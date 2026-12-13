/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section5.CompleteFinitenessGeneral
import CountingOMinimal.Section5.RankTwoCrofton
import CountingOMinimal.Section5.CellPointCrofton

/-!
# §5: Lemma 5.8 — the coordinate Crofton inequality — proved in full generality

**`lemma_5_8_unconditional`**: for every o-minimal structure `S`, every definable family
`Z ⊆ Space (m + n)` with bounded fibres, every `j ≥ 1` and every `T` with `dim Z_T ≤ j`, there are
constants `E_I`, **independent of the parameter `T`**, with

  `(H n j).real (Z_T) ≤ ∑_{|I| = j} E_I · Vol_j(π_I (Z_T))`.

This is the paper's Lemma 5.8 verbatim, with no hypothesis beyond the paper's own.

The proof generalises the planar argument of `Extras/Supplements/Section5/PlanarCellCrofton.lean` to arbitrary `j`:
`ScaledFiberCrofton` is the scaled point-Crofton bound (multiplicative in a constant), built up over
finite unions (`scaledFiberCrofton_union`, `scaledFiberCrofton_sUnion_finset`) and over the singular
locus (`scaledFiberCrofton_of_null`, via the singular-locus nullity of
`Section5/CompleteFinitenessGeneral.lean`); a C¹ cell refinement yields open subsets on which a
`j × j` coordinate minor is nonzero (`scaledFiberCrofton_open_inverse_selection`,
`injective_of_scalarMinor_ne_zero`), the injective layers are disjointed definably
(`definable_disjointed_fin_general`, `disjoint_image_of_injOn_general`), and each is bounded by
`inverseAreaConst` through the affine Cauchy–Binet bound of `Section5/LinearCrofton.lean`.  The
degenerate case `n ≤ j` is `Section5/Lemma58Degenerate.lean`.

With `Section6/FinitenessResolved.lean` this gives Lemma 6.2 and Proposition 6.1 unconditionally.
-/

/-!
# Coordinate Crofton in arbitrary dimension

A scaled upper point-Crofton bound for definable sets, using the general
maximal-rank atlas. The scale is absorbed into the constants of Lemma 5.8.
-/

namespace CountingOMinimal.GeneralCrofton

open MeasureTheory Set Function Bornology Filter Topology
open scoped ENNReal NNReal MeasureTheory BigOperators ContDiff
open CroftonFiniteness MaximalRank CodimOne GraphChart

noncomputable section

/-- The sum of all coordinate point-multiplicity integrals. -/
def coordinateFiberSum {n : ℕ} (j : ℕ) (A : Set (Space n)) : ℝ≥0∞ :=
  ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
    ∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞)

/-- Upper point Crofton with a dimension-dependent multiplicative constant. -/
def ScaledFiberCrofton {n : ℕ} (j : ℕ) (K : ℝ≥0∞) (A : Set (Space n)) : Prop :=
  H n j A ≤ K * coordinateFiberSum j A

lemma coordinateFiberSum_mono {n j : ℕ} {A B : Set (Space n)} (hAB : A ⊆ B) :
    coordinateFiberSum j A ≤ coordinateFiberSum j B := by
  unfold coordinateFiberSum
  apply Finset.sum_le_sum
  intro I _hI
  apply lintegral_mono
  intro y
  apply ENat.toENNReal_mono
  apply Set.encard_mono
  intro x hx
  exact ⟨hAB hx.1, hx.2⟩

lemma scaledFiberCrofton_of_null {n j : ℕ} {K : ℝ≥0∞} {A : Set (Space n)}
    (hA : H n j A = 0) : ScaledFiberCrofton j K A := by
  unfold ScaledFiberCrofton
  rw [hA]
  exact bot_le

lemma scaledFiberCrofton_union {n j : ℕ} {K : ℝ≥0∞} {A B : Set (Space n)}
    (hAB : Disjoint A B) (hA : ScaledFiberCrofton j K A)
    (hB : ScaledFiberCrofton j K B) : ScaledFiberCrofton j K (A ∪ B) := by
  unfold ScaledFiberCrofton coordinateFiberSum at hA hB ⊢
  calc
    H n j (A ∪ B) ≤ H n j A + H n j B := measure_union_le _ _
    _ ≤ K * (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          ∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞)) +
        K * ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          ∫⁻ y : I → ℝ, (fiberCount I B y : ℝ≥0∞) := add_le_add hA hB
    _ = K * ((∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          ∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞)) +
        ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          ∫⁻ y : I → ℝ, (fiberCount I B y : ℝ≥0∞)) := by rw [mul_add]
    _ ≤ K * ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ∫⁻ y : I → ℝ, (fiberCount I (A ∪ B) y : ℝ≥0∞) := by
      apply mul_le_mul_right
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro I _hI
      calc
        (∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞)) +
            ∫⁻ y : I → ℝ, (fiberCount I B y : ℝ≥0∞) ≤
            ∫⁻ y : I → ℝ, ((fiberCount I A y : ℝ≥0∞) +
              (fiberCount I B y : ℝ≥0∞)) := le_lintegral_add _ _
        _ = ∫⁻ y : I → ℝ, (fiberCount I (A ∪ B) y : ℝ≥0∞) := by
          apply lintegral_congr
          intro y
          rw [fiberCount_union hAB]

lemma scaledFiberCrofton_sUnion_finset {n j : ℕ} {K : ℝ≥0∞}
    (D : Finset (Set (Space n)))
    (hdisj : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B)
    (hpiece : ∀ A ∈ D, ScaledFiberCrofton j K A) :
    ScaledFiberCrofton j K (⋃₀ (D : Set (Set (Space n)))) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [ScaledFiberCrofton, coordinateFiberSum]
  | @insert A D hAD ih =>
      have hAunion : Disjoint A (⋃₀ (D : Set (Set (Space n)))) := by
        rw [Set.disjoint_left]
        intro x hxA hx
        obtain ⟨B, hBD, hxB⟩ := hx
        exact Set.disjoint_left.1 (hdisj A (Finset.mem_insert_self A D)
          B (Finset.mem_insert_of_mem hBD) (by intro h; subst B; exact hAD hBD)) hxA hxB
      have hdisj' : ∀ B ∈ D, ∀ C ∈ D, B ≠ C → Disjoint B C := by
        intro B hB C hC hBC
        exact hdisj B (Finset.mem_insert_of_mem hB) C
          (Finset.mem_insert_of_mem hC) hBC
      have hpiece' : ∀ B ∈ D, ScaledFiberCrofton j K B := by
        intro B hB
        exact hpiece B (Finset.mem_insert_of_mem hB)
      rw [Finset.coe_insert, sUnion_insert]
      exact scaledFiberCrofton_union hAunion
        (hpiece A (Finset.mem_insert_self A D)) (ih hdisj' hpiece')

/-- On a set where a coordinate projection is injective, its point
multiplicity is the indicator of the projected image. -/
theorem lintegral_fiberCount_eq_volume_of_injOn {n : ℕ} (I : Finset (Fin n))
    {A : Set (Space n)} (hinj : InjOn I.restrict A)
    (hmeas : MeasurableSet (I.restrict '' A)) :
    (∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞)) = volume (I.restrict '' A) := by
  classical
  have hsub (y : I → ℝ) : (A ∩ {x | I.restrict x = y}).Subsingleton := by
    intro z hz w hw
    exact hinj hz.1 hw.1 (hz.2.trans hw.2.symm)
  have hcount (y : I → ℝ) : (fiberCount I A y : ℝ≥0∞) =
      (I.restrict '' A).indicator (fun _ => (1 : ℝ≥0∞)) y := by
    change (((A ∩ {x | I.restrict x = y}).encard : ENat) : ℝ≥0∞) = _
    by_cases hy : y ∈ I.restrict '' A
    · obtain ⟨z, hzA, hzy⟩ := hy
      have hz : z ∈ A ∩ {x | I.restrict x = y} := ⟨hzA, hzy⟩
      rw [(hsub y).eq_singleton_of_mem hz]
      have hy' : y ∈ I.restrict '' A := ⟨z, hzA, hzy⟩
      simp [Set.indicator_of_mem, hy']
    · have hempty : A ∩ {x | I.restrict x = y} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro z hz
        exact hy ⟨z, hz.1, hz.2⟩
      rw [hempty]
      simp [Set.indicator_of_notMem, hy]
  simp_rw [hcount]
  exact lintegral_indicator_one hmeas

/-- The constant furnished by inversion of a dominant coordinate minor. -/
def inverseAreaConst (d n : ℕ) : ℝ≥0∞ :=
  (chartAreaConst d n ((d : NNReal) + 1) : ℝ≥0∞) ^ (d : ℝ)

/-- A nonzero square coordinate minor forces its row selection to be injective. -/
lemma injective_of_scalarMinor_ne_zero {d n : ℕ} {G : Space d → Space n}
    {e : Fin d → Fin n} {p : Space d} (h : scalarMinor G e p ≠ 0) : Injective e := by
  intro a b hab
  by_contra hne
  apply h
  unfold scalarMinor
  apply Matrix.det_zero_of_row_eq hne
  funext c
  simp [hab]

/-- One open chart on which a selected coordinate projection is injective and
has a dominant nonzero minor. -/
theorem scaledFiberCrofton_open_inverse_selection {d n : ℕ}
    {G : Space d → Space n} {U : Set (Space d)} {e : Fin d → Fin n}
    (hU : IsOpen U) (hG : ContDiffOn ℝ 1 G U)
    (hF : InjOn (coordinateSelection G e) U)
    (hδ : ∀ p ∈ U, scalarMinor G e p ≠ 0)
    (hminor : ∀ p ∈ U, ∀ e' : Fin d → Fin n,
      |scalarMinor G e' p| ≤ |scalarMinor G e p|) :
    ScaledFiberCrofton d (inverseAreaConst d n) (G '' U) := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · simp [ScaledFiberCrofton, coordinateFiberSum]
  obtain ⟨p₀, hp₀⟩ := hUne
  have he : Injective e := injective_of_scalarMinor_ne_zero (hδ p₀ hp₀)
  let P : Space d → Space d := coordinateSelection G e
  let g : Space d → Space d := Function.invFunOn P U
  have hVopen : IsOpen (P '' U) := isOpen_image_coordinateSelection hU hG e hδ
  have hGat (p : Space d) (hp : p ∈ U) : DifferentiableAt ℝ G p :=
    (hG.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
  have hdet (p : Space d) (hp : p ∈ U) : (fderiv ℝ P p).det ≠ 0 := by
    change (fderiv ℝ (coordinateSelection G e) p).det ≠ 0
    rw [← scalarMinor_eq_fderiv_det e (hGat p hp)]
    exact hδ p hp
  have hder (p : Space d) (hp : p ∈ U) : HasFDerivAt g
      (((fderiv ℝ P p).toContinuousLinearEquivOfDetNeZero (hdet p hp)).symm :
        Space d →L[ℝ] Space d) (P p) := by
    exact hasFDerivAt_preimageOn_coordinateSelection hU hG e hF hp (hdet p hp)
  have hcomp (p : Space d) (hp : p ∈ U) : HasFDerivAt (G ∘ g)
      (fderiv ℝ G (g (P p)) ∘L
        (((fderiv ℝ P p).toContinuousLinearEquivOfDetNeZero (hdet p hp)).symm :
          Space d →L[ℝ] Space d)) (P p) := by
    have hg : g (P p) = p := hF.leftInvOn_invFunOn hp
    have hout : HasFDerivAt G (fderiv ℝ G (g (P p))) (g (P p)) := by
      rw [hg]
      exact (hGat p hp).hasFDerivAt
    exact hout.comp (P p) (hder p hp)
  have hnorm (p : Space d) (hp : p ∈ U) :
      ‖fderiv ℝ G p ∘L
        (((fderiv ℝ P p).toContinuousLinearEquivOfDetNeZero (hdet p hp)).symm :
          Space d →L[ℝ] Space d)‖ ≤ (d : ℝ) := by
    apply norm_comp_symm_le_of_minor
    · rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero, matrixOf_det]
      exact hdet p hp
    · intro k j
      rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
      change |((matrixOf (fderiv ℝ (coordinateSelection G e) p)).updateRow j
        (matrixOf (fderiv ℝ G p) k)).det| ≤ |(matrixOf (fderiv ℝ P p)).det|
      rw [updateRow_matrixOf_fderiv e (hGat p hp) k j, matrixOf_det]
      change |scalarMinor G (Function.update e j k) p| ≤
        |(fderiv ℝ (coordinateSelection G e) p).det|
      rw [← scalarMinor_eq_fderiv_det e (hGat p hp)]
      exact hminor p hp (Function.update e j k)
  have harea : H n d (G '' U) ≤ inverseAreaConst d n *
      volume ((Finset.univ.image e : Finset (Fin n)).restrict '' (G '' U)) := by
    rw [← comp_preimageOn_coordinateSelection_image G e U hF]
    have h := RankTwoCrofton.H_image_le_selection_projection e he
      hVopen.measurableSet (F := G ∘ g) (K := (d : NNReal)) (by
        rintro q ⟨p, hp, rfl⟩
        exact (hcomp p hp).differentiableAt.differentiableWithinAt) (by
        rintro q ⟨p, hp, rfl⟩
        have hd := hcomp p hp
        rw [hd.differentiableAt.fderivWithin (hVopen.uniqueDiffWithinAt ⟨p, hp, rfl⟩),
          hd.fderiv]
        have hg : g (P p) = p := hF.leftInvOn_invFunOn hp
        rw [hg]
        rw [← NNReal.coe_le_coe]
        push_cast
        exact hnorm p hp) (by
        rintro q ⟨p, hp, rfl⟩
        change coordMap e ((G ∘ g) (P p)) = P p
        rw [Function.comp_apply, show g (P p) = p from hF.leftInvOn_invFunOn hp]
        rfl)
    simpa only [inverseAreaConst] using h
  have houtinj : InjOn (coordMap e) (G '' U) := by
    rintro z ⟨p, hp, rfl⟩ w ⟨q, hq, rfl⟩ hzw
    have hpq : p = q := hF hp hq hzw
    rw [hpq]
  have hrestrictinj : InjOn (Finset.univ.image e : Finset (Fin n)).restrict (G '' U) := by
    intro z hz w hw hzw
    apply houtinj hz hw
    apply (selectionMeasurableEquiv e he).injective
    simpa only [selectionMeasurableEquiv_coordMap] using hzw
  have hselimage : coordMap e '' (G '' U) = P '' U := by
    rw [Set.image_image]
    rfl
  have himage : selectionMeasurableEquiv e he '' (coordMap e '' (G '' U)) =
      (Finset.univ.image e : Finset (Fin n)).restrict '' (G '' U) := by
    rw [Set.image_image]
    congr 1
    funext x
    exact selectionMeasurableEquiv_coordMap e he x
  have hrestrictimage :
      (Finset.univ.image e : Finset (Fin n)).restrict '' (G '' U) =
        selectionMeasurableEquiv e he '' (P '' U) := by
    rw [← hselimage]
    exact himage.symm
  have hmeas : MeasurableSet
      ((Finset.univ.image e : Finset (Fin n)).restrict '' (G '' U)) := by
    rw [hrestrictimage]
    exact (selectionMeasurableEquiv e he).measurableSet_image.2 hVopen.measurableSet
  have hcount := lintegral_fiberCount_eq_volume_of_injOn
    (Finset.univ.image e : Finset (Fin n)) hrestrictinj hmeas
  have hmem : (Finset.univ.image e : Finset (Fin n)) ∈
      Finset.powersetCard d (Finset.univ : Finset (Fin n)) := by
    apply Finset.mem_powersetCard.mpr
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ he]
    simp
  unfold ScaledFiberCrofton coordinateFiberSum
  calc
    H n d (G '' U) ≤ inverseAreaConst d n *
        volume ((Finset.univ.image e : Finset (Fin n)).restrict '' (G '' U)) := harea
    _ = inverseAreaConst d n * ∫⁻ y : ↥(Finset.univ.image e : Finset (Fin n)) → ℝ,
        (fiberCount (Finset.univ.image e : Finset (Fin n)) (G '' U) y : ℝ≥0∞) := by
      rw [hcount]
    _ ≤ inverseAreaConst d n * ∑ I ∈ Finset.powersetCard d (Finset.univ : Finset (Fin n)),
        ∫⁻ y : I → ℝ, (fiberCount I (G '' U) y : ℝ≥0∞) := by
      apply mul_le_mul_right
      exact Finset.single_le_sum
        (f := fun I : Finset (Fin n) => ∫⁻ y : I → ℝ, (fiberCount I (G '' U) y : ℝ≥0∞))
        (fun _ _ => by simp) hmem

end
end CountingOMinimal.GeneralCrofton


namespace CountingOMinimal.GeneralCrofton

open MeasureTheory Set Function Bornology Filter Topology
open scoped ENNReal NNReal MeasureTheory BigOperators ContDiff
open CroftonFiniteness MaximalRank CodimOne GraphChart

noncomputable section

lemma disjoint_image_of_injOn_general {d n : ℕ} {G : Space d → Space n}
    {B : Set (Space d)} (hinj : InjOn G B) {C D : Set (Space d)}
    (hCB : C ⊆ B) (hDB : D ⊆ B) (hCD : Disjoint C D) :
    Disjoint (G '' C) (G '' D) := by
  rw [Set.disjoint_left]
  rintro z ⟨p, hpC, rfl⟩ ⟨q, hqD, hqz⟩
  have hpq : p = q := hinj (hCB hpC) (hDB hqD) hqz.symm
  subst q
  exact Set.disjoint_left.mp hCD hpC hqD

lemma definable_disjointed_fin_general (S : OMinStructure) {d N : ℕ}
    {L : Fin N → Set (Space d)} (hL : ∀ i, S.Definable d (L i)) (i : Fin N) :
    S.Definable d (disjointed L i) := by
  classical
  have hprevious : S.Definable d (⋂ j ∈ Finset.Iio i, (L j)ᶜ) := by
    apply definable_biInter S (Finset.Iio i)
    intro j hj
    exact S.definable_compl d (hL j)
  have heq : disjointed L i = L i ∩ ⋂ j ∈ Finset.Iio i, (L j)ᶜ := by
    rw [disjointed_eq_inter_compl]
    ext p
    simp
  rw [heq]
  exact S.definable_inter (hL i) hprevious

/-- An open cell inside an injective layer of a dominant-minor patch. -/
theorem scaledFiberCrofton_open_subset_dominant {d n : ℕ}
    {G : Space d → Space n} {B C L : Set (Space d)} {e : Fin d → Fin n}
    (hCopen : IsOpen C) (hG : ContDiffOn ℝ 1 G B)
    (hCL : C ⊆ L) (hLR : L ⊆ dominantMinorRegion G B e)
    (hinj : InjOn (coordinateSelection G e) L) :
    ScaledFiberCrofton d (inverseAreaConst d n) (G '' C) := by
  have hCB : C ⊆ B := fun p hp => (mem_dominantMinorRegion.mp (hLR (hCL hp))).1
  apply scaledFiberCrofton_open_inverse_selection hCopen (hG.mono hCB) (hinj.mono hCL)
  · intro p hp
    exact (mem_dominantMinorRegion.mp (hLR (hCL hp))).2.1
  · intro p hp e'
    exact (mem_dominantMinorRegion.mp (hLR (hCL hp))).2.2 e'

/-- A definable injective layer in one dominant-minor patch. -/
theorem scaledFiberCrofton_injective_layer_dominant (S : OMinStructure)
    {d n : ℕ} (hd : 0 < d) {G : Space d → Space n} {B L : Set (Space d)}
    {e : Fin d → Fin n} (hL : S.Definable d L)
    (hLR : L ⊆ dominantMinorRegion G B e)
    (hF : InjOn (coordinateSelection G e) L)
    (hG : ContDiffOn ℝ 1 G B) (hGdef : S.Definable (d + n) (graphOf G))
    (hinjG : InjOn G B) :
    ScaledFiberCrofton d (inverseAreaConst d n) (G '' L) := by
  classical
  rcases L.eq_empty_or_nonempty with rfl | hLne
  · simpa using scaledFiberCrofton_of_null (j := d) (K := inverseAreaConst d n)
      (A := (∅ : Set (Space n))) (by simp)
  obtain ⟨D, hDcell, hDdisj, hDcover, hDadapted⟩ :=
    theorem36Hypothesis_unconditional (S := S) d hd L hL
  let E : Finset (Set (Space d)) := D.filter (fun C => C ⊆ L)
  have hsubB (C : Set (Space d)) (hCE : C ∈ E) : C ⊆ B := by
    have hCL := (Finset.mem_filter.mp hCE).2
    intro q hq
    exact (mem_dominantMinorRegion.mp (hLR (hCL hq))).1
  have hleon (C : Set (Space d)) (hCE : C ∈ E) : C ⊆ L :=
    (Finset.mem_filter.mp hCE).2
  have hAE : G '' L = ⋃₀ ((E.image fun C => G '' C : Finset (Set (Space n))) :
      Set (Set (Space n))) := by
    apply Set.Subset.antisymm
    · rintro z ⟨q, hqL, rfl⟩
      obtain ⟨C, hCD, hqC⟩ := hDcover q
      have hCL : C ⊆ L := by
        rcases hDadapted C hCD with hCL | hdisj
        · exact hCL
        · exact False.elim (Set.disjoint_left.mp hdisj hqC hqL)
      have hCE : C ∈ E := Finset.mem_filter.mpr ⟨hCD, hCL⟩
      exact ⟨G '' C, by simp only [Finset.coe_image, Set.mem_image]; exact ⟨C, hCE, rfl⟩,
        ⟨q, hqC, rfl⟩⟩
    · rintro z ⟨A, hA, hzA⟩
      simp only [Finset.coe_image, Set.mem_image] at hA
      obtain ⟨C, hCE, rfl⟩ := hA
      obtain ⟨q, hqC, rfl⟩ := hzA
      exact ⟨q, hleon C hCE hqC, rfl⟩
  rw [hAE]
  apply scaledFiberCrofton_sUnion_finset
  · intro A hA B' hB' hne
    obtain ⟨C, hCE, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨C', hCE', rfl⟩ := Finset.mem_image.mp hB'
    apply disjoint_image_of_injOn_general hinjG (hsubB C hCE) (hsubB C' hCE')
    apply hDdisj C ((Finset.mem_filter.mp hCE).1) C' ((Finset.mem_filter.mp hCE').1)
    intro hcc
    apply hne
    rw [hcc]
  · intro A hA
    obtain ⟨C, hCE, rfl⟩ := Finset.mem_image.mp hA
    have hdata : C ∈ D ∧ C ⊆ L := Finset.mem_filter.mp hCE
    obtain ⟨k, hC⟩ := hDcell C hdata.1
    by_cases hk : k = d
    · subst k
      exact scaledFiberCrofton_open_subset_dominant
        (hC.isOpen_of_index_eq rfl) hG hdata.2 hLR hF
    · have hlt : k < d := lt_of_le_of_ne hC.index_le hk
      have hrect := ImmersionFiniteness.isJRectifiableModuloNull_definable_image_cell_noContinuity
        S k (fun l hl _ => BandStep.c1RefinedBase_pos_all_proved S l hl) hC G hGdef
      exact scaledFiberCrofton_of_null (hrect.higher_measure_eq_zero hlt)

/-- A whole dominant-minor patch, assembled from disjoint definable layers. -/
theorem scaledFiberCrofton_dominantMinorRegion (S : OMinStructure)
    {d n : ℕ} (hd : 0 < d) {G : Space d → Space n} {B : Set (Space d)}
    (hB : S.Definable d B) (hBopen : IsOpen B)
    (hG : ContDiffOn ℝ 1 G B) (hGdef : S.Definable (d + n) (graphOf G))
    (hinjG : InjOn G B) (e : Fin d → Fin n) :
    ScaledFiberCrofton d (inverseAreaConst d n) (G '' dominantMinorRegion G B e) := by
  classical
  obtain ⟨N, L, hLdef, hLR, hF, hcover⟩ :=
    exists_layers_dominantMinorRegion S hd hB hGdef hBopen hG e
  let L' : Fin N → Set (Space d) := disjointed L
  have hL'def (i : Fin N) : S.Definable d (L' i) :=
    definable_disjointed_fin_general S hLdef i
  have hL'sub (i : Fin N) : L' i ⊆ L i := disjointed_subset L i
  have hL'R (i : Fin N) : L' i ⊆ dominantMinorRegion G B e :=
    (hL'sub i).trans (hLR i)
  have hL'B (i : Fin N) : L' i ⊆ B := by
    intro p hp
    exact (mem_dominantMinorRegion.mp (hL'R i hp)).1
  have hcover' : dominantMinorRegion G B e ⊆ ⋃ i, L' i := by
    intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hp)
    have hunion : (⋃ i, L' i) = ⋃ i, L i := iUnion_disjointed
    exact hunion.symm ▸ mem_iUnion.mpr ⟨i, hi⟩
  let E : Finset (Set (Space n)) := Finset.univ.image fun i : Fin N => G '' L' i
  have hAE : G '' dominantMinorRegion G B e = ⋃₀ (E : Set (Set (Space n))) := by
    apply Set.Subset.antisymm
    · rintro z ⟨p, hp, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover' hp)
      refine ⟨G '' L' i, ?_, ⟨p, hi, rfl⟩⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    · rintro z ⟨A, hA, hzA⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨p, hp, rfl⟩ := hzA
      exact ⟨p, hL'R i hp, rfl⟩
  rw [hAE]
  apply scaledFiberCrofton_sUnion_finset
  · intro A hA C hC hne
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hC
    apply disjoint_image_of_injOn_general hinjG (hL'B i) (hL'B k)
    apply disjoint_disjointed L
    intro hik
    apply hne
    rw [hik]
  · intro A hA
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hA
    exact scaledFiberCrofton_injective_layer_dominant S hd (hL'def i) (hL'R i)
      ((hF i).mono (hL'sub i)) hG hGdef hinjG

/-- The number of all coordinate selections times the inverse-chart constant. -/
def regularAreaConst (d n : ℕ) : ℝ≥0∞ :=
  (Fintype.card (Fin d → Fin n) : ℝ≥0∞) * inverseAreaConst d n

/-- The regular part of an open injective C1 chart. -/
theorem scaledFiberCrofton_regularRegion (S : OMinStructure)
    {d n : ℕ} (hd : 0 < d) {G : Space d → Space n} {B : Set (Space d)}
    (hB : S.Definable d B) (hBopen : IsOpen B)
    (hG : ContDiffOn ℝ 1 G B) (hGdef : S.Definable (d + n) (graphOf G))
    (hinjG : InjOn G B) :
    H n d (G '' regularRegion G B) ≤ regularAreaConst d n * coordinateFiberSum d (G '' B) := by
  classical
  let R : ℝ≥0∞ := coordinateFiberSum d (G '' B)
  let D : (Fin d → Fin n) → Set (Space d) := fun e => dominantMinorRegion G B e
  have hcover : G '' regularRegion G B ⊆ ⋃ e, G '' D e := by
    rintro z ⟨p, hp, rfl⟩
    obtain ⟨hpB, e₀, he₀⟩ := mem_regularRegion.mp hp
    obtain ⟨e, he⟩ := exists_mem_dominantMinorRegion hpB ⟨e₀, he₀⟩
    exact mem_iUnion.mpr ⟨e, ⟨p, he, rfl⟩⟩
  have hdom (e : Fin d → Fin n) :
      H n d (G '' D e) ≤ inverseAreaConst d n * R := by
    have hscaled := scaledFiberCrofton_dominantMinorRegion S hd hB hBopen hG hGdef hinjG e
    apply hscaled.trans
    apply mul_le_mul_right
    exact coordinateFiberSum_mono (image_mono (show D e ⊆ B from
      fun p hp => (mem_dominantMinorRegion.mp hp).1))
  calc
    H n d (G '' regularRegion G B) ≤ H n d (⋃ e, G '' D e) := measure_mono hcover
    _ ≤ ∑' e : Fin d → Fin n, H n d (G '' D e) := measure_iUnion_le _
    _ = ∑ e : Fin d → Fin n, H n d (G '' D e) := by rw [tsum_fintype]
    _ ≤ ∑ _e : Fin d → Fin n, inverseAreaConst d n * R :=
      Finset.sum_le_sum fun e _ => hdom e
    _ = (Fintype.card (Fin d → Fin n) : ℝ≥0∞) * (inverseAreaConst d n * R) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = regularAreaConst d n * R := by rw [regularAreaConst, mul_assoc]

/-- A bounded open injective definable C1 chart. -/
theorem scaledFiberCrofton_open_injective_c1 (S : OMinStructure)
    {d n : ℕ} (hd : 0 < d) {G : Space d → Space n} {B : Set (Space d)}
    (hB : S.Definable d B) (hBopen : IsOpen B)
    (hG : ContDiffOn ℝ 1 G B) (hGdef : S.Definable (d + n) (graphOf G))
    (hinjG : InjOn G B) (hbdd : IsBounded (G '' B)) :
    ScaledFiberCrofton d (regularAreaConst d n) (G '' B) := by
  have hsing : H n d (G '' (B \ regularRegion G B)) = 0 :=
    H_singularRegion_null S hd hB hBopen hG hGdef hbdd
  have hreg := scaledFiberCrofton_regularRegion S hd hB hBopen hG hGdef hinjG
  have hsub : G '' B ⊆ G '' regularRegion G B ∪ G '' (B \ regularRegion G B) := by
    rintro z ⟨p, hp, rfl⟩
    by_cases hpR : p ∈ regularRegion G B
    · exact Or.inl ⟨p, hpR, rfl⟩
    · exact Or.inr ⟨p, ⟨hp, hpR⟩, rfl⟩
  unfold ScaledFiberCrofton
  calc
    H n d (G '' B) ≤ H n d (G '' regularRegion G B) + H n d (G '' (B \ regularRegion G B)) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ = H n d (G '' regularRegion G B) := by rw [hsing, add_zero]
    _ ≤ regularAreaConst d n * coordinateFiberSum d (G '' B) := hreg

end
end CountingOMinimal.GeneralCrofton


namespace CountingOMinimal.GeneralCrofton

open MeasureTheory Set Function Bornology Filter Topology
open scoped ENNReal NNReal MeasureTheory BigOperators ContDiff
open CroftonFiniteness MaximalRank CodimOne GraphChart

noncomputable section

/-- A bounded definable cell chart of arbitrary positive index. -/
theorem scaledFiberCrofton_cellChart (S : OMinStructure) {d n : ℕ} (hd : 0 < d)
    {C : Set (Space n)} (c : CellChart n d C)
    (hcdef : S.Definable (d + n) (graphOf c.φ)) (hbdd : IsBounded C) :
    ScaledFiberCrofton d (regularAreaConst d n) C := by
  classical
  let G : Space d → Space n := c.φ
  have hGdef : S.Definable (d + n) (graphOf G) := hcdef
  have hinjG : InjOn G univ := by
    intro p hp q hq hpq
    have h := congrArg c.ψ hpq
    change c.ψ (c.φ p) = c.ψ (c.φ q) at h
    rw [c.left p, c.left q] at h
    exact h
  have hC : G '' univ = C := by
    apply Set.Subset.antisymm
    · rintro z ⟨p, -, rfl⟩
      exact c.mapsTo (mem_univ p)
    · intro q hq
      obtain ⟨p, hp⟩ := c.surjOn q hq
      exact ⟨p, mem_univ p, hp⟩
  have hGbd : IsBounded (G '' univ) := by
    rw [hC]
    exact hbdd
  let fs : Finset (Space d → ℝ) :=
    Finset.univ.image (fun i : Fin n => fun u => G u i)
  have hfs : ∀ f ∈ fs, S.Definable (d + 1) (graphOn f) := by
    intro f hf
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hf
    exact definable_graphOn_coordinate S hGdef i
  obtain ⟨D, ⟨hDcell, hDdisj, hDcover, -⟩, -, hDcont⟩ :=
    (BandStep.c1RefinedBase_pos_all_proved S d hd) ∅ fs univ (by simp) hfs
      (definable_univ S d)
  let E : Finset (Set (Space n)) := D.image fun B => G '' B
  have hCB (B : Set (Space d)) : B ⊆ (univ : Set (Space d)) := subset_univ _
  have hAE : C = ⋃₀ (E : Set (Set (Space n))) := by
    rw [← hC]
    apply Set.Subset.antisymm
    · rintro z ⟨p, -, rfl⟩
      obtain ⟨B, hBD, hpB⟩ := hDcover p
      refine ⟨G '' B, Finset.mem_image.mpr ⟨B, hBD, rfl⟩, ⟨p, hpB, rfl⟩⟩
    · rintro z ⟨A, hA, hzA⟩
      obtain ⟨B, hBD, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨p, hpB, rfl⟩ := hzA
      exact ⟨p, mem_univ p, rfl⟩
  rw [hAE]
  apply scaledFiberCrofton_sUnion_finset
  · intro A hA B' hB' hne
    obtain ⟨B, hBD, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨B', hBD', rfl⟩ := Finset.mem_image.mp hB'
    apply disjoint_image_of_injOn_general hinjG (hCB B) (hCB B')
    apply hDdisj B hBD B' hBD'
    intro hBB
    apply hne
    rw [hBB]
  · intro A hA
    obtain ⟨B, hBD, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨e, hBcell⟩ := hDcell B hBD
    by_cases he : e = d
    · subst e
      apply scaledFiberCrofton_open_injective_c1 S hd (IsCell.definable S hBcell)
        (hBcell.isOpen_of_index_eq rfl) _ hGdef (hinjG.mono (hCB B))
        (hGbd.subset (image_mono (hCB B)))
      apply contDiffOn_pi.mpr
      intro i
      exact hDcont B hBD (fun u => G u i)
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    · have helt : e < d := lt_of_le_of_ne hBcell.index_le he
      have hrect := ImmersionFiniteness.isJRectifiableModuloNull_definable_image_cell_noContinuity
        S e (fun k hk _ => BandStep.c1RefinedBase_pos_all_proved S k hk) hBcell G hGdef
      exact scaledFiberCrofton_of_null (hrect.higher_measure_eq_zero helt)

/-- Every bounded cell of positive index has scaled upper point Crofton. -/
theorem scaledFiberCrofton_cell_index (S : OMinStructure) {d n : ℕ} (hd : 0 < d)
    {C : Set (Space n)} (hC : IsCell S n C d) (hbdd : IsBounded C) :
    ScaledFiberCrofton d (regularAreaConst d n) C := by
  obtain ⟨c, hcdef⟩ := IsCell.exists_definableCellChart (S := S) hC
  exact scaledFiberCrofton_cellChart S hd c hcdef hbdd

/-- Every bounded definable set of dimension at most a positive proper index
has scaled upper point Crofton. -/
theorem scaledFiberCrofton_definable_dim_le (S : OMinStructure)
    {n j : ℕ} (hn : 0 < n) (hj : 0 < j) (hjn : j < n) {A : Set (Space n)}
    (hA : S.Definable n A) (hbdd : IsBounded A)
    (hdim : dim S n A ≤ (j : WithBot ℕ)) :
    ScaledFiberCrofton j (regularAreaConst j n) A := by
  classical
  obtain ⟨D, hDcell, hDdisj, hDcover, hDadapted⟩ :=
    theorem36Hypothesis_unconditional (S := S) n hn A hA
  let E : Finset (Set (Space n)) := D.filter (fun C => C ⊆ A)
  have hAE : A = ⋃₀ (E : Set (Set (Space n))) := by
    apply Set.Subset.antisymm
    · intro x hxA
      obtain ⟨C, hCD, hxC⟩ := hDcover x
      have hCA : C ⊆ A := by
        rcases hDadapted C hCD with hCA | hdisj
        · exact hCA
        · exact False.elim (Set.disjoint_left.1 hdisj hxC hxA)
      exact ⟨C, by simp [E, hCD, hCA], hxC⟩
    · intro x hx
      obtain ⟨C, hCE, hxC⟩ := hx
      exact ((Finset.mem_filter.1 hCE).2) hxC
  rw [hAE]
  apply scaledFiberCrofton_sUnion_finset
  · intro C hCE C' hCE' hne
    exact hDdisj C ((Finset.mem_filter.1 hCE).1)
      C' ((Finset.mem_filter.1 hCE').1) hne
  · intro C hCE
    have hdata : C ∈ D ∧ C ⊆ A := Finset.mem_filter.1 hCE
    obtain ⟨e, hC⟩ := hDcell C hdata.1
    have hej : e ≤ j := by
      exact_mod_cast (le_dim_of_cell hC hdata.2).trans hdim
    by_cases he : e = j
    · subst e
      exact scaledFiberCrofton_cell_index S hj hC (hbdd.subset hdata.2)
    · have hnull : H n j C = 0 :=
        (isJRectifiableModuloNull_cell_all S hC).higher_measure_eq_zero (by omega)
      exact scaledFiberCrofton_of_null hnull

lemma inverseAreaConst_ne_top (d n : ℕ) : inverseAreaConst d n ≠ ⊤ := by
  unfold inverseAreaConst
  exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (by exact ENNReal.coe_ne_top)

lemma regularAreaConst_ne_top (d n : ℕ) : regularAreaConst d n ≠ ⊤ := by
  unfold regularAreaConst
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (inverseAreaConst_ne_top d n)

/-- **Lemma 5.8 in every dimension**, with constants independent of the family
parameter. -/
theorem lemma_5_8_unconditional {m n : ℕ} (S : OMinStructure)
    (Z : Set (Space (m + n))) (hZ : S.IsDefinableFamily Z)
    (j : ℕ) (hj : 1 ≤ j) (hbdd : ∀ T : Space m, Bornology.IsBounded (fiber Z T))
    (hdim : ∀ T : Space m, dim S n (fiber Z T) ≤ (j : WithBot ℕ)) :
    ∃ E : Finset (Fin n) → ℝ, ∀ T : Space m,
      (H n j).real (fiber Z T) ≤
        ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          E I * volume.real (I.restrict '' fiber Z T) := by
  classical
  by_cases hjn : n ≤ j
  · exact lemma_5_8_of_le S Z hZ (j := j) hj hbdd hdim hjn
  have hjn' : j < n := Nat.lt_of_not_ge hjn
  have hn : 0 < n := by omega
  let K : ℝ≥0∞ := regularAreaConst j n
  let P := Finset.powersetCard j (Finset.univ : Finset (Fin n))
  have hreal (T : Space m) : (H n j).real (fiber Z T) ≤
      K.toReal * ∑ I ∈ P, fiberIntegral I (fiber Z T) := by
    have hupper : H n j (fiber Z T) ≤ K * ∑ I ∈ P,
        ∫⁻ y : I → ℝ, (fiberCount I (fiber Z T) y : ℝ≥0∞) := by
      simpa only [K, P, ScaledFiberCrofton, coordinateFiberSum] using
        scaledFiberCrofton_definable_dim_le S hn (by omega) hjn'
          (lemma_3_1_vi_proof S hZ T) (hbdd T) (hdim T)
    have hItop (I : Finset (Fin n)) (hI : I ∈ P) :
        (∫⁻ y : I → ℝ, (fiberCount I (fiber Z T) y : ℝ≥0∞)) ≠ ⊤ := by
      apply fiberLintegral_ne_top_of_bounded_dim_le S hn Z hZ I hbdd _ T
      intro U
      rw [show I.card = j from (Finset.mem_powersetCard.mp hI).2]
      exact hdim U
    have hQtop : (∑ I ∈ P, ∫⁻ y : I → ℝ,
        (fiberCount I (fiber Z T) y : ℝ≥0∞)) ≠ ⊤ := ENNReal.sum_ne_top.mpr hItop
    have hKtop : K ≠ ⊤ := regularAreaConst_ne_top j n
    change (H n j (fiber Z T)).toReal ≤ _
    calc
      (H n j (fiber Z T)).toReal ≤ (K * ∑ I ∈ P, ∫⁻ y : I → ℝ,
          (fiberCount I (fiber Z T) y : ℝ≥0∞)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hKtop hQtop) hupper
      _ = K.toReal * (∑ I ∈ P, ∫⁻ y : I → ℝ,
          (fiberCount I (fiber Z T) y : ℝ≥0∞)).toReal := ENNReal.toReal_mul
      _ = K.toReal * ∑ I ∈ P, fiberIntegral I (fiber Z T) := by
        rw [ENNReal.toReal_sum hItop]
        rfl
  have hchoice : ∀ I : Finset (Fin n), ∃ E : ℝ, I ∈ P → ∀ T : Space m,
      fiberIntegral I (fiber Z T) ≤ E * volume.real (I.restrict '' fiber Z T) := by
    intro I
    by_cases hI : I ∈ P
    · obtain ⟨E, hE⟩ := eq_5_2_proved S Z hZ j hj hbdd hdim I hI
      exact ⟨E, fun _ => hE⟩
    · exact ⟨0, fun h => (hI h).elim⟩
  choose E hE using hchoice
  refine ⟨fun I => K.toReal * E I, fun T => (hreal T).trans ?_⟩
  calc
    K.toReal * (∑ I ∈ P, fiberIntegral I (fiber Z T)) ≤
        K.toReal * ∑ I ∈ P, E I * volume.real (I.restrict '' fiber Z T) := by
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      exact Finset.sum_le_sum fun I hI => hE I hI T
    _ = ∑ I ∈ P, (K.toReal * E I) * volume.real (I.restrict '' fiber Z T) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro I hI
      ring

#print axioms CountingOMinimal.GeneralCrofton.scaledFiberCrofton_open_inverse_selection
#print axioms CountingOMinimal.GeneralCrofton.scaledFiberCrofton_open_injective_c1
#print axioms CountingOMinimal.GeneralCrofton.scaledFiberCrofton_cell_index
#print axioms CountingOMinimal.GeneralCrofton.scaledFiberCrofton_definable_dim_le
#print axioms CountingOMinimal.GeneralCrofton.lemma_5_8_unconditional

end
end CountingOMinimal.GeneralCrofton
