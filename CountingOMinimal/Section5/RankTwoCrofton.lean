/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section5.CompleteFinitenessTwo
import CountingOMinimal.Section5.GraphChartCrofton
import CountingOMinimal.Section5.CodimOneCrofton

/-!
# §5: the `j = 2` coordinate Crofton bound for a single bounded definable set

* `ElemRankTwoCrofton`'s main theorem,
  **`exists_coordinate_bound_definable_of_dim_le_two`**: for every ambient dimension `m > 0` and
  every bounded definable `A ⊆ Space m` with `dim A ≤ 2`, there is `E` with
  `(H m 2).real A ≤ ∑_{|I| = 2} E I · Vol_2(π_I A)` — the `j = 2` case of Lemma 5.8 for a single
  set, **unconditional** (no point-Crofton hypothesis), in the exact `real` form.
* The route: quantitative planar chart bounds
  (`H_image_le_of_coordinatePair_inverse`, `H_image_open_subset_dominant_of_injOn_le`), the
  projection-volume sum `projectionVolumeSum` with `CoordBound2` as its multiplicative form,
  additivity over finite unions (`coordBound2_iUnion`, `coordBound2_union`), and the rank-two
  decomposition of a bounded definable planar set into an injective layer and dominant-minor regions
  (`exists_coordBound2_dominantMinorRegion`, `exists_coordBound2_of_rank_two`).

The family form (a constant uniform in the parameter) is not claimed here; that is
`Section5/FedererCrofton.lean`'s route.
-/

namespace CountingOMinimal.RankTwoCrofton

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

open CountingOMinimal CountingOMinimal.GraphChart
open CountingOMinimal.CodimOne
open CountingOMinimal.VectorJacobianAtlas
open CountingOMinimal.FinitenessTwo

/-- A bounded-derivative chart with an arbitrary injective coordinate
right-inverse is bounded by that coordinate projection. -/
theorem H_image_le_selection_projection {d n : ℕ}
    (e : Fin d → Fin n) (he : Injective e)
    {B : Set (Space d)} {F : Space d → Space n} {K : NNReal}
    (hBmeas : MeasurableSet B) (hF : DifferentiableOn ℝ F B)
    (hK : ∀ x ∈ B, ‖fderivWithin ℝ F B x‖₊ ≤ K)
    (hproj : ∀ x ∈ B, coordMap e (F x) = x) :
    H n d (F '' B) ≤ (chartAreaConst d n (K + 1) : ℝ≥0∞) ^ (d : ℝ) *
      volume ((Finset.univ.image e : Finset (Fin n)).restrict '' (F '' B)) := by
  have himage : coordMap e '' (F '' B) = B := by
    ext y
    constructor
    · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      rwa [hproj x hx]
    · intro hy
      exact ⟨F y, ⟨y, hy, rfl⟩, hproj y hy⟩
  rw [volume_selection_restrict_image e he, himage]
  exact H_image_le_of_bounded_fderivWithin_chart hBmeas hF hK

/-- Quantitative form of the inverse coordinate-pair chart: its area is
bounded by one coordinate projection with a constant depending only on `m`. -/
theorem H_image_le_of_coordinatePair_inverse {m : ℕ} {G : Plane → Space m}
    {U : Set Plane} {a b : Fin m}
    (hU : IsOpen U) (hG : ContDiffOn ℝ 1 G U)
    (hVbdd : IsBounded (coordinatePair G a b '' U))
    (hF : InjOn (coordinatePair G a b) U)
    (hδ : ∀ p ∈ U, (fderiv ℝ (fun q => G q a) p) ![1, 0] *
      (fderiv ℝ (fun q => G q b) p) ![0, 1] -
      (fderiv ℝ (fun q => G q a) p) ![0, 1] *
      (fderiv ℝ (fun q => G q b) p) ![1, 0] ≠ 0)
    (hminor₁ : ∀ p ∈ U, ∀ k : Fin m,
      |(fderiv ℝ (fun q => G q b) p) ![0, 1] *
          (fderiv ℝ (fun q => G q k) p) ![1, 0] -
        (fderiv ℝ (fun q => G q b) p) ![1, 0] *
          (fderiv ℝ (fun q => G q k) p) ![0, 1]| ≤
      2 * |(fderiv ℝ (fun q => G q a) p) ![1, 0] *
        (fderiv ℝ (fun q => G q b) p) ![0, 1] -
        (fderiv ℝ (fun q => G q a) p) ![0, 1] *
        (fderiv ℝ (fun q => G q b) p) ![1, 0]|)
    (hminor₂ : ∀ p ∈ U, ∀ k : Fin m,
      |(fderiv ℝ (fun q => G q a) p) ![0, 1] *
          (fderiv ℝ (fun q => G q k) p) ![1, 0] -
        (fderiv ℝ (fun q => G q a) p) ![1, 0] *
          (fderiv ℝ (fun q => G q k) p) ![0, 1]| ≤
      2 * |(fderiv ℝ (fun q => G q a) p) ![1, 0] *
        (fderiv ℝ (fun q => G q b) p) ![0, 1] -
        (fderiv ℝ (fun q => G q a) p) ![0, 1] *
        (fderiv ℝ (fun q => G q b) p) ![1, 0]|) :
    H m 2 (G '' U) ≤ (chartAreaConst 2 m (4 + 1) : ℝ≥0∞) ^ (2 : ℝ) *
      volume ((Finset.univ.image ![a, b] : Finset (Fin m)).restrict '' (G '' U)) := by
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · simp
  let F : Plane → Plane := coordinatePair G a b
  let g : Plane → Plane := preimageOn F U
  have hF' : InjOn F U := hF
  have hab : a ≠ b := by
    intro hab
    subst b
    obtain ⟨p, hp⟩ := hUne
    exact hδ p hp (by ring)
  have he : Injective ![a, b] := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hab hij).elim
    · exact (hab hij.symm).elim
    · rfl
  have hVopen : IsOpen (F '' U) := isOpen_image_coordinatePair hU hG hδ
  have hVbdd' : IsBounded (F '' U) := hVbdd
  have hfd (k : Fin m) (p : Plane) (hp : p ∈ U) :
      DifferentiableAt ℝ (fun q => G q k) p := by
    have hk : ContDiffOn ℝ 1 (fun q => G q k) U := contDiffOn_pi.mp hG k
    exact (hk.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
  have hder (p : Plane) (hp : p ∈ U) : HasFDerivAt g
      ((minorEquiv ((fderiv ℝ (fun q => G q a) p) ![1, 0])
        ((fderiv ℝ (fun q => G q a) p) ![0, 1])
        ((fderiv ℝ (fun q => G q b) p) ![1, 0])
        ((fderiv ℝ (fun q => G q b) p) ![0, 1]) (hδ p hp)).symm :
        Plane →L[ℝ] Plane) (F p) := by
    exact hasFDerivAt_preimageOn_coordinatePair hU hG hF' hp (hδ p hp)
  have hcomp (p : Plane) (hp : p ∈ U) : HasFDerivAt (G ∘ g)
      (ContinuousLinearMap.pi (fun k : Fin m =>
        (fderiv ℝ (fun q => G q k) (g (F p))) ∘L
        ((minorEquiv ((fderiv ℝ (fun q => G q a) p) ![1, 0])
          ((fderiv ℝ (fun q => G q a) p) ![0, 1])
          ((fderiv ℝ (fun q => G q b) p) ![1, 0])
          ((fderiv ℝ (fun q => G q b) p) ![0, 1]) (hδ p hp)).symm :
          Plane →L[ℝ] Plane))) (F p) := by
    apply hasFDerivAt_pi.mpr
    intro k
    have hg : g (F p) = p := by
      change preimageOn F U (F p) = p
      exact preimageOn_image hF' hp
    have hout : HasFDerivAt (fun q => G q k)
        (fderiv ℝ (fun q => G q k) (g (F p))) (g (F p)) := by
      rw [hg]
      exact (hfd k p hp).hasFDerivAt
    exact hout.comp (F p) (hder p hp)
  rw [← comp_preimageOn_coordinatePair_image G a b U hF]
  apply H_image_le_selection_projection ![a, b] he hVopen.measurableSet
  · rintro q ⟨p, hp, rfl⟩
    exact (hcomp p hp).differentiableAt.differentiableWithinAt
  · rintro q ⟨p, hp, rfl⟩
    have hd := hcomp p hp
    rw [hd.differentiableAt.fderivWithin (hVopen.uniqueDiffWithinAt ⟨p, hp, rfl⟩),
      hd.fderiv]
    rw [← NNReal.coe_le_coe]
    push_cast
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0 : ℝ) ≤ 4)
    intro v
    rw [pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * ‖v‖)]
    intro k
    have hg : g (F p) = p := by
      change preimageOn F U (F p) = p
      exact preimageOn_image hF' hp
    rw [hg]
    change ‖((fderiv ℝ (fun q => G q k) p) ∘L
      ((minorEquiv ((fderiv ℝ (fun q => G q a) p) ![1, 0])
        ((fderiv ℝ (fun q => G q a) p) ![0, 1])
        ((fderiv ℝ (fun q => G q b) p) ![1, 0])
        ((fderiv ℝ (fun q => G q b) p) ![0, 1]) (hδ p hp)).symm :
        Plane →L[ℝ] Plane)) v‖ ≤ 4 * ‖v‖
    rw [eq_row_partials (fderiv ℝ (fun q => G q k) p)]
    exact row_comp_minorEquiv_symm_norm_le (hδ p hp) (hminor₁ p hp k)
      (hminor₂ p hp k) v
  · rintro q ⟨p, hp, rfl⟩
    change coordMap ![a, b] ((G ∘ g) (F p)) = F p
    rw [Function.comp_apply, show g (F p) = p from preimageOn_image hF' hp]
    ext i
    fin_cases i <;> rfl

/-- The dominant-minor form used by the planar atlas. -/
theorem H_image_open_subset_dominant_of_injOn_le {m : ℕ}
    {G : Plane → Space m} {B C L : Set Plane} {a b : Fin m}
    (hCopen : IsOpen C) (hG : ContDiffOn ℝ 1 G B)
    (hbdd : IsBounded (G '' B)) (hCL : C ⊆ L)
    (hLR : L ⊆ ImmersionFiniteness.dominantMinorRegion G B a b)
    (hinj : InjOn (coordinatePair G a b) L) :
    H m 2 (G '' C) ≤ (chartAreaConst 2 m (4 + 1) : ℝ≥0∞) ^ (2 : ℝ) *
      volume ((Finset.univ.image ![a, b] : Finset (Fin m)).restrict '' (G '' C)) := by
  have hCB : C ⊆ B := fun p hp =>
    (ImmersionFiniteness.mem_dominantMinorRegion.mp (hLR (hCL hp))).1
  apply H_image_le_of_coordinatePair_inverse hCopen (hG.mono hCB)
    (ImmersionFiniteness.bounded_coordinatePair_image a b
      (hbdd.subset (image_mono hCB))) (hinj.mono hCL)
  · intro p hp
    rw [← ImmersionFiniteness.scalarMinor_eq]
    exact (ImmersionFiniteness.mem_dominantMinorRegion.mp (hLR (hCL hp))).2.1
  · intro p hp k
    rw [← ImmersionFiniteness.scalarMinor_eq G a b p]
    calc
      |(fderiv ℝ (fun q => G q b) p) ![0, 1] *
            (fderiv ℝ (fun q => G q k) p) ![1, 0] -
          (fderiv ℝ (fun q => G q b) p) ![1, 0] *
            (fderiv ℝ (fun q => G q k) p) ![0, 1]| =
          |ImmersionFiniteness.scalarMinor G k b p| := by
            congr 1
            simp only [ImmersionFiniteness.scalarMinor,
              ImmersionFiniteness.coordPartial_zero, ImmersionFiniteness.coordPartial_one]
            ring
      _ ≤ |ImmersionFiniteness.scalarMinor G a b p| :=
        (ImmersionFiniteness.mem_dominantMinorRegion.mp (hLR (hCL hp))).2.2 k b
      _ ≤ 2 * |ImmersionFiniteness.scalarMinor G a b p| := by
        nlinarith [abs_nonneg (ImmersionFiniteness.scalarMinor G a b p)]
  · intro p hp k
    rw [← ImmersionFiniteness.scalarMinor_eq G a b p]
    calc
      |(fderiv ℝ (fun q => G q a) p) ![0, 1] *
            (fderiv ℝ (fun q => G q k) p) ![1, 0] -
          (fderiv ℝ (fun q => G q a) p) ![1, 0] *
            (fderiv ℝ (fun q => G q k) p) ![0, 1]| =
          |ImmersionFiniteness.scalarMinor G k a p| := by
            congr 1
            simp only [ImmersionFiniteness.scalarMinor,
              ImmersionFiniteness.coordPartial_zero, ImmersionFiniteness.coordPartial_one]
            ring
      _ ≤ |ImmersionFiniteness.scalarMinor G a b p| :=
        (ImmersionFiniteness.mem_dominantMinorRegion.mp (hLR (hCL hp))).2.2 k a
      _ ≤ 2 * |ImmersionFiniteness.scalarMinor G a b p| := by
        nlinarith [abs_nonneg (ImmersionFiniteness.scalarMinor G a b p)]

/-- The finite sum of the ordinary `j`-dimensional coordinate volumes. -/
def projectionVolumeSum (m j : ℕ) (A : Set (Space m)) : ℝ≥0∞ :=
  ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)),
    volume (I.restrict '' A)

lemma projectionVolumeSum_mono {m j : ℕ} {A B : Set (Space m)} (hAB : A ⊆ B) :
    projectionVolumeSum m j A ≤ projectionVolumeSum m j B := by
  apply Finset.sum_le_sum
  intro I hI
  exact measure_mono (image_mono hAB)

lemma projectionVolumeSum_ne_top {m j : ℕ} {A : Set (Space m)}
    (hA : IsBounded A) : projectionVolumeSum m j A ≠ ⊤ := by
  apply ENNReal.sum_ne_top.mpr
  intro I hI
  exact (volume_restrict_image_lt_top hA I).ne

/-- A finite-constant quantitative coordinate bound in dimension two. -/
def CoordBound2 (m : ℕ) (C : NNReal) (A : Set (Space m)) : Prop :=
  H m 2 A ≤ (C : ℝ≥0∞) * projectionVolumeSum m 2 A

lemma coordBound2_null {m : ℕ} {A : Set (Space m)} (hA : H m 2 A = 0) :
    CoordBound2 m 0 A := by
  simp [CoordBound2, hA]

lemma coordBound2_iUnion {m : ℕ} {ι : Type*} [Fintype ι]
    (C : ι → NNReal) (A : ι → Set (Space m))
    (h : ∀ i, CoordBound2 m (C i) (A i)) :
    CoordBound2 m (∑ i, C i) (⋃ i, A i) := by
  unfold CoordBound2 at h ⊢
  calc
    H m 2 (⋃ i, A i) ≤ ∑' i, H m 2 (A i) := measure_iUnion_le _
    _ = ∑ i, H m 2 (A i) := by rw [tsum_fintype]
    _ ≤ ∑ i, (C i : ℝ≥0∞) * projectionVolumeSum m 2 (A i) :=
      Finset.sum_le_sum fun i _ => h i
    _ ≤ ∑ i, (C i : ℝ≥0∞) * projectionVolumeSum m 2 (⋃ i, A i) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_right (projectionVolumeSum_mono (subset_iUnion A i)) _
    _ = ((∑ i, C i : NNReal) : ℝ≥0∞) * projectionVolumeSum m 2 (⋃ i, A i) := by
      push_cast
      rw [Finset.sum_mul]

lemma coordBound2_union {m : ℕ} {C D : NNReal} {A B : Set (Space m)}
    (hA : CoordBound2 m C A) (hB : CoordBound2 m D B) :
    CoordBound2 m (C + D) (A ∪ B) := by
  unfold CoordBound2 at hA hB ⊢
  calc
    H m 2 (A ∪ B) ≤ H m 2 A + H m 2 B := measure_union_le _ _
    _ ≤ (C : ℝ≥0∞) * projectionVolumeSum m 2 A +
        (D : ℝ≥0∞) * projectionVolumeSum m 2 B := add_le_add hA hB
    _ ≤ (C : ℝ≥0∞) * projectionVolumeSum m 2 (A ∪ B) +
        (D : ℝ≥0∞) * projectionVolumeSum m 2 (A ∪ B) := by
      apply add_le_add
      · exact mul_le_mul_right (projectionVolumeSum_mono subset_union_left) _
      · exact mul_le_mul_right (projectionVolumeSum_mono subset_union_right) _
    _ = ((C + D : NNReal) : ℝ≥0∞) * projectionVolumeSum m 2 (A ∪ B) := by
      rw [ENNReal.coe_add, add_mul]

/-- The finite constant arising from one inverse rank-two chart. -/
def rankTwoAreaConst (m : ℕ) : NNReal := chartAreaConst 2 m (4 + 1) ^ 2

lemma coe_rankTwoAreaConst (m : ℕ) :
    (rankTwoAreaConst m : ℝ≥0∞) =
      (chartAreaConst 2 m (4 + 1) : ℝ≥0∞) ^ (2 : ℝ) := by
  simp [rankTwoAreaConst]

lemma pairSelection_card {m : ℕ} {a b : Fin m} (hab : a ≠ b) :
    (Finset.univ.image ![a, b] : Finset (Fin m)).card = 2 := by
  have he : Injective ![a, b] := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hab hij).elim
    · exact (hab hij.symm).elim
    · rfl
  rw [Finset.card_image_of_injective _ he]
  simp

/-- Quantitative bound on a full-index cell in one injective layer. -/
theorem coordBound2_open_subset_dominant_of_injOn {m : ℕ}
    {G : Plane → Space m} {B C L : Set Plane} {a b : Fin m}
    (hCopen : IsOpen C) (hG : ContDiffOn ℝ 1 G B)
    (hbdd : IsBounded (G '' B)) (hCL : C ⊆ L)
    (hLR : L ⊆ ImmersionFiniteness.dominantMinorRegion G B a b)
    (hinj : InjOn (coordinatePair G a b) L) :
    CoordBound2 m (rankTwoAreaConst m) (G '' C) := by
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · simp [CoordBound2]
  have hab : a ≠ b := by
    intro hab
    subst b
    obtain ⟨p, hp⟩ := hCne
    have hne := (ImmersionFiniteness.mem_dominantMinorRegion.mp (hLR (hCL hp))).2.1
    apply hne
    simp only [ImmersionFiniteness.scalarMinor]
    ring
  have hle := H_image_open_subset_dominant_of_injOn_le
    hCopen hG hbdd hCL hLR hinj
  unfold CoordBound2
  rw [coe_rankTwoAreaConst]
  apply hle.trans
  apply mul_le_mul_right
  apply Finset.single_le_sum (f := fun I : Finset (Fin m) => volume (I.restrict '' (G '' C)))
  · intro I hI
    exact bot_le
  · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, pairSelection_card hab⟩

/-- One definable injective layer has a finite quantitative bound. -/
theorem exists_coordBound2_injective_layer (S : OMinStructure) {m : ℕ}
    {G : Plane → Space m} {B L : Set Plane} {a b : Fin m}
    (hL : S.Definable 2 L)
    (hLR : L ⊆ ImmersionFiniteness.dominantMinorRegion G B a b)
    (hinj : InjOn (coordinatePair G a b) L)
    (hG : ContDiffOn ℝ 1 G B)
    (hGdef : S.Definable (2 + m) (graphOf G))
    (hbdd : IsBounded (G '' B)) :
    ∃ C : NNReal, CoordBound2 m C (G '' L) := by
  classical
  obtain ⟨D, hDcell, -, hDcover, hDadapted⟩ :=
    theorem36Hypothesis_unconditional (S := S) 2 (by omega) L hL
  let E : Finset (Set Plane) := D.filter (fun C => C ⊆ L)
  have hpiece (C : ↥E) : ∃ c : NNReal, CoordBound2 m c (G '' (C : Set Plane)) := by
    have hdata : (C : Set Plane) ∈ D ∧ (C : Set Plane) ⊆ L :=
      Finset.mem_filter.mp C.property
    obtain ⟨e, hC⟩ := hDcell (C : Set Plane) hdata.1
    by_cases he : e = 2
    · subst e
      exact ⟨rankTwoAreaConst m, coordBound2_open_subset_dominant_of_injOn
        (hC.isOpen_of_index_eq rfl) hG hbdd hdata.2 hLR hinj⟩
    · have helt : e < 2 := lt_of_le_of_ne hC.index_le he
      have hrect := ImmersionFiniteness.isJRectifiableModuloNull_definable_image_cell_noContinuity
        S e (fun k hk _ => BandStep.c1RefinedBase_pos_all_proved S k hk) hC G hGdef
      exact ⟨0, coordBound2_null (hrect.higher_measure_eq_zero helt)⟩
  choose c hc using hpiece
  let U : ↥E → Set (Space m) := fun C => G '' (C : Set Plane)
  have hU := coordBound2_iUnion c U (fun C => by simpa [U] using hc C)
  refine ⟨∑ C, c C, ?_⟩
  have hEq : G '' L = ⋃ C : ↥E, U C := by
    ext q
    constructor
    · rintro ⟨p, hpL, rfl⟩
      obtain ⟨C, hCD, hpC⟩ := hDcover p
      have hCL : C ⊆ L := by
        rcases hDadapted C hCD with hCL | hdisj
        · exact hCL
        · exact False.elim (Set.disjoint_left.mp hdisj hpC hpL)
      have hCE : C ∈ E := Finset.mem_filter.mpr ⟨hCD, hCL⟩
      exact mem_iUnion.mpr ⟨⟨C, hCE⟩, p, hpC, rfl⟩
    · intro hq
      obtain ⟨C, p, hpC, hpq⟩ := mem_iUnion.mp hq
      have hCL : (C : Set Plane) ⊆ L := (Finset.mem_filter.mp C.property).2
      exact ⟨p, hCL hpC, hpq⟩
  rw [hEq]
  exact hU

/-- A dominant-minor region has a finite quantitative bound. -/
theorem exists_coordBound2_dominantMinorRegion (S : OMinStructure) {m : ℕ}
    {G : Plane → Space m} {B : Set Plane} (hB : S.Definable 2 B)
    (hBopen : IsOpen B) (hG : ContDiffOn ℝ 1 G B)
    (hGdef : S.Definable (2 + m) (graphOf G))
    (hbdd : IsBounded (G '' B)) (a b : Fin m) :
    ∃ C : NNReal, CoordBound2 m C
      (G '' ImmersionFiniteness.dominantMinorRegion G B a b) := by
  classical
  obtain ⟨N, L, hLdef, hLR, hinj, hcover⟩ :=
    ImmersionFiniteness.exists_layers_dominantMinorRegion S hB hGdef hBopen hG a b
  have hlayer (i : Fin N) : ∃ C : NNReal, CoordBound2 m C (G '' L i) :=
    exists_coordBound2_injective_layer S (hLdef i) (hLR i) (hinj i) hG hGdef hbdd
  choose c hc using hlayer
  let U : Fin N → Set (Space m) := fun i => G '' L i
  have hU := coordBound2_iUnion c U hc
  refine ⟨∑ i, c i, ?_⟩
  have hEq : G '' ImmersionFiniteness.dominantMinorRegion G B a b = ⋃ i, U i := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hp)
      exact mem_iUnion.mpr ⟨i, p, hi, rfl⟩
    · intro hq
      obtain ⟨i, p, hp, hpq⟩ := mem_iUnion.mp hq
      exact ⟨p, hLR i hp, hpq⟩
  rw [hEq]
  exact hU

/-- Quantitative coordinate bound for a planar map of rank two everywhere. -/
theorem exists_coordBound2_of_rank_two (S : OMinStructure) {m : ℕ}
    {G : Plane → Space m} {B : Set Plane} (hB : S.Definable 2 B)
    (hBopen : IsOpen B) (hG : ContDiffOn ℝ 1 G B)
    (hGdef : S.Definable (2 + m) (graphOf G))
    (hbdd : IsBounded (G '' B))
    (hrank : ∀ p ∈ B, ∃ a b, ImmersionFiniteness.scalarMinor G a b p ≠ 0) :
    ∃ C : NNReal, CoordBound2 m C (G '' B) := by
  classical
  have hdom (ab : Fin m × Fin m) : ∃ C : NNReal, CoordBound2 m C
      (G '' ImmersionFiniteness.dominantMinorRegion G B ab.1 ab.2) :=
    exists_coordBound2_dominantMinorRegion S hB hBopen hG hGdef hbdd ab.1 ab.2
  choose c hc using hdom
  let U : Fin m × Fin m → Set (Space m) := fun ab =>
    G '' ImmersionFiniteness.dominantMinorRegion G B ab.1 ab.2
  have hU := coordBound2_iUnion c U hc
  refine ⟨∑ ab, c ab, ?_⟩
  have hEq : G '' B = ⋃ ab, U ab := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨a, b, hpR⟩ := ImmersionFiniteness.exists_mem_dominantMinorRegion hp (hrank p hp)
      exact mem_iUnion.mpr ⟨(a, b), p, hpR, rfl⟩
    · intro hq
      obtain ⟨⟨a, b⟩, p, hp, hpq⟩ := mem_iUnion.mp hq
      exact ⟨p, (ImmersionFiniteness.mem_dominantMinorRegion.mp hp).1, hpq⟩
  rw [hEq]
  exact hU

/-- **Quantitative coordinate Crofton bound for every bounded definable
planar `C¹` image**, including its singular locus. -/
theorem exists_coordBound2_planar_definable (S : OMinStructure) {m : ℕ}
    {G : Plane → Space m} {B : Set Plane} (hB : S.Definable 2 B)
    (hBopen : IsOpen B) (hG : ContDiffOn ℝ 1 G B)
    (hGdef : S.Definable (2 + m) (graphOf G))
    (hbdd : IsBounded (G '' B)) :
    ∃ C : NNReal, CoordBound2 m C (G '' B) := by
  classical
  let R := ImmersionFiniteness.regularRegion G B
  obtain ⟨C, hreg⟩ := exists_coordBound2_of_rank_two S
    (ImmersionFiniteness.definable_regularRegion S hB hGdef)
    (ImmersionFiniteness.isOpen_regularRegion hBopen hG)
    (hG.mono (ImmersionFiniteness.regularRegion_subset G B)) hGdef
    (hbdd.subset (image_mono (ImmersionFiniteness.regularRegion_subset G B)))
    (fun p hp => (ImmersionFiniteness.mem_regularRegion.mp hp).2)
  have hsing : CoordBound2 m 0 (G '' SingularNullity.singularMinorRegion G B) :=
    coordBound2_null (SingularNullity.H_singularMinorRegion_null S hB hBopen hG hGdef)
  refine ⟨C + 0, ?_⟩
  have hu := coordBound2_union hreg hsing
  have hEq : G '' B = G '' R ∪ G '' SingularNullity.singularMinorRegion G B := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      by_cases hpR : p ∈ R
      · exact Or.inl ⟨p, hpR, rfl⟩
      · exact Or.inr ⟨p, ⟨hp, hpR⟩, rfl⟩
    · intro hq
      rcases hq with ⟨p, hp, hpq⟩ | ⟨p, hp, hpq⟩
      · exact ⟨p, (ImmersionFiniteness.mem_regularRegion.mp hp).1, hpq⟩
      · exact ⟨p, (SingularNullity.mem_singularMinorRegion.mp hp).1, hpq⟩
  rw [hEq]
  exact hu

/-- No continuity hypothesis is needed: first refine the planar source into
`C¹` cells and discard the lower-index images. -/
theorem exists_coordBound2_total_definable_image_plane (S : OMinStructure) {m : ℕ}
    {G : Plane → Space m} {B : Set Plane} (hB : S.Definable 2 B)
    (hGdef : S.Definable (2 + m) (graphOf G))
    (hbdd : IsBounded (G '' B)) :
    ∃ C : NNReal, CoordBound2 m C (G '' B) := by
  classical
  let fs : Finset (Plane → ℝ) :=
    Finset.univ.image (fun i : Fin m => fun u => G u i)
  have hfs : ∀ f ∈ fs, S.Definable 3 (graphOn f) := by
    intro f hf
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hf
    exact definable_graphOn_coordinate S hGdef i
  obtain ⟨D, ⟨hDcell, -, hDcover, hDadapted⟩, -, hDcont⟩ :=
    BandStep.c1RefinedBase_pos_all_proved S 2 (by omega) ∅ fs B
      (by simp) hfs hB
  let E : Finset (Set Plane) := D.filter (fun C => C ⊆ B)
  have hpiece (C : ↥E) : ∃ c : NNReal, CoordBound2 m c (G '' (C : Set Plane)) := by
    have hdata : (C : Set Plane) ∈ D ∧ (C : Set Plane) ⊆ B :=
      Finset.mem_filter.mp C.property
    obtain ⟨e, hC⟩ := hDcell (C : Set Plane) hdata.1
    by_cases he : e = 2
    · subst e
      have hG : ContDiffOn ℝ 1 G (C : Set Plane) := by
        apply contDiffOn_pi.mpr
        intro i
        exact hDcont (C : Set Plane) hdata.1 (fun u => G u i)
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      exact exists_coordBound2_planar_definable S (IsCell.definable S hC)
        (hC.isOpen_of_index_eq rfl) hG hGdef
        (hbdd.subset (image_mono hdata.2))
    · have helt : e < 2 := lt_of_le_of_ne hC.index_le he
      have hrect := ImmersionFiniteness.isJRectifiableModuloNull_definable_image_cell_noContinuity
        S e (fun k hk _ => BandStep.c1RefinedBase_pos_all_proved S k hk) hC G hGdef
      exact ⟨0, coordBound2_null (hrect.higher_measure_eq_zero helt)⟩
  choose c hc using hpiece
  let U : ↥E → Set (Space m) := fun C => G '' (C : Set Plane)
  have hU := coordBound2_iUnion c U (fun C => by simpa [U] using hc C)
  refine ⟨∑ C, c C, ?_⟩
  have hEq : G '' B = ⋃ C : ↥E, U C := by
    ext q
    constructor
    · rintro ⟨p, hpB, rfl⟩
      obtain ⟨C, hCD, hpC⟩ := hDcover p
      have hCB : C ⊆ B := by
        rcases hDadapted C hCD with hCB | hdisj
        · exact hCB
        · exact False.elim (Set.disjoint_left.mp hdisj hpC hpB)
      have hCE : C ∈ E := Finset.mem_filter.mpr ⟨hCD, hCB⟩
      exact mem_iUnion.mpr ⟨⟨C, hCE⟩, p, hpC, rfl⟩
    · intro hq
      obtain ⟨C, p, hpC, hpq⟩ := mem_iUnion.mp hq
      have hCB : (C : Set Plane) ⊆ B := (Finset.mem_filter.mp C.property).2
      exact ⟨p, hCB hpC, hpq⟩
  rw [hEq]
  exact hU

/-- Every bounded two-cell has a quantitative coordinate bound. -/
theorem exists_coordBound2_cell_two (S : OMinStructure) {m : ℕ}
    {A : Set (Space m)} (hA : IsCell S m A 2) (hbdd : IsBounded A) :
    ∃ Cst : NNReal, CoordBound2 m Cst A := by
  obtain ⟨c, hcdef⟩ := IsCell.exists_definableCellChart (S := S) hA
  have himage : c.φ '' (Set.univ : Set Plane) = A := by
    ext p
    constructor
    · intro hp
      obtain ⟨u, hu, hup⟩ := hp
      rw [← hup]
      exact c.mapsTo (Set.mem_univ u)
    · intro hp
      obtain ⟨u, hu⟩ := c.surjOn p hp
      exact ⟨u, Set.mem_univ u, hu⟩
  rw [← himage]
  exact exists_coordBound2_total_definable_image_plane S (definable_univ S 2)
    hcdef (by rwa [himage])

/-- **Single-set Lemma-5.8 estimate in dimension at most two**.  The constant
is finite and the set may have any ambient dimension. -/
theorem exists_coordBound2_definable_of_dim_le_two (S : OMinStructure)
    {m : ℕ} {A : Set (Space m)} (hA : S.Definable m A)
    (hbdd : IsBounded A) (hm : 0 < m) (hdim : dim S m A ≤ (2 : WithBot ℕ)) :
    ∃ C : NNReal, CoordBound2 m C A := by
  classical
  obtain ⟨D, hDcell, -, hDcover, hDadapted⟩ :=
    theorem36Hypothesis_unconditional (S := S) m hm A hA
  let E : Finset (Set (Space m)) := D.filter (fun C => C ⊆ A)
  have hpiece (C : ↥E) : ∃ c : NNReal, CoordBound2 m c (C : Set (Space m)) := by
    have hdata : (C : Set (Space m)) ∈ D ∧ (C : Set (Space m)) ⊆ A :=
      Finset.mem_filter.mp C.property
    obtain ⟨e, hC⟩ := hDcell (C : Set (Space m)) hdata.1
    have he2 : e ≤ 2 := by
      have hle : (e : WithBot ℕ) ≤ (2 : WithBot ℕ) :=
        (le_dim_of_cell hC hdata.2).trans hdim
      exact_mod_cast hle
    by_cases he : e = 2
    · subst e
      exact exists_coordBound2_cell_two S hC (hbdd.subset hdata.2)
    · have helt : e < 2 := lt_of_le_of_ne he2 he
      have hnull := (isJRectifiableModuloNull_cell_all S hC).higher_measure_eq_zero helt
      exact ⟨0, coordBound2_null hnull⟩
  choose c hc using hpiece
  let U : ↥E → Set (Space m) := fun C => (C : Set (Space m))
  have hU := coordBound2_iUnion c U hc
  refine ⟨∑ C, c C, ?_⟩
  have hEq : A = ⋃ C : ↥E, U C := by
    ext p
    constructor
    · intro hpA
      obtain ⟨C, hCD, hpC⟩ := hDcover p
      have hCA : C ⊆ A := by
        rcases hDadapted C hCD with hCA | hdisj
        · exact hCA
        · exact False.elim (Set.disjoint_left.mp hdisj hpC hpA)
      have hCE : C ∈ E := Finset.mem_filter.mpr ⟨hCD, hCA⟩
      exact mem_iUnion.mpr ⟨⟨C, hCE⟩, hpC⟩
    · intro hp
      obtain ⟨C, hpC⟩ := mem_iUnion.mp hp
      exact (Finset.mem_filter.mp C.property).2 hpC
  rw [hEq]
  exact hU

lemma toReal_projectionVolumeSum {m j : ℕ} {A : Set (Space m)}
    (hA : IsBounded A) :
    (projectionVolumeSum m j A).toReal =
      ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)),
        volume.real (I.restrict '' A) := by
  rw [projectionVolumeSum, ENNReal.toReal_sum]
  · rfl
  · intro I hI
    exact (volume_restrict_image_lt_top hA I).ne

/-- Real-valued form, in precisely the coordinate sum used by Lemma 5.8. -/
theorem exists_coordinate_bound_planar_definable (S : OMinStructure) {m : ℕ}
    {G : Plane → Space m} {B : Set Plane} (hB : S.Definable 2 B)
    (hBopen : IsOpen B) (hG : ContDiffOn ℝ 1 G B)
    (hGdef : S.Definable (2 + m) (graphOf G))
    (hbdd : IsBounded (G '' B)) :
    ∃ E : Finset (Fin m) → ℝ,
      (H m 2).real (G '' B) ≤
        ∑ I ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin m)),
          E I * volume.real (I.restrict '' (G '' B)) := by
  obtain ⟨C, hC⟩ := exists_coordBound2_planar_definable S hB hBopen hG hGdef hbdd
  refine ⟨fun _ => (C : ℝ), ?_⟩
  have hPtop : projectionVolumeSum m 2 (G '' B) ≠ ⊤ := projectionVolumeSum_ne_top hbdd
  rw [Measure.real_def]
  calc
    (H m 2 (G '' B)).toReal ≤
        ((C : ℝ≥0∞) * projectionVolumeSum m 2 (G '' B)).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hPtop) hC
    _ = (C : ℝ) * (projectionVolumeSum m 2 (G '' B)).toReal := by
      rw [ENNReal.toReal_mul]
      simp
    _ = ∑ I ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin m)),
        (C : ℝ) * volume.real (I.restrict '' (G '' B)) := by
      rw [toReal_projectionVolumeSum (j := 2) hbdd, Finset.mul_sum]

/-- Real coordinate form for arbitrary bounded definable sets of dimension
at most two. -/
theorem exists_coordinate_bound_definable_of_dim_le_two (S : OMinStructure)
    {m : ℕ} {A : Set (Space m)} (hA : S.Definable m A)
    (hbdd : IsBounded A) (hm : 0 < m) (hdim : dim S m A ≤ (2 : WithBot ℕ)) :
    ∃ E : Finset (Fin m) → ℝ,
      (H m 2).real A ≤
        ∑ I ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin m)),
          E I * volume.real (I.restrict '' A) := by
  obtain ⟨C, hC⟩ := exists_coordBound2_definable_of_dim_le_two S hA hbdd hm hdim
  refine ⟨fun _ => (C : ℝ), ?_⟩
  have hPtop : projectionVolumeSum m 2 A ≠ ⊤ := projectionVolumeSum_ne_top hbdd
  rw [Measure.real_def]
  calc
    (H m 2 A).toReal ≤ ((C : ℝ≥0∞) * projectionVolumeSum m 2 A).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hPtop) hC
    _ = (C : ℝ) * (projectionVolumeSum m 2 A).toReal := by
      rw [ENNReal.toReal_mul]
      simp
    _ = ∑ I ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin m)),
        (C : ℝ) * volume.real (I.restrict '' A) := by
      rw [toReal_projectionVolumeSum (j := 2) hbdd, Finset.mul_sum]

end
end CountingOMinimal.RankTwoCrofton

#print axioms CountingOMinimal.RankTwoCrofton.exists_coordBound2_total_definable_image_plane
#print axioms CountingOMinimal.RankTwoCrofton.exists_coordBound2_cell_two
#print axioms CountingOMinimal.RankTwoCrofton.exists_coordBound2_definable_of_dim_le_two
#print axioms CountingOMinimal.RankTwoCrofton.exists_coordinate_bound_definable_of_dim_le_two
#print axioms CountingOMinimal.RankTwoCrofton.H_image_le_selection_projection
#print axioms CountingOMinimal.RankTwoCrofton.H_image_le_of_coordinatePair_inverse
#print axioms CountingOMinimal.RankTwoCrofton.H_image_open_subset_dominant_of_injOn_le
#print axioms CountingOMinimal.RankTwoCrofton.coordBound2_iUnion
#print axioms CountingOMinimal.RankTwoCrofton.coordBound2_open_subset_dominant_of_injOn
#print axioms CountingOMinimal.RankTwoCrofton.exists_coordBound2_injective_layer
#print axioms CountingOMinimal.RankTwoCrofton.exists_coordBound2_dominantMinorRegion
#print axioms CountingOMinimal.RankTwoCrofton.exists_coordBound2_of_rank_two
#print axioms CountingOMinimal.RankTwoCrofton.exists_coordBound2_planar_definable
#print axioms CountingOMinimal.RankTwoCrofton.exists_coordinate_bound_planar_definable
