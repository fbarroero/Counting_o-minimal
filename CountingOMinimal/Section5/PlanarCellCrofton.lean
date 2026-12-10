/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section5.CompleteFinitenessTwo
import CountingOMinimal.Section5.CellPointCrofton
import CountingOMinimal.Section5.CodimOneCrofton

/-!
# §5: Lemma 5.8 at `j = 2` in the family form

**`lemma_5_8_j_two`**: for every definable family `Z ⊆ Space (m + n)` with bounded fibres and
`dim Z_T ≤ 2`, there are constants `E_I`, **independent of the parameter `T`**, with

  `(H n 2).real (Z_T) ≤ ∑_{|I| = 2} E_I · Vol_2(π_I (Z_T))`.

This is exactly the `j = 2` instance of §6's hypothesis `h58` — the shape
`Section6/OrthogonalResolved.lean` consumes.  `n ≤ 2` falls back to the landed degenerate theorem; for
`n > 2` the argument refines the dominant-minor atlas to quantitative inverse-pair area bounds
(`H_image_le_coordinatePair_inverse`), computes the point multiplicity of a coordinate pair exactly
(`lintegral_pointMultiplicity_pairEmbedding_eq_volume`), and assembles with an explicit constant
(`planarAreaConst`, `finalPlanarConst`).

So Lemma 5.8 is now proved at `j = 1` (`Section5/CurveCrofton.lean`), at `j = 2` in the family form
(here), and for `j ≥ n` (`Section5/Lemma58Degenerate.lean`); the remaining case is `3 ≤ j ≤ n - 2`.
-/

namespace CountingOMinimal
namespace PlanarCrofton

open MeasureTheory Set Function Bornology Filter Topology
open scoped ENNReal NNReal MeasureTheory BigOperators ContDiff
open ImmersionFiniteness VectorJacobianAtlas CodimOne FinitenessTwo

noncomputable section

/-- The ordered pair determined by two distinct coordinates. -/
def pairEmbedding {n : ℕ} {a b : Fin n} (hab : a ≠ b) : Fin 2 ↪ Fin n :=
  ⟨![a, b], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

@[simp] lemma pairEmbedding_zero {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    pairEmbedding hab 0 = a := rfl

@[simp] lemma pairEmbedding_one {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    pairEmbedding hab 1 = b := rfl

lemma coordinateProjection_pairEmbedding {n : ℕ} {a b : Fin n} (hab : a ≠ b)
    {G : Plane → Space n} (p : Plane) :
    CroftonFiniteness.coordinateProjection (pairEmbedding hab) (G p) =
      coordinatePair G a b p := by
    funext i
    fin_cases i <;> rfl

lemma ne_of_scalarMinor {n : ℕ} {G : Plane → Space n} {B : Set Plane}
    {a b : Fin n} {p : Plane} (hp : p ∈ nonsingularRegion G B a b) : a ≠ b := by
  intro hab
  subst b
  have hzero : scalarMinor G a a p = 0 := by simp only [scalarMinor]; ring
  exact (mem_nonsingularRegion.mp hp).2 hzero

/-- Two output coordinates of an arbitrary point. -/
def outputPair {n : ℕ} (a b : Fin n) (x : Space n) : Plane := ![x a, x b]

lemma coordinateProjection_pairEmbedding_output {n : ℕ} {a b : Fin n}
    (hab : a ≠ b) (x : Space n) :
    CroftonFiniteness.coordinateProjection (pairEmbedding hab) x = outputPair a b x := by
  funext i
  fin_cases i <;> rfl

/-- A projected coordinate-pair fibre of a set on which that pair is
injective has at most one point. -/
lemma coordinateSlice_pairEmbedding_subsingleton {n : ℕ} {a b : Fin n} (hab : a ≠ b)
    {A : Set (Space n)}
    (hinj : InjOn (outputPair a b) A)
    (y : Plane) : (CroftonFiniteness.coordinateSlice A (pairEmbedding hab) y).Subsingleton := by
    intro z hz w hw
    apply hinj hz.1 hw.1
    have heqz : outputPair a b z = y := by
      rw [← coordinateProjection_pairEmbedding_output hab z]
      exact hz.2
    have heqw : outputPair a b w = y := by
      rw [← coordinateProjection_pairEmbedding_output hab w]
      exact hw.2
    exact heqz.trans heqw.symm

/-- With a measurable projected image, the point-multiplicity integral of a
coordinate-pair-injective set is exactly the projected volume. -/
theorem lintegral_pointMultiplicity_pairEmbedding_eq_volume {n : ℕ}
    {a b : Fin n} (hab : a ≠ b) {A : Set (Space n)}
    (hinj : InjOn (outputPair a b) A)
    (hmeas : MeasurableSet (outputPair a b '' A)) :
    (∫⁻ y, CroftonFiniteness.pointMultiplicity A (pairEmbedding hab) y) =
      volume (outputPair a b '' A) := by
  classical
  have hcount (y : Plane) : CroftonFiniteness.pointMultiplicity A (pairEmbedding hab) y =
      (outputPair a b '' A).indicator (fun _ => (1 : ℝ≥0∞)) y := by
    unfold CroftonFiniteness.pointMultiplicity
    by_cases hy : y ∈ outputPair a b '' A
    · obtain ⟨z, hzA, hzy⟩ := hy
      have hz : z ∈ CroftonFiniteness.coordinateSlice A (pairEmbedding hab) y := by
        refine ⟨hzA, ?_⟩
        rw [coordinateProjection_pairEmbedding_output]
        exact hzy
      have hsingle := (coordinateSlice_pairEmbedding_subsingleton hab hinj y).eq_singleton_of_mem hz
      rw [hsingle]
      have hy' : y ∈ outputPair a b '' A := ⟨z, hzA, hzy⟩
      simp [hy']
    · have hempty : CroftonFiniteness.coordinateSlice A (pairEmbedding hab) y = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro z hz
        apply hy
        refine ⟨z, hz.1, ?_⟩
        rw [← coordinateProjection_pairEmbedding_output hab z]
        exact hz.2
      rw [hempty]
      simp [Set.indicator_of_notMem, hy, ENat.card_coe_set_eq]
  simp_rw [hcount]
  exact lintegral_indicator_one hmeas

/-- Quantitative form of `H_image_ne_top_of_coordinatePair_inverse`.
The selected projected volume replaces the boundedness-only conclusion. -/
theorem H_image_le_coordinatePair_inverse {m : ℕ} {G : Plane → Space m}
    {U : Set Plane} {a b : Fin m}
    (hU : IsOpen U) (hG : ContDiffOn ℝ 1 G U)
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
    H m 2 (G '' U) ≤
      (imageAreaConst 2 m ((4 : NNReal) + 1) : ℝ≥0∞) ^ (2 : ℝ) *
        volume (coordinatePair G a b '' U) := by
  let F : Plane → Plane := coordinatePair G a b
  let g : Plane → Plane := preimageOn F U
  have hF' : InjOn F U := hF
  have hVopen : IsOpen (F '' U) := isOpen_image_coordinatePair hU hG hδ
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
  apply H_image_le_of_bounded_fderivWithin (K := (4 : NNReal)) hVopen.measurableSet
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

end
end PlanarCrofton
end CountingOMinimal

namespace CountingOMinimal
namespace PlanarCrofton

open MeasureTheory Set Function Bornology Filter Topology
open scoped ENNReal NNReal MeasureTheory BigOperators ContDiff
open ImmersionFiniteness VectorJacobianAtlas CodimOne FinitenessTwo CroftonFiniteness

noncomputable section

/-- The uniform constant supplied by the inverse-coordinate-pair estimate. -/
def planarAreaConst (n : ℕ) : ℝ≥0∞ :=
  (imageAreaConst 2 n ((4 : NNReal) + 1) : ℝ≥0∞) ^ (2 : ℝ)

/-- Point Crofton in dimension two, with a fixed multiplicative constant. -/
def ScaledPairCrofton {n : ℕ} (K : ℝ≥0∞) (A : Set (Space n)) : Prop :=
  H n 2 A ≤ K * ∑ I : Fin 2 ↪ Fin n, ∫⁻ y, pointMultiplicity A I y

lemma pointMultiplicity_union {n : ℕ} {A B : Set (Space n)}
    (hAB : Disjoint A B) (I : Fin 2 ↪ Fin n) (y : Plane) :
    pointMultiplicity (A ∪ B) I y = pointMultiplicity A I y + pointMultiplicity B I y := by
  have hset : coordinateSlice (A ∪ B) I y = coordinateSlice A I y ∪ coordinateSlice B I y := by
    ext x
    simp only [coordinateSlice, mem_union, mem_inter_iff, mem_setOf_eq]
    tauto
  have hdisj : Disjoint (coordinateSlice A I y) (coordinateSlice B I y) :=
    hAB.mono (fun x hx => hx.1) (fun x hx => hx.1)
  simp only [pointMultiplicity, ENat.card_coe_set_eq, hset,
    Set.encard_union_eq hdisj, ENat.toENNReal_add]

lemma scaledPairCrofton_union {n : ℕ} {K : ℝ≥0∞} {A B : Set (Space n)}
    (hAB : Disjoint A B) (hA : ScaledPairCrofton K A)
    (hB : ScaledPairCrofton K B) : ScaledPairCrofton K (A ∪ B) := by
  unfold ScaledPairCrofton at hA hB ⊢
  calc
    H n 2 (A ∪ B) ≤ H n 2 A + H n 2 B := measure_union_le _ _
    _ ≤ K * (∑ I : Fin 2 ↪ Fin n, ∫⁻ y, pointMultiplicity A I y) +
        K * ∑ I : Fin 2 ↪ Fin n, ∫⁻ y, pointMultiplicity B I y :=
      add_le_add hA hB
    _ = K * ((∑ I : Fin 2 ↪ Fin n, ∫⁻ y, pointMultiplicity A I y) +
        ∑ I : Fin 2 ↪ Fin n, ∫⁻ y, pointMultiplicity B I y) := by rw [mul_add]
    _ ≤ K * ∑ I : Fin 2 ↪ Fin n, ∫⁻ y, pointMultiplicity (A ∪ B) I y := by
      apply mul_le_mul_right
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro I _
      calc
        (∫⁻ y, pointMultiplicity A I y) + ∫⁻ y, pointMultiplicity B I y ≤
            ∫⁻ y, (pointMultiplicity A I y + pointMultiplicity B I y) :=
          le_lintegral_add _ _
        _ = ∫⁻ y, pointMultiplicity (A ∪ B) I y := by
          apply lintegral_congr
          intro y
          rw [pointMultiplicity_union hAB]

lemma scaledPairCrofton_of_null {n : ℕ} {K : ℝ≥0∞} {A : Set (Space n)}
    (hA : H n 2 A = 0) : ScaledPairCrofton K A := by
  unfold ScaledPairCrofton
  rw [hA]
  exact bot_le

lemma scaledPairCrofton_sUnion_finset {n : ℕ} {K : ℝ≥0∞}
    (D : Finset (Set (Space n)))
    (hdisj : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B)
    (hpiece : ∀ A ∈ D, ScaledPairCrofton K A) :
    ScaledPairCrofton K (⋃₀ (D : Set (Set (Space n)))) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [ScaledPairCrofton]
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
      have hpiece' : ∀ B ∈ D, ScaledPairCrofton K B := by
        intro B hB
        exact hpiece B (Finset.mem_insert_of_mem hB)
      rw [Finset.coe_insert, sUnion_insert]
      exact scaledPairCrofton_union hAunion
        (hpiece A (Finset.mem_insert_self A D)) (ih hdisj' hpiece')

lemma pointMultiplicity_mono {n : ℕ} {A B : Set (Space n)} (hAB : A ⊆ B)
    (I : Fin 2 ↪ Fin n) (y : Plane) : pointMultiplicity A I y ≤ pointMultiplicity B I y := by
  simp only [pointMultiplicity, ENat.card_coe_set_eq]
  apply ENat.toENNReal_mono
  apply Set.encard_mono
  intro x hx
  exact ⟨hAB hx.1, hx.2⟩

lemma lintegral_pointMultiplicity_mono {n : ℕ} {A B : Set (Space n)}
    (hAB : A ⊆ B) (I : Fin 2 ↪ Fin n) :
    (∫⁻ y, pointMultiplicity A I y) ≤ ∫⁻ y, pointMultiplicity B I y := by
  apply lintegral_mono
  exact pointMultiplicity_mono hAB I

/-- One coordinate term is controlled by the full ordered-pair sum. -/
lemma scaledPairCrofton_of_single {n : ℕ} {K : ℝ≥0∞} {A : Set (Space n)}
    (I : Fin 2 ↪ Fin n)
    (h : H n 2 A ≤ K * ∫⁻ y, pointMultiplicity A I y) : ScaledPairCrofton K A := by
  apply h.trans
  apply mul_le_mul_right
  exact Finset.single_le_sum
    (f := fun J : Fin 2 ↪ Fin n => ∫⁻ y, pointMultiplicity A J y)
    (fun J _ => by simp) (Finset.mem_univ I)

/-- The inverse-chart estimate in point-Crofton form. -/
theorem scaledPairCrofton_open_inverse_pair {n : ℕ} {G : Plane → Space n}
    {U : Set Plane} {a b : Fin n} (hab : a ≠ b)
    (hU : IsOpen U) (hG : ContDiffOn ℝ 1 G U)
    (hF : InjOn (coordinatePair G a b) U)
    (hδ : ∀ p ∈ U, (fderiv ℝ (fun q => G q a) p) ![1, 0] *
      (fderiv ℝ (fun q => G q b) p) ![0, 1] -
      (fderiv ℝ (fun q => G q a) p) ![0, 1] *
        (fderiv ℝ (fun q => G q b) p) ![1, 0] ≠ 0)
    (hminor₁ : ∀ p ∈ U, ∀ k : Fin n,
      |(fderiv ℝ (fun q => G q b) p) ![0, 1] *
          (fderiv ℝ (fun q => G q k) p) ![1, 0] -
        (fderiv ℝ (fun q => G q b) p) ![1, 0] *
          (fderiv ℝ (fun q => G q k) p) ![0, 1]| ≤
      2 * |(fderiv ℝ (fun q => G q a) p) ![1, 0] *
        (fderiv ℝ (fun q => G q b) p) ![0, 1] -
        (fderiv ℝ (fun q => G q a) p) ![0, 1] *
        (fderiv ℝ (fun q => G q b) p) ![1, 0]|)
    (hminor₂ : ∀ p ∈ U, ∀ k : Fin n,
      |(fderiv ℝ (fun q => G q a) p) ![0, 1] *
          (fderiv ℝ (fun q => G q k) p) ![1, 0] -
        (fderiv ℝ (fun q => G q a) p) ![1, 0] *
          (fderiv ℝ (fun q => G q k) p) ![0, 1]| ≤
      2 * |(fderiv ℝ (fun q => G q a) p) ![1, 0] *
        (fderiv ℝ (fun q => G q b) p) ![0, 1] -
        (fderiv ℝ (fun q => G q a) p) ![0, 1] *
        (fderiv ℝ (fun q => G q b) p) ![1, 0]|) :
    H n 2 (G '' U) ≤ planarAreaConst n *
      ∫⁻ y, pointMultiplicity (G '' U) (pairEmbedding hab) y := by
  have houtinj : InjOn (outputPair a b) (G '' U) := by
    rintro z ⟨p, hp, rfl⟩ w ⟨q, hq, rfl⟩ heq
    have hpq : p = q := by
      apply hF hp hq
      exact heq
    rw [hpq]
  have hopen : IsOpen (coordinatePair G a b '' U) :=
    isOpen_image_coordinatePair hU hG hδ
  have himage : outputPair a b '' (G '' U) = coordinatePair G a b '' U := by
    ext y
    constructor
    · rintro ⟨z, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨G p, ⟨p, hp, rfl⟩, rfl⟩
  have hmeas : MeasurableSet (outputPair a b '' (G '' U)) := by
    rw [himage]
    exact hopen.measurableSet
  have hintegral := lintegral_pointMultiplicity_pairEmbedding_eq_volume hab houtinj hmeas
  have harea := H_image_le_coordinatePair_inverse hU hG hF hδ hminor₁ hminor₂
  unfold planarAreaConst
  rw [hintegral, himage]
  exact harea

end
end PlanarCrofton
end CountingOMinimal

namespace CountingOMinimal
namespace PlanarCrofton

open MeasureTheory Set Function Bornology Filter Topology
open scoped ENNReal NNReal MeasureTheory BigOperators ContDiff
open ImmersionFiniteness VectorJacobianAtlas CodimOne FinitenessTwo CroftonFiniteness

noncomputable section

lemma disjoint_image_of_injOn {n : ℕ} {G : Plane → Space n} {B : Set Plane}
    (hinj : InjOn G B) {C D : Set Plane} (hCB : C ⊆ B) (hDB : D ⊆ B)
    (hCD : Disjoint C D) : Disjoint (G '' C) (G '' D) := by
  rw [Set.disjoint_left]
  rintro z ⟨p, hpC, rfl⟩ ⟨q, hqD, hqz⟩
  have hpq : p = q := hinj (hCB hpC) (hDB hqD) hqz.symm
  subst q
  exact Set.disjoint_left.mp hCD hpC hqD

/-- A definable injective layer inside a maximal-minor patch satisfies the
scaled point-Crofton inequality. -/
theorem scaledPairCrofton_injective_layer_dominant (S : OMinStructure)
    {n : ℕ} {G : Plane → Space n} {B L : Set Plane} {a b : Fin n}
    (hL : S.Definable 2 L) (hLR : L ⊆ dominantMinorRegion G B a b)
    (hF : InjOn (coordinatePair G a b) L)
    (hG : ContDiffOn ℝ 1 G B) (hGdef : S.Definable (2 + n) (graphOf G))
    (hinjG : InjOn G B) : ScaledPairCrofton (planarAreaConst n) (G '' L) := by
  classical
  rcases L.eq_empty_or_nonempty with rfl | hLne
  · simpa using scaledPairCrofton_of_null (K := planarAreaConst n)
      (A := (∅ : Set (Space n))) (by simp)
  obtain ⟨p, hpL⟩ := hLne
  have hab : a ≠ b := ne_of_scalarMinor (mem_nonsingularRegion.mpr
    ⟨(mem_dominantMinorRegion.mp (hLR hpL)).1, (mem_dominantMinorRegion.mp (hLR hpL)).2.1⟩)
  obtain ⟨D, hDcell, hDdisj, hDcover, hDadapted⟩ :=
    theorem36Hypothesis_unconditional (S := S) 2 (by omega) L hL
  let E : Finset (Set Plane) := D.filter (fun C => C ⊆ L)
  have hsubB (C : Set Plane) (hCE : C ∈ E) : C ⊆ B := by
    have hCL := (Finset.mem_filter.mp hCE).2
    intro q hq
    exact (mem_dominantMinorRegion.mp (hLR (hCL hq))).1
  have hleon (C : Set Plane) (hCE : C ∈ E) : C ⊆ L :=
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
  apply scaledPairCrofton_sUnion_finset
  · intro A hA B' hB' hne
    obtain ⟨C, hCE, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨C', hCE', rfl⟩ := Finset.mem_image.mp hB'
    apply disjoint_image_of_injOn hinjG (hsubB C hCE) (hsubB C' hCE')
    apply hDdisj C ((Finset.mem_filter.mp hCE).1) C' ((Finset.mem_filter.mp hCE').1)
    intro hcc
    apply hne
    rw [hcc]
  · intro A hA
    obtain ⟨C, hCE, rfl⟩ := Finset.mem_image.mp hA
    have hdata : C ∈ D ∧ C ⊆ L := Finset.mem_filter.mp hCE
    obtain ⟨e, hC⟩ := hDcell C hdata.1
    by_cases he : e = 2
    · subst e
      apply scaledPairCrofton_of_single (pairEmbedding hab)
      apply scaledPairCrofton_open_inverse_pair hab
        (hC.isOpen_of_index_eq rfl) (hG.mono (hsubB C hCE))
        (hF.mono hdata.2)
      · intro q hq
        rw [← scalarMinor_eq]
        exact (mem_dominantMinorRegion.mp (hLR (hdata.2 hq))).2.1
      · intro q hq k
        rw [← scalarMinor_eq G a b q]
        calc
          |(fderiv ℝ (fun r => G r b) q) ![0, 1] *
                (fderiv ℝ (fun r => G r k) q) ![1, 0] -
              (fderiv ℝ (fun r => G r b) q) ![1, 0] *
                (fderiv ℝ (fun r => G r k) q) ![0, 1]| =
              |scalarMinor G k b q| := by
                congr 1
                simp only [scalarMinor, coordPartial_zero, coordPartial_one]
                ring
          _ ≤ |scalarMinor G a b q| :=
            (mem_dominantMinorRegion.mp (hLR (hdata.2 hq))).2.2 k b
          _ ≤ 2 * |scalarMinor G a b q| := by
            nlinarith [abs_nonneg (scalarMinor G a b q)]
      · intro q hq k
        rw [← scalarMinor_eq G a b q]
        calc
          |(fderiv ℝ (fun r => G r a) q) ![0, 1] *
                (fderiv ℝ (fun r => G r k) q) ![1, 0] -
              (fderiv ℝ (fun r => G r a) q) ![1, 0] *
                (fderiv ℝ (fun r => G r k) q) ![0, 1]| =
              |scalarMinor G k a q| := by
                congr 1
                simp only [scalarMinor, coordPartial_zero, coordPartial_one]
                ring
          _ ≤ |scalarMinor G a b q| :=
            (mem_dominantMinorRegion.mp (hLR (hdata.2 hq))).2.2 k a
          _ ≤ 2 * |scalarMinor G a b q| := by
            nlinarith [abs_nonneg (scalarMinor G a b q)]
    · have helt : e < 2 := lt_of_le_of_ne hC.index_le he
      have hrect := isJRectifiableModuloNull_definable_image_cell_noContinuity
        S e (fun k hk _ => BandStep.c1RefinedBase_pos_all_proved S k hk) hC G hGdef
      exact scaledPairCrofton_of_null (hrect.higher_measure_eq_zero helt)

end
end PlanarCrofton
end CountingOMinimal

namespace CountingOMinimal
namespace PlanarCrofton

open MeasureTheory Set Function Bornology Filter Topology
open scoped ENNReal NNReal MeasureTheory BigOperators ContDiff
open ImmersionFiniteness VectorJacobianAtlas CodimOne FinitenessTwo CroftonFiniteness

noncomputable section

lemma definable_disjointed_fin (S : OMinStructure) {N : ℕ}
    {L : Fin N → Set Plane} (hL : ∀ i, S.Definable 2 (L i)) (i : Fin N) :
    S.Definable 2 (disjointed L i) := by
  classical
  have hprevious : S.Definable 2 (⋂ j ∈ Finset.Iio i, (L j)ᶜ) := by
    apply definable_biInter S (Finset.Iio i)
    intro j hj
    exact S.definable_compl 2 (hL j)
  have heq : disjointed L i = L i ∩ ⋂ j ∈ Finset.Iio i, (L j)ᶜ := by
    rw [disjointed_eq_inter_compl]
    ext p
    simp
  rw [heq]
  exact S.definable_inter (hL i) hprevious

/-- A whole maximal-minor region, assembled from disjoint definable layers. -/
theorem scaledPairCrofton_dominantMinorRegion (S : OMinStructure)
    {n : ℕ} {G : Plane → Space n} {B : Set Plane}
    (hB : S.Definable 2 B) (hBopen : IsOpen B)
    (hG : ContDiffOn ℝ 1 G B) (hGdef : S.Definable (2 + n) (graphOf G))
    (hinjG : InjOn G B) (a b : Fin n) :
    ScaledPairCrofton (planarAreaConst n) (G '' dominantMinorRegion G B a b) := by
  classical
  obtain ⟨N, L, hLdef, hLR, hF, hcover⟩ :=
    exists_layers_dominantMinorRegion S hB hGdef hBopen hG a b
  let L' : Fin N → Set Plane := disjointed L
  have hL'def (i : Fin N) : S.Definable 2 (L' i) := definable_disjointed_fin S hLdef i
  have hL'sub (i : Fin N) : L' i ⊆ L i := disjointed_subset L i
  have hL'R (i : Fin N) : L' i ⊆ dominantMinorRegion G B a b :=
    (hL'sub i).trans (hLR i)
  have hL'B (i : Fin N) : L' i ⊆ B := by
    intro p hp
    exact (mem_dominantMinorRegion.mp (hL'R i hp)).1
  have hcover' : dominantMinorRegion G B a b ⊆ ⋃ i, L' i := by
    intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hp)
    have hunion : (⋃ i, L' i) = ⋃ i, L i := iUnion_disjointed
    exact hunion.symm ▸ mem_iUnion.mpr ⟨i, hi⟩
  let E : Finset (Set (Space n)) := Finset.univ.image fun i : Fin N => G '' L' i
  have hAE : G '' dominantMinorRegion G B a b = ⋃₀ (E : Set (Set (Space n))) := by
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
  apply scaledPairCrofton_sUnion_finset
  · intro A hA C hC hne
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hC
    apply disjoint_image_of_injOn hinjG (hL'B i) (hL'B k)
    apply disjoint_disjointed L
    intro hik
    apply hne
    rw [hik]
  · intro A hA
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hA
    exact scaledPairCrofton_injective_layer_dominant S (hL'def i) (hL'R i)
      ((hF i).mono (hL'sub i)) hG hGdef hinjG

/-- The inverse-chart constant times the number of ordered coordinate pairs. -/
def planarCroftonConst (n : ℕ) : ℝ≥0∞ :=
  (Fintype.card (Fin 2 ↪ Fin n) : ℝ≥0∞) * planarAreaConst n

/-- The regular image of an open injective C1 planar chart. -/
theorem scaledPairCrofton_regularRegion (S : OMinStructure)
    {n : ℕ} {G : Plane → Space n} {B : Set Plane}
    (hB : S.Definable 2 B) (hBopen : IsOpen B)
    (hG : ContDiffOn ℝ 1 G B) (hGdef : S.Definable (2 + n) (graphOf G))
    (hinjG : InjOn G B) :
    H n 2 (G '' regularRegion G B) ≤ planarCroftonConst n *
      ∑ I : Fin 2 ↪ Fin n, ∫⁻ y, pointMultiplicity (G '' B) I y := by
  classical
  let R : ℝ≥0∞ := ∑ I : Fin 2 ↪ Fin n, ∫⁻ y, pointMultiplicity (G '' B) I y
  let D : (Fin 2 ↪ Fin n) → Set Plane := fun I =>
    dominantMinorRegion G B (I 0) (I 1)
  have hcover : G '' regularRegion G B ⊆ ⋃ I, G '' D I := by
    rintro z ⟨p, hp, rfl⟩
    obtain ⟨hpB, a, b, habminor⟩ := mem_regularRegion.mp hp
    obtain ⟨c, d, hcd⟩ := exists_mem_dominantMinorRegion hpB ⟨a, b, habminor⟩
    have hcdne : c ≠ d := ne_of_scalarMinor
      (mem_nonsingularRegion.mpr ⟨(mem_dominantMinorRegion.mp hcd).1,
        (mem_dominantMinorRegion.mp hcd).2.1⟩)
    let I : Fin 2 ↪ Fin n := pairEmbedding hcdne
    have hpD : p ∈ D I := by
      change p ∈ dominantMinorRegion G B (I 0) (I 1)
      exact hcd
    exact mem_iUnion.mpr ⟨I, ⟨p, hpD, rfl⟩⟩
  have hdom (I : Fin 2 ↪ Fin n) : H n 2 (G '' D I) ≤ planarAreaConst n * R := by
    have hscaled := scaledPairCrofton_dominantMinorRegion S hB hBopen hG hGdef hinjG
      (I 0) (I 1)
    apply hscaled.trans
    apply mul_le_mul_right
    apply Finset.sum_le_sum
    intro J _
    apply lintegral_pointMultiplicity_mono
    exact image_mono (show D I ⊆ B from fun p hp => (mem_dominantMinorRegion.mp hp).1)
  calc
    H n 2 (G '' regularRegion G B) ≤ H n 2 (⋃ I, G '' D I) := measure_mono hcover
    _ ≤ ∑' I : Fin 2 ↪ Fin n, H n 2 (G '' D I) := measure_iUnion_le _
    _ = ∑ I : Fin 2 ↪ Fin n, H n 2 (G '' D I) := by rw [tsum_fintype]
    _ ≤ ∑ _I : Fin 2 ↪ Fin n, planarAreaConst n * R :=
      Finset.sum_le_sum fun I _ => hdom I
    _ = (Fintype.card (Fin 2 ↪ Fin n) : ℝ≥0∞) * (planarAreaConst n * R) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = planarCroftonConst n * R := by rw [planarCroftonConst, mul_assoc]

/-- A definable open injective C1 planar image satisfies scaled point Crofton. -/
theorem scaledPairCrofton_open_injective_c1 (S : OMinStructure)
    {n : ℕ} {G : Plane → Space n} {B : Set Plane}
    (hB : S.Definable 2 B) (hBopen : IsOpen B)
    (hG : ContDiffOn ℝ 1 G B) (hGdef : S.Definable (2 + n) (graphOf G))
    (hinjG : InjOn G B) : ScaledPairCrofton (planarCroftonConst n) (G '' B) := by
  unfold ScaledPairCrofton
  have hsing : H n 2 (G '' (B \ regularRegion G B)) = 0 :=
    SingularNullity.H_singularMinorRegion_null S hB hBopen hG hGdef
  have hreg := scaledPairCrofton_regularRegion S hB hBopen hG hGdef hinjG
  have hsub : G '' B ⊆ G '' regularRegion G B ∪ G '' (B \ regularRegion G B) := by
    rintro z ⟨p, hp, rfl⟩
    by_cases hpR : p ∈ regularRegion G B
    · exact Or.inl ⟨p, hpR, rfl⟩
    · exact Or.inr ⟨p, ⟨hp, hpR⟩, rfl⟩
  calc
    H n 2 (G '' B) ≤ H n 2 (G '' regularRegion G B) + H n 2 (G '' (B \ regularRegion G B)) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ = H n 2 (G '' regularRegion G B) := by rw [hsing, add_zero]
    _ ≤ planarCroftonConst n *
        ∑ I : Fin 2 ↪ Fin n, ∫⁻ y, pointMultiplicity (G '' B) I y := hreg

end
end PlanarCrofton
end CountingOMinimal

namespace CountingOMinimal
namespace PlanarCrofton

open MeasureTheory Set Function Bornology Filter Topology
open scoped ENNReal NNReal MeasureTheory BigOperators ContDiff
open ImmersionFiniteness VectorJacobianAtlas CodimOne FinitenessTwo CroftonFiniteness

noncomputable section

/-- A definable cell chart of index two has scaled point-Crofton area. -/
theorem scaledPairCrofton_cellChart (S : OMinStructure) {n : ℕ}
    {C : Set (Space n)} (c : CellChart n 2 C)
    (hcdef : S.Definable (2 + n) (graphOf c.φ)) :
    ScaledPairCrofton (planarCroftonConst n) C := by
  classical
  let G : Plane → Space n := c.φ
  have hGdef : S.Definable (2 + n) (graphOf G) := hcdef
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
  let fs : Finset (Plane → ℝ) :=
    Finset.univ.image (fun i : Fin n => fun u => G u i)
  have hfs : ∀ f ∈ fs, S.Definable 3 (graphOn f) := by
    intro f hf
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hf
    exact definable_graphOn_coordinate S hGdef i
  obtain ⟨D, ⟨hDcell, hDdisj, hDcover, -⟩, -, hDcont⟩ :=
    DefinableFDeriv.c1RefinedBase_two_proved S ∅ fs univ (by simp) hfs
      (definable_univ S 2)
  let E : Finset (Set (Space n)) := D.image fun B => G '' B
  have hCB (B : Set Plane) : B ⊆ (univ : Set Plane) := subset_univ _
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
  apply scaledPairCrofton_sUnion_finset
  · intro A hA B' hB' hne
    obtain ⟨B, hBD, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨B', hBD', rfl⟩ := Finset.mem_image.mp hB'
    apply disjoint_image_of_injOn hinjG (hCB B) (hCB B')
    apply hDdisj B hBD B' hBD'
    intro hBB
    apply hne
    rw [hBB]
  · intro A hA
    obtain ⟨B, hBD, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨e, hBcell⟩ := hDcell B hBD
    by_cases he : e = 2
    · subst e
      apply scaledPairCrofton_open_injective_c1 S (IsCell.definable S hBcell)
        (hBcell.isOpen_of_index_eq rfl) _ hGdef (hinjG.mono (hCB B))
      apply contDiffOn_pi.mpr
      intro i
      exact hDcont B hBD (fun u => G u i)
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    · have helt : e < 2 := lt_of_le_of_ne hBcell.index_le he
      have hrect := isJRectifiableModuloNull_definable_image_cell_noContinuity
        S e (fun k hk _ => BandStep.c1RefinedBase_pos_all_proved S k hk) hBcell G hGdef
      exact scaledPairCrofton_of_null (hrect.higher_measure_eq_zero helt)

/-- Every index-two cell has scaled point-Crofton area. -/
theorem scaledPairCrofton_cell_index_two (S : OMinStructure) {n : ℕ}
    {C : Set (Space n)} (hC : IsCell S n C 2) :
    ScaledPairCrofton (planarCroftonConst n) C := by
  obtain ⟨c, hcdef⟩ := IsCell.exists_definableCellChart (S := S) hC
  exact scaledPairCrofton_cellChart S c hcdef

end
end PlanarCrofton
end CountingOMinimal

namespace CountingOMinimal
namespace PlanarCrofton

open MeasureTheory Set Function Bornology Filter Topology
open scoped ENNReal NNReal MeasureTheory BigOperators ContDiff
open ImmersionFiniteness VectorJacobianAtlas CodimOne FinitenessTwo CroftonFiniteness

noncomputable section

/-- The two-element coordinate set underlying an ordered pair. -/
def pairFinset {n : ℕ} (I : Fin 2 ↪ Fin n) : Finset (Fin n) := Finset.univ.image I

lemma mem_pairFinset {n : ℕ} (I : Fin 2 ↪ Fin n) (i : Fin 2) : I i ∈ pairFinset I := by
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

lemma pairFinset_card {n : ℕ} (I : Fin 2 ↪ Fin n) : (pairFinset I).card = 2 := by
  rw [pairFinset, Finset.card_image_of_injective _ I.injective]
  simp

lemma pairFinset_mem_powersetCard {n : ℕ} (I : Fin 2 ↪ Fin n) :
    pairFinset I ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin n)) := by
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, pairFinset_card I⟩

/-- The canonical equivalence between positions in an ordered pair and its
underlying coordinate set. -/
def pairFinsetEquiv {n : ℕ} (I : Fin 2 ↪ Fin n) : Fin 2 ≃ pairFinset I := by
  let F : Fin 2 → pairFinset I := fun i => ⟨I i, mem_pairFinset I i⟩
  apply Equiv.ofBijective F
  constructor
  · intro i j hij
    apply I.injective
    exact congrArg Subtype.val hij
  · rintro ⟨j, hj⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hj
    exact ⟨i, rfl⟩

/-- Measure-preserving change from set-indexed coordinates to ordered-pair
coordinates. -/
def pairReindex {n : ℕ} (I : Fin 2 ↪ Fin n) : (pairFinset I → ℝ) ≃ᵐ Plane :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => ℝ) (pairFinsetEquiv I).symm

@[simp] lemma pairReindex_apply {n : ℕ} (I : Fin 2 ↪ Fin n)
    (y : pairFinset I → ℝ) (i : Fin 2) :
    pairReindex I y i = y ⟨I i, mem_pairFinset I i⟩ := by
  let e := pairFinsetEquiv I
  unfold pairReindex
  rw [MeasurableEquiv.coe_piCongrLeft]
  conv_lhs => rw [← e.symm_apply_apply i]
  exact Equiv.piCongrLeft_apply_apply (fun _ : Fin 2 => ℝ) e.symm y (e i)

lemma measurePreserving_pairReindex {n : ℕ} (I : Fin 2 ↪ Fin n) :
    MeasurePreserving (pairReindex I) volume volume :=
  volume_measurePreserving_piCongrLeft (fun _ : Fin 2 => ℝ) (pairFinsetEquiv I).symm

/-- Ordered-pair point multiplicity is the set-coordinate fibre count after
canonical reindexing. -/
theorem lintegral_pointMultiplicity_eq_pairFiberCount {n : ℕ}
    (A : Set (Space n)) (I : Fin 2 ↪ Fin n) :
    (∫⁻ y, pointMultiplicity A I y) =
      ∫⁻ y : pairFinset I → ℝ, (fiberCount (pairFinset I) A y : ℝ≥0∞) := by
  have hmp := measurePreserving_pairReindex I
  calc
    (∫⁻ y, pointMultiplicity A I y) =
        ∫⁻ y : pairFinset I → ℝ, pointMultiplicity A I (pairReindex I y) := by
      exact MeasurePreserving.lintegral_map_equiv
        (fun y : Plane => pointMultiplicity A I y) (pairReindex I) hmp
    _ = ∫⁻ y : pairFinset I → ℝ, (fiberCount (pairFinset I) A y : ℝ≥0∞) := by
      apply lintegral_congr
      intro y
      have hset : coordinateSlice A I (pairReindex I y) =
          A ∩ {x | (pairFinset I).restrict x = y} := by
        ext x
        simp only [coordinateSlice, mem_inter_iff, mem_setOf_eq]
        apply and_congr_right
        intro hxA
        constructor
        · intro hxy
          funext i
          obtain ⟨j, rfl⟩ := (pairFinsetEquiv I).surjective i
          have hj := congrFun hxy j
          change x (I j) = pairReindex I y j at hj
          rw [pairReindex_apply] at hj
          exact hj
        · intro hxy
          funext j
          have hj := congrFun hxy (pairFinsetEquiv I j)
          change x (I j) = pairReindex I y j
          rw [pairReindex_apply]
          exact hj
      simp only [pointMultiplicity, fiberCount, ENat.card_coe_set_eq, hset]

end
end PlanarCrofton
end CountingOMinimal

namespace CountingOMinimal
namespace PlanarCrofton

open MeasureTheory Set Function Bornology Filter Topology
open scoped ENNReal NNReal MeasureTheory BigOperators ContDiff
open ImmersionFiniteness VectorJacobianAtlas CodimOne FinitenessTwo CroftonFiniteness

noncomputable section

/-- The final harmonic constant, including reindexing from ordered pairs to
coordinate sets. -/
def finalPlanarConst (n : ℕ) : ℝ≥0∞ :=
  planarCroftonConst n * (Fintype.card (Fin 2 ↪ Fin n) : ℝ≥0∞)

lemma orderedPairSum_le_card_mul_finsetSum {n : ℕ} (A : Set (Space n)) :
    (∑ I : Fin 2 ↪ Fin n, ∫⁻ y, pointMultiplicity A I y) ≤
      (Fintype.card (Fin 2 ↪ Fin n) : ℝ≥0∞) *
        ∑ J ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin n)),
          ∫⁻ y : J → ℝ, (fiberCount J A y : ℝ≥0∞) := by
  let Q : ℝ≥0∞ := ∑ J ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin n)),
    ∫⁻ y : J → ℝ, (fiberCount J A y : ℝ≥0∞)
  calc
    (∑ I : Fin 2 ↪ Fin n, ∫⁻ y, pointMultiplicity A I y) =
        ∑ I : Fin 2 ↪ Fin n, ∫⁻ y : pairFinset I → ℝ,
          (fiberCount (pairFinset I) A y : ℝ≥0∞) := by
      apply Finset.sum_congr rfl
      intro I _
      exact lintegral_pointMultiplicity_eq_pairFiberCount A I
    _ ≤ ∑ _I : Fin 2 ↪ Fin n, Q := by
      apply Finset.sum_le_sum
      intro I _
      exact Finset.single_le_sum
        (f := fun J : Finset (Fin n) => ∫⁻ y : J → ℝ, (fiberCount J A y : ℝ≥0∞))
        (fun J hJ => by simp) (pairFinset_mem_powersetCard I)
    _ = (Fintype.card (Fin 2 ↪ Fin n) : ℝ≥0∞) * Q := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem scaledFiberCrofton_cell_index_two (S : OMinStructure) {n : ℕ}
    {C : Set (Space n)} (hC : IsCell S n C 2) :
    H n 2 C ≤ finalPlanarConst n *
      ∑ I ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin n)),
        ∫⁻ y : I → ℝ, (fiberCount I C y : ℝ≥0∞) := by
  have h := scaledPairCrofton_cell_index_two S hC
  calc
    H n 2 C ≤ planarCroftonConst n *
        ∑ I : Fin 2 ↪ Fin n, ∫⁻ y, pointMultiplicity C I y := h
    _ ≤ planarCroftonConst n * ((Fintype.card (Fin 2 ↪ Fin n) : ℝ≥0∞) *
        ∑ I ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin n)),
          ∫⁻ y : I → ℝ, (fiberCount I C y : ℝ≥0∞)) := by
      apply mul_le_mul_right
      exact orderedPairSum_le_card_mul_finsetSum C
    _ = finalPlanarConst n *
        ∑ I ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin n)),
          ∫⁻ y : I → ℝ, (fiberCount I C y : ℝ≥0∞) := by
      rw [finalPlanarConst, mul_assoc]

/-- Scaled set-coordinate point Crofton in dimension two. -/
def ScaledFiberCrofton {n : ℕ} (K : ℝ≥0∞) (A : Set (Space n)) : Prop :=
  H n 2 A ≤ K * ∑ I ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin n)),
    ∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞)

lemma scaledFiberCrofton_union {n : ℕ} {K : ℝ≥0∞} {A B : Set (Space n)}
    (hAB : Disjoint A B) (hA : ScaledFiberCrofton K A)
    (hB : ScaledFiberCrofton K B) : ScaledFiberCrofton K (A ∪ B) := by
  let P := Finset.powersetCard 2 (Finset.univ : Finset (Fin n))
  unfold ScaledFiberCrofton at hA hB ⊢
  calc
    H n 2 (A ∪ B) ≤ H n 2 A + H n 2 B := measure_union_le _ _
    _ ≤ K * (∑ I ∈ P, ∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞)) +
        K * ∑ I ∈ P, ∫⁻ y : I → ℝ, (fiberCount I B y : ℝ≥0∞) := add_le_add hA hB
    _ = K * ((∑ I ∈ P, ∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞)) +
        ∑ I ∈ P, ∫⁻ y : I → ℝ, (fiberCount I B y : ℝ≥0∞)) := by rw [mul_add]
    _ ≤ K * ∑ I ∈ P, ∫⁻ y : I → ℝ, (fiberCount I (A ∪ B) y : ℝ≥0∞) := by
      apply mul_le_mul_right
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro I hI
      calc
        (∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞)) +
            ∫⁻ y : I → ℝ, (fiberCount I B y : ℝ≥0∞) ≤
            ∫⁻ y : I → ℝ, ((fiberCount I A y : ℝ≥0∞) +
              (fiberCount I B y : ℝ≥0∞)) := le_lintegral_add _ _
        _ = ∫⁻ y : I → ℝ, (fiberCount I (A ∪ B) y : ℝ≥0∞) := by
          apply lintegral_congr
          intro y
          rw [fiberCount_union hAB]

lemma scaledFiberCrofton_of_null {n : ℕ} {K : ℝ≥0∞} {A : Set (Space n)}
    (hA : H n 2 A = 0) : ScaledFiberCrofton K A := by
  unfold ScaledFiberCrofton
  rw [hA]
  exact bot_le

lemma scaledFiberCrofton_sUnion_finset {n : ℕ} {K : ℝ≥0∞}
    (D : Finset (Set (Space n)))
    (hdisj : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B)
    (hpiece : ∀ A ∈ D, ScaledFiberCrofton K A) :
    ScaledFiberCrofton K (⋃₀ (D : Set (Set (Space n)))) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [ScaledFiberCrofton]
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
      have hpiece' : ∀ B ∈ D, ScaledFiberCrofton K B := by
        intro B hB
        exact hpiece B (Finset.mem_insert_of_mem hB)
      rw [Finset.coe_insert, sUnion_insert]
      exact scaledFiberCrofton_union hAunion
        (hpiece A (Finset.mem_insert_self A D)) (ih hdisj' hpiece')

/-- Every definable set of dimension at most two satisfies the scaled upper
point-Crofton bound in proper ambient dimension. -/
theorem scaledFiberCrofton_definable_dim_le_two (S : OMinStructure)
    {n : ℕ} (hn : 0 < n) (hn2 : 2 < n) {A : Set (Space n)}
    (hA : S.Definable n A) (hdim : dim S n A ≤ (2 : WithBot ℕ)) :
    ScaledFiberCrofton (finalPlanarConst n) A := by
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
    have hej : e ≤ 2 := by
      exact_mod_cast (le_dim_of_cell hC hdata.2).trans hdim
    by_cases he : e = 2
    · subst e
      exact scaledFiberCrofton_cell_index_two S hC
    · have hnull : H n 2 C = 0 :=
        (isJRectifiableModuloNull_cell_all S hC).higher_measure_eq_zero (by omega)
      exact scaledFiberCrofton_of_null hnull

end
end PlanarCrofton
end CountingOMinimal

namespace CountingOMinimal
namespace PlanarCrofton

open MeasureTheory Set Function Bornology Filter Topology
open scoped ENNReal NNReal MeasureTheory BigOperators ContDiff
open ImmersionFiniteness VectorJacobianAtlas CodimOne FinitenessTwo CroftonFiniteness

noncomputable section

lemma planarAreaConst_ne_top (n : ℕ) : planarAreaConst n ≠ ⊤ := by
  unfold planarAreaConst
  exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (by exact ENNReal.coe_ne_top)

lemma planarCroftonConst_ne_top (n : ℕ) : planarCroftonConst n ≠ ⊤ := by
  unfold planarCroftonConst
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (planarAreaConst_ne_top n)

lemma finalPlanarConst_ne_top (n : ℕ) : finalPlanarConst n ≠ ⊤ := by
  unfold finalPlanarConst
  exact ENNReal.mul_ne_top (planarCroftonConst_ne_top n) (ENNReal.natCast_ne_top _)

/-- **Lemma 5.8 at j = 2**, in every ambient dimension and with constants
independent of the family parameter. -/
theorem lemma_5_8_j_two {m n : ℕ} (S : OMinStructure)
    (Z : Set (Space (m + n))) (hZ : S.IsDefinableFamily Z)
    (hbdd : ∀ T, Bornology.IsBounded (fiber Z T))
    (hdim : ∀ T, dim S n (fiber Z T) ≤ (2 : WithBot ℕ)) :
    ∃ E : Finset (Fin n) → ℝ, ∀ T : Space m, (H n 2).real (fiber Z T) ≤
      ∑ I ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin n)),
        E I * volume.real (I.restrict '' fiber Z T) := by
  classical
  by_cases hn2 : n ≤ 2
  · exact lemma_5_8_of_le S Z hZ (j := 2) (by norm_num) hbdd hdim hn2
  have hn : 0 < n := by omega
  have hn2' : 2 < n := by omega
  let K : ℝ≥0∞ := finalPlanarConst n
  let P := Finset.powersetCard 2 (Finset.univ : Finset (Fin n))
  have hreal (T : Space m) : (H n 2).real (fiber Z T) ≤
      K.toReal * ∑ I ∈ P, fiberIntegral I (fiber Z T) := by
    have hupper := scaledFiberCrofton_definable_dim_le_two S hn hn2'
      (lemma_3_1_vi_proof S hZ T) (hdim T)
    have hItop (I : Finset (Fin n)) (hI : I ∈ P) :
        (∫⁻ y : I → ℝ, (fiberCount I (fiber Z T) y : ℝ≥0∞)) ≠ ⊤ := by
      apply fiberLintegral_ne_top_of_bounded_dim_le S hn Z hZ I hbdd _ T
      intro U
      rw [show I.card = 2 from (Finset.mem_powersetCard.mp hI).2]
      exact hdim U
    have hQtop : (∑ I ∈ P, ∫⁻ y : I → ℝ,
        (fiberCount I (fiber Z T) y : ℝ≥0∞)) ≠ ⊤ := ENNReal.sum_ne_top.mpr hItop
    have hKtop : K ≠ ⊤ := finalPlanarConst_ne_top n
    change (H n 2 (fiber Z T)).toReal ≤ _
    calc
      (H n 2 (fiber Z T)).toReal ≤ (K * ∑ I ∈ P, ∫⁻ y : I → ℝ,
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
    · obtain ⟨E, hE⟩ := eq_5_2_proved S Z hZ 2 (by norm_num) hbdd hdim I hI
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

end
end PlanarCrofton
end CountingOMinimal

#print axioms CountingOMinimal.PlanarCrofton.H_image_le_coordinatePair_inverse
#print axioms CountingOMinimal.PlanarCrofton.scaledPairCrofton_open_injective_c1
#print axioms CountingOMinimal.PlanarCrofton.scaledPairCrofton_cell_index_two
#print axioms CountingOMinimal.PlanarCrofton.scaledFiberCrofton_definable_dim_le_two
#print axioms CountingOMinimal.PlanarCrofton.lemma_5_8_j_two
