/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section5.DefinableCrofton
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import toMathlib.BanachIndicatrix.Open

/-!
# Multiplicity of the coordinate projections of a surface

Apply the Banach indicatrix formula to a chart followed by a coordinate
projection. The image multiplicity is bounded by the parameter multiplicity,
with equality on injective charts.
-/

namespace CountingOMinimal.CroftonFiniteness

open MeasureTheory Set Function Filter Topology
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- Output multiplicity under a coordinate projection is bounded by parameter
multiplicity (which can be larger when the parametrization identifies points). -/
lemma pointMultiplicity_image_le_parameterMultiplicity {n : ℕ}
    {B : Set (Space 2)} (F : Space 2 → Space n) (I : Fin 2 ↪ Fin n) (y : Space 2) :
    pointMultiplicity (F '' B) I y ≤
      (ENat.card {x : Space 2 | x ∈ B ∧ coordinateProjection I (F x) = y} : ℝ≥0∞) := by
  let P : Set (Space 2) := {x | x ∈ B ∧ coordinateProjection I (F x) = y}
  have himage : F '' P = coordinateSlice (F '' B) I y := by
    ext z
    constructor
    · rintro ⟨x, ⟨hxB, hxy⟩, rfl⟩
      exact ⟨⟨x, hxB, rfl⟩, hxy⟩
    · rintro ⟨⟨x, hxB, rfl⟩, hxy⟩
      exact ⟨x, ⟨hxB, hxy⟩, rfl⟩
  calc
    pointMultiplicity (F '' B) I y = (coordinateSlice (F '' B) I y).encard := by
      simp only [pointMultiplicity, ENat.card_coe_set_eq]
    _ = (F '' P).encard := congrArg (fun t : Set (Space n) => (t.encard : ℝ≥0∞)) himage.symm
    _ ≤ P.encard := ENat.toENNReal_mono (Set.encard_image_le F P)
    _ = (ENat.card {x : Space 2 | x ∈ B ∧ coordinateProjection I (F x) = y} : ℝ≥0∞) := by
      simp only [P, ENat.card_coe_set_eq]

/-- On an injective parametrization, output and parameter multiplicities agree. -/
lemma pointMultiplicity_image_eq_parameterMultiplicity_of_injOn {n : ℕ}
    {B : Set (Space 2)} {F : Space 2 → Space n} (hF : InjOn F B)
    (I : Fin 2 ↪ Fin n) (y : Space 2) :
    pointMultiplicity (F '' B) I y =
      (ENat.card {x : Space 2 | x ∈ B ∧ coordinateProjection I (F x) = y} : ℝ≥0∞) := by
  let P : Set (Space 2) := {x | x ∈ B ∧ coordinateProjection I (F x) = y}
  have himage : F '' P = coordinateSlice (F '' B) I y := by
    ext z
    constructor
    · rintro ⟨x, ⟨hxB, hxy⟩, rfl⟩
      exact ⟨⟨x, hxB, rfl⟩, hxy⟩
    · rintro ⟨⟨x, hxB, rfl⟩, hxy⟩
      exact ⟨x, ⟨hxB, hxy⟩, rfl⟩
  have hPF : InjOn F P := hF.mono (fun x hx => hx.1)
  calc
    pointMultiplicity (F '' B) I y = (coordinateSlice (F '' B) I y).encard := by
      simp only [pointMultiplicity, ENat.card_coe_set_eq]
    _ = (F '' P).encard := congrArg (fun t : Set (Space n) => (t.encard : ℝ≥0∞)) himage.symm
    _ = P.encard := congrArg (fun N : ENat => (N : ℝ≥0∞)) hPF.encard_image
    _ = (ENat.card {x : Space 2 | x ∈ B ∧ coordinateProjection I (F x) = y} : ℝ≥0∞) := by
      simp only [P, ENat.card_coe_set_eq]

/-- For a `C¹` parametrization of a surface, every coordinate point-multiplicity
integral is bounded by the corresponding parameter-space Jacobian integral. -/
theorem lintegral_pointMultiplicity_image_le_jacobian {n : ℕ}
    {B : Set (Space 2)} (hB : IsOpen B) {F : Space 2 → Space n}
    (hF : ContDiffOn ℝ 1 F B) (I : Fin 2 ↪ Fin n) :
    (∫⁻ y, pointMultiplicity (F '' B) I y) ≤
      ∫⁻ x in B, ENNReal.ofReal
        |(fderiv ℝ (coordinateProjection I ∘ F) x).det| := by
  have hproj : ContDiff ℝ 1 (coordinateProjection I) := by
    apply contDiff_pi.mpr
    intro k
    exact contDiff_apply ℝ (fun _ : Fin n => ℝ) (I k)
  rw [lintegral_abs_det_fderiv_eq_lintegral_card_fiber
    (volume : Measure (Space 2)) hB (hproj.comp_contDiffOn hF)]
  apply lintegral_mono
  intro y
  exact pointMultiplicity_image_le_parameterMultiplicity F I y

/-- The injective-chart rectangular-area reduction.  A sum-of-minors Jacobian
majorant gives ordinary point Crofton; injectivity is essential for this direction. -/
theorem H_le_pointMultiplicitySum_of_contDiffOn_of_injOn_of_jacobian_bound {n : ℕ}
    {B : Set (Space 2)} (hB : IsOpen B) {F : Space 2 → Space n}
    (hF : ContDiffOn ℝ 1 F B) (hinj : InjOn F B)
    (harea : H n 2 (F '' B) ≤ ∑ I : Fin 2 ↪ Fin n,
      ∫⁻ x in B, ENNReal.ofReal |(fderiv ℝ (coordinateProjection I ∘ F) x).det|) :
    H n 2 (F '' B) ≤ ∑ I : Fin 2 ↪ Fin n, ∫⁻ y, pointMultiplicity (F '' B) I y := by
  apply harea.trans
  apply Finset.sum_le_sum
  intro I _
  rw [lintegral_abs_det_fderiv_eq_lintegral_card_fiber
    (volume : Measure (Space 2)) hB]
  · apply lintegral_mono
    intro y
    exact (pointMultiplicity_image_eq_parameterMultiplicity_of_injOn hinj I y).ge
  · have hproj : ContDiff ℝ 1 (coordinateProjection I) := by
      apply contDiff_pi.mpr
      intro k
      exact contDiff_apply ℝ (fun _ : Fin n => ℝ) (I k)
    exact hproj.comp_contDiffOn hF

/-- Ordinary point multiplicity is additive over every pairwise-disjoint union.
This is the substitute for the false component-multiplicity union assembly. -/
lemma pointMultiplicity_iUnion {ι : Type*} {n : ℕ} {A : ι → Set (Space n)}
    (hA : Pairwise (Disjoint on A)) (I : Fin 2 ↪ Fin n) (y : Space 2) :
    pointMultiplicity (⋃ i, A i) I y = ∑' i, pointMultiplicity (A i) I y := by
  let F : ι → Set (Space n) := fun i => coordinateSlice (A i) I y
  have hF : Set.univ.PairwiseDisjoint F := by
    intro i _ j _ hij
    exact (hA hij).mono (fun x hx => hx.1) (fun x hx => hx.1)
  have hunion : coordinateSlice (⋃ i, A i) I y = ⋃ i, F i := by
    ext x
    simp only [coordinateSlice, mem_iUnion, mem_ofPred_eq, F]
    constructor
    · rintro ⟨⟨i, hxi⟩, hxy⟩
      exact ⟨i, hxi, hxy⟩
    · rintro ⟨i, hxi, hxy⟩
      exact ⟨⟨i, hxi⟩, hxy⟩
  simp only [pointMultiplicity, ENat.card_coe_set_eq]
  change ((coordinateSlice (⋃ i, A i) I y).encard : ℝ≥0∞) =
    ∑' i, ((coordinateSlice (A i) I y).encard : ℝ≥0∞)
  rw [hunion, ← ENNReal.tsum_set_one,
    tsum_iUnion (f := fun _ : Space n => (1 : ℝ≥0∞)) hF]
  simp only [ENNReal.tsum_set_one, F]

/-- Point Crofton assembles over a countable pairwise-disjoint family.
AEMeasurability is needed only to interchange the sum and the integral. -/
theorem H_le_pointMultiplicitySum_iUnion {ι : Type*} [Countable ι] {n : ℕ}
    {A : ι → Set (Space n)} (hA : Pairwise (Disjoint on A))
    (hmeas : ∀ i (I : Fin 2 ↪ Fin n), AEMeasurable (pointMultiplicity (A i) I))
    (hbound : ∀ i, H n 2 (A i) ≤
      ∑ I : Fin 2 ↪ Fin n, ∫⁻ y, pointMultiplicity (A i) I y) :
    H n 2 (⋃ i, A i) ≤ ∑ I : Fin 2 ↪ Fin n, ∫⁻ y, pointMultiplicity (⋃ i, A i) I y := by
  calc
    H n 2 (⋃ i, A i) ≤ ∑' i, H n 2 (A i) := measure_iUnion_le _
    _ ≤ ∑' i, ∑ I : Fin 2 ↪ Fin n, ∫⁻ y, pointMultiplicity (A i) I y :=
      tsum_le_tsum hbound
    _ = ∑' i, ∑' I : Fin 2 ↪ Fin n, ∫⁻ y, pointMultiplicity (A i) I y := by
      congr 1
      funext i
      rw [tsum_fintype]
    _ = ∑' I : Fin 2 ↪ Fin n, ∑' i, ∫⁻ y, pointMultiplicity (A i) I y := tsum_comm
    _ = ∑' I : Fin 2 ↪ Fin n, ∑' i, ∫⁻ y, pointMultiplicity (A i) I y := rfl
    _ = ∑' I : Fin 2 ↪ Fin n, ∫⁻ y, ∑' i, pointMultiplicity (A i) I y := by
      apply tsum_congr
      intro I
      rw [lintegral_tsum (fun i => hmeas i I)]
    _ = ∑' I : Fin 2 ↪ Fin n, ∫⁻ y, pointMultiplicity (⋃ i, A i) I y := by
      apply tsum_congr
      intro I
      apply lintegral_congr
      intro y
      rw [pointMultiplicity_iUnion hA I y]
    _ = ∑ I : Fin 2 ↪ Fin n, ∫⁻ y, pointMultiplicity (⋃ i, A i) I y := by
      rw [tsum_fintype]

#print axioms tsum_indicator_image_eq_card_fiber
#print axioms exists_disjoint_injective_partition_regular
#print axioms lintegral_abs_det_fderiv_regular_eq_lintegral_card_fiber
#print axioms lintegral_abs_det_fderiv_eq_lintegral_card_fiber
#print axioms pointMultiplicity_image_le_parameterMultiplicity
#print axioms pointMultiplicity_image_eq_parameterMultiplicity_of_injOn
#print axioms lintegral_pointMultiplicity_image_le_jacobian
#print axioms H_le_pointMultiplicitySum_of_contDiffOn_of_injOn_of_jacobian_bound
#print axioms pointMultiplicity_iUnion
#print axioms H_le_pointMultiplicitySum_iUnion

end

end CountingOMinimal.CroftonFiniteness
