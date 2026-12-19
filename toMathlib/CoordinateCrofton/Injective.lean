/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import toMathlib.UpperArea.RegularAndSingular
import toMathlib.CoordinateMinors.Derivative
import toMathlib.BanachIndicatrix.Measurable

/-!
# Coordinate Crofton bounds on an injective Euclidean chart

The upper area inequality and Cauchy–Binet reduce the estimate to a sum of
Jacobian integrals. The multiplicity formula identifies each integral with
the integral of a fibre cardinality.
-/

namespace CountingOMinimal.Federer

open MeasureTheory Measure Set Function Filter Topology Module
open scoped ENNReal NNReal MeasureTheory BigOperators RealInnerProductSpace

noncomputable section

/-- The sharp (constant one) Euclidean upper Crofton estimate on an injective chart on which
the full derivative exists and is injective. -/
theorem euclideanHausdorffMeasure_image_le_sum_encard_fibers
    {j n : ℕ} (hj : 1 ≤ j) {f : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n)}
    {s : Set (EuclideanSpace ℝ (Fin j))} (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hdi : ∀ x ∈ s, Injective (fderiv ℝ f x)) (hfi : InjOn f s) :
    μHE[j] (f '' s) ≤ ∑ I : Set.powersetCard (Fin n) j,
      ∫⁻ y : EuclideanSpace ℝ (Fin j),
        ((f '' s ∩ {z | orderedCoordProj I z = y}).encard : ℝ≥0∞) := by
  let : Nonempty (Fin j) := ⟨⟨0, hj⟩⟩
  let : Nontrivial (EuclideanSpace ℝ (Fin j)) := inferInstance
  let p : Set.powersetCard (Fin n) j →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin j) :=
    fun I => LinearMap.toContinuousLinearMap (orderedCoordProj I)
  have harea : μHE[finrank ℝ (EuclideanSpace ℝ (Fin j))] (f '' s) ≤
      ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).normDet :=
    euclideanHausdorffMeasure_image_le_lintegral_normDet_fderiv_aux
      (f := f) (s := s) hs hd hdi
  have hminor : ∀ x ∈ s, (fderiv ℝ f x).normDet ≤
      ∑ I, |((p I).comp (fderiv ℝ f x)).det| := by
    intro x hx
    calc
      (fderiv ℝ f x).normDet ≤ ∑ I : Set.powersetCard (Fin n) j,
          |(linearCoordinateMinor (fderiv ℝ f x).toLinearMap I).det| :=
        normDet_le_sum_abs_det_linearCoordinateMinor _
      _ = ∑ I, |((p I).comp (fderiv ℝ f x)).det| := by
        apply Finset.sum_congr rfl
        intro I hI
        have h := normDet_orderedCoordProj_comp (fderiv ℝ f x).toLinearMap I
        have habs := (orderedCoordProj I ∘ₗ (fderiv ℝ f x).toLinearMap).normDet_eq_abs_det
        rw [h] at habs
        change |(linearCoordinateMinor (fderiv ℝ f x).toLinearMap I).det| =
          |(orderedCoordProj I ∘ₗ (fderiv ℝ f x).toLinearMap).det|
        exact habs
  have hproj : ∀ I, ∀ x ∈ s,
      HasFDerivWithinAt (p I ∘ f) ((p I).comp (fderiv ℝ f x)) s x := by
    intro I x hx
    exact ((p I).hasFDerivAt.comp x (hd x hx).hasFDerivAt).hasFDerivWithinAt
  have hmain := euclideanHausdorffMeasure_image_le_sum_encard_fibers_of_injective
    (f := f) (f' := fun x => fderiv ℝ f x)
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin j)))) p hs hfi harea hminor hproj
  simp only [finrank_euclideanSpace, Fintype.card_fin] at hmain
  change μHE[j] (f '' s) ≤ ∑ I : Set.powersetCard (Fin n) j,
    ∫⁻ y : EuclideanSpace ℝ (Fin j),
      ((f '' s ∩ {z | orderedCoordProj I z = y}).encard : ℝ≥0∞) at hmain
  exact hmain

/-- On an injective measurable Euclidean chart, the multiplicity integral for
an ordered coordinate projection is exactly the corresponding Jacobian
integral. -/
theorem lintegral_orderedCoordProj_fiber_eq_lintegral_det_fderiv
    {j n : ℕ} (hj : 1 ≤ j)
    {f : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n)}
    {s : Set (EuclideanSpace ℝ (Fin j))} (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x) (hfi : InjOn f s)
    (I : Set.powersetCard (Fin n) j) :
    (∫⁻ y : EuclideanSpace ℝ (Fin j),
        ((f '' s ∩ {z | orderedCoordProj I z = y}).encard : ℝ≥0∞)) =
      ∫⁻ x in s, ENNReal.ofReal
        |((LinearMap.toContinuousLinearMap (orderedCoordProj I)).comp
          (fderiv ℝ f x)).det| := by
  let : Nonempty (Fin j) := ⟨⟨0, hj⟩⟩
  let : Nontrivial (EuclideanSpace ℝ (Fin j)) := inferInstance
  let p : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin j) :=
    LinearMap.toContinuousLinearMap (orderedCoordProj I)
  have hproj : ∀ x ∈ s,
      HasFDerivWithinAt (p ∘ f) (p.comp (fderiv ℝ f x)) s x := by
    intro x hx
    exact (p.hasFDerivAt.comp x (hd x hx).hasFDerivAt).hasFDerivWithinAt
  exact lintegral_encard_image_fiber_eq_lintegral_abs_det_fderivWithin
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin j))))
    (p := p) (g' := fun x => p.comp (fderiv ℝ f x)) hs hfi hproj

/-- The same identity with the minor written using `linearCoordinateMinor`. -/
theorem lintegral_orderedCoordProj_fiber_eq_lintegral_linearCoordinateMinor
    {j n : ℕ} (hj : 1 ≤ j)
    {f : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n)}
    {s : Set (EuclideanSpace ℝ (Fin j))} (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x) (hfi : InjOn f s)
    (I : Set.powersetCard (Fin n) j) :
    (∫⁻ y : EuclideanSpace ℝ (Fin j),
        ((f '' s ∩ {z | orderedCoordProj I z = y}).encard : ℝ≥0∞)) =
      ∫⁻ x in s, ENNReal.ofReal
        |(linearCoordinateMinor (fderiv ℝ f x).toLinearMap I).det| := by
  rw [lintegral_orderedCoordProj_fiber_eq_lintegral_det_fderiv hj hs hd hfi I]
  apply lintegral_congr
  intro x
  congr 1
  have h := (orderedCoordProj I ∘ₗ (fderiv ℝ f x).toLinearMap).normDet_eq_abs_det
  rw [normDet_orderedCoordProj_comp] at h
  change |(linearCoordinateMinor (fderiv ℝ f x).toLinearMap I).det| =
    |(orderedCoordProj I ∘ₗ (fderiv ℝ f x).toLinearMap).det| at h
  exact h.symm

end
end CountingOMinimal.Federer
