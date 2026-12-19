/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section5.FedererSharp
import toMathlib.CoordinateMinors.Derivative

/-!
# Coordinate multiplicity integrals for the lower bound in Theorem 5.7

The Cauchy–Binet identity in `toMathlib.CoordinateMinors.Derivative` expresses the
Jacobian as the Euclidean norm of the coordinate minors. Here we identify the
integral of each absolute minor with the corresponding `fiberIntegral` and
record its nonnegativity and conversion to `ℝ≥0∞`.
-/

namespace CountingOMinimal.FedererLower

open MeasureTheory Measure Set Function Filter Topology Module
open scoped ENNReal NNReal MeasureTheory BigOperators RealInnerProductSpace

noncomputable section

/-- On an injective chart, a reindexed coordinate multiplicity integral is
exactly the integral of the absolute determinant of the projected derivative. -/
theorem lintegral_fiberCount_ofLp_image_eq_lintegral_abs_det_orderedCoordProj_comp
    {j n : ℕ} (hj : 1 ≤ j)
    {f : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n)}
    {s : Set (EuclideanSpace ℝ (Fin j))} (I : Set.powersetCard (Fin n) j)
    (hs : MeasurableSet s) (hfi : InjOn f s)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x) :
    (∫⁻ y : Space (I : Finset (Fin n)).card,
        (fiberCount (I : Finset (Fin n)) (WithLp.ofLp '' (f '' s))
          (restrictReindexEquiv (I : Finset (Fin n)) y) : ℝ≥0∞)) =
      ∫⁻ x in s, ENNReal.ofReal
        |((LinearMap.toContinuousLinearMap (orderedCoordProj I)).comp
          (fderiv ℝ f x)).det| := by
  letI : Nonempty (Fin j) := ⟨⟨0, hj⟩⟩
  letI : Nontrivial (EuclideanSpace ℝ (Fin j)) := inferInstance
  rw [CountingOMinimal.Federer.lintegral_fiberCount_ofLp_image_eq_orderedCoordProj]
  exact CountingOMinimal.Federer.lintegral_encard_image_fiber_eq_lintegral_abs_det_fderivWithin
    volume hs hfi (fun x hx => hasFDerivWithinAt_orderedCoordProj_comp I hd x hx)

/-- **Per-piece coordinate identity in the paper's `fiberIntegral` notation.**
No finiteness assumption is needed because both sides are converted to real
numbers with `ENNReal.toReal`. -/
theorem fiberIntegral_ofLp_image_eq_toReal_lintegral_abs_det_orderedCoordProj_comp
    {j n : ℕ} (hj : 1 ≤ j)
    {f : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n)}
    {s : Set (EuclideanSpace ℝ (Fin j))} (I : Set.powersetCard (Fin n) j)
    (hs : MeasurableSet s) (hfi : InjOn f s)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x) :
    fiberIntegral (I : Finset (Fin n)) (WithLp.ofLp '' (f '' s)) =
      (∫⁻ x in s, ENNReal.ofReal
        |((LinearMap.toContinuousLinearMap (orderedCoordProj I)).comp
          (fderiv ℝ f x)).det|).toReal := by
  unfold fiberIntegral
  rw [CroftonFiniteness.lintegral_fiberCount_eq_reindex]
  exact congrArg ENNReal.toReal
    (lintegral_fiberCount_ofLp_image_eq_lintegral_abs_det_orderedCoordProj_comp
      hj I hs hfi hd)

/-- Per-piece coordinate identity written directly with `linearCoordinateMinor`. -/
theorem fiberIntegral_ofLp_image_eq_toReal_lintegral_abs_det_linearCoordinateMinor
    {j n : ℕ} (hj : 1 ≤ j)
    {f : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n)}
    {s : Set (EuclideanSpace ℝ (Fin j))} (I : Set.powersetCard (Fin n) j)
    (hs : MeasurableSet s) (hfi : InjOn f s)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x) :
    fiberIntegral (I : Finset (Fin n)) (WithLp.ofLp '' (f '' s)) =
      (∫⁻ x in s, ENNReal.ofReal
        |(linearCoordinateMinor (fderiv ℝ f x).toLinearMap I).det|).toReal := by
  calc
    fiberIntegral (I : Finset (Fin n)) (WithLp.ofLp '' (f '' s)) =
        (∫⁻ x in s, ENNReal.ofReal
          |((LinearMap.toContinuousLinearMap (orderedCoordProj I)).comp
            (fderiv ℝ f x)).det|).toReal :=
      fiberIntegral_ofLp_image_eq_toReal_lintegral_abs_det_orderedCoordProj_comp
        hj I hs hfi hd
    _ = (∫⁻ x in s, ENNReal.ofReal
        |(linearCoordinateMinor (fderiv ℝ f x).toLinearMap I).det|).toReal := by
      congr 1
      apply lintegral_congr
      intro x
      rw [abs_det_orderedCoordProj_comp]

/-- Fiber integrals are nonnegative as real numbers, including when the
underlying extended integral is infinite. -/
theorem fiberIntegral_nonneg {n : ℕ} (I : Finset (Fin n)) (A : Set (Space n)) :
    0 ≤ fiberIntegral I A := ENNReal.toReal_nonneg

/-- When a fiber integral is finite, `ENNReal.ofReal` exactly undoes the
`toReal` in its definition. -/
theorem ofReal_fiberIntegral {n : ℕ} (I : Finset (Fin n)) (A : Set (Space n))
    (hfin : (∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞)) ≠ ∞) :
    ENNReal.ofReal (fiberIntegral I A) = ∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞) := by
  rw [fiberIntegral, ENNReal.ofReal_toReal hfin]

#print axioms hasFDerivWithinAt_orderedCoordProj_comp
#print axioms normDet_fderiv_sq_eq_sum_det_orderedCoordProj_comp_sq
#print axioms sqrt_sum_det_orderedCoordProj_comp_sq
#print axioms lintegral_fiberCount_ofLp_image_eq_lintegral_abs_det_orderedCoordProj_comp
#print axioms fiberIntegral_ofLp_image_eq_toReal_lintegral_abs_det_orderedCoordProj_comp
#print axioms abs_det_orderedCoordProj_comp
#print axioms fiberIntegral_ofLp_image_eq_toReal_lintegral_abs_det_linearCoordinateMinor
#print axioms fiberIntegral_nonneg
#print axioms ofReal_fiberIntegral
#print axioms sqrt_sum_abs_det_linearCoordinateMinor_sq
#print axioms sqrt_sum_abs_det_orderedCoordProj_comp_sq
#print axioms rpow_sum_sq_ofReal_abs_det_orderedCoordProj_comp

end
end CountingOMinimal.FedererLower
