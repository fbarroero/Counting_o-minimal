/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import toMathlib.CoordinateMinors.NormDet
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! # Cauchy–Binet for derivatives and coordinate projections -/

namespace CountingOMinimal.FedererLower

open MeasureTheory Measure Set Function Filter Topology Module
open scoped ENNReal NNReal MeasureTheory BigOperators RealInnerProductSpace

noncomputable section

/-- The derivative of an ordered coordinate projection of a differentiable map. -/
lemma hasFDerivWithinAt_orderedCoordProj_comp
    {j n : ℕ} {f : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n)}
    {s : Set (EuclideanSpace ℝ (Fin j))} (I : Set.powersetCard (Fin n) j)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x) (x : EuclideanSpace ℝ (Fin j)) (hx : x ∈ s) :
    HasFDerivWithinAt
      ((LinearMap.toContinuousLinearMap (orderedCoordProj I)) ∘ f)
      ((LinearMap.toContinuousLinearMap (orderedCoordProj I)).comp (fderiv ℝ f x)) s x := by
  exact ((LinearMap.toContinuousLinearMap (orderedCoordProj I)).hasFDerivAt.comp x
    (hd x hx).hasFDerivAt).hasFDerivWithinAt

/-- Squared Cauchy--Binet for the derivative of a map, with the coordinate
minors written as determinants of the projected derivatives. -/
theorem normDet_fderiv_sq_eq_sum_det_orderedCoordProj_comp_sq
    {j n : ℕ} (f : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin j)) :
    (fderiv ℝ f x).normDet ^ 2 = ∑ I : Set.powersetCard (Fin n) j,
      |((LinearMap.toContinuousLinearMap (orderedCoordProj I)).comp
        (fderiv ℝ f x)).det| ^ 2 := by
  rw [normDet_sq_eq_sum_linearCoordinateMinor_sq]
  apply Finset.sum_congr rfl
  intro I _
  have h := normDet_orderedCoordProj_comp (fderiv ℝ f x).toLinearMap I
  have habs := (orderedCoordProj I ∘ₗ (fderiv ℝ f x).toLinearMap).normDet_eq_abs_det
  rw [h] at habs
  change (linearCoordinateMinor (fderiv ℝ f x).toLinearMap I).det ^ 2 =
    |((orderedCoordProj I ∘ₗ (fderiv ℝ f x).toLinearMap)).det| ^ 2
  rw [← habs, sq_abs]

/-- The Euclidean norm of the vector of absolute coordinate-minor Jacobians
is exactly the full Jacobian (without any constant). -/
theorem sqrt_sum_det_orderedCoordProj_comp_sq
    {j n : ℕ} (f : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin j)) :
    Real.sqrt (∑ I : Set.powersetCard (Fin n) j,
      |((LinearMap.toContinuousLinearMap (orderedCoordProj I)).comp
        (fderiv ℝ f x)).det| ^ 2) = (fderiv ℝ f x).normDet := by
  rw [← normDet_fderiv_sq_eq_sum_det_orderedCoordProj_comp_sq,
    Real.sqrt_sq (LinearMap.normDet_nonneg _)]

/-- The projected derivative and the coordinate minor have the same absolute
determinant. -/
theorem abs_det_orderedCoordProj_comp
    {j n : ℕ} (L : EuclideanSpace ℝ (Fin j) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (I : Set.powersetCard (Fin n) j) :
    |((LinearMap.toContinuousLinearMap (orderedCoordProj I)).comp L).det| =
      |(linearCoordinateMinor L.toLinearMap I).det| := by
  have h := normDet_orderedCoordProj_comp L.toLinearMap I
  have habs := (orderedCoordProj I ∘ₗ L.toLinearMap).normDet_eq_abs_det
  rw [h] at habs
  exact habs.symm

/-- Cauchy--Binet in square-root form for an arbitrary linear map. -/
theorem sqrt_sum_abs_det_linearCoordinateMinor_sq
    {j n : ℕ} (L : EuclideanSpace ℝ (Fin j) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    Real.sqrt (∑ I : Set.powersetCard (Fin n) j,
      |(linearCoordinateMinor L I).det| ^ 2) = L.normDet := by
  calc
    Real.sqrt (∑ I : Set.powersetCard (Fin n) j,
        |(linearCoordinateMinor L I).det| ^ 2) = Real.sqrt (L.normDet ^ 2) := by
      congr 1
      rw [normDet_sq_eq_sum_linearCoordinateMinor_sq]
      simp only [sq_abs]
    _ = L.normDet := Real.sqrt_sq L.normDet_nonneg

/-- The same square-root identity with projected continuous derivatives. -/
theorem sqrt_sum_abs_det_orderedCoordProj_comp_sq
    {j n : ℕ} (L : EuclideanSpace ℝ (Fin j) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    Real.sqrt (∑ I : Set.powersetCard (Fin n) j,
      |((LinearMap.toContinuousLinearMap (orderedCoordProj I)).comp L).det| ^ 2) =
        L.normDet := by
  rw [← sqrt_sum_abs_det_linearCoordinateMinor_sq L.toLinearMap]
  congr 1
  apply Finset.sum_congr rfl
  intro I _
  rw [abs_det_orderedCoordProj_comp]

/-- The `ENNReal` pointwise Jacobian identity used by the mixed `L¹`/`ℓ²`
step.  The exponent `1/2` is real (`rpow`); the squaring exponents are natural. -/
theorem rpow_sum_sq_ofReal_abs_det_orderedCoordProj_comp
    {j n : ℕ} (L : EuclideanSpace ℝ (Fin j) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (∑ I : Set.powersetCard (Fin n) j,
      (ENNReal.ofReal |((LinearMap.toContinuousLinearMap (orderedCoordProj I)).comp
        L).det|) ^ 2) ^ (1 / (2 : ℝ)) = ENNReal.ofReal L.normDet := by
  let a : Set.powersetCard (Fin n) j → ℝ := fun I =>
    |((LinearMap.toContinuousLinearMap (orderedCoordProj I)).comp L).det|
  have hsum : ENNReal.ofReal (∑ I, a I ^ 2) =
      ∑ I, (ENNReal.ofReal (a I)) ^ 2 := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun I _ => sq_nonneg (a I))]
    apply Finset.sum_congr rfl
    intro I _
    exact ENNReal.ofReal_pow (abs_nonneg _) 2
  calc
    (∑ I : Set.powersetCard (Fin n) j,
        (ENNReal.ofReal |((LinearMap.toContinuousLinearMap (orderedCoordProj I)).comp
          L).det|) ^ 2) ^ (1 / (2 : ℝ)) =
        (ENNReal.ofReal (∑ I, a I ^ 2)) ^ (1 / (2 : ℝ)) := by rw [hsum]
    _ = ENNReal.ofReal ((∑ I, a I ^ 2) ^ (1 / (2 : ℝ))) :=
      ENNReal.ofReal_rpow_of_nonneg
        (Finset.sum_nonneg fun I _ => sq_nonneg (a I)) (by norm_num)
    _ = ENNReal.ofReal L.normDet := by
      congr 1
      rw [← Real.sqrt_eq_rpow]
      exact sqrt_sum_abs_det_orderedCoordProj_comp_sq L

end
end CountingOMinimal.FedererLower
