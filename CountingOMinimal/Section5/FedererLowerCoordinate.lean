/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
-- §5: the sharp Cauchy–Binet identity for the lower half of Theorem 5.7.
--
-- `normDet_fderiv_sq_eq_sum_det_orderedCoordProj_comp_sq` and `sqrt_sum_det_orderedCoordProj_comp_sq`:
-- (normDet (Df x))^2 = sum_I |det (pi_I o Df x)|^2, i.e. the l2 norm of the vector of absolute
-- coordinate minors is exactly the Jacobian.  This is what makes the lower half sharp.
-- Also the per-piece multiplicity identities in orderedCoordProj form, `fiberIntegral_nonneg`,
-- `ofReal_fiberIntegral`.  Namespace `FedererLower` (the same mathematics as the landed
-- `Section5/FedererLowerMultiplicity.lean`, which carries the linearCoordinateMinor form).
--
-- Provenance: swarm `smxget60y`, member m6; recompiled and axiom-audited by the coordinator.  Every
-- declaration prints only [propext, Classical.choice, Quot.sound].
import CountingOMinimal.Section5.FedererSharp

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
