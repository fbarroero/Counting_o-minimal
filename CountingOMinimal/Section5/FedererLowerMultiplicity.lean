/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: the per-piece multiplicity identity for the lower half of Theorem 5.7

On an injective differentiable chart `F = WithLp.ofLp ∘ f ∘ WithLp.toLp`, the paper's
`a_I(F '' s)` is exactly the source integral of the absolute `I`-th coordinate minor:

* `lintegral_orderedCoordProj_fiber_eq_lintegral_det_fderiv` — the Euclidean ordered-coordinate form,
  from the Banach-indicatrix identity `lintegral_encard_image_fiber_eq_lintegral_abs_det_fderivWithin`
  (`Section5/FedererMultiplicity.lean`);
* `lintegral_fiberCount_image_eq_lintegral_linearCoordinateMinor` — the same in the repository's
  `fiberCount` notation with `linearCoordinateMinor`;
* `fiberIntegral_image_eq_toReal_lintegral_linearCoordinateMinor` — the real-valued form used by
  the lower half: `a_I (F '' s) = (∫⁻ |det (linearCoordinateMinor (fderiv f x) I)|).toReal`.

Provenance: swarm `smxget60y`, member m5; recompiled and axiom-audited by the coordinator.  Every
declaration prints only [propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.FedererSharp

namespace CountingOMinimal.Federer

open MeasureTheory Measure Set Function Filter Topology Module
open scoped ENNReal NNReal MeasureTheory BigOperators RealInnerProductSpace

noncomputable section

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
  letI : Nonempty (Fin j) := ⟨⟨0, hj⟩⟩
  letI : Nontrivial (EuclideanSpace ℝ (Fin j)) := inferInstance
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

/-- Actual point multiplicity, indexed by the subtype `I`, on the
`Space n`-image of an injective measurable Euclidean chart. -/
theorem lintegral_fiberCount_ofLp_image_eq_lintegral_linearCoordinateMinor
    {j n : ℕ} (hj : 1 ≤ j)
    {f : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n)}
    {s : Set (EuclideanSpace ℝ (Fin j))} (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x) (hfi : InjOn f s)
    (I : Set.powersetCard (Fin n) j) :
    (∫⁻ y : ↥(I : Finset (Fin n)) → ℝ,
        (fiberCount (I : Finset (Fin n)) (WithLp.ofLp '' (f '' s)) y : ℝ≥0∞)) =
      ∫⁻ x in s, ENNReal.ofReal
        |(linearCoordinateMinor (fderiv ℝ f x).toLinearMap I).det| := by
  calc
    (∫⁻ y : ↥(I : Finset (Fin n)) → ℝ,
        (fiberCount (I : Finset (Fin n)) (WithLp.ofLp '' (f '' s)) y : ℝ≥0∞)) =
        ∫⁻ y : Space (I : Finset (Fin n)).card,
          (fiberCount (I : Finset (Fin n)) (WithLp.ofLp '' (f '' s))
            (restrictReindexEquiv (I : Finset (Fin n)) y) : ℝ≥0∞) :=
      CroftonFiniteness.lintegral_fiberCount_eq_reindex _ _
    _ = ∫⁻ y : EuclideanSpace ℝ (Fin j),
        ((f '' s ∩ {z | orderedCoordProj I z = y}).encard : ℝ≥0∞) :=
      lintegral_fiberCount_ofLp_image_eq_orderedCoordProj I (f '' s)
    _ = ∫⁻ x in s, ENNReal.ofReal
        |(linearCoordinateMinor (fderiv ℝ f x).toLinearMap I).det| :=
      lintegral_orderedCoordProj_fiber_eq_lintegral_linearCoordinateMinor
        hj hs hd hfi I

/-- The paper's real-valued `a_I` on an injective measurable chart is the
real-valued projected Jacobian integral.  No finiteness hypothesis is needed:
`fiberIntegral` is defined by `ENNReal.toReal`, so the identity is obtained by
applying that function to the extended-nonnegative identity. -/
theorem fiberIntegral_ofLp_image_eq_toReal_lintegral_linearCoordinateMinor
    {j n : ℕ} (hj : 1 ≤ j)
    {f : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n)}
    {s : Set (EuclideanSpace ℝ (Fin j))} (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x) (hfi : InjOn f s)
    (I : Set.powersetCard (Fin n) j) :
    fiberIntegral (I : Finset (Fin n)) (WithLp.ofLp '' (f '' s)) =
      (∫⁻ x in s, ENNReal.ofReal
        |(linearCoordinateMinor (fderiv ℝ f x).toLinearMap I).det|).toReal := by
  exact congrArg ENNReal.toReal
    (lintegral_fiberCount_ofLp_image_eq_lintegral_linearCoordinateMinor
      hj hs hd hfi I)

/-- Chart-level form with the same Euclidean representative interface as the
sharp area argument. -/
theorem lintegral_fiberCount_image_eq_lintegral_linearCoordinateMinor
    {j n : ℕ} (hj : 1 ≤ j) {F : Space j → Space n} {s : Set (Space j)}
    (hs : MeasurableSet s) (f : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n))
    (himage : F '' s = WithLp.ofLp '' (f '' (WithLp.toLp 2 '' s)))
    (hd : ∀ x ∈ WithLp.toLp 2 '' s, DifferentiableAt ℝ f x)
    (hfi : InjOn f (WithLp.toLp 2 '' s))
    (I : Set.powersetCard (Fin n) j) :
    (∫⁻ y : ↥(I : Finset (Fin n)) → ℝ,
        (fiberCount (I : Finset (Fin n)) (F '' s) y : ℝ≥0∞)) =
      ∫⁻ x in WithLp.toLp 2 '' s, ENNReal.ofReal
        |(linearCoordinateMinor (fderiv ℝ f x).toLinearMap I).det| := by
  have hsE : MeasurableSet (WithLp.toLp 2 '' s : Set (EuclideanSpace ℝ (Fin j))) :=
    (MeasurableEquiv.toLp 2 (Space j)).measurableSet_image.2 hs
  rw [himage]
  exact lintegral_fiberCount_ofLp_image_eq_lintegral_linearCoordinateMinor
    hj hsE hd hfi I

/-- Real-valued version of the chart-level identity for the paper's `a_I`. -/
theorem fiberIntegral_image_eq_toReal_lintegral_linearCoordinateMinor
    {j n : ℕ} (hj : 1 ≤ j) {F : Space j → Space n} {s : Set (Space j)}
    (hs : MeasurableSet s) (f : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n))
    (himage : F '' s = WithLp.ofLp '' (f '' (WithLp.toLp 2 '' s)))
    (hd : ∀ x ∈ WithLp.toLp 2 '' s, DifferentiableAt ℝ f x)
    (hfi : InjOn f (WithLp.toLp 2 '' s))
    (I : Set.powersetCard (Fin n) j) :
    fiberIntegral (I : Finset (Fin n)) (F '' s) =
      (∫⁻ x in WithLp.toLp 2 '' s, ENNReal.ofReal
        |(linearCoordinateMinor (fderiv ℝ f x).toLinearMap I).det|).toReal := by
  exact congrArg ENNReal.toReal
    (lintegral_fiberCount_image_eq_lintegral_linearCoordinateMinor
      hj hs f himage hd hfi I)

#print axioms CountingOMinimal.Federer.lintegral_fiberCount_image_eq_lintegral_linearCoordinateMinor
#print axioms CountingOMinimal.Federer.fiberIntegral_image_eq_toReal_lintegral_linearCoordinateMinor
#print axioms CountingOMinimal.Federer.lintegral_orderedCoordProj_fiber_eq_lintegral_det_fderiv
#print axioms CountingOMinimal.Federer.lintegral_orderedCoordProj_fiber_eq_lintegral_linearCoordinateMinor
#print axioms CountingOMinimal.Federer.lintegral_fiberCount_ofLp_image_eq_lintegral_linearCoordinateMinor
#print axioms CountingOMinimal.Federer.fiberIntegral_ofLp_image_eq_toReal_lintegral_linearCoordinateMinor

end
end CountingOMinimal.Federer
