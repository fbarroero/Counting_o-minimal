/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

Portions of this file are adapted from the Tau Ceti library
(https://github.com/TauCetiProject/TauCeti, commit fe8dc1699e1f6211a389ed63ec82ce109065427c,
2026-12-06), released under the Apache License, Version 2.0. The upstream files carry the notice

  Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: The Tau Ceti contributors

From `TauCeti/MeasureTheory/Function/AreaFormula/Basic.lean`:
`ApproximatesLinearOn.euclideanHausdorffMeasure_image_le`,
`ApproximatesLinearOn.ofReal_normDet_mul_volume_le`, and the injectivity criterion in the latter proof. From
`TauCeti/MeasureTheory/Measure/Haar/Lipschitz.lean`:
`lipschitzOnWith_euclideanHausdorffMeasure_image_le`
(`LipschitzOnWith.euclideanHausdorffMeasure_image_le`).
These declarations were modified for this repository: they were placed in its namespaces, renamed
where an upstream name is given in parentheses, and edited, to a degree that varies from one
declaration to the next. See NOTICE.
-/
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Area estimates for maps approximated by a linear map

An antilipschitz linear approximation with sufficiently small relative error
controls Hausdorff measure in both directions and implies injectivity.
-/

namespace CountingOMinimal
namespace FedererMain

open MeasureTheory Set Function Module
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace U] [BorelSpace U] [MeasurableSpace V] [BorelSpace V]

omit [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] in
/-- A Lipschitz image bound for normalised Euclidean Hausdorff measure. -/
theorem lipschitzOnWith_euclideanHausdorffMeasure_image_le_rpow
    {f : U → V} {s : Set U} {K : ℝ≥0} (hf : LipschitzOnWith K f s) (d : ℕ) :
    μHE[d] (f '' s) ≤ (K : ℝ≥0∞) ^ (d : ℝ) * μHE[d] s := by
  have h := hf.hausdorffMeasure_image_le (d := (d : ℝ)) (by positivity)
  rw [MeasureTheory.Measure.euclideanHausdorffMeasure_def,
    MeasureTheory.Measure.euclideanHausdorffMeasure_def]
  simp only [smul_apply]
  calc MeasureTheory.Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d)))
        μH[d] * μH[d] (f '' s)
      ≤ MeasureTheory.Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d)))
          μH[d] * ((K : ℝ≥0∞) ^ (d : ℝ) * μH[d] s) := by gcongr
    _ = (K : ℝ≥0∞) ^ (d : ℝ) *
          (MeasureTheory.Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d)))
            μH[d] * μH[d] s) := by rw [mul_left_comm]

omit [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] in
/-- Natural-power form of the Euclidean Lipschitz image bound. -/
theorem lipschitzOnWith_euclideanHausdorffMeasure_image_le
    {f : U → V} {s : Set U} {K : ℝ≥0} (hf : LipschitzOnWith K f s) (d : ℕ) :
    μHE[d] (f '' s) ≤ (K : ℝ≥0∞) ^ d * μHE[d] s := by
  simpa only [ENNReal.rpow_natCast] using
    lipschitzOnWith_euclideanHausdorffMeasure_image_le_rpow hf d

omit [FiniteDimensional ℝ V] in
/-- Upper area bound near an antilipschitz linear map. -/
theorem ApproximatesLinearOn.euclideanHausdorffMeasure_image_le
    {f : U → V} {A : U →L[ℝ] V} {s : Set U} {δ K : ℝ≥0}
    (hf : ApproximatesLinearOn f A s δ) (hA : AntilipschitzWith K A) :
    μHE[finrank ℝ U] (f '' s) ≤
      ((1 + δ * K) ^ finrank ℝ U : ℝ≥0) * (ENNReal.ofReal A.normDet * volume s) := by
  classical
  set g : V → V := f ∘ Function.invFun A with hg_def
  have hg (x : U) : g (A x) = f x := by
    simp only [hg_def, Function.comp_apply]
    rw [Function.leftInverse_invFun hA.injective x]
  have himage : f '' s = g '' (A '' s) := by
    rw [image_image]
    simp only [hg]
  have hlip : LipschitzOnWith (1 + δ * K) g (A '' s) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hxy : ‖x - y‖ ≤ K * ‖A x - A y‖ := by
      simpa [dist_eq_norm] using hA.le_mul_dist x y
    rw [hg, hg, dist_eq_norm, dist_eq_norm, NNReal.coe_add, NNReal.coe_one, NNReal.coe_mul]
    calc ‖f x - f y‖ = ‖(A x - A y) + (f x - f y - A (x - y))‖ := by rw [map_sub]; abel_nf
      _ ≤ ‖A x - A y‖ + ‖f x - f y - A (x - y)‖ := norm_add_le _ _
      _ ≤ ‖A x - A y‖ + δ * (K * ‖A x - A y‖) := by
          gcongr
          exact (hf x hx y hy).trans (by gcongr)
      _ = (1 + δ * K) * ‖A x - A y‖ := by ring
  rw [himage, ENNReal.coe_pow,
    ← (A : U →ₗ[ℝ] V).euclideanHausdorffMeasure_image_eq_normDet_mul_volume]
  exact lipschitzOnWith_euclideanHausdorffMeasure_image_le (d := finrank ℝ U) hlip

end
end FedererMain
end CountingOMinimal

namespace CountingOMinimal.FedererMain

open MeasureTheory Set Function Module
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace U] [BorelSpace U] [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ V] in
/-- Lower area bound near a linear map.  Besides the estimate, its proof shows
that `f` is injective on the approximation set. -/
theorem ApproximatesLinearOn.ofReal_normDet_mul_volume_le
    {f : U → V} {A : U →L[ℝ] V} {s : Set U} {δ K : ℝ≥0}
    (hf : ApproximatesLinearOn f A s δ) (hA : AntilipschitzWith K A) (hδ : δ * K < 1) :
    ENNReal.ofReal A.normDet * volume s ≤
      ((1 - δ * K)⁻¹ ^ finrank ℝ U : ℝ≥0) * μHE[finrank ℝ U] (f '' s) := by
  have hδ' : (δ : ℝ) * K < 1 := by exact_mod_cast hδ
  have hkey : ∀ x ∈ s, ∀ y ∈ s, (1 - δ * K) * ‖A x - A y‖ ≤ ‖f x - f y‖ := by
    intro x hx y hy
    have hxy : ‖x - y‖ ≤ K * ‖A x - A y‖ := by
      simpa [dist_eq_norm] using hA.le_mul_dist x y
    have h1 : ‖A x - A y‖ ≤ ‖f x - f y‖ + ‖f x - f y - A (x - y)‖ := by
      calc ‖A x - A y‖ = ‖(f x - f y) - (f x - f y - A (x - y))‖ := by rw [map_sub]; abel_nf
        _ ≤ ‖f x - f y‖ + ‖f x - f y - A (x - y)‖ := norm_sub_le _ _
    have h2 : ‖f x - f y - A (x - y)‖ ≤ δ * (K * ‖A x - A y‖) :=
      (hf x hx y hy).trans (by gcongr)
    nlinarith
  have hpos : (0 : ℝ) < 1 - δ * K := by linarith
  have hinj : InjOn f s := fun x hx y hy hfxy => by
    have h := hkey x hx y hy
    rw [hfxy, sub_self, norm_zero] at h
    exact hA.injective (sub_eq_zero.1 (norm_le_zero_iff.1
      (nonpos_of_mul_nonpos_right h hpos)))
  set g : V → V := A ∘ invFunOn f s
  have hg : ∀ x ∈ s, g (f x) = A x := fun x hx => by
    simp [g, hinj.leftInvOn_invFunOn hx]
  have himage : A '' s = g '' (f '' s) := by
    rw [image_image]
    exact image_congr fun x hx => (hg x hx).symm
  have hlip : LipschitzOnWith (1 - δ * K)⁻¹ g (f '' s) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hg x hx, hg y hy, dist_eq_norm, dist_eq_norm, NNReal.coe_inv,
      NNReal.coe_sub hδ.le, NNReal.coe_one, NNReal.coe_mul, inv_mul_eq_div,
      le_div_iff₀ hpos, mul_comm]
    exact hkey x hx y hy
  have h := lipschitzOnWith_euclideanHausdorffMeasure_image_le hlip (finrank ℝ U)
  rw [← himage] at h
  rw [ENNReal.coe_pow]
  calc ENNReal.ofReal A.normDet * volume s = μHE[finrank ℝ U] (A '' s) :=
        ((A : U →ₗ[ℝ] V).euclideanHausdorffMeasure_image_eq_normDet_mul_volume s).symm
    _ ≤ _ := h

end
end CountingOMinimal.FedererMain

namespace CountingOMinimal.FedererMain

open MeasureTheory Set Function Module
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Composition of an approximation with a continuous linear map. -/
theorem ApproximatesLinearOn.comp_clm {f : E → F} {A : E →L[ℝ] F}
    {s : Set E} {δ : ℝ≥0} (hf : ApproximatesLinearOn f A s δ) (B : F →L[ℝ] G) :
    ApproximatesLinearOn (fun x => B (f x)) (B.comp A) s (‖B‖₊ * δ) := by
  intro x hx y hy
  have h : ‖f x - f y - A (x - y)‖ ≤ (δ : ℝ) * ‖x - y‖ := hf x hx y hy
  have heq : B (f x) - B (f y) - (B.comp A) (x - y) =
      B (f x - f y - A (x - y)) := by simp [map_sub]
  have hcast : ((‖B‖₊ * δ : ℝ≥0) : ℝ) = ‖B‖ * (δ : ℝ) := by norm_cast
  rw [heq, hcast]
  calc ‖B (f x - f y - A (x - y))‖ ≤ ‖B‖ * ‖f x - f y - A (x - y)‖ := B.le_opNorm _
    _ ≤ ‖B‖ * ((δ : ℝ) * ‖x - y‖) := mul_le_mul_of_nonneg_left h (norm_nonneg B)
    _ = ‖B‖ * (δ : ℝ) * ‖x - y‖ := by ring

end
end CountingOMinimal.FedererMain
