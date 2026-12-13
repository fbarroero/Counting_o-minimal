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
`ApproximatesLinearOn.ofReal_normDet_mul_volume_le`, and the copies in namespace `FedererMain` of
the declarations of `Section5/FedererSingularNullity.lean` listed there (same upstream sources,
including `TauCeti/MeasureTheory/Function/AreaFormula/Lipschitz.lean` and
`TauCeti/Analysis/InnerProductSpace/NormDet.lean`). From
`TauCeti/MeasureTheory/Measure/Haar/Lipschitz.lean`:
`lipschitzOnWith_euclideanHausdorffMeasure_image_le`
(`LipschitzOnWith.euclideanHausdorffMeasure_image_le`).
These declarations were modified for this repository: they were placed in its namespaces, renamed
where an upstream name is given in parentheses, and edited, to a degree that varies from one
declaration to the next. See NOTICE.

# §5: Federer 3.2.27, upper half, for measurable rectifiable sets — the constant form

**The headline theorem** is `federer_3_2_27_upper_measurable_const`:

  `∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧ ∀ {j n}, 1 ≤ j → j ≤ n → ∀ {A : Set (Space n)},
      MeasurableSet A → IsHJRctifiable A j →
        H n j A ≤ C * ∑ I ∈ powersetCard j univ, ∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞)`

with the explicit constant `9`, uniform in `j` and `n`.  This is the upper half of Theorem 5.7
(Federer 3.2.27) in the form the paper uses, with Federer's measurability hypothesis restored
(without it the statement is false — `Section5/FedererCrofton.lean`).  The
sharper constant `1` is not proved.

The chain: a globally Lipschitz Euclidean chart satisfies the constant-`9` bound on every measurable
parameter set (`pointCroftonUpperENNConst_toSpaceMap`); on a linearisation piece the upper area
bound `(1 + δK)^j` is paired with the *lower* area bound `(1 - ‖π_s‖δK_s)^{-j}` for the chosen
coordinate projection, Cauchy–Binet sums over the projections, and `2δK ≤ 1/j` makes both factors at
most `3`; the singular locus is discarded by the lifting nullity argument, the charts are
disjointified on their images, and the rectifiable assembly extends each chart to a globally
Lipschitz map, exhausts it by compact sets and discards the null residual.

The file is self-contained (it reproves the Euclidean area bounds, the singular nullity, the sheet
assembly and the multiplicity identities in their own namespace `FedererMain`, so that it does not
shadow the landed modules `FedererArea`, `FedererMultiplicity`, `FedererSingularNullity`,
`FedererSheetAssembly`).

Provenance: swarm `smxg6gcoz`, member m2; recompiled and axiom-audited by the coordinator.  Every
declaration prints only [propext, Classical.choice, Quot.sound].
-/


import CountingOMinimal.Section5.LinearCrofton
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import CountingOMinimal.Section5.FedererCrofton
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Topology.Instances.Matrix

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

/-- On an injective coordinate chart, point multiplicity is the indicator of the
projected image.  This version is untruncated and does not require boundedness. -/
theorem fiberCount_eq_indicator_of_injOn {j n : ℕ}
    (I : Finset (Fin n)) {B : Set (Space j)} {F : Space j → Space n}
    (hI : InjOn (fun x => I.restrict (F x)) B) (y : I → ℝ) :
    (fiberCount I (F '' B) y : ℝ≥0∞) =
      (I.restrict '' (F '' B)).indicator (fun _ => 1) y := by
  have hsub (z : I → ℝ) : (F '' B ∩ {x | I.restrict x = z}).Subsingleton := by
    intro u hu v hv
    obtain ⟨⟨a, ha, rfl⟩, haz⟩ := hu
    obtain ⟨⟨b, hb, rfl⟩, hbz⟩ := hv
    have hab : a = b := hI ha hb (haz.trans hbz.symm)
    rw [hab]
  change (((F '' B ∩ {x | I.restrict x = y}).encard : ENat) : ℝ≥0∞) = _
  by_cases hy : y ∈ I.restrict '' (F '' B)
  · obtain ⟨z, ⟨x, hx, rfl⟩, hzy⟩ := hy
    have hz : F x ∈ F '' B ∩ {w | I.restrict w = y} :=
      ⟨⟨x, hx, rfl⟩, hzy⟩
    rw [(hsub y).eq_singleton_of_mem hz]
    have hy' : y ∈ I.restrict '' (F '' B) := ⟨F x, ⟨x, hx, rfl⟩, hzy⟩
    simp [Set.indicator_of_mem hy']
  · have hempty : F '' B ∩ {z | I.restrict z = y} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro z hz
      obtain ⟨⟨x, hx, rfl⟩, hxy⟩ := hz
      exact hy ⟨F x, ⟨x, hx, rfl⟩, hxy⟩
    rw [hempty]
    simp [Set.indicator_of_notMem hy]

/-- The multiplicity integral on an injective coordinate chart is exactly the
projected volume, provided that projected image is measurable. -/
theorem lintegral_fiberCount_eq_volume_of_injOn {j n : ℕ}
    (I : Finset (Fin n)) {B : Set (Space j)} {F : Space j → Space n}
    (hI : InjOn (fun x => I.restrict (F x)) B)
    (hmeas : MeasurableSet (I.restrict '' (F '' B))) :
    (∫⁻ y : I → ℝ, (fiberCount I (F '' B) y : ℝ≥0∞)) =
      volume (I.restrict '' (F '' B)) := by
  simp_rw [fiberCount_eq_indicator_of_injOn I hI]
  exact lintegral_indicator_one hmeas

/-- A global continuous map injective on a measurable coordinate chart has a
measurable projected image, so its point-multiplicity integral is projected volume. -/
theorem lintegral_fiberCount_eq_volume_of_continuousOn_injOn {j n : ℕ}
    (I : Finset (Fin n)) {B : Set (Space j)} {F : Space j → Space n}
    (hB : MeasurableSet B) (hF : Continuous F)
    (hI : InjOn (fun x => I.restrict (F x)) B) :
    (∫⁻ y : I → ℝ, (fiberCount I (F '' B) y : ℝ≥0∞)) =
      volume (I.restrict '' (F '' B)) := by
  have hFI : Continuous (fun x => I.restrict (F x)) :=
    continuous_pi fun i => (continuous_apply i.1).comp hF
  have hmeas : MeasurableSet ((fun x => I.restrict (F x)) '' B) :=
    hB.image_of_continuousOn_injOn hFI.continuousOn hI
  rw [show (fun x => I.restrict (F x)) '' B = I.restrict '' (F '' B) by
    rw [Set.image_image]] at hmeas
  exact lintegral_fiberCount_eq_volume_of_injOn I hI hmeas

#print axioms fiberCount_eq_indicator_of_injOn
#print axioms lintegral_fiberCount_eq_volume_of_injOn
#print axioms lintegral_fiberCount_eq_volume_of_continuousOn_injOn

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

#print axioms CountingOMinimal.FedererMain.ApproximatesLinearOn.ofReal_normDet_mul_volume_le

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

/-- Sufficient accuracy relative to an antilipschitz linearisation gives
injectivity on the approximation set. -/
theorem ApproximatesLinearOn.injOn_of_antilipschitz {f : E → F} {A : E →L[ℝ] F}
    {s : Set E} {δ K : ℝ≥0} (hf : ApproximatesLinearOn f A s δ)
    (hA : AntilipschitzWith K A) (hδ : δ * K < 1) : InjOn f s := by
  intro x hx y hy hxy
  have h1 : ‖x - y‖ ≤ (K : ℝ) * ‖A (x - y)‖ := by
    simpa [dist_eq_norm] using hA.le_mul_dist x y
  have h2 : ‖A (x - y)‖ ≤ ‖f x - f y‖ + (δ : ℝ) * ((K : ℝ) * ‖A (x - y)‖) := by
    calc ‖A (x - y)‖ = ‖(f x - f y) - (f x - f y - A (x - y))‖ := by rw [map_sub]; abel_nf
      _ ≤ ‖f x - f y‖ + ‖f x - f y - A (x - y)‖ := norm_sub_le _ _
      _ ≤ ‖f x - f y‖ + (δ : ℝ) * ‖x - y‖ := by gcongr; exact hf x hx y hy
      _ ≤ ‖f x - f y‖ + (δ : ℝ) * ((K : ℝ) * ‖A (x - y)‖) := by gcongr
  have h3 : (1 - (δ : ℝ) * (K : ℝ)) * ‖A (x - y)‖ ≤ ‖f x - f y‖ := by linarith
  have hpos : (0 : ℝ) < 1 - (δ : ℝ) * (K : ℝ) := by
    have hlt : ((δ * K : ℝ≥0) : ℝ) < 1 := by exact_mod_cast hδ
    push_cast at hlt
    linarith
  rw [hxy, sub_self, norm_zero] at h3
  have hzero : ‖A (x - y)‖ = 0 := by nlinarith [norm_nonneg (A (x - y))]
  exact sub_eq_zero.1 (hA.injective (by simpa using hzero))

/-- Transport a Euclidean chart to the project's underlying coordinate spaces. -/
def toSpaceMap {j n : ℕ} (f : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n)) :
    Space j → Space n := fun x => WithLp.ofLp (f (WithLp.toLp 2 x))

theorem toSpaceMap_image {j n : ℕ} (f : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n))
    (B : Set (Space j)) :
    toSpaceMap f '' B = WithLp.ofLp '' (f '' (WithLp.toLp 2 '' B)) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨f (WithLp.toLp 2 x), ⟨WithLp.toLp 2 x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨w, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩

theorem continuous_toSpaceMap {j n : ℕ} {f : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) : Continuous (toSpaceMap f) :=
  (PiLp.continuous_ofLp 2 _).comp (hf.comp (PiLp.continuous_toLp 2 _))

/-- Coordinate projection of a Euclidean chart as a continuous linear map. -/
def orderedCoordProjCLM {j n : ℕ} (s : Set.powersetCard (Fin n) j) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin j) :=
  LinearMap.toContinuousLinearMap (orderedCoordProj s)

@[simp] theorem orderedCoordProjCLM_apply {j n : ℕ} (s : Set.powersetCard (Fin n) j)
    (x : EuclideanSpace ℝ (Fin n)) : orderedCoordProjCLM s x = orderedCoordProj s x := rfl

theorem injOn_restrict_toSpaceMap_of_injOn {j n : ℕ}
    (f : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n))
    (B : Set (Space j)) (s : Set.powersetCard (Fin n) j)
    (hinj : InjOn (fun x => orderedCoordProj s (f x)) (WithLp.toLp 2 '' B)) :
    InjOn (fun x => (s : Finset (Fin n)).restrict (toSpaceMap f x)) B := by
  intro x hx y hy hxy
  apply WithLp.toLp_injective 2
  apply hinj ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  change orderedCoordProj s (f (WithLp.toLp 2 x)) = orderedCoordProj s (f (WithLp.toLp 2 y))
  apply (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (orderedCoordEquiv s)).injective
  apply WithLp.ofLp_injective 2
  simpa only [toSpaceMap, restrict_ofLp_eq_reindex_orderedCoordProj] using hxy

end
end CountingOMinimal.FedererMain

namespace CountingOMinimal.FedererMain

open MeasureTheory Set Function Module
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- One nonsingular coordinate minor bounds the corresponding point-multiplicity
integral on a continuously transported chart, up to the explicit lower-area error factor. -/
theorem ofReal_abs_det_minor_mul_volume_le_lintegral_fiberCount {j n : ℕ}
    (f : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n)) (A : EuclideanSpace ℝ (Fin j) →L[ℝ]
      EuclideanSpace ℝ (Fin n)) {B : Set (Space j)} {δ K : ℝ≥0}
    (s : Set.powersetCard (Fin n) j) (hB : MeasurableSet B) (hfcont : Continuous f)
    (hf : ApproximatesLinearOn f A (WithLp.toLp 2 '' B) δ)
    (hA : AntilipschitzWith K ((orderedCoordProjCLM s).comp A))
    (hδ : (‖orderedCoordProjCLM s‖₊ * δ) * K < 1) :
    ENNReal.ofReal |(linearCoordinateMinor (A : EuclideanSpace ℝ (Fin j) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin n)) s).det| * volume (WithLp.toLp 2 '' B) ≤
      ((1 - ‖orderedCoordProjCLM s‖₊ * δ * K)⁻¹ ^ j : ℝ≥0) *
        ∫⁻ y : ↥(s : Finset (Fin n)) → ℝ,
          (fiberCount (s : Finset (Fin n)) (toSpaceMap f '' B) y : ℝ≥0∞) := by
  let P := orderedCoordProjCLM s
  let g := fun x => P (f x)
  have hg : ApproximatesLinearOn g (P.comp A) (WithLp.toLp 2 '' B)
      (‖P‖₊ * δ) := ApproximatesLinearOn.comp_clm hf P
  have hlow := ApproximatesLinearOn.ofReal_normDet_mul_volume_le hg hA hδ
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin j)) = j := by simp
  rw [hfin] at hlow
  have hnorm : (P.comp A).normDet =
      |(linearCoordinateMinor (A : EuclideanSpace ℝ (Fin j) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin n)) s).det| := by
    exact normDet_orderedCoordProj_comp (A : EuclideanSpace ℝ (Fin j) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)) s
  rw [hnorm] at hlow
  have hinjE : InjOn g (WithLp.toLp 2 '' B) :=
    ApproximatesLinearOn.injOn_of_antilipschitz hg hA hδ
  have hinjS : InjOn (fun x => (s : Finset (Fin n)).restrict (toSpaceMap f x)) B := by
    apply injOn_restrict_toSpaceMap_of_injOn f B s
    simpa only [g, P, orderedCoordProjCLM_apply] using hinjE
  have hcount := lintegral_fiberCount_eq_volume_of_continuousOn_injOn
    (s : Finset (Fin n)) hB (continuous_toSpaceMap hfcont) hinjS
  have hmu : (μHE[j] : Measure (EuclideanSpace ℝ (Fin j))) = volume := by
    simpa using (InnerProductSpace.euclideanHausdorffMeasure_eq_volume
      (V := EuclideanSpace ℝ (Fin j)))
  have hvol : μHE[j] (g '' (WithLp.toLp 2 '' B)) =
      volume ((s : Finset (Fin n)).restrict '' (toSpaceMap f '' B)) := by
    rw [hmu]
    have himg : g '' (WithLp.toLp 2 '' B) =
        orderedCoordProj s '' (f '' (WithLp.toLp 2 '' B)) := by
      rw [Set.image_image, Set.image_image, Set.image_image]
      rfl
    rw [himg, ← volume_restrict_ofLp_image_eq_orderedCoordProj s
      (f '' (WithLp.toLp 2 '' B)), ← toSpaceMap_image]
  rw [hvol, ← hcount] at hlow
  exact hlow

#print axioms CountingOMinimal.FedererMain.ofReal_abs_det_minor_mul_volume_le_lintegral_fiberCount

end
end CountingOMinimal.FedererMain

namespace CountingOMinimal.FedererMain

open MeasureTheory Set Function Module
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- A full nonsingular linearisation piece.  The left-hand Hausdorff measure is
bounded by the upper-area error factor times the sum of the projected
multiplicity integrals with their lower-area error factors.  Zero minors are
included and need no injectivity hypothesis. -/
theorem H_toSpaceMap_image_le_sum_mul_lintegral_fiberCount {j n : ℕ}
    (f : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n))
    (A : EuclideanSpace ℝ (Fin j) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {B : Set (Space j)} {δ K : ℝ≥0} (KA : Set.powersetCard (Fin n) j → ℝ≥0)
    (hB : MeasurableSet B) (hfcont : Continuous f)
    (hf : ApproximatesLinearOn f A (WithLp.toLp 2 '' B) δ)
    (hA : AntilipschitzWith K A)
    (hminor : ∀ s, (linearCoordinateMinor (A : EuclideanSpace ℝ (Fin j) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin n)) s).det ≠ 0 →
      AntilipschitzWith (KA s) ((orderedCoordProjCLM s).comp A))
    (hδ : ∀ s, (linearCoordinateMinor (A : EuclideanSpace ℝ (Fin j) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin n)) s).det ≠ 0 →
      (‖orderedCoordProjCLM s‖₊ * δ) * KA s < 1) :
    H n j (toSpaceMap f '' B) ≤ ((1 + δ * K) ^ j : ℝ≥0) *
      ∑ s : Set.powersetCard (Fin n) j,
        (((1 - ‖orderedCoordProjCLM s‖₊ * δ * KA s)⁻¹ ^ j : ℝ≥0) : ℝ≥0∞) *
          ∫⁻ y : ↥(s : Finset (Fin n)) → ℝ,
            (fiberCount (s : Finset (Fin n)) (toSpaceMap f '' B) y : ℝ≥0∞) := by
  conv_lhs => rw [toSpaceMap_image, H_ofLp_image]
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin j)) = j := by simp
  have hup := ApproximatesLinearOn.euclideanHausdorffMeasure_image_le hf hA
  rw [hfin] at hup
  calc
    μHE[j] (f '' (WithLp.toLp 2 '' B)) ≤ ((1 + δ * K) ^ j : ℝ≥0) *
        (ENNReal.ofReal A.normDet * volume (WithLp.toLp 2 '' B)) := hup
    _ ≤ ((1 + δ * K) ^ j : ℝ≥0) *
        (∑ s : Set.powersetCard (Fin n) j,
          ENNReal.ofReal |(linearCoordinateMinor (A : EuclideanSpace ℝ (Fin j) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin n)) s).det| * volume (WithLp.toLp 2 '' B)) := by
      gcongr
      calc
        ENNReal.ofReal A.normDet * volume (WithLp.toLp 2 '' B) ≤
            ENNReal.ofReal (∑ s : Set.powersetCard (Fin n) j,
              |(linearCoordinateMinor (A : EuclideanSpace ℝ (Fin j) →ₗ[ℝ]
                EuclideanSpace ℝ (Fin n)) s).det|) * volume (WithLp.toLp 2 '' B) := by
          gcongr
          exact normDet_le_sum_abs_det_linearCoordinateMinor
            (A : EuclideanSpace ℝ (Fin j) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
        _ = _ := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _), Finset.sum_mul]
    _ ≤ ((1 + δ * K) ^ j : ℝ≥0) *
        (∑ s : Set.powersetCard (Fin n) j,
          (((1 - ‖orderedCoordProjCLM s‖₊ * δ * KA s)⁻¹ ^ j : ℝ≥0) : ℝ≥0∞) *
            ∫⁻ y : ↥(s : Finset (Fin n)) → ℝ,
              (fiberCount (s : Finset (Fin n)) (toSpaceMap f '' B) y : ℝ≥0∞)) := by
      apply mul_le_mul le_rfl _ zero_le zero_le
      apply Finset.sum_le_sum
      intro s _hs
      by_cases hdet : (linearCoordinateMinor (A : EuclideanSpace ℝ (Fin j) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin n)) s).det = 0
      · rw [hdet, abs_zero]
        simp
      · exact ofReal_abs_det_minor_mul_volume_le_lintegral_fiberCount f A s hB hfcont hf
          (hminor s hdet) (hδ s hdet)

#print axioms CountingOMinimal.FedererMain.H_toSpaceMap_image_le_sum_mul_lintegral_fiberCount

end
end CountingOMinimal.FedererMain

namespace CountingOMinimal.FedererMain

open MeasureTheory Set Function Module
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- Elementary uniform bound for the upper linearisation error power. -/
theorem one_add_pow_le_three_of_two_mul_le_inv {j : ℕ} (hj : 1 ≤ j) {x : ℝ}
    (hx : 0 ≤ x) (hxj : 2 * x ≤ (j : ℝ)⁻¹) : (1 + x) ^ j ≤ 3 := by
  have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hbase : 1 + x ≤ 1 + (j : ℝ)⁻¹ := by linarith
  calc
    (1 + x) ^ j ≤ (1 + (j : ℝ)⁻¹) ^ j := by gcongr
    _ ≤ Real.exp 1 := Real.one_add_inv_pow_le_exp
    _ ≤ 3 := Real.exp_one_lt_three.le

/-- The same uniform bound for the lower linearisation error power. -/
theorem inv_one_sub_pow_le_three_of_two_mul_le_inv {j : ℕ} (hj : 1 ≤ j) {x : ℝ}
    (hx : 0 ≤ x) (hxj : 2 * x ≤ (j : ℝ)⁻¹) : (1 - x)⁻¹ ^ j ≤ 3 := by
  have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hinv : (j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hjR
  have hxhalf : x ≤ 1 / 2 := by linarith
  have hden : 0 < 1 - x := by linarith
  have hi : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    rw [inv_le_iff_one_le_mul₀ hden]
    nlinarith [mul_nonneg hx (show 0 ≤ 1 - 2 * x by linarith)]
  have hbase : (1 - x)⁻¹ ≤ 1 + (j : ℝ)⁻¹ := by linarith
  calc
    (1 - x)⁻¹ ^ j ≤ (1 + (j : ℝ)⁻¹) ^ j := by gcongr
    _ ≤ Real.exp 1 := Real.one_add_inv_pow_le_exp
    _ ≤ 3 := Real.exp_one_lt_three.le

#print axioms CountingOMinimal.FedererMain.one_add_pow_le_three_of_two_mul_le_inv
#print axioms CountingOMinimal.FedererMain.inv_one_sub_pow_le_three_of_two_mul_le_inv

end
end CountingOMinimal.FedererMain

namespace CountingOMinimal.FedererMain

open MeasureTheory Set Function Module
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

theorem nn_one_add_pow_le_three {j : ℕ} (hj : 1 ≤ j) {x : ℝ≥0}
    (hx : 2 * (x : ℝ) ≤ (j : ℝ)⁻¹) : ((1 + x) ^ j : ℝ≥0) ≤ 3 := by
  have h := one_add_pow_le_three_of_two_mul_le_inv hj x.coe_nonneg hx
  exact_mod_cast h

theorem nn_inv_one_sub_pow_le_three {j : ℕ} (hj : 1 ≤ j) {x : ℝ≥0}
    (hx : 2 * (x : ℝ) ≤ (j : ℝ)⁻¹) : ((1 - x)⁻¹ ^ j : ℝ≥0) ≤ 3 := by
  have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hinv : (j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hjR
  have hxleR : (x : ℝ) ≤ 1 := by nlinarith [x.coe_nonneg]
  have hxle : x ≤ 1 := by exact_mod_cast hxleR
  have hR : (((1 - x)⁻¹ ^ j : ℝ≥0) : ℝ) ≤ 3 := by
    rw [NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_sub hxle]
    exact inv_one_sub_pow_le_three_of_two_mul_le_inv hj x.coe_nonneg hx
  exact_mod_cast hR

#print axioms CountingOMinimal.FedererMain.nn_one_add_pow_le_three
#print axioms CountingOMinimal.FedererMain.nn_inv_one_sub_pow_le_three

end
end CountingOMinimal.FedererMain

namespace CountingOMinimal.FedererMain

open MeasureTheory Set Function Module
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- Constant form of the nonsingular linearisation-piece estimate. -/
theorem H_toSpaceMap_image_le_nine_sum_lintegral_fiberCount {j n : ℕ} (hj : 1 ≤ j)
    (f : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n))
    (A : EuclideanSpace ℝ (Fin j) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {B : Set (Space j)} {δ K : ℝ≥0} (KA : Set.powersetCard (Fin n) j → ℝ≥0)
    (hB : MeasurableSet B) (hfcont : Continuous f)
    (hf : ApproximatesLinearOn f A (WithLp.toLp 2 '' B) δ)
    (hA : AntilipschitzWith K A)
    (hminor : ∀ s, (linearCoordinateMinor (A : EuclideanSpace ℝ (Fin j) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin n)) s).det ≠ 0 →
      AntilipschitzWith (KA s) ((orderedCoordProjCLM s).comp A))
    (hx : 2 * ((δ * K : ℝ≥0) : ℝ) ≤ (j : ℝ)⁻¹)
    (hxs : ∀ s, 2 * (((‖orderedCoordProjCLM s‖₊ * δ * KA s : ℝ≥0) : ℝ)) ≤
      (j : ℝ)⁻¹) :
    H n j (toSpaceMap f '' B) ≤ 9 *
      ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ∫⁻ y : I → ℝ, (fiberCount I (toSpaceMap f '' B) y : ℝ≥0∞) := by
  have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hinv : (j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hjR
  have hδ (s : Set.powersetCard (Fin n) j)
      (_hdet : (linearCoordinateMinor (A : EuclideanSpace ℝ (Fin j) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin n)) s).det ≠ 0) :
      (‖orderedCoordProjCLM s‖₊ * δ) * KA s < 1 := by
    have hreal : (((‖orderedCoordProjCLM s‖₊ * δ * KA s : ℝ≥0) : ℝ)) < 1 := by
      have hnon : (0 : ℝ) ≤ (((‖orderedCoordProjCLM s‖₊ * δ * KA s : ℝ≥0) : ℝ)) := by positivity
      linarith [hxs s]
    exact_mod_cast hreal
  have hmain := H_toSpaceMap_image_le_sum_mul_lintegral_fiberCount f A KA hB hfcont hf hA
    hminor hδ
  have hupNN : ((1 + δ * K) ^ j : ℝ≥0) ≤ 3 := nn_one_add_pow_le_three hj hx
  have hup : (((1 + δ * K) ^ j : ℝ≥0) : ℝ≥0∞) ≤ 3 := by exact_mod_cast hupNN
  have hlow (s : Set.powersetCard (Fin n) j) :
      ((((1 - ‖orderedCoordProjCLM s‖₊ * δ * KA s)⁻¹ ^ j : ℝ≥0) : ℝ≥0∞)) ≤ 3 := by
    have hNN := nn_inv_one_sub_pow_le_three hj (hxs s)
    exact_mod_cast hNN
  calc
    H n j (toSpaceMap f '' B) ≤ ((1 + δ * K) ^ j : ℝ≥0) *
        ∑ s : Set.powersetCard (Fin n) j,
          (((1 - ‖orderedCoordProjCLM s‖₊ * δ * KA s)⁻¹ ^ j : ℝ≥0) : ℝ≥0∞) *
            ∫⁻ y : ↥(s : Finset (Fin n)) → ℝ,
              (fiberCount (s : Finset (Fin n)) (toSpaceMap f '' B) y : ℝ≥0∞) := hmain
    _ ≤ 3 * ∑ s : Set.powersetCard (Fin n) j, 3 *
          ∫⁻ y : ↥(s : Finset (Fin n)) → ℝ,
            (fiberCount (s : Finset (Fin n)) (toSpaceMap f '' B) y : ℝ≥0∞) := by
      apply mul_le_mul hup _ zero_le zero_le
      apply Finset.sum_le_sum
      intro s _hs
      exact mul_le_mul (hlow s) le_rfl zero_le zero_le
    _ = 9 * ∑ s : Set.powersetCard (Fin n) j,
          ∫⁻ y : ↥(s : Finset (Fin n)) → ℝ,
            (fiberCount (s : Finset (Fin n)) (toSpaceMap f '' B) y : ℝ≥0∞) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _hs
      ring
    _ = 9 * ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          ∫⁻ y : I → ℝ, (fiberCount I (toSpaceMap f '' B) y : ℝ≥0∞) := by
      congr 1
      exact sum_setPowersetCard_eq_sum_finsetPowersetCard
        (fun I : Finset (Fin n) =>
          ∫⁻ y : I → ℝ, (fiberCount I (toSpaceMap f '' B) y : ℝ≥0∞))

#print axioms CountingOMinimal.FedererMain.H_toSpaceMap_image_le_nine_sum_lintegral_fiberCount

end
end CountingOMinimal.FedererMain

namespace CountingOMinimal.FedererMain

open MeasureTheory Set Function Module
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- A positive accuracy making all finitely many upper and projected error
constants smaller than `(2j)⁻¹`. -/
theorem exists_small_accuracy {j n : ℕ} (hj : 1 ≤ j) (K : ℝ≥0)
    (KA : Set.powersetCard (Fin n) j → ℝ≥0) :
    ∃ δ : ℝ≥0, 0 < δ ∧
      2 * ((δ * K : ℝ≥0) : ℝ) ≤ (j : ℝ)⁻¹ ∧
      ∀ s, 2 * (((‖orderedCoordProjCLM s‖₊ * δ * KA s : ℝ≥0) : ℝ)) ≤
        (j : ℝ)⁻¹ := by
  let D : ℝ := 1 + (K : ℝ) +
    ∑ s : Set.powersetCard (Fin n) j, ((‖orderedCoordProjCLM s‖₊ * KA s : ℝ≥0) : ℝ)
  let ε : ℝ := (j : ℝ)⁻¹ / (4 * D)
  have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hjpos : (0 : ℝ) < (j : ℝ) := by linarith
  have hjinv : 0 < (j : ℝ)⁻¹ := inv_pos.mpr hjpos
  have hsum : 0 ≤ ∑ s : Set.powersetCard (Fin n) j,
      ((‖orderedCoordProjCLM s‖₊ * KA s : ℝ≥0) : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hε : 0 < ε := div_pos hjinv (by positivity)
  have hscale (M : ℝ) (hM : 0 ≤ M) (hMD : M ≤ D) : 2 * (ε * M) ≤ (j : ℝ)⁻¹ := by
    have hscaled : ε * M ≤ (j : ℝ)⁻¹ / 4 := by
      calc
        ε * M = ((j : ℝ)⁻¹ * M) / (4 * D) := by dsimp [ε]; ring
        _ ≤ ((j : ℝ)⁻¹ * D) / (4 * D) := by gcongr
        _ = (j : ℝ)⁻¹ / 4 := by field_simp
    nlinarith
  have hKD : (K : ℝ) ≤ D := by
    dsimp only [D]
    simp only [NNReal.coe_mul] at hsum ⊢
    nlinarith [K.coe_nonneg, hsum]
  have hPD (s : Set.powersetCard (Fin n) j) :
      (((‖orderedCoordProjCLM s‖₊ * KA s : ℝ≥0) : ℝ)) ≤ D := by
    have hsingle : (((‖orderedCoordProjCLM s‖₊ * KA s : ℝ≥0) : ℝ)) ≤
        ∑ t : Set.powersetCard (Fin n) j, ((‖orderedCoordProjCLM t‖₊ * KA t : ℝ≥0) : ℝ) :=
      Finset.single_le_sum
        (f := fun t : Set.powersetCard (Fin n) j =>
          ((‖orderedCoordProjCLM t‖₊ * KA t : ℝ≥0) : ℝ))
        (fun t _ => by positivity) (Finset.mem_univ s)
    dsimp only [D]
    simp only [NNReal.coe_mul] at hsum hsingle ⊢
    nlinarith [K.coe_nonneg, hsum]
  refine ⟨Real.toNNReal ε, Real.toNNReal_pos.mpr hε, ?_, ?_⟩
  · have h := hscale (K : ℝ) K.coe_nonneg hKD
    simpa only [NNReal.coe_mul, Real.coe_toNNReal _ hε.le] using h
  · intro s
    have h := hscale (((‖orderedCoordProjCLM s‖₊ * KA s : ℝ≥0) : ℝ))
      (by positivity) (hPD s)
    simp only [NNReal.coe_mul, Real.coe_toNNReal _ hε.le] at h ⊢
    convert h using 1 <;> ring

#print axioms CountingOMinimal.FedererMain.exists_small_accuracy

end
end CountingOMinimal.FedererMain

namespace CountingOMinimal.FedererMain

open MeasureTheory Set Function Module
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- Choose antilipschitz constants for a linear map and all of its nonzero
coordinate minors, and a compatible positive approximation accuracy. -/
theorem exists_nine_approximation_parameters {j n : ℕ} (hj : 1 ≤ j)
    (A : EuclideanSpace ℝ (Fin j) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∃ (δ K : ℝ≥0) (KA : Set.powersetCard (Fin n) j → ℝ≥0), 0 < δ ∧
      (A.normDet ≠ 0 → AntilipschitzWith K A) ∧
      (∀ s, (linearCoordinateMinor (A : EuclideanSpace ℝ (Fin j) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin n)) s).det ≠ 0 →
        AntilipschitzWith (KA s) ((orderedCoordProjCLM s).comp A)) ∧
      2 * ((δ * K : ℝ≥0) : ℝ) ≤ (j : ℝ)⁻¹ ∧
      ∀ s, 2 * (((‖orderedCoordProjCLM s‖₊ * δ * KA s : ℝ≥0) : ℝ)) ≤
        (j : ℝ)⁻¹ := by
  classical
  have hmain : ∃ K : ℝ≥0, A.normDet ≠ 0 → AntilipschitzWith K A := by
    by_cases hA : A.normDet = 0
    · exact ⟨0, fun h => (h hA).elim⟩
    · have hinj : Function.Injective (A : EuclideanSpace ℝ (Fin j) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin n)) :=
        ((A : EuclideanSpace ℝ (Fin j) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin n)).normDet_ne_zero_tfae.out 1 5).mp hA
      obtain ⟨K, _hKpos, hK⟩ :=
        (A : EuclideanSpace ℝ (Fin j) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin n)).injective_iff_antilipschitz.mp hinj
      exact ⟨K, fun _ => hK⟩
  obtain ⟨K, hK⟩ := hmain
  have hm (s : Set.powersetCard (Fin n) j) :
      ∃ Ks : ℝ≥0, (linearCoordinateMinor (A : EuclideanSpace ℝ (Fin j) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin n)) s).det ≠ 0 →
        AntilipschitzWith Ks ((orderedCoordProjCLM s).comp A) := by
    by_cases hs : (linearCoordinateMinor (A : EuclideanSpace ℝ (Fin j) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin n)) s).det = 0
    · exact ⟨0, fun h => (h hs).elim⟩
    · have hnorm : ((orderedCoordProjCLM s).comp A).normDet ≠ 0 := by
        rw [show ((orderedCoordProjCLM s).comp A).normDet =
          |(linearCoordinateMinor (A : EuclideanSpace ℝ (Fin j) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin n)) s).det| from
          normDet_orderedCoordProj_comp (A : EuclideanSpace ℝ (Fin j) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin n)) s]
        exact abs_ne_zero.mpr hs
      have hinj : Function.Injective (((orderedCoordProjCLM s).comp A) :
          EuclideanSpace ℝ (Fin j) →ₗ[ℝ] EuclideanSpace ℝ (Fin j)) :=
        ((((orderedCoordProjCLM s).comp A) : EuclideanSpace ℝ (Fin j) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin j)).normDet_ne_zero_tfae.out 1 5).mp hnorm
      obtain ⟨Ks, _hKspos, hKs⟩ :=
        (((orderedCoordProjCLM s).comp A) : EuclideanSpace ℝ (Fin j) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin j)).injective_iff_antilipschitz.mp hinj
      exact ⟨Ks, fun _ => hKs⟩
  choose KA hKA using hm
  obtain ⟨δ, hδ, hx, hxs⟩ := exists_small_accuracy (j := j) (n := n) hj K KA
  exact ⟨δ, K, KA, hδ, hK, hKA, hx, hxs⟩

#print axioms CountingOMinimal.FedererMain.exists_nine_approximation_parameters

end
end CountingOMinimal.FedererMain
namespace CountingOMinimal.FedererMain

open MeasureTheory Measure Set Filter Metric Module Function
open scoped NNReal ENNReal Topology

noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-- Normalised Hausdorff measure under a Lipschitz map. -/
theorem lipschitzOnWith_euclideanHausdorffMeasure_image_le_aux {f : X → Y} {s : Set X}
    {K : ℝ≥0} (hf : LipschitzOnWith K f s) (d : ℕ) :
    μHE[d] (f '' s) ≤ (K : ℝ≥0∞) ^ d * μHE[d] s := by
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
    _ = (K : ℝ≥0∞) ^ d * μHE[d] s := by
      rw [ENNReal.rpow_natCast, MeasureTheory.Measure.euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def, smul_eq_mul]

/-- Upper area estimate on a piece with an injective linear approximation. -/
theorem approximatesLinearOn_euclideanHausdorffMeasure_image_le_aux
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [InnerProductSpace ℝ Y]
    {f : X → Y} {A : X →L[ℝ] Y} {s : Set X} {δ K : ℝ≥0}
    (hf : ApproximatesLinearOn f A s δ) (hA : AntilipschitzWith K A) :
    μHE[finrank ℝ X] (f '' s) ≤
      ((1 + δ * K) ^ finrank ℝ X : ℝ≥0) * (ENNReal.ofReal A.normDet * volume s) := by
  classical
  set g : Y → Y := f ∘ Function.invFun A with hg_def
  have hg (x : X) : g (A x) = f x := by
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
    ← (A : X →ₗ[ℝ] Y).euclideanHausdorffMeasure_image_eq_normDet_mul_volume]
  exact lipschitzOnWith_euclideanHausdorffMeasure_image_le_aux hlip _
variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- The source-dimensional Jacobian depends continuously on a continuous linear map. -/
theorem continuous_normDet_aux :
    Continuous fun A : U →L[ℝ] V => A.normDet := by
  let b := stdOrthonormalBasis ℝ U
  have h (A : U →L[ℝ] V) :
      A.normDet = √(Matrix.gram ℝ fun i => A (b i)).det := by
    have hsq := (A : U →ₗ[ℝ] V).normDet_sq_eq_det_gram b
    simp only [RCLike.ofReal_real_eq_id, id] at hsq
    exact (hsq ▸ Real.sqrt_sq A.normDet_nonneg).symm
  simp_rw [h]
  refine Continuous.sqrt (Continuous.matrix_det (continuous_matrix fun i j => ?_))
  simp only [Matrix.gram_apply]
  fun_prop

omit [FiniteDimensional ℝ V] in
/-- A neighbourhood of an injective linear map with uniform antilipschitz and Jacobian bounds. -/
theorem exists_ball_antilipschitzWith_normDet_le_aux (B : U →L[ℝ] V)
    (hB : Injective B) {τ : ℝ} (hτ : 1 < τ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ K : ℝ≥0, ∀ C : U →L[ℝ] V, dist C B < ρ →
      AntilipschitzWith K C ∧ C.normDet ≤ τ * B.normDet ∧ B.normDet ≤ τ * C.normDet := by
  obtain ⟨K₀, hK₀pos, hK₀⟩ :=
    (B : U →ₗ[ℝ] V).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hB)
  have hJ : 0 < B.normDet := lt_of_le_of_ne B.normDet_nonneg
    (Ne.symm fun h => (LinearMap.normDet_eq_zero_iff_ker_ne_bot.1 h)
      (LinearMap.ker_eq_bot.2 hB))
  have hev : ∀ᶠ C in 𝓝 B, C.normDet ∈ Ioo (B.normDet / τ) (τ * B.normDet) :=
    (continuous_normDet_aux.tendsto B).eventually
      (Ioo_mem_nhds (div_lt_self hJ hτ) (lt_mul_of_one_lt_left hJ hτ))
  obtain ⟨ε, hε, hεJ⟩ := Metric.eventually_nhds_iff.1 hev
  have hK₀' : (0 : ℝ) < K₀ := hK₀pos
  refine ⟨min ε (1 / (2 * K₀)), lt_min hε (by positivity), 2 * K₀,
    fun C hC => ⟨?_, ?_, ?_⟩⟩
  · refine ContinuousLinearMap.antilipschitz_of_bound C fun x => ?_
    have h1 : ‖x‖ ≤ K₀ * ‖B x‖ := by simpa using hK₀.le_mul_dist x 0
    have h2 : ‖B - C‖ ≤ 1 / (2 * K₀) := by
      rw [← dist_eq_norm, dist_comm]
      exact hC.le.trans (min_le_right _ _)
    have h3 : ‖B x‖ ≤ ‖C x‖ + 1 / (2 * K₀) * ‖x‖ := by
      calc ‖B x‖ = ‖C x + (B - C) x‖ := by simp
        _ ≤ ‖C x‖ + ‖(B - C) x‖ := norm_add_le _ _
        _ ≤ ‖C x‖ + 1 / (2 * K₀) * ‖x‖ := by
            gcongr
            exact ((B - C).le_opNorm x).trans (by gcongr)
    have h4 : K₀ * (1 / (2 * K₀) * ‖x‖) = ‖x‖ / 2 := by field_simp
    push_cast
    nlinarith
  · exact (hεJ (hC.trans_le (min_le_left _ _))).2.le
  · have h := (hεJ (hC.trans_le (min_le_left _ _))).1
    rw [div_lt_iff₀ (zero_lt_one.trans hτ)] at h
    linarith


variable [MeasurableSpace U] [BorelSpace U] [MeasurableSpace V] [BorelSpace V]
  {f : U → V} {s : Set U}

/-- A countable cover of injective derivative values, with uniform one-sided area controls. -/
theorem exists_seq_ball_cover_upper_aux {W : Set (U →L[ℝ] V)} (hW : W.Nonempty)
    (hWinj : ∀ C ∈ W, Injective C) {τ : ℝ} (hτ : 1 < τ) :
    ∃ (B : ℕ → U →L[ℝ] V) (ρ : ℕ → ℝ) (K δ : ℕ → ℝ≥0),
      (∀ k, 0 < δ k ∧ (((1 + δ k * K k) ^ finrank ℝ U : ℝ≥0) : ℝ) ≤ τ) ∧
      (∀ k, ∀ C : U →L[ℝ] V, dist C (B k) < ρ k →
        AntilipschitzWith (K k) C ∧ C.normDet ≤ τ * (B k).normDet ∧
          (B k).normDet ≤ τ * C.normDet) ∧
      ∀ C ∈ W, ∃ k, dist C (B k) < ρ k := by
  set G := {B : U →L[ℝ] V | Injective B}
  choose ρ hρ K hK using fun B : G =>
    exists_ball_antilipschitzWith_normDet_le_aux (B : U →L[ℝ] V) B.property hτ
  have hδex (K : ℝ≥0) (m : ℕ) : ∃ δ : ℝ≥0, 0 < δ ∧
      (((1 + δ * K) ^ m : ℝ≥0) : ℝ) ≤ τ := by
    have hc : ContinuousAt (fun δ : ℝ => (1 + δ * (K : ℝ)) ^ m) 0 := by fun_prop
    have ht : Tendsto (fun δ : ℝ => (1 + δ * (K : ℝ)) ^ m) (𝓝 0) (𝓝 1) := by
      simpa using hc.tendsto
    have h₁ : ∀ᶠ δ : ℝ in 𝓝 0, (1 + δ * K) ^ m < τ :=
      ht.eventually_lt_const hτ
    obtain ⟨δ, h₁, hδ⟩ :=
      ((h₁.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    refine ⟨δ.toNNReal, Real.toNNReal_pos.2 hδ, ?_⟩
    rw [NNReal.coe_pow, NNReal.coe_add, NNReal.coe_one, NNReal.coe_mul,
      Real.coe_toNNReal _ (le_of_lt hδ)]
    exact h₁.le
  choose δ hδ using fun B : G => hδex (K B) (finrank ℝ U)
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun B : G => ball (B : U →L[ℝ] V) (ρ B)) fun _ => isOpen_ball
  have hcover : ∀ C ∈ W, ∃ B ∈ T, C ∈ ball (B : U →L[ℝ] V) (ρ B) := by
    intro C hC
    have hmem : C ∈ ⋃ B : G, ball (B : U →L[ℝ] V) (ρ B) :=
      mem_iUnion.2 ⟨⟨C, hWinj C hC⟩, mem_ball_self (hρ _)⟩
    rw [← hTU] at hmem
    simpa only [mem_iUnion, exists_prop] using hmem
  obtain ⟨C₀, hC₀⟩ := hW
  obtain ⟨b, rfl⟩ := hTc.exists_eq_range (let ⟨B, hB, _⟩ := hcover C₀ hC₀; ⟨B, hB⟩)
  refine ⟨fun k => b k, fun k => ρ (b k), fun k => K (b k), fun k => δ (b k),
    fun k => hδ (b k), fun k => hK (b k), fun C hC => ?_⟩
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hcover C hC
  exact ⟨k, hk⟩


/-- Partition a regular locus into pieces with an upper area estimate, up to an arbitrary
factor `τ³`. -/
theorem exists_partition_upper_aux (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x) (hinj : ∀ x ∈ s, Injective (fderiv ℝ f x))
    (hsne : s.Nonempty) {τ : ℝ} (hτ : 1 < τ) :
    ∃ P : ℕ × ℕ → Set U, (∀ p, MeasurableSet (P p)) ∧ Pairwise (Disjoint on P) ∧
      ⋃ p, P p = s ∧ ∀ p, μHE[finrank ℝ U] (f '' P p) ≤
        ENNReal.ofReal (τ ^ 3) * ∫⁻ x in P p, ENNReal.ofReal (fderiv ℝ f x).normDet := by
  obtain ⟨B, ρ, K, δ, hδ, hK, hcover⟩ :=
    exists_seq_ball_cover_upper_aux (hsne.image (fderiv ℝ f))
      (by rintro _ ⟨x, hx, rfl⟩; exact hinj x hx) hτ
  set S : ℕ → Set U := fun k => s ∩ fderiv ℝ f ⁻¹' ball (B k) (ρ k)
  have hSm (k : ℕ) : MeasurableSet (S k) :=
    hs.inter (measurable_fderiv ℝ f isOpen_ball.measurableSet)
  set D := disjointed S
  have hDS (k : ℕ) : D k ⊆ S k := disjointed_subset S k
  choose t A ht_disj ht_meas ht_cover ht_approx ht_A using fun k =>
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f (D k) (fderiv ℝ f)
      (fun x hx => (hd x (hDS k hx).1).hasFDerivAt.hasFDerivWithinAt) (fun _ => δ k)
      fun _ => (hδ k).1.ne'
  refine ⟨fun p => D p.1 ∩ t p.1 p.2,
    fun p => (MeasurableSet.disjointed hSm p.1).inter (ht_meas p.1 p.2), ?_, ?_, ?_⟩
  · rintro ⟨k, n⟩ ⟨k', n'⟩ hne
    by_cases hk : k = k'
    · subst hk
      exact (ht_disj k fun hn => hne (Prod.ext rfl hn)).mono inter_subset_right
        inter_subset_right
    · exact (disjoint_disjointed S hk).mono inter_subset_left inter_subset_left
  · refine Subset.antisymm (iUnion_subset fun p => inter_subset_left.trans
      ((hDS p.1).trans inter_subset_left)) fun x hx => ?_
    obtain ⟨k, hk⟩ := hcover _ (mem_image_of_mem _ hx)
    obtain ⟨k', hk'⟩ := mem_iUnion.1 (by rw [iUnion_disjointed]; exact mem_iUnion.2 ⟨k, hx, hk⟩ :
      x ∈ ⋃ k, D k)
    obtain ⟨n, hn⟩ := mem_iUnion.1 (ht_cover k' hk')
    exact mem_iUnion.2 ⟨(k', n), hk', hn⟩
  · rintro ⟨k, n⟩
    rcases (D k ∩ t k n).eq_empty_or_nonempty with h | ⟨x₁, hx₁⟩
    · simp [h]
    obtain ⟨y, hy, hAy⟩ := ht_A k ⟨x₁, hx₁.1⟩ n
    obtain ⟨hAanti, hA₁, hA₂⟩ := hK k (A k n) (by rw [hAy]; exact (hDS k hy).2)
    have hτ0 : 0 ≤ τ := zero_le_one.trans hτ.le
    have hfactor : (((1 + δ k * K k) ^ finrank ℝ U : ℝ≥0) : ℝ≥0∞) ≤
        ENNReal.ofReal τ := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (hδ k).2
    have hτ3 : τ ^ 3 = τ * τ ^ 2 := by ring
    rw [hτ3]
    calc μHE[finrank ℝ U] (f '' (D k ∩ t k n))
        ≤ ((1 + δ k * K k) ^ finrank ℝ U : ℝ≥0) *
            (ENNReal.ofReal (A k n).normDet * volume (D k ∩ t k n)) :=
          approximatesLinearOn_euclideanHausdorffMeasure_image_le_aux (ht_approx k n) hAanti
      _ ≤ ENNReal.ofReal τ * ∫⁻ x in D k ∩ t k n,
            ENNReal.ofReal (τ ^ 2) * ENNReal.ofReal (fderiv ℝ f x).normDet := by
          rw [← setLIntegral_const]
          refine mul_le_mul' hfactor (setLIntegral_mono'
            ((MeasurableSet.disjointed hSm k).inter (ht_meas k n)) fun x hx => ?_)
          obtain ⟨-, hx₁', hx₂'⟩ := hK k (fderiv ℝ f x) (hDS k hx.1).2
          rw [← ENNReal.ofReal_mul (sq_nonneg τ)]
          apply ENNReal.ofReal_le_ofReal
          calc (A k n).normDet ≤ τ * (B k).normDet := hA₁
            _ ≤ τ * (τ * (fderiv ℝ f x).normDet) := by gcongr
            _ = τ ^ 2 * (fderiv ℝ f x).normDet := by ring
      _ = ENNReal.ofReal (τ * τ ^ 2) *
            ∫⁻ x in D k ∩ t k n, ENNReal.ofReal (fderiv ℝ f x).normDet := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
            ENNReal.ofReal_mul hτ0]


/-- Upper area estimate on a regular locus, up to `τ³`. -/
theorem euclideanHausdorffMeasure_image_le_lintegral_normDet_of_one_lt_aux
    (hs : MeasurableSet s) (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hinj : ∀ x ∈ s, Injective (fderiv ℝ f x)) {τ : ℝ} (hτ : 1 < τ) :
    μHE[finrank ℝ U] (f '' s) ≤
      ENNReal.ofReal (τ ^ 3) * ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).normDet := by
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · simp
  obtain ⟨P, hPm, hPd, hPU, hpiece⟩ := exists_partition_upper_aux hs hd hinj hsne hτ
  calc μHE[finrank ℝ U] (f '' s) = μHE[finrank ℝ U] (⋃ p, f '' P p) := by
        rw [← image_iUnion, hPU]
    _ ≤ ∑' p, μHE[finrank ℝ U] (f '' P p) := measure_iUnion_le _
    _ ≤ ∑' p, ENNReal.ofReal (τ ^ 3) *
          ∫⁻ x in P p, ENNReal.ofReal (fderiv ℝ f x).normDet := tsum_le_tsum hpiece
    _ = ENNReal.ofReal (τ ^ 3) * ∑' p,
          ∫⁻ x in P p, ENNReal.ofReal (fderiv ℝ f x).normDet := ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (τ ^ 3) * ∫⁻ x in ⋃ p, P p,
          ENNReal.ofReal (fderiv ℝ f x).normDet := by rw [lintegral_iUnion hPm hPd]
    _ = ENNReal.ofReal (τ ^ 3) * ∫⁻ x in s,
          ENNReal.ofReal (fderiv ℝ f x).normDet := by rw [hPU]

/-- Upper area formula on a measurable set where the full derivative exists and is injective.
Neither global injectivity nor a Lipschitz hypothesis is needed. -/
theorem euclideanHausdorffMeasure_image_le_lintegral_normDet_fderiv_aux
    (hs : MeasurableSet s) (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hinj : ∀ x ∈ s, Injective (fderiv ℝ f x)) :
    μHE[finrank ℝ U] (f '' s) ≤
      ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).normDet := by
  have hlim {a b : ℝ≥0∞} (h : ∀ τ : ℝ, 1 < τ → a ≤ ENNReal.ofReal (τ ^ 3) * b) :
      a ≤ b := by
    rcases eq_or_ne b ⊤ with rfl | hb
    · exact le_top
    have ht : Tendsto (fun τ : ℝ => ENNReal.ofReal (τ ^ 3) * b) (𝓝[>] 1) (𝓝 b) := by
      have h1 : Tendsto (fun τ : ℝ => ENNReal.ofReal (τ ^ 3)) (𝓝[>] 1) (𝓝 1) := by
        simpa using (ENNReal.tendsto_ofReal ((continuous_pow 3).tendsto (1 : ℝ))).mono_left
          nhdsWithin_le_nhds
      simpa using ENNReal.Tendsto.mul_const h1 (Or.inr hb)
    exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun τ hτ => h τ hτ)
  exact hlim fun _ hτ =>
    euclideanHausdorffMeasure_image_le_lintegral_normDet_of_one_lt_aux hs hd hinj hτ

/-- Upper area bound with a supplied derivative. -/
theorem euclideanHausdorffMeasure_image_le_lintegral_normDet_aux
    {g : U → V} {g' : U → U →L[ℝ] V} (hs : MeasurableSet s)
    (hg : ∀ x ∈ s, HasFDerivAt g (g' x) x) (hg' : ∀ x ∈ s, Injective (g' x)) :
    μHE[finrank ℝ U] (g '' s) ≤ ∫⁻ x in s, ENNReal.ofReal (g' x).normDet := by
  calc μHE[finrank ℝ U] (g '' s) ≤
        ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ g x).normDet :=
      euclideanHausdorffMeasure_image_le_lintegral_normDet_fderiv_aux hs
        (fun x hx => (hg x hx).differentiableAt)
        (fun x hx => (hg x hx).fderiv ▸ hg' x hx)
    _ = ∫⁻ x in s, ENNReal.ofReal (g' x).normDet :=
      setLIntegral_congr_fun hs fun x hx => by rw [(hg x hx).fderiv]

/-- Upper area bound through a `1`-Lipschitz factorization. -/
theorem euclideanHausdorffMeasure_image_le_lintegral_normDet_factor_aux
    {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    {h : U → X} {g : U → V} {g' : U → U →L[ℝ] V} {p : V → X}
    (hs : MeasurableSet s) (hp : LipschitzOnWith 1 p (g '' s))
    (hpg : ∀ x ∈ s, p (g x) = h x) (hg : ∀ x ∈ s, HasFDerivAt g (g' x) x)
    (hg' : ∀ x ∈ s, Injective (g' x)) :
    μHE[finrank ℝ U] (h '' s) ≤ ∫⁻ x in s, ENNReal.ofReal (g' x).normDet := by
  have himage : h '' s = p '' (g '' s) := by
    rw [image_image]
    exact (image_congr fun x hx => hpg x hx).symm
  calc μHE[finrank ℝ U] (h '' s) ≤ 1 ^ finrank ℝ U * μHE[finrank ℝ U] (g '' s) := by
        rw [himage]
        simpa using lipschitzOnWith_euclideanHausdorffMeasure_image_le_aux hp (finrank ℝ U)
    _ ≤ ∫⁻ x in s, ENNReal.ofReal (g' x).normDet := by
        rw [one_pow, one_mul]
        exact euclideanHausdorffMeasure_image_le_lintegral_normDet_aux hs hg hg'


/-- Zero-Jacobian nullity on a bounded measurable piece with bounded derivative. -/
theorem euclideanHausdorffMeasure_image_eq_zero_of_bounded_aux
    (hs : MeasurableSet s) (R : ℝ) (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (h0 : ∀ x ∈ s, (fderiv ℝ f x).normDet = 0)
    (hR : ∀ x ∈ s, ‖x‖ ≤ R) (hR' : ∀ x ∈ s, ‖fderiv ℝ f x‖ ≤ R) :
    μHE[finrank ℝ U] (f '' s) = 0 := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ V U).symm.toContinuousLinearMap
  let ι₁ : V →L[ℝ] WithLp 2 (V × U) := e ∘L ContinuousLinearMap.inl ℝ V U
  let ι₂ : U →L[ℝ] WithLp 2 (V × U) := e ∘L ContinuousLinearMap.inr ℝ V U
  let D : ℝ → (U →L[ℝ] V) → U →L[ℝ] WithLp 2 (V × U) :=
    fun ε A => ι₁ ∘L A + ε • ι₂
  have hDsnd (ε : ℝ) (A : U →L[ℝ] V) (v : U) : (D ε A v).snd = ε • v := by
    simp [D, ι₁, ι₂, e]
  have hfst : LipschitzWith 1 (WithLp.fst : WithLp 2 (V × U) → V) :=
    LipschitzWith.of_edist_le WithLp.edist_fst_le
  have hle (ε : ℝ) (hε : ε ≠ 0) : μHE[finrank ℝ U] (f '' s) ≤
      ∫⁻ x in s, ENNReal.ofReal (D ε (fderiv ℝ f x)).normDet :=
    euclideanHausdorffMeasure_image_le_lintegral_normDet_factor_aux hs
      hfst.lipschitzOnWith (fun x _ => by simp [ι₁, ι₂, e])
      (fun x hx => (ι₁.hasFDerivAt.comp x (hd x hx).hasFDerivAt).add
        (ι₂.hasFDerivAt.const_smul ε))
      (fun x _ v w h => smul_right_injective U hε
        (by simpa [hDsnd] using congrArg WithLp.snd h))
  have hcont : Continuous fun B : U →L[ℝ] WithLp 2 (V × U) => B.normDet :=
    continuous_normDet_aux
  have hDcont : Continuous fun p : ℝ × (U →L[ℝ] V) => D p.1 p.2 :=
    (continuous_const.clm_comp continuous_snd).add (continuous_fst.smul continuous_const)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : U →L[ℝ] V) R))
    |>.exists_bound_of_continuousOn (hcont.comp hDcont).continuousOn
  have hlim : Tendsto (fun ε => ∫⁻ x in s, ENNReal.ofReal (D ε (fderiv ℝ f x)).normDet)
      (𝓝 0) (𝓝 (∫⁻ x in s, ENNReal.ofReal (D 0 (fderiv ℝ f x)).normDet)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => ENNReal.ofReal C)
      (Eventually.of_forall fun ε => ?_) ?_ ?_ (Eventually.of_forall fun x => ?_)
    · exact ENNReal.measurable_ofReal.comp ((hcont.comp (continuous_const.clm_comp
        continuous_id |>.add continuous_const)).measurable.comp (measurable_fderiv ℝ f))
    · filter_upwards [Icc_mem_nhds (neg_one_lt_zero : (-1 : ℝ) < 0) zero_lt_one] with ε hε
      refine (ae_restrict_iff' hs).2 (Eventually.of_forall fun x hx => ?_)
      exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans
        (hC (ε, fderiv ℝ f x) ⟨hε, mem_closedBall_zero_iff.2 (hR' x hx)⟩))
    · rw [setLIntegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((measure_mono fun x hx =>
        mem_closedBall_zero_iff.2 (hR x hx)).trans_lt measure_closedBall_lt_top).ne
    · exact (ENNReal.continuous_ofReal.comp (hcont.comp
        (hDcont.comp (continuous_id.prodMk continuous_const)))).tendsto 0
  have hzero : ∫⁻ x in s, ENNReal.ofReal (D 0 (fderiv ℝ f x)).normDet = 0 := by
    refine (setLIntegral_congr_fun hs fun x hx => ?_).trans lintegral_zero
    have h : (D 0 (fderiv ℝ f x) : U →ₗ[ℝ] WithLp 2 (V × U)) =
        (ι₁ : V →ₗ[ℝ] WithLp 2 (V × U)) ∘ₗ (fderiv ℝ f x : U →ₗ[ℝ] V) := by
      simp [D]
    rw [h, LinearMap.normDet_comp]
    simp [h0 x hx]
  rw [hzero] at hlim
  exact le_antisymm (ge_of_tendsto (hlim.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
    (eventually_nhdsWithin_of_forall fun ε hε => hle ε hε)) bot_le


/-- The regular locus is Borel measurable. -/
theorem measurableSet_setOf_differentiableAt_normDet_ne_zero_aux (f : U → V) :
    MeasurableSet {x | DifferentiableAt ℝ f x ∧ (fderiv ℝ f x).normDet ≠ 0} :=
  (measurableSet_of_differentiableAt ℝ f).inter
    (measurableSet_eq_fun (continuous_normDet_aux.measurable.comp
      (measurable_fderiv ℝ f)) measurable_const).compl

/-- **Singular-locus nullity.** If `f` has full derivative at every point of `s` and its
source-dimensional Jacobian vanishes there, then `f '' s` has zero source-dimensional
Euclidean Hausdorff measure. The set `s` need not be measurable. -/
theorem euclideanHausdorffMeasure_image_eq_zero_of_normDet_fderiv_eq_zero
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (h0 : ∀ x ∈ s, (fderiv ℝ f x).normDet = 0) :
    μHE[finrank ℝ U] (f '' s) = 0 := by
  let t : ℕ → Set U := fun n => {x | DifferentiableAt ℝ f x} ∩
    {x | (fderiv ℝ f x).normDet = 0} ∩ {x | ‖x‖ ≤ n} ∩ {x | ‖fderiv ℝ f x‖ ≤ n}
  have ht (n : ℕ) : MeasurableSet (t n) :=
    (((measurableSet_of_differentiableAt ℝ f).inter
      (measurableSet_eq_fun (continuous_normDet_aux.measurable.comp
        (measurable_fderiv ℝ f)) measurable_const)).inter
      (measurableSet_le measurable_norm measurable_const)).inter
      (measurableSet_le (measurable_fderiv ℝ f).norm measurable_const)
  have hst : s ⊆ ⋃ n, t n := fun x hx => by
    obtain ⟨n, hn⟩ := exists_nat_ge (max ‖x‖ ‖fderiv ℝ f x‖)
    exact mem_iUnion.2 ⟨n, ⟨⟨hd x hx, h0 x hx⟩, (le_max_left _ _).trans hn⟩,
      (le_max_right _ _).trans hn⟩
  refine measure_mono_null (image_mono hst) ?_
  rw [image_iUnion]
  exact measure_iUnion_null fun n => euclideanHausdorffMeasure_image_eq_zero_of_bounded_aux
    (ht n) n (fun x hx => hx.1.1.1) (fun x hx => hx.1.1.2)
    (fun x hx => hx.1.2) (fun x hx => hx.2)

/-- A Lipschitz map sends the complement of its differentiability-and-nonzero-Jacobian locus to
a null set. -/
theorem lipschitzWith_euclideanHausdorffMeasure_image_compl_regular_aux
    {K : ℝ≥0} (hf : LipschitzWith K f) :
    μHE[finrank ℝ U]
      (f '' {x | DifferentiableAt ℝ f x ∧ (fderiv ℝ f x).normDet ≠ 0}ᶜ) = 0 := by
  have hN : μHE[finrank ℝ U] {x | ¬DifferentiableAt ℝ f x} = 0 := by
    rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
    exact ae_iff.1 hf.ae_differentiableAt
  have hsub : {x | DifferentiableAt ℝ f x ∧ (fderiv ℝ f x).normDet ≠ 0}ᶜ ⊆
      {x | DifferentiableAt ℝ f x ∧ (fderiv ℝ f x).normDet = 0} ∪
        {x | ¬DifferentiableAt ℝ f x} := fun x hx => by
    by_cases h : DifferentiableAt ℝ f x
    exacts [Or.inl ⟨h, not_not.1 fun h' => hx ⟨h, h'⟩⟩, Or.inr h]
  refine measure_mono_null ((image_mono hsub).trans (image_union _ _ _).subset)
    (measure_union_null ?_ ?_)
  · exact euclideanHausdorffMeasure_image_eq_zero_of_normDet_fderiv_eq_zero
      (fun x hx => hx.1) (fun x hx => hx.2)
  · exact le_antisymm ((lipschitzOnWith_euclideanHausdorffMeasure_image_le_aux
      hf.lipschitzOnWith (finrank ℝ U)).trans (by rw [hN, mul_zero])) bot_le

/-- Sard-nullity of the zero-Jacobian locus of a globally Lipschitz map. -/
theorem lipschitzWith_euclideanHausdorffMeasure_image_zero_jacobian_aux
    {K : ℝ≥0} (hf : LipschitzWith K f) :
    μHE[finrank ℝ U] (f '' {x | (fderiv ℝ f x).normDet = 0}) = 0 := by
  refine measure_mono_null (image_mono ?_)
    (lipschitzWith_euclideanHausdorffMeasure_image_compl_regular_aux hf)
  exact fun x hx h => h.2 hx

#print axioms euclideanHausdorffMeasure_image_le_lintegral_normDet_factor_aux
#print axioms euclideanHausdorffMeasure_image_eq_zero_of_normDet_fderiv_eq_zero
#print axioms lipschitzWith_euclideanHausdorffMeasure_image_compl_regular_aux
#print axioms lipschitzWith_euclideanHausdorffMeasure_image_zero_jacobian_aux

end
end CountingOMinimal.FedererMain
namespace CountingOMinimal.CroftonFiniteness

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

private lemma fiberCount_mono_aux {n : ℕ} {A B : Set (Space n)} (hAB : A ⊆ B)
    (I : Finset (Fin n)) (y : I → ℝ) :
    (fiberCount I A y : ℝ≥0∞) ≤ fiberCount I B y := by
  unfold fiberCount
  gcongr

/-- Finite multiplicity bookkeeping for pairwise-disjoint images.  In
particular, neither measurability of `fiberCount` nor measurability of the sets
`D k` is needed for this inequality. -/
private lemma sum_lintegral_fiberCount_le_aux {n : ℕ} (I : Finset (Fin n))
    (D : ℕ → Set (Space n)) (E : Finset ℕ)
    (hdisj : Set.PairwiseDisjoint (E : Set ℕ) D) :
    ∑ k ∈ E, ∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞) ≤
      ∫⁻ y : I → ℝ, (fiberCount I (⋃ k ∈ E, D k) y : ℝ≥0∞) := by
  classical
  induction E using Finset.induction_on with
  | empty => simp [fiberCount]
  | @insert k E hk ih =>
      have hdisjE : Set.PairwiseDisjoint (E : Set ℕ) D := by
        intro a ha b hb hab
        exact hdisj (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) hab
      have hdisjk : Disjoint (D k) (⋃ l ∈ E, D l) := by
        rw [Set.disjoint_left]
        intro x hxk hx
        obtain ⟨l, hlE, hxl⟩ := mem_iUnion₂.1 hx
        exact Set.disjoint_left.1 (hdisj (Finset.mem_insert_self k E)
          (Finset.mem_insert_of_mem hlE) (by rintro rfl; exact hk hlE)) hxk hxl
      rw [Finset.sum_insert hk]
      calc
        (∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞)) +
            ∑ l ∈ E, ∫⁻ y : I → ℝ, (fiberCount I (D l) y : ℝ≥0∞)
          ≤ (∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞)) +
            ∫⁻ y : I → ℝ, (fiberCount I (⋃ l ∈ E, D l) y : ℝ≥0∞) :=
          add_le_add_right (ih hdisjE) _
        _ ≤ ∫⁻ y : I → ℝ, ((fiberCount I (D k) y : ℝ≥0∞) +
            (fiberCount I (⋃ l ∈ E, D l) y : ℝ≥0∞)) := le_lintegral_add _ _
        _ = ∫⁻ y : I → ℝ, (fiberCount I (D k ∪ ⋃ l ∈ E, D l) y : ℝ≥0∞) := by
          apply lintegral_congr
          intro y
          rw [fiberCount_union hdisjk]
        _ = ∫⁻ y : I → ℝ, (fiberCount I (⋃ l ∈ insert k E, D l) y : ℝ≥0∞) := by
          simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]

/-- Countable multiplicity bookkeeping after disjointification. -/
private lemma tsum_lintegral_fiberCount_le_aux {n : ℕ} (I : Finset (Fin n))
    (D : ℕ → Set (Space n)) (A : Set (Space n))
    (hdisj : Pairwise (Disjoint on D)) (hDA : ∀ k, D k ⊆ A) :
    ∑' k, ∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞) ≤
      ∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun E => ?_
  calc
    ∑ k ∈ E, ∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞)
      ≤ ∫⁻ y : I → ℝ, (fiberCount I (⋃ k ∈ E, D k) y : ℝ≥0∞) :=
        sum_lintegral_fiberCount_le_aux I D E (hdisj.set_pairwise _)
    _ ≤ ∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞) := by
      apply lintegral_mono
      intro y
      exact fiberCount_mono_aux (iUnion₂_subset fun k _ => hDA k) I y

/-- **Disjointified-image assembly.**  Let `f` be continuous and injective on
each measurable chart `Q k`.  If the upper point-Crofton bound with constant
`C` is hereditary on measurable subsets of each chart, then it holds for the
whole countable image.

The proof uses the measurable domains
`R k = Q k ∩ f ⁻¹' (disjointed (fun k => f '' Q k) k)`.  Their images are
pairwise disjoint, have union `f '' ⋃ k, Q k`, and remain inside the injective
charts.  Thus the local-to-global multiplicity sum does not require every
coordinate projection to be injective simultaneously. -/
theorem pointCroftonUpperENNConst_of_hereditary_injective_image_pieces
    (C : ℝ≥0∞) {j n : ℕ} {f : Space j → Space n} (hf : Continuous f)
    (Q : ℕ → Set (Space j)) (hQmeas : ∀ k, MeasurableSet (Q k))
    (hQinj : ∀ k, InjOn f (Q k))
    (hpiece : ∀ k {R : Set (Space j)}, MeasurableSet R → R ⊆ Q k →
      PointCroftonUpperENNConst C j (f '' R)) :
    PointCroftonUpperENNConst C j (f '' ⋃ k, Q k) := by
  let P : ℕ → Set (Space n) := fun k => f '' Q k
  have hPmeas : ∀ k, MeasurableSet (P k) := fun k =>
    (hQmeas k).image_of_continuousOn_injOn hf.continuousOn (hQinj k)
  let D : ℕ → Set (Space n) := disjointed P
  have hDmeas : ∀ k, MeasurableSet (D k) := MeasurableSet.disjointed hPmeas
  have hDP : ∀ k, D k ⊆ P k := fun k => disjointed_subset P k
  let R : ℕ → Set (Space j) := fun k => Q k ∩ f ⁻¹' D k
  have hRmeas : ∀ k, MeasurableSet (R k) := fun k =>
    (hQmeas k).inter (hf.measurable (hDmeas k))
  have hRQ : ∀ k, R k ⊆ Q k := fun k => inter_subset_left
  have hDR : ∀ k, f '' R k = D k := by
    intro k
    apply Subset.antisymm
    · rintro _ ⟨x, ⟨hxQ, hxD⟩, rfl⟩
      exact hxD
    · intro z hz
      obtain ⟨x, hxQ, rfl⟩ := hDP k hz
      exact ⟨x, ⟨hxQ, hz⟩, rfl⟩
  have himage : f '' (⋃ k, Q k) = ⋃ k, D k := by
    rw [image_iUnion, ← iUnion_disjointed]
  have hcount : PointCroftonUpperENNConst C j (⋃ k, D k) := by
    unfold PointCroftonUpperENNConst
    calc
      H n j (⋃ k, D k) = ∑' k, H n j (D k) :=
        measure_iUnion (disjoint_disjointed P) hDmeas
      _ ≤ ∑' k, C * ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          ∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞) := by
        apply ENNReal.tsum_le_tsum
        intro k
        rw [← hDR k]
        exact hpiece k (hRmeas k) (hRQ k)
      _ = C * ∑' k, ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          ∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞) := ENNReal.tsum_mul_left
      _ = C * ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          ∑' k, ∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞) := by
        rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      _ ≤ C * ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          ∫⁻ y : I → ℝ, (fiberCount I (⋃ k, D k) y : ℝ≥0∞) := by
        gcongr with I hI
        exact tsum_lintegral_fiberCount_le_aux I D (⋃ k, D k)
          (disjoint_disjointed P) (fun k => subset_iUnion D k)
  rwa [← himage] at hcount

#print axioms pointCroftonUpperENNConst_of_hereditary_injective_image_pieces

end
end CountingOMinimal.CroftonFiniteness

namespace CountingOMinimal.FedererMain

open MeasureTheory Set Function Module
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

theorem toSpaceMap_image_ofLp {j n : ℕ}
    (f : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n))
    (D : Set (EuclideanSpace ℝ (Fin j))) :
    toSpaceMap f '' (WithLp.ofLp '' D) = WithLp.ofLp '' (f '' D) := by
  rw [toSpaceMap_image]
  congr 2
  simp only [Set.image_image, WithLp.toLp_ofLp]
  exact Set.image_id D

theorem injOn_toSpaceMap_of_injOn {j n : ℕ}
    {f : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n)} {B : Set (Space j)}
    (hf : InjOn f (WithLp.toLp 2 '' B)) : InjOn (toSpaceMap f) B := by
  intro x hx y hy hxy
  apply WithLp.toLp_injective 2
  apply hf ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  exact WithLp.ofLp_injective 2 hxy

/-- Upper point-Crofton with the dimension-independent constant `9` for one
measurable image of a globally Lipschitz Euclidean chart. -/
theorem pointCroftonUpperENNConst_toSpaceMap {j n : ℕ} (hj : 1 ≤ j)
    (f : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n)) {L : ℝ≥0}
    (hf : LipschitzWith L f) {B : Set (Space j)} (hB : MeasurableSet B) :
    CroftonFiniteness.PointCroftonUpperENNConst 9 j (toSpaceMap f '' B) := by
  classical
  choose δ K KA hδ hK hminor hx hxs using
    (fun A : EuclideanSpace ℝ (Fin j) →L[ℝ] EuclideanSpace ℝ (Fin n) =>
      exists_nine_approximation_parameters (j := j) (n := n) hj A)
  let regular : Set (EuclideanSpace ℝ (Fin j)) :=
    {x | DifferentiableAt ℝ f x ∧ (fderiv ℝ f x).normDet ≠ 0}
  let BE : Set (EuclideanSpace ℝ (Fin j)) := WithLp.toLp 2 '' B
  let good : Set (EuclideanSpace ℝ (Fin j)) := BE ∩ regular
  let SG : Set (Space j) := WithLp.ofLp '' good
  have hRmeas : MeasurableSet regular :=
    measurableSet_setOf_differentiableAt_normDet_ne_zero_aux f
  have hBEmeas : MeasurableSet BE :=
    (MeasurableEquiv.toLp 2 (Space j)).measurableSet_image.mpr hB
  have hgoodmeas : MeasurableSet good := hBEmeas.inter hRmeas
  have hreg : CroftonFiniteness.PointCroftonUpperENNConst 9 j (toSpaceMap f '' SG) := by
    by_cases hg : good.Nonempty
    · have hderiv : ∀ x ∈ good, HasFDerivWithinAt f (fderiv ℝ f x) good x := by
        intro x hx
        exact hx.2.1.hasFDerivAt.hasFDerivWithinAt
      obtain ⟨pieces, Ac, hpdisj, hpmeas, hpcover, hpapprox, hpAc⟩ :=
        exists_partition_approximatesLinearOn_of_hasFDerivWithinAt
          f good (fderiv ℝ f) hderiv δ (fun A => (hδ A).ne')
      let Q : ℕ → Set (EuclideanSpace ℝ (Fin j)) := fun k => good ∩ pieces k
      let QS : ℕ → Set (Space j) := fun k => WithLp.ofLp '' Q k
      have hQmeas (k : ℕ) : MeasurableSet (Q k) := hgoodmeas.inter (hpmeas k)
      have hQSmeas (k : ℕ) : MeasurableSet (QS k) :=
        (MeasurableEquiv.toLp 2 (Space j)).symm.measurableSet_image.mpr (hQmeas k)
      have hQSimage (k : ℕ) : WithLp.toLp 2 '' QS k = Q k := by
        simp only [QS, Set.image_image, WithLp.toLp_ofLp]
        exact Set.image_id (Q k)
      have hnorm (k : ℕ) : (Ac k).normDet ≠ 0 := by
        obtain ⟨x, hx, hAk⟩ := hpAc hg k
        rw [hAk]
        exact hx.2.2
      have hsmall (k : ℕ) : δ (Ac k) * K (Ac k) < 1 := by
        have hinv : (j : ℝ)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by exact_mod_cast hj : (1 : ℝ) ≤ (j : ℝ))
        have hreal : (((δ (Ac k) * K (Ac k) : ℝ≥0) : ℝ)) < 1 := by
          have hnon : (0 : ℝ) ≤ (((δ (Ac k) * K (Ac k) : ℝ≥0) : ℝ)) := by positivity
          linarith [hx (Ac k)]
        exact_mod_cast hreal
      have hQinjE (k : ℕ) : InjOn f (Q k) := by
        have ha := hpapprox k
        have hi := ApproximatesLinearOn.injOn_of_antilipschitz ha (hK (Ac k) (hnorm k))
          (hsmall k)
        simpa only [Q] using hi
      have hQinj (k : ℕ) : InjOn (toSpaceMap f) (QS k) := by
        apply injOn_toSpaceMap_of_injOn
        rw [hQSimage]
        exact hQinjE k
      have hpiece : ∀ k {T : Set (Space j)}, MeasurableSet T → T ⊆ QS k →
          CroftonFiniteness.PointCroftonUpperENNConst 9 j (toSpaceMap f '' T) := by
        intro k T hTmeas hTsub
        have hsub : WithLp.toLp 2 '' T ⊆ Q k := by
          rw [← hQSimage k]
          exact Set.image_mono hTsub
        have ha : ApproximatesLinearOn f (Ac k) (WithLp.toLp 2 '' T) (δ (Ac k)) :=
          (hpapprox k).mono_set hsub
        exact H_toSpaceMap_image_le_nine_sum_lintegral_fiberCount hj f (Ac k) (KA (Ac k))
          hTmeas hf.continuous ha (hK (Ac k) (hnorm k)) (hminor (Ac k))
          (hx (Ac k)) (hxs (Ac k))
      have hm := CroftonFiniteness.pointCroftonUpperENNConst_of_hereditary_injective_image_pieces
        (C := 9) (f := toSpaceMap f) (continuous_toSpaceMap hf.continuous) QS hQSmeas hQinj hpiece
      have hQunion : (⋃ k, Q k) = good := by
        dsimp only [Q]
        rw [← inter_iUnion, inter_eq_left.mpr hpcover]
      have hQSunion : (⋃ k, QS k) = SG := by
        dsimp only [QS]
        rw [← image_iUnion, hQunion]
      rwa [hQSunion] at hm
    · have hg0 : good = ∅ := not_nonempty_iff_eq_empty.mp hg
      simp [CroftonFiniteness.PointCroftonUpperENNConst, SG, hg0]
  have hsingular : μHE[j] (f '' regularᶜ) = 0 := by
    have h := lipschitzWith_euclideanHausdorffMeasure_image_compl_regular_aux hf
    simpa only [show finrank ℝ (EuclideanSpace ℝ (Fin j)) = j by simp, regular] using h
  have hbad : μHE[j] (f '' (BE \ regular)) = 0 := by
    have hsub : BE \ regular ⊆ regularᶜ := fun _ hx => hx.2
    exact measure_mono_null (Set.image_mono hsub) hsingular
  have hbadH : H n j (WithLp.ofLp '' (f '' (BE \ regular))) = 0 := by
    rw [H_ofLp_image, hbad]
  have hSGsub : SG ⊆ B := by
    rintro x ⟨z, ⟨⟨b, hb, hbz⟩, _hzR⟩, rfl⟩
    rw [← hbz]
    simpa using hb
  have hcover : toSpaceMap f '' B ⊆ toSpaceMap f '' SG ∪
      WithLp.ofLp '' (f '' (BE \ regular)) := by
    rintro y ⟨x, hx, rfl⟩
    by_cases hr : WithLp.toLp 2 x ∈ regular
    · left
      rw [show SG = WithLp.ofLp '' good from rfl, toSpaceMap_image_ofLp]
      have hxBE : WithLp.toLp 2 x ∈ BE := ⟨x, hx, rfl⟩
      have hxgood : WithLp.toLp 2 x ∈ good := ⟨hxBE, hr⟩
      exact ⟨f (WithLp.toLp 2 x), ⟨WithLp.toLp 2 x, hxgood, rfl⟩, rfl⟩
    · right
      have hxBE : WithLp.toLp 2 x ∈ BE := ⟨x, hx, rfl⟩
      exact ⟨f (WithLp.toLp 2 x),
        ⟨WithLp.toLp 2 x, ⟨hxBE, hr⟩, rfl⟩, rfl⟩
  unfold CroftonFiniteness.PointCroftonUpperENNConst at hreg ⊢
  calc
    H n j (toSpaceMap f '' B) ≤ H n j (toSpaceMap f '' SG ∪
        WithLp.ofLp '' (f '' (BE \ regular))) := measure_mono hcover
    _ ≤ H n j (toSpaceMap f '' SG) + H n j (WithLp.ofLp '' (f '' (BE \ regular))) :=
      measure_union_le _ _
    _ = H n j (toSpaceMap f '' SG) := by rw [hbadH, add_zero]
    _ ≤ 9 * ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ∫⁻ y : I → ℝ, (fiberCount I (toSpaceMap f '' SG) y : ℝ≥0∞) := hreg
    _ ≤ 9 * ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ∫⁻ y : I → ℝ, (fiberCount I (toSpaceMap f '' B) y : ℝ≥0∞) := by
      apply mul_le_mul le_rfl _ zero_le zero_le
      apply Finset.sum_le_sum
      intro I _hI
      apply lintegral_mono
      intro y
      change (((toSpaceMap f '' SG ∩ {x | I.restrict x = y}).encard : ENat) : ℝ≥0∞) ≤
        (((toSpaceMap f '' B ∩ {x | I.restrict x = y}).encard : ENat) : ℝ≥0∞)
      exact ENat.toENNReal_mono (Set.encard_mono
        (Set.inter_subset_inter_left _ (Set.image_mono hSGsub)))

#print axioms CountingOMinimal.FedererMain.pointCroftonUpperENNConst_toSpaceMap

end
end CountingOMinimal.FedererMain
namespace CountingOMinimal
namespace CroftonFiniteness

open MeasureTheory Set Function Bornology Filter
open scoped ENNReal NNReal MeasureTheory BigOperators Topology

noncomputable section

lemma fiberCount_mono {n : ℕ} {A B : Set (Space n)} (hAB : A ⊆ B)
    (I : Finset (Fin n)) (y : I → ℝ) :
    (fiberCount I A y : ℝ≥0∞) ≤ fiberCount I B y := by
  unfold fiberCount
  gcongr

/-- Finite sums of multiplicity integrals over pairwise-disjoint sets are bounded by
the multiplicity integral of their union. No measurability is needed. -/
lemma sum_lintegral_fiberCount_le {n : ℕ} (I : Finset (Fin n))
    (D : ℕ → Set (Space n)) (E : Finset ℕ)
    (hdisj : Set.PairwiseDisjoint (E : Set ℕ) D) :
    ∑ k ∈ E, ∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞) ≤
      ∫⁻ y : I → ℝ, (fiberCount I (⋃ k ∈ E, D k) y : ℝ≥0∞) := by
  classical
  induction E using Finset.induction_on with
  | empty => simp [fiberCount]
  | @insert k E hk ih =>
      have hdisjE : Set.PairwiseDisjoint (E : Set ℕ) D := by
        intro a ha b hb hab
        exact hdisj (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) hab
      have hdisjk : Disjoint (D k) (⋃ l ∈ E, D l) := by
        rw [Set.disjoint_left]
        intro x hxk hx
        obtain ⟨l, hlE, hxl⟩ := mem_iUnion₂.1 hx
        exact Set.disjoint_left.1 (hdisj (Finset.mem_insert_self k E)
          (Finset.mem_insert_of_mem hlE) (by rintro rfl; exact hk hlE)) hxk hxl
      rw [Finset.sum_insert hk]
      calc
        (∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞)) +
            ∑ l ∈ E, ∫⁻ y : I → ℝ, (fiberCount I (D l) y : ℝ≥0∞)
          ≤ (∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞)) +
            ∫⁻ y : I → ℝ, (fiberCount I (⋃ l ∈ E, D l) y : ℝ≥0∞) :=
          add_le_add_right (ih hdisjE) _
        _ ≤ ∫⁻ y : I → ℝ, ((fiberCount I (D k) y : ℝ≥0∞) +
            (fiberCount I (⋃ l ∈ E, D l) y : ℝ≥0∞)) := le_lintegral_add _ _
        _ = ∫⁻ y : I → ℝ, (fiberCount I (D k ∪ ⋃ l ∈ E, D l) y : ℝ≥0∞) := by
          apply lintegral_congr
          intro y
          rw [fiberCount_union hdisjk]
        _ = ∫⁻ y : I → ℝ, (fiberCount I (⋃ l ∈ insert k E, D l) y : ℝ≥0∞) := by
          simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]

/-- The countable form of `sum_lintegral_fiberCount_le`, with the union majorized by `A`. -/
lemma tsum_lintegral_fiberCount_le {n : ℕ} (I : Finset (Fin n))
    (D : ℕ → Set (Space n)) (A : Set (Space n))
    (hdisj : Pairwise (Disjoint on D)) (hDA : ∀ k, D k ⊆ A) :
    ∑' k, ∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞) ≤
      ∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun E => ?_
  calc
    ∑ k ∈ E, ∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞)
      ≤ ∫⁻ y : I → ℝ, (fiberCount I (⋃ k ∈ E, D k) y : ℝ≥0∞) :=
        sum_lintegral_fiberCount_le I D E (hdisj.set_pairwise _)
    _ ≤ ∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞) := by
      apply lintegral_mono
      intro y
      exact fiberCount_mono (iUnion₂_subset fun k _ => hDA k) I y

/-- Assemble the constant upper Crofton bound from measurable images of bounded measurable
sets under globally Lipschitz maps. The exceptional part of `A` outside the images is null. -/
lemma pointCroftonUpperENNConst_of_lipschitz_image_cover
    (C : ℝ≥0∞)
    (hsingle : ∀ {j n : ℕ}, 1 ≤ j → j ≤ n →
      ∀ {F : Space j → Space n} {K : NNReal} {s : Set (Space j)},
        MeasurableSet s → IsBounded s → LipschitzWith K F →
          PointCroftonUpperENNConst C j (F '' s))
    {j n : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) {A : Set (Space n)}
    (P : ℕ → Set (Space n)) (hPmeas : ∀ k, MeasurableSet (P k)) (hPA : ∀ k, P k ⊆ A)
    (F : ℕ → Space j → Space n) (K : ℕ → NNReal) (s : ℕ → Set (Space j))
    (hsmeas : ∀ k, MeasurableSet (s k)) (hsbdd : ∀ k, IsBounded (s k))
    (hF : ∀ k, LipschitzWith (K k) (F k)) (hP : ∀ k, F k '' s k = P k)
    (hnull : H n j (A \ ⋃ k, P k) = 0) : PointCroftonUpperENNConst C j A := by
  let D := disjointed P
  have hDmeas : ∀ k, MeasurableSet (D k) := MeasurableSet.disjointed hPmeas
  have hDP : ∀ k, D k ⊆ P k := fun k => disjointed_subset P k
  have hDA : ∀ k, D k ⊆ A := fun k => (hDP k).trans (hPA k)
  let Q : ℕ → Set (Space j) := fun k => s k ∩ F k ⁻¹' D k
  have hQmeas : ∀ k, MeasurableSet (Q k) := fun k =>
    (hsmeas k).inter ((hF k).continuous.measurable (hDmeas k))
  have hQbdd : ∀ k, IsBounded (Q k) := fun k => (hsbdd k).subset inter_subset_left
  have hDQ : ∀ k, F k '' Q k = D k := by
    intro k
    apply Subset.antisymm
    · rintro _ ⟨x, ⟨hxs, hxD⟩, rfl⟩
      exact hxD
    · intro z hz
      obtain ⟨x, hxs, rfl⟩ := hP k ▸ hDP k hz
      exact ⟨x, ⟨hxs, hz⟩, rfl⟩
  have hpiece : ∀ k, PointCroftonUpperENNConst C j (D k) := by
    intro k
    rw [← hDQ k]
    exact hsingle hj hjn (hQmeas k) (hQbdd k) (hF k)
  have hmeasure : H n j (⋃ k, D k) = ∑' k, H n j (D k) := by
    apply measure_iUnion
    · exact disjoint_disjointed P
    · exact hDmeas
  have hHA : H n j A ≤ ∑' k, H n j (D k) := by
    calc
      H n j A ≤ H n j (A \ ⋃ k, P k) + H n j (⋃ k, P k) := by
        apply (measure_mono (show A ⊆ (A \ ⋃ k, P k) ∪ ⋃ k, P k by
          intro x hx
          by_cases hxP : x ∈ ⋃ k, P k
          · exact Or.inr hxP
          · exact Or.inl ⟨hx, hxP⟩)).trans
        exact measure_union_le _ _
      _ = H n j (⋃ k, D k) := by rw [hnull, zero_add, iUnion_disjointed]
      _ = ∑' k, H n j (D k) := hmeasure
  unfold PointCroftonUpperENNConst at hpiece ⊢
  calc
    H n j A ≤ ∑' k, H n j (D k) := hHA
    _ ≤ ∑' k, C * ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞) :=
      ENNReal.tsum_le_tsum hpiece
    _ = C * ∑' k, ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞) := ENNReal.tsum_mul_left
    _ = C * ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ∑' k, ∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞) := by
      rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    _ ≤ C * ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞) := by
      gcongr with I hI
      exact tsum_lintegral_fiberCount_le I D A (disjoint_disjointed P) hDA

/-- A bounded measurable subset of `Space j` is exhausted, up to volume zero, by
compact subsets. -/
lemma exists_compact_exhaustion {j : ℕ} {s : Set (Space j)}
    (hs : MeasurableSet s) (hsbdd : IsBounded s) :
    ∃ K : ℕ → Set (Space j), (∀ k, K k ⊆ s) ∧ (∀ k, IsCompact (K k)) ∧
      volume (s \ ⋃ k, K k) = 0 := by
  have hvol : volume s ≠ ⊤ := hsbdd.measure_lt_top.ne
  have hex : ∀ k : ℕ, ∃ K, K ⊆ s ∧ IsCompact K ∧
      volume (s \ K) < (1 / 2 : ℝ≥0∞) ^ k := by
    intro k
    exact hs.exists_isCompact_sdiff_lt hvol (pow_ne_zero _ (by norm_num))
  choose K hKs hKc hKsmall using hex
  refine ⟨K, hKs, hKc, ?_⟩
  apply ENNReal.eq_zero_of_le_mul_pow (ε := 1) (by norm_num : (1 / 2 : ℝ≥0∞) < 1)
  intro k
  rw [ENNReal.coe_one, one_mul]
  exact (measure_mono (sdiff_subset_sdiff (Subset.rfl) (subset_iUnion K k))).trans
    (hKsmall k).le

/-- Reduce the corrected measurable rectifiable upper bound to the same bound for one
bounded measurable Lipschitz image. The apparently nonmeasurable parameter sets in the
definition of rectifiability are replaced by compact subsets of extended charts. -/
theorem pointCroftonUpperENNConst_of_isHJRctifiable
    (C : ℝ≥0∞)
    (hsingle : ∀ {j n : ℕ}, 1 ≤ j → j ≤ n →
      ∀ {F : Space j → Space n} {K : NNReal} {s : Set (Space j)},
        MeasurableSet s → IsBounded s → LipschitzWith K F →
          PointCroftonUpperENNConst C j (F '' s))
    {j n : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) {A : Set (Space n)}
    (hA : MeasurableSet A) (hrect : IsHJRctifiable A j) :
    PointCroftonUpperENNConst C j A := by
  classical
  obtain ⟨T, hTcount, hTrect, hAnull, hUnull, hfin⟩ := hrect
  by_cases hT : T.Nonempty
  · choose B L f hBbdd hLip himage using fun c : T => hTrect c c.property
    choose F hF hFeq using fun c : T => (hLip c).extend_pi
    choose R hBR using fun c : T => (hBbdd c).subset_closedBall (0 : Space j)
    let S : T → Set (Space j) := fun c =>
      Metric.closedBall 0 (R c) ∩ F c ⁻¹' A
    have hSmeas : ∀ c, MeasurableSet (S c) := fun c =>
      measurableSet_closedBall.inter ((hF c).continuous.measurable hA)
    have hSbdd : ∀ c, IsBounded (S c) := fun c =>
      Metric.isBounded_closedBall.subset inter_subset_left
    have hex : ∀ c : T, ∃ K : ℕ → Set (Space j), (∀ k, K k ⊆ S c) ∧
        (∀ k, IsCompact (K k)) ∧ volume (S c \ ⋃ k, K k) = 0 :=
      fun c => exists_compact_exhaustion (hSmeas c) (hSbdd c)
    choose cK hcKS hcKc hcKnull using hex
    have hresnull : ∀ c : T, H n j (F c '' (S c \ ⋃ k, cK c k)) = 0 := by
      intro c
      rw [← nonpos_iff_eq_zero]
      simpa only [hcKnull c, mul_zero] using
        H_image_le_of_lipschitzOnWith (K := L c) (hF c).lipschitzOnWith
        (B := S c \ ⋃ k, cK c k) (f := F c)
    letI : Encodable T := hTcount.toEncodable
    have hUnion_res_null : H n j (⋃ c : T, F c '' (S c \ ⋃ k, cK c k)) = 0 := by
      apply measure_iUnion_null
      exact hresnull
    have hcover : A \ (⋃ q : T × ℕ, F q.1 '' cK q.1 q.2) ⊆
        (A \ ⋃₀ T) ∪ ⋃ c : T, F c '' (S c \ ⋃ k, cK c k) := by
      rintro x ⟨hxA, hxnot⟩
      by_cases hxT : x ∈ ⋃₀ T
      · obtain ⟨Z, hZT, hxZ⟩ := hxT
        let c : T := ⟨Z, hZT⟩
        have hxZ' : x ∈ f c '' B c := by simpa only [himage c] using hxZ
        obtain ⟨b, hb, hbx⟩ := hxZ'
        have hFbx : F c b = x := (hFeq c hb).symm.trans hbx
        have hbS : b ∈ S c := ⟨hBR c hb, by
          change F c b ∈ A
          rw [hFbx]
          exact hxA⟩
        have hbnot : b ∉ ⋃ k, cK c k := by
          intro hbK
          obtain ⟨k, hbk⟩ := mem_iUnion.1 hbK
          apply hxnot
          exact mem_iUnion.2 ⟨(c, k), ⟨b, hbk, hFbx⟩⟩
        exact Or.inr (mem_iUnion.2 ⟨c, ⟨b, ⟨hbS, hbnot⟩, hFbx⟩⟩)
      · exact Or.inl ⟨hxA, hxT⟩
    have hcover_null : H n j (A \ ⋃ q : T × ℕ, F q.1 '' cK q.1 q.2) = 0 := by
      exact measure_mono_null hcover (measure_union_null hAnull hUnion_res_null)
    letI : Nonempty T := hT.to_subtype
    obtain ⟨e, he⟩ := (Set.countable_univ : (Set.univ : Set (T × ℕ)).Countable).exists_surjective
      (Set.univ_nonempty : (Set.univ : Set (T × ℕ)).Nonempty)
    let e' : ℕ → T × ℕ := fun k => (e k).1
    have he' : Surjective e' := by
      intro q
      obtain ⟨k, hk⟩ := he ⟨q, Set.mem_univ q⟩
      exact ⟨k, congrArg Subtype.val hk⟩
    let P : ℕ → Set (Space n) := fun k => F (e' k).1 '' cK (e' k).1 (e' k).2
    let G : ℕ → Space j → Space n := fun k => F (e' k).1
    let M : ℕ → NNReal := fun k => L (e' k).1
    let Q : ℕ → Set (Space j) := fun k => cK (e' k).1 (e' k).2
    have hUnion : (⋃ k, P k) = ⋃ q : T × ℕ, F q.1 '' cK q.1 q.2 := by
      apply Subset.antisymm
      · exact iUnion_subset fun k => subset_iUnion_of_subset (e' k) Subset.rfl
      · refine iUnion_subset fun q => ?_
        obtain ⟨k, hk⟩ := he' q
        subst q
        exact subset_iUnion_of_subset k Subset.rfl
    refine pointCroftonUpperENNConst_of_lipschitz_image_cover C hsingle hj hjn
      P ?_ ?_ G M Q ?_ ?_ ?_ ?_ ?_
    · intro k
      exact ((hcKc (e' k).1 (e' k).2).image (hF (e' k).1).continuous).measurableSet
    · intro k z hz
      obtain ⟨b, hb, rfl⟩ := hz
      exact (hcKS (e' k).1 (e' k).2 hb).2
    · intro k
      exact (hcKc (e' k).1 (e' k).2).measurableSet
    · intro k
      exact (hcKc (e' k).1 (e' k).2).isBounded
    · intro k
      exact hF (e' k).1
    · intro k
      rfl
    · rwa [hUnion]
  · have hTempty : T = ∅ := not_nonempty_iff_eq_empty.mp hT
    subst T
    simp only [sUnion_empty, diff_empty] at hAnull
    unfold PointCroftonUpperENNConst
    rw [hAnull]
    exact zero_le

#print axioms pointCroftonUpperENNConst_of_lipschitz_image_cover
#print axioms exists_compact_exhaustion
#print axioms pointCroftonUpperENNConst_of_isHJRctifiable

end
end CroftonFiniteness
end CountingOMinimal

namespace CountingOMinimal.FedererMain

open MeasureTheory Set Function Module
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- Constant upper point-Crofton for a measurable image of any globally
Lipschitz map between the project's coordinate spaces. -/
theorem pointCroftonUpperENNConst_of_measurable_lipschitzWith {j n : ℕ} (hj : 1 ≤ j)
    {F : Space j → Space n} {L : ℝ≥0} (hF : LipschitzWith L F)
    {B : Set (Space j)} (hB : MeasurableSet B) :
    CroftonFiniteness.PointCroftonUpperENNConst 9 j (F '' B) := by
  let eDom := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin j => ℝ)
  let eCod := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  let fE : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n) :=
    fun x => eCod.symm (F (eDom x))
  have hfE : LipschitzWith (‖(eCod.symm : Space n →L[ℝ] EuclideanSpace ℝ (Fin n))‖₊ *
      (L * ‖(eDom : EuclideanSpace ℝ (Fin j) →L[ℝ] Space j)‖₊)) fE := by
    simpa only [fE, Function.comp_def] using
      eCod.symm.lipschitzWith.comp (hF.comp eDom.lipschitzWith)
  have hmap : toSpaceMap fE = F := by
    funext x
    rfl
  have h := pointCroftonUpperENNConst_toSpaceMap hj fE hfE hB
  rwa [hmap] at h

/-- The corrected measurable rectifiable upper half of Federer 3.2.27, with
one constant valid in all dimensions. -/
theorem measurableRectifiablePointCroftonUpperENNConst_nine :
    CroftonFiniteness.MeasurableRectifiablePointCroftonUpperENNConst 9 := by
  intro n j hj hjn A hA hrect
  apply CroftonFiniteness.pointCroftonUpperENNConst_of_isHJRctifiable 9 ?_ hj hjn hA hrect
  intro m k _hmk _hkn F L s hs _hbounded hF
  exact pointCroftonUpperENNConst_of_measurable_lipschitzWith _hmk hF hs

/-- Existential constant form of Federer 3.2.27 for measurable rectifiable sets. -/
theorem federer_3_2_27_upper_measurable_const :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧ ∀ {j n : ℕ}, 1 ≤ j → j ≤ n →
      ∀ {A : Set (Space n)}, MeasurableSet A → IsHJRctifiable A j →
        H n j A ≤ C * ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          ∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞) := by
  refine ⟨9, by norm_num, by norm_num, ?_⟩
  intro j n hj hjn A hA hrect
  exact measurableRectifiablePointCroftonUpperENNConst_nine j hj hjn hA hrect

#print axioms CountingOMinimal.FedererMain.pointCroftonUpperENNConst_of_measurable_lipschitzWith
#print axioms CountingOMinimal.FedererMain.measurableRectifiablePointCroftonUpperENNConst_nine
#print axioms CountingOMinimal.FedererMain.federer_3_2_27_upper_measurable_const

end
end CountingOMinimal.FedererMain
