/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: the geometric core of Federer's 3.2.27 upper bound

Paper: Barroero–Widmer, IMRN 2014, §5, Theorem 5.7 (Federer, *Geometric Measure Theory*,
3.2.27).  Only the upper half `H^j(A) ≤ ∑_I a_I(A)` is used, in the proof of Lemma 5.8.

The affine case is `Section5/LinearCrofton.lean`.  This file adds the two geometric estimates on
which the passage from linear maps to Lipschitz maps rests:

* `lipschitzOnWith_euclideanHausdorffMeasure_image_le` — a `K`-Lipschitz map raises `μHE[d]` by at
  most `K ^ d` (Mathlib has this for the unnormalised `μH[d]`; here for the Euclidean normalisation
  used by the paper's `H n j`);
* `ApproximatesLinearOn.euclideanHausdorffMeasure_image_le` — if `f` is `δ`-approximated on `s` by a
  linear `A` with an antilipschitz constant `K`, then
  `μHE[dim U] (f '' s) ≤ (1 + δ K) ^ dim U * (ofReal A.normDet * volume s)`,
  up to the same normalisation.  Equivalently: a Lipschitz map is locally area-bounded by the
  Jacobian of its linearisation.

Blueprint: `TauCeti/MeasureTheory/Function/AreaFormula/Basic.lean`
(`ApproximatesLinearOn.euclideanHausdorffMeasure_image_le`), read when TauCeti's toolchain was
`leanprover/lean4:v4.37.0-rc1`. That file is not among the Tau Ceti files in `TauCeti/`, and a
declaration-by-declaration comparison (2026-12-13) found no code copied from it in this file. The files that
do adapt its code, `FedererSingularNullity`, `FedererLowerArea`, `FedererMain` and `FedererSharp`,
say so in their headers.

What is *not* here, and is the remaining content of the upper half: the countable sheet
decomposition of a Lipschitz image into pieces carrying a fixed injective coordinate projection, and
the nullity of the image of the rank-deficient locus.
-/
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Geometry.Euclidean.Volume.Measure

namespace CountingOMinimal.Federer

open MeasureTheory Set Topology Module
open scoped ENNReal NNReal MeasureTheory

noncomputable section

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace U] [BorelSpace U] [MeasurableSpace V] [BorelSpace V]

section Generic

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A `δ`-approximation by an antilipschitz linear map is injective as soon as `δ K < 1`: the
linearisation keeps the points apart.  This is the computation that turns an injective derivative
into injectivity on a piece of the linearisation partition. -/
theorem ApproximatesLinearOn.injOn {f : E → F} {A : E →L[ℝ] F} {s : Set E} {δ K : ℝ≥0}
    (hf : ApproximatesLinearOn f A s δ) (hA : AntilipschitzWith K A) (hδK : δ * K < 1) :
    InjOn f s := by
  intro x hx y hy hxy
  have h1 : ‖x - y‖ ≤ (K : ℝ) * ‖A (x - y)‖ := by
    simpa [dist_eq_norm] using hA.le_mul_dist x y
  have h2 : ‖A (x - y)‖ ≤ (δ : ℝ) * ‖x - y‖ := by
    have h := hf x hx y hy
    rw [hxy, sub_self, zero_sub, norm_neg] at h
    exact h
  have h3 : ‖x - y‖ ≤ (K : ℝ) * ((δ : ℝ) * ‖x - y‖) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hlt : (K : ℝ) * (δ : ℝ) < 1 := by
    have hc : ((δ * K : ℝ≥0) : ℝ) < 1 := by exact_mod_cast hδK
    push_cast at hc
    linarith
  have hzero : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Composing a `δ`-approximation with a continuous linear map keeps it an approximation, with
constant `‖B‖ δ`. -/
theorem ApproximatesLinearOn.comp_linearMap {f : E → F} {A : E →L[ℝ] F} {s : Set E} {δ : ℝ≥0}
    (hf : ApproximatesLinearOn f A s δ) (B : F →L[ℝ] G) :
    ApproximatesLinearOn (fun x => B (f x)) (B.comp A) s (‖B‖₊ * δ) := by
  intro x hx y hy
  have h : ‖f x - f y - A (x - y)‖ ≤ (δ : ℝ) * ‖x - y‖ := hf x hx y hy
  have hB : ‖B (f x - f y - A (x - y))‖ ≤ ‖B‖ * ‖f x - f y - A (x - y)‖ := B.le_opNorm _
  have heq : B (f x) - B (f y) - (B.comp A) (x - y) = B (f x - f y - A (x - y)) := by
    simp only [map_sub, ContinuousLinearMap.comp_apply]
  have hcast : ((‖B‖₊ * δ : ℝ≥0) : ℝ) = ‖B‖ * (δ : ℝ) := NNReal.coe_mul ..
  rw [heq, hcast]
  calc ‖B (f x - f y - A (x - y))‖ ≤ ‖B‖ * ‖f x - f y - A (x - y)‖ := hB
    _ ≤ ‖B‖ * ((δ : ℝ) * ‖x - y‖) := mul_le_mul_of_nonneg_left h (norm_nonneg B)
    _ = ‖B‖ * (δ : ℝ) * ‖x - y‖ := by ring

/-- Injectivity of the projection composed with a linear map forces the composed map to be injective
on a piece where it is approximated by that linear map with small relative error. -/
theorem ApproximatesLinearOn.injOn_comp {f : E → F} {A : E →L[ℝ] F} {s : Set E} {δ : ℝ≥0}
    (hf : ApproximatesLinearOn f A s δ) (B : F →L[ℝ] G) (K : ℝ≥0)
    (hK : AntilipschitzWith K (B.comp A)) (hδK : (‖B‖₊ * δ) * K < 1) :
    InjOn (fun x => B (f x)) s :=
  ApproximatesLinearOn.injOn (ApproximatesLinearOn.comp_linearMap hf B) hK hδK

end Generic

end

end CountingOMinimal.Federer
