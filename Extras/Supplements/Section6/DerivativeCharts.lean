/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section5.AreaFiniteness
import CountingOMinimal.Section5.Measure
import CountingOMinimal.Section5.FiniteCharts
import CountingOMinimal.Section6.Core
import CountingOMinimal.Section6.HFinite

/-!
# §6: the finiteness residual from C¹ charts with bounded derivative

The C¹ cell decomposition is complete in every dimension (`Section3/C1Band.lean`), but C¹ alone
does not bound derivatives, so it does not give finite `H^d`.  What does give finiteness is a
*bounded-derivative* chart: `Section5/AreaFiniteness.lean`'s `H_image_ne_top_of_bounded_fderivWithin`
needs only a measurable bounded domain, differentiability on it and a uniform bound on
`fderivWithin` — no convexity, no global Lipschitz.

* `IsBoundedDerivativeImage`, `FiniteBoundedDerivativeCover` — one / finitely many such charts, and
  `measure_ne_top`: an exact finite cover by bounded-derivative images in dimension `d` has finite
  `H^d`;
* `BoundedDefinableFiniteDerivativeCover` — the strong form of that cover property for bounded
  definable sets, and `boundedDefinableHFinite_of_boundedDefinableFiniteDerivativeCover`: it
  implies `BoundedDefinableHFinite` directly;
* `IsBoundedC1DerivativeImage`, `FiniteBoundedC1DerivativeCover` — the C¹ version, which also gives
  `IsJRectifiable` (open domains), hence exact rectification;
* `FiniteC1DerivativeCellChartsFromTwo` — the input actually needed: finite exact
  bounded-derivative C¹ charts for bounded cells of index `d ≥ 2` only (index one and the
  degenerate cases are unconditional);
* `boundedDefinableHFinite_of_finiteC1DerivativeCellChartsFromTwo` — **that input implies
  `BoundedDefinableHFinite S`**, through `boundedCellExactRectifiable_of_positiveProper` and the
  cell assembly of `Section6/HFinite.lean` (the assembly is not duplicated here; the member's copy
  of it was dropped in favour of the landed `H_ne_top_of_dim_le_of_cell_rectification`).

So the residual has a strictly weaker sufficient input than the Lipschitz-chart property: bounded
derivatives on C¹ charts suffice.  What is not proved is the production of those charts.
-/

open MeasureTheory Set Function
open scoped ENNReal NNReal

namespace CountingOMinimal
namespace DerivativeCharts

noncomputable section

/-- A set covered by one bounded-measurable-domain differentiable chart with a
uniform bound on its within-derivative.  No convexity or global Lipschitz
assertion is made. -/
def IsBoundedDerivativeImage {n d : ℕ} (A : Set (Space n)) : Prop :=
  ∃ (B : Set (Space d)) (K : NNReal) (f : Space d → Space n),
    MeasurableSet B ∧ Bornology.IsBounded B ∧ DifferentiableOn ℝ f B ∧
      (∀ x ∈ B, ‖fderivWithin ℝ f B x‖₊ ≤ K) ∧ f '' B = A

/-- One bounded-derivative image has finite exact-dimensional Hausdorff measure. -/
theorem IsBoundedDerivativeImage.measure_ne_top {n d : ℕ} {A : Set (Space n)}
    (hA : IsBoundedDerivativeImage (d := d) A) : H n d A ≠ ⊤ := by
  obtain ⟨B, K, f, hBmeas, hBbdd, hf, hK, rfl⟩ := hA
  exact H_image_ne_top_of_bounded_fderivWithin hBmeas hBbdd hf hK

/-- A finite exact cover by bounded-derivative images in dimension `d`. -/
def FiniteBoundedDerivativeCover {n : ℕ} (A : Set (Space n)) (d : ℕ) : Prop :=
  ∃ T : Set (Set (Space n)), T.Finite ∧ A = ⋃₀ T ∧
    ∀ B ∈ T, IsBoundedDerivativeImage (d := d) B

/-- Finitely many bounded-derivative images have finite union measure. -/
theorem FiniteBoundedDerivativeCover.measure_ne_top {n d : ℕ} {A : Set (Space n)}
    (hA : FiniteBoundedDerivativeCover A d) : H n d A ≠ ⊤ := by
  obtain ⟨T, hTf, hAT, hT⟩ := hA
  rw [hAT, sUnion_eq_biUnion]
  exact measure_biUnion_ne_top hTf fun B hB => (hT B hB).measure_ne_top

/-- The geometric input needed on the C¹/bounded-derivative route: refine each
bounded definable set of dimension at most `d` into finitely many exact charts
with measurable bounded domains and uniformly bounded within-derivatives. -/
def BoundedDefinableFiniteDerivativeCover (S : OMinStructure) : Prop :=
  ∀ {n d : ℕ} (A : Set (Space n)), S.Definable n A → Bornology.IsBounded A →
    dim S n A ≤ (d : WithBot ℕ) → FiniteBoundedDerivativeCover A d

/-- The exact §6 Hausdorff-finiteness residual follows from finite exact
bounded-derivative covers. -/
theorem boundedDefinableHFinite_of_boundedDefinableFiniteDerivativeCover
    (S : OMinStructure) (regular : BoundedDefinableFiniteDerivativeCover S) :
    BoundedDefinableHFinite S := by
  intro n d A hAdef hAbdd hdim
  exact (regular A hAdef hAbdd hdim).measure_ne_top

/-- A globally C¹ map has uniformly bounded within-derivative on every bounded
open domain: its derivative is continuous on the compact closure of the domain. -/
theorem exists_fderivWithin_bound_of_contDiff {d n : ℕ} {B : Set (Space d)}
    {f : Space d → Space n} (hBopen : IsOpen B) (hBbdd : Bornology.IsBounded B)
    (hf : ContDiff ℝ 1 f) :
    ∃ K : NNReal, ∀ x ∈ B, ‖fderivWithin ℝ f B x‖₊ ≤ K := by
  obtain ⟨C, hC⟩ := hBbdd.isCompact_closure.exists_bound_of_continuousOn
    (hf.continuous_fderiv one_ne_zero).continuousOn
  let K : NNReal := ⟨max C 0, le_max_right _ _⟩
  refine ⟨K, fun x hx => ?_⟩
  rw [(hf.differentiable one_ne_zero x).fderivWithin
    (hBopen.uniqueDiffWithinAt hx), ← NNReal.coe_le_coe]
  change ‖fderiv ℝ f x‖ ≤ max C 0
  exact (hC x (subset_closure hx)).trans (le_max_left _ _)

/-- One C¹ bounded-derivative image on an open bounded domain.  Openness gives
rectifiability modulo null sets as well as area finiteness. -/
def IsBoundedC1DerivativeImage {n d : ℕ} (A : Set (Space n)) : Prop :=
  ∃ (B : Set (Space d)) (K : NNReal) (f : Space d → Space n),
    IsOpen B ∧ Bornology.IsBounded B ∧ ContDiffOn ℝ 1 f B ∧
      (∀ x ∈ B, ‖fderivWithin ℝ f B x‖₊ ≤ K) ∧ f '' B = A

/-- A globally C¹ chart on a bounded open domain automatically qualifies as a
C¹ bounded-derivative image. -/
theorem IsBoundedC1DerivativeImage.of_contDiff {n d : ℕ} {A : Set (Space n)}
    {B : Set (Space d)} {f : Space d → Space n}
    (hBopen : IsOpen B) (hBbdd : Bornology.IsBounded B)
    (hf : ContDiff ℝ 1 f) (himage : f '' B = A) : IsBoundedC1DerivativeImage (d := d) A := by
  obtain ⟨K, hK⟩ := exists_fderivWithin_bound_of_contDiff hBopen hBbdd hf
  exact ⟨B, K, f, hBopen, hBbdd, hf.contDiffOn, hK, himage⟩

/-- A C¹ bounded-derivative image is exactly rectifiable. -/
theorem IsBoundedC1DerivativeImage.isHJRctifiable {n d : ℕ} {A : Set (Space n)}
    (hA : IsBoundedC1DerivativeImage (d := d) A) : IsHJRctifiable A d := by
  obtain ⟨B, K, f, hBopen, hBbdd, hf, hK, rfl⟩ := hA
  exact isHJRctifiable_image_of_contDiffOn_bounded_fderivWithin hBopen hBbdd hf hK

/-- A finite exact cover by C¹ bounded-derivative images. -/
def FiniteBoundedC1DerivativeCover {n : ℕ} (A : Set (Space n)) (d : ℕ) : Prop :=
  ∃ T : Set (Set (Space n)), T.Finite ∧ A = ⋃₀ T ∧
    ∀ B ∈ T, IsBoundedC1DerivativeImage (d := d) B

/-- Finite exact C¹ bounded-derivative covers assemble with both clauses of
Definition 5.5, not just the measure-finiteness clause. -/
theorem FiniteBoundedC1DerivativeCover.isHJRctifiable {n d : ℕ} {A : Set (Space n)}
    (hA : FiniteBoundedC1DerivativeCover A d) : IsHJRctifiable A d := by
  classical
  obtain ⟨T, hTf, rfl, hT⟩ := hA
  have h := isHJRctifiable_sUnion_finset hTf.toFinset
    (fun B hB => (hT B (hTf.mem_toFinset.1 hB)).isHJRctifiable)
  simpa using h

/-- The remaining regularity input on the C¹ route, restricted to the only cells
not covered by the point, interval, and full-dimensional identity arguments. -/
def FiniteC1DerivativeCellChartsFromTwo (S : OMinStructure) : Prop :=
  ∀ {n : ℕ} {C : Set (Space n)} {d : ℕ}, IsCell S n C d →
    2 ≤ d → d < n → Bornology.IsBounded C → FiniteBoundedC1DerivativeCover C d

/-- C¹ bounded-derivative cell charts give exact rectification of every bounded
positive proper-dimensional cell; index one is already unconditional. -/
theorem boundedPositiveProperCellExactRectifiable_of_finiteC1DerivativeCellChartsFromTwo
    (S : OMinStructure) (regular : FiniteC1DerivativeCellChartsFromTwo S) :
    BoundedPositiveProperCellExactRectifiable S := by
  intro n C d hC hd hdn hCbdd
  by_cases hd1 : d = 1
  · subst d
    exact OneDim.isHJRctifiable_cell_of_index_one S hC hCbdd
  · have hd2 : 2 ≤ d := by omega
    exact (regular hC hd2 hdn hCbdd).isHJRctifiable

/-- The exact §6 finiteness residual from C¹ bounded-derivative charts only for
bounded proper cells of index at least two. -/
theorem boundedDefinableHFinite_of_finiteC1DerivativeCellChartsFromTwo
    (S : OMinStructure) (regular : FiniteC1DerivativeCellChartsFromTwo S) :
    BoundedDefinableHFinite S := by
  have cells : BoundedCellExactRectifiable S :=
    boundedCellExactRectifiable_of_positiveProper S
      (boundedPositiveProperCellExactRectifiable_of_finiteC1DerivativeCellChartsFromTwo S regular)
  intro n j A hdef hbdd hdim
  exact H_ne_top_of_dim_le_of_cell_rectification S A hdef hbdd hdim
    (fun C e hC hCA => cells hC (hbdd.subset hCA))

end
end DerivativeCharts
end CountingOMinimal

#print axioms CountingOMinimal.DerivativeCharts.IsBoundedDerivativeImage.measure_ne_top
#print axioms CountingOMinimal.DerivativeCharts.FiniteBoundedDerivativeCover.measure_ne_top
#print axioms CountingOMinimal.DerivativeCharts.boundedDefinableHFinite_of_boundedDefinableFiniteDerivativeCover
#print axioms CountingOMinimal.DerivativeCharts.exists_fderivWithin_bound_of_contDiff
#print axioms CountingOMinimal.DerivativeCharts.IsBoundedC1DerivativeImage.of_contDiff
#print axioms CountingOMinimal.DerivativeCharts.IsBoundedC1DerivativeImage.isHJRctifiable
#print axioms CountingOMinimal.DerivativeCharts.FiniteBoundedC1DerivativeCover.isHJRctifiable
#print axioms CountingOMinimal.DerivativeCharts.boundedPositiveProperCellExactRectifiable_of_finiteC1DerivativeCellChartsFromTwo
#print axioms CountingOMinimal.DerivativeCharts.boundedDefinableHFinite_of_finiteC1DerivativeCellChartsFromTwo
