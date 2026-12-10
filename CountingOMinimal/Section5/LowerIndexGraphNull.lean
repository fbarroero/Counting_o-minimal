/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: the graph over a cell of index ≤ 1 is H^j-null — the lower-index step of the d = 2 plan

Paper context: §5, Proposition 5.6.  In the plan for `H²`-finiteness of a graph over a 2-cell
(`docs/plan.md` §5w) the base is first `C¹`-refined into cells; the cells of index `≤ 1` contribute
nothing.  This file discharges that step in every dimension:

* `measure_eq_zero_graph_cell_of_index_le_one` — if `C` is a cell of index `d ≤ 1` and `f` is
  continuous on `C` with definable graph, and the graph is bounded, then `H (n+1) 2 (graph) = 0`;
* `measure_ne_top_graph_cell_of_index_le_one` — the finiteness form;
* `measure_eq_zero_graph_subcell_of_index_le_one` — the assembly-facing form: the same for a
  subcell `C ⊆ X` with all hypotheses given on the original base `X` (graph definability on `C`
  obtained by intersecting with a definable cylinder, boundedness by subset).

The observation that makes it short: the graph is itself an `IsCell` of the same index (`IsCell.graph`),
and a graph over a cell of index `1` is `(H¹,1)`-rectifiable by `Section5/DimensionOne.lean`, hence
null in `H²` by `IsJRectifiable.higher_measure_eq_zero`; index `0` is a singleton.

Provenance: swarm `smxena9sl`, member m1; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.TwoDimAssembly

namespace CountingOMinimal

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory Topology ContDiff

noncomputable section

/-- The graph over a bounded cell of index at most one is Hausdorff 2-null.
In fact the graph is itself a cell of the same index, so no parametrized-curve
construction is needed. -/
theorem measure_eq_zero_graph_cell_of_index_le_one
    (S : OMinStructure) {n d : ℕ} {C : Set (Space n)} {f : Space n → ℝ}
    (hC : IsCell S n C d) (hd : d ≤ 1) (hf : ContinuousOn f C)
    (hdef : S.Definable (n + 1)
      {p | init p ∈ C ∧ lastCoord p = f (init p)})
    (hbdd : Bornology.IsBounded
      {p | init p ∈ C ∧ lastCoord p = f (init p)}) :
    H (n + 1) 2 {p | init p ∈ C ∧ lastCoord p = f (init p)} = 0 := by
  have hG : IsCell S (n + 1)
      {p | init p ∈ C ∧ lastCoord p = f (init p)} d := IsCell.graph hC hf hdef
  interval_cases d
  · exact hG.isHJRctifiable_zero.higher_measure_eq_zero (by omega)
  · exact (OneDim.isHJRctifiable_cell_of_index_one S hG hbdd).higher_measure_eq_zero
      (by omega)

/-- Finiteness form of `measure_eq_zero_graph_cell_of_index_le_one`. -/
theorem measure_ne_top_graph_cell_of_index_le_one
    (S : OMinStructure) {n d : ℕ} {C : Set (Space n)} {f : Space n → ℝ}
    (hC : IsCell S n C d) (hd : d ≤ 1) (hf : ContinuousOn f C)
    (hdef : S.Definable (n + 1)
      {p | init p ∈ C ∧ lastCoord p = f (init p)})
    (hbdd : Bornology.IsBounded
      {p | init p ∈ C ∧ lastCoord p = f (init p)}) :
    H (n + 1) 2 {p | init p ∈ C ∧ lastCoord p = f (init p)} ≠ ⊤ := by
  rw [measure_eq_zero_graph_cell_of_index_le_one S hC hd hf hdef hbdd]
  exact ENNReal.zero_ne_top

/-- Restriction form for the cell partition assembly: all graph hypotheses may
be given on an ambient set `X`, rather than rebuilt on the small cell `C`. -/
theorem measure_eq_zero_graph_subcell_of_index_le_one
    (S : OMinStructure) {n d : ℕ} {X C : Set (Space n)} {f : Space n → ℝ}
    (hC : IsCell S n C d) (hd : d ≤ 1) (hCX : C ⊆ X)
    (hf : ContinuousOn f X)
    (hdef : S.Definable (n + 1)
      {p | init p ∈ X ∧ lastCoord p = f (init p)})
    (hbdd : Bornology.IsBounded
      {p | init p ∈ X ∧ lastCoord p = f (init p)}) :
    H (n + 1) 2 {p | init p ∈ C ∧ lastCoord p = f (init p)} = 0 := by
  have hcyl : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ C} :=
    definable_cylinder (S := S) (IsCell.definable S hC)
  have hdefC : S.Definable (n + 1)
      {p | init p ∈ C ∧ lastCoord p = f (init p)} := by
    have hi := definable_inter' (S := S) hdef hcyl
    convert hi using 1
    apply Set.ext
    intro p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨hpC, hpf⟩
      exact ⟨⟨hCX hpC, hpf⟩, hpC⟩
    · rintro ⟨⟨hpX, hpf⟩, hpC⟩
      exact ⟨hpC, hpf⟩
  have hbddC : Bornology.IsBounded
      {p | init p ∈ C ∧ lastCoord p = f (init p)} := by
    apply hbdd.subset
    rintro p ⟨hpC, hpf⟩
    exact ⟨hCX hpC, hpf⟩
  exact measure_eq_zero_graph_cell_of_index_le_one S hC hd (hf.mono hCX) hdefC hbddC

#print axioms CountingOMinimal.measure_eq_zero_graph_cell_of_index_le_one
#print axioms CountingOMinimal.measure_ne_top_graph_cell_of_index_le_one
#print axioms CountingOMinimal.measure_eq_zero_graph_subcell_of_index_le_one

end
end CountingOMinimal
