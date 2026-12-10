/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section6.HFinite
import CountingOMinimal.Section5.GraphBandAssembly
import CountingOMinimal.Section5.GraphOnlyReduction
import CountingOMinimal.Section3.C1Band

/-!
# §6/§5: cell measure finiteness alone gives the finiteness residual — and Proposition 5.6

The C¹ ladder is complete in every dimension, so every cell is rectifiable modulo `H^d`-null sets
(`isJRectifiableModuloNull_cell_allC1`, from `Section3/C1Band.lean`'s
`c1RefinedBase_pos_all_proved`).  `IsJRectifiableModuloNull` lacks only the exact-measure clause,
so **finite `H^d` of the cell upgrades it to `IsJHRctifiable` with no Lipschitz-cover input at
all**:

* `boundedCellExactRectifiable_of_cellMeasureFinite_allC1` — `BoundedCellExactMeasureFinite S`
  upgrades to `BoundedCellExactRectifiable S`;
* `boundedDefinableHFinite_of_cellExactMeasureFinite_allC1` — hence the second §6 residual;
* `boundedCellExactMeasureFinite_of_positiveProper_allC1` — index `0` and index `n` cells are
  discharged, so only positive proper dimensional cells are needed;
  `boundedDefinableHFinite_of_positiveProperCellMeasureFinite_allC1` is the sharpened form;
* `proposition_5_6_of_cellMeasureFinite_allC1` — the same input also gives Proposition 5.6.

So the whole remaining geometric content of both §6's finiteness residual and Proposition 5.6 is
**finite `H^d` of a bounded `d`-cell** (positive and proper); no Lipschitz or `M`-cell chart
hypothesis is needed on this route.  That statement is not proved here.
-/

namespace CountingOMinimal

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory
noncomputable section

/-- Every cell is rectifiable modulo null sets in its own dimension.  This is
just the general C¹ assembly with the completed positive-dimensional C¹ ladder. -/
theorem isJRectifiableModuloNull_cell_allC1 (S : OMinStructure)
    {n d : ℕ} {C : Set (Space n)} (hC : IsCell S n C d) :
    IsJRectifiableModuloNull C d := by
  apply isJRectifiableModuloNull_cell S _ hC
  intro k hk _hkd
  exact BandStep.c1RefinedBase_pos_all_proved S k hk

/-- Exact-dimensional Hausdorff finiteness upgrades every bounded cell's C¹
rectification modulo null sets to full `IsHJRctifiable`. -/
theorem boundedCellExactRectifiable_of_cellMeasureFinite_allC1
    (S : OMinStructure) (hfinite : BoundedCellExactMeasureFinite S) :
    BoundedCellExactRectifiable S := by
  intro n C d hC hbdd
  exact (isJRectifiableModuloNull_cell_allC1 S hC).isHJRctifiable
    (hfinite hC hbdd)

/-- **The full second §6 residual from cell measure finiteness alone.**
Unlike the older scalar-cover reduction, this uses no Lipschitz-cover input. -/
theorem boundedDefinableHFinite_of_cellExactMeasureFinite_allC1
    (S : OMinStructure) (hfinite : BoundedCellExactMeasureFinite S) :
    BoundedDefinableHFinite S :=
  boundedDefinableHFinite_of_cellExactRectifiable S
    (boundedCellExactRectifiable_of_cellMeasureFinite_allC1 S hfinite)

/-- Full-dimensional and index-zero cells already have finite exact measure;
thus only positive proper-dimensional cells are needed. -/
theorem boundedCellExactMeasureFinite_of_positiveProper_allC1
    (S : OMinStructure) (hfinite : BoundedPositiveProperCellExactMeasureFinite S) :
    BoundedCellExactMeasureFinite S := by
  intro n C d hC hbdd
  by_cases hd : d = 0
  · subst d
    obtain ⟨_, _, _, _, _, hfin⟩ := hC.isHJRctifiable_zero
    exact hfin
  by_cases hdn : d = n
  · subst d
    exact H_ne_top_of_isBounded hbdd
  · exact hfinite hC (Nat.pos_of_ne_zero hd) (lt_of_le_of_ne hC.index_le hdn) hbdd

/-- The sharpened cell-only reduction of the complete §6 residual. -/
theorem boundedDefinableHFinite_of_positiveProperCellMeasureFinite_allC1
    (S : OMinStructure) (hfinite : BoundedPositiveProperCellExactMeasureFinite S) :
    BoundedDefinableHFinite S :=
  boundedDefinableHFinite_of_cellExactMeasureFinite_allC1 S
    (boundedCellExactMeasureFinite_of_positiveProper_allC1 S hfinite)

/-- The same input also gives Proposition 5.6 itself. -/
theorem proposition_5_6_of_cellMeasureFinite_allC1
    (S : OMinStructure) (hfinite : BoundedCellExactMeasureFinite S)
    {n : ℕ} {A : Set (Space n)} (hdef : S.IsDefinable n A)
    (hbdd : Bornology.IsBounded A) {d : ℕ}
    (hdim : dim S n A = (d : WithBot ℕ)) (hd : 0 < d) :
    ∀ j : ℕ, d ≤ j → j ≤ n → IsHJRctifiable A j :=
  proposition_5_6_of_cellExactRectifiable S
    (boundedCellExactRectifiable_of_cellMeasureFinite_allC1 S hfinite)
    hdef hbdd hdim hd

#print axioms CountingOMinimal.isJRectifiableModuloNull_cell_allC1
#print axioms CountingOMinimal.boundedCellExactRectifiable_of_cellMeasureFinite_allC1
#print axioms CountingOMinimal.boundedDefinableHFinite_of_cellExactMeasureFinite_allC1
#print axioms CountingOMinimal.boundedCellExactMeasureFinite_of_positiveProper_allC1
#print axioms CountingOMinimal.boundedDefinableHFinite_of_positiveProperCellMeasureFinite_allC1
#print axioms CountingOMinimal.proposition_5_6_of_cellMeasureFinite_allC1

/-- **The §5 graph/band package implies §6's finiteness residual.**

`Section5/GraphBandAssembly.lean` derives finite `H^d` of every bounded `d`-cell from
`BoundedGraphBandMeasureFinite S` — the graph case over an arbitrary-codimension base and the band
case — and the cell-to-residual assembly above turns that into `BoundedDefinableHFinite S`.  So §6's
finiteness input is now that single §5 package (which in turn is what remains of Proposition 5.6). -/
theorem boundedDefinableHFinite_of_graphBand (S : OMinStructure)
    (hGB : BoundedGraphBandMeasureFinite S) : BoundedDefinableHFinite S :=
  boundedDefinableHFinite_of_cellExactMeasureFinite_allC1 S
    (fun {_n _C _d} hC hbdd =>
      boundedCellMeasureFiniteAt_all_of_graphBand S hGB _ hC hbdd)

/-- **The graph case alone implies §6's finiteness residual.**

`Section5/GraphOnlyReduction.lean` eliminates the band case: every cell of index `d < n` is, up to a
coordinate permutation, a graph over an extended cell of the same index, so bounded-cell finiteness
at `d` is *equivalent* to the graph-cell statement at `d`.  Hence `(G)`, the finiteness of a bounded
definable scalar graph over a base of dimension `d` in any ambient dimension, already gives
`BoundedDefinableHFinite S` — no band hypothesis is needed. -/
theorem boundedDefinableHFinite_of_graphMeasureFinite (S : OMinStructure)
    (hG : ∀ d, BoundedGraphMeasureFiniteAt S d) : BoundedDefinableHFinite S :=
  boundedDefinableHFinite_of_cellExactMeasureFinite_allC1 S
    (fun {_n _C d} hC hbdd =>
      boundedCellMeasureFiniteAt_of_graphCell S
        (boundedGraphCellMeasureFiniteAt_of_graphMeasureFiniteAt S hG d) hC hbdd)

end
end CountingOMinimal

#print axioms CountingOMinimal.boundedDefinableHFinite_of_graphMeasureFinite
