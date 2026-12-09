/-
Copyright: TBD (the repository has no licence or copyright holder yet).
-/
import CountingOMinimal.Section6.Proposition
import CountingOMinimal.Section6.OrthogonalReduction
import CountingOMinimal.Section6.HFinite
import CountingOMinimal.Section6.MCellFinite
import CountingOMinimal.Section6.DerivativeCharts
import CountingOMinimal.Section6.CellMeasureReduction

/-!
# §6 of Barroero--Widmer, compiled: Lemma 6.2 in the bounded form and Proposition 6.1, both from the two residuals named in `Core.lean` (`OrthogonalDimensionReflection`, `BoundedDefinableHFinite`)

and the paper's Lemmas 5.8 and 5.4.

The first residual, `OrthogonalDimensionReflection`, is itself reduced in
`OrthogonalReduction.lean` to `DimImageLowerBound S` — the single missing statement of the
corrected Lemma 3.8 (iv) — together with the definability of a fixed matrix action.  The second,
`BoundedDefinableHFinite`, is assembled in `HFinite.lean` from a cell decomposition: it follows
from §5's `BoundedCellExactRectifiable` (in particular from the finite Lipschitz chart property),
it is *unconditional* for `j ≤ 1`, and for `j ≤ 2` it follows from the 2-cell `H²`-finiteness of
`Section5/TwoDimAssembly.lean`.  `MCellFinite.lean` adds the M-cell bridge (the permuted-chart
property implies the residual) and proves the residual **unconditionally for ambient dimension
`n ≤ 3`, every `j`**.  `DerivativeCharts.lean` gives a strictly weaker sufficient input: finite
exact C¹ charts with bounded `fderivWithin` on bounded proper cells of index `≥ 2` (no Lipschitz
hypothesis).  `CellMeasureReduction.lean` sharpens the input to its minimal form — finite `H^d` of
a bounded positive-proper `d`-cell — since the completed C¹ ladder already rectifies every cell
modulo null sets; the same input gives Proposition 5.6.

`Counterexample.lean` is the evidence that the *unbounded* form of the statement layer's
`lemma_6_2` cannot be proved this way, and is why `Bounded.lean` carries `BoundedFibers`.
-/

#print axioms CountingOMinimal.lemma_6_2_bounded
#print axioms CountingOMinimal.proposition_6_1_of_dim_iso
#print axioms CountingOMinimal.orthogonalDimensionReflection_of_dimImageLowerBound
#print axioms CountingOMinimal.boundedDefinableHFinite_at_most_one
