/-
Copyright: TBD (the repository has no licence or copyright holder yet).
-/
import CountingOMinimal.Section6.Proposition
import CountingOMinimal.Section6.OrthogonalReduction

/-!
# §6 of Barroero--Widmer, compiled: Lemma 6.2 in the bounded form and Proposition 6.1, both from the two residuals named in `Core.lean` (`OrthogonalDimensionReflection`, `BoundedDefinableHFinite`)

and the paper's Lemmas 5.8 and 5.4.

The first residual, `OrthogonalDimensionReflection`, is itself reduced in
`OrthogonalReduction.lean` to `DimImageLowerBound S` — the single missing statement of the
corrected Lemma 3.8 (iv) — together with the definability of a fixed matrix action.

`Counterexample.lean` is the evidence that the *unbounded* form of the statement layer's
`lemma_6_2` cannot be proved this way, and is why `Bounded.lean` carries `BoundedFibers`.
-/

#print axioms CountingOMinimal.lemma_6_2_bounded
#print axioms CountingOMinimal.proposition_6_1_of_dim_iso
#print axioms CountingOMinimal.orthogonalDimensionReflection_of_dimImageLowerBound
