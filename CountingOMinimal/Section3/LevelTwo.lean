/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Theorem 3.6 at `n = 3`, unconditionally

Level 2 is the first level at which nothing is assumed anywhere:

* `CD_2` is unconditional in the tree (`cellDecomposition_succ_of_uniformFiniteness_all` from
  `refinedBase_one` and `hasUniformFiniteness_one`);
* `OC_2` is `OCStep.openSubsetContinuityOC_two`;
* `PC_2` follows from `OC_2` and `CellRefine S 2` (`PCStep.piecewiseContinuity_two`);
* `RefinedBase S 2` is `PiecewiseContinuity S 2 → RefinedBase S 2` (`FamAdapt.lean`);
* `UF_2` is `UFTwo.hasUniformFiniteness_two_free`.

So `theorem36Hypothesis_three` applies with no hypotheses left, and Corollary 3.13 at `k = 2`
follows from it.
-/
import CountingOMinimal.Section3.PCStep
import CountingOMinimal.Section3.UFTwo
import CountingOMinimal.Section3.FamAdapt
import CountingOMinimal.Section3.CellDecomp3
import CountingOMinimal.Section3.Corollary313

open Set Function
open scoped Topology

namespace CountingOMinimal
noncomputable section

variable {S : OMinStructure}

/-- `PC_2`, unconditionally: `OC_2` is unconditional and `CellRefine S 2` holds for every cell of
index `< 2`. -/
theorem piecewiseContinuity_two_free : PiecewiseContinuity S 2 :=
  piecewiseContinuity_two (S := S) (openSubsetContinuityOC_two (S := S))

/-- `RefinedBase S 2`, unconditionally, from `PC_2` alone (`FamAdapt`). -/
theorem refinedBase_two : RefinedBase S 2 :=
  refinedBase_of_piecewiseContinuity (S := S) piecewiseContinuity_two_free

/-- `CellDecompositionFam S 2`, unconditionally. -/
theorem cellDecompositionFam_two : CellDecompositionFam S 2 :=
  cellDecompositionFam_of_piecewiseContinuity (S := S) piecewiseContinuity_two_free

/-- **Theorem 3.6 at `n = 3`, unconditionally**: every definable `A ⊆ ℝ³` has an adapted cell
partition. -/
theorem theorem36_three_unconditional {A : Set (Space 3)} (hA : S.Definable 3 A) :
    ∃ D : Finset (Set (Space 3)), IsCellPartitionAdapted S 3 D A :=
  theorem36Hypothesis_three (S := S) (hasUniformFiniteness_two_free (S := S))
    (refinedBase_two (S := S)) A hA

end
end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.piecewiseContinuity_two_free
#print axioms CountingOMinimal.refinedBase_two
#print axioms CountingOMinimal.cellDecompositionFam_two
#print axioms CountingOMinimal.theorem36_three_unconditional
