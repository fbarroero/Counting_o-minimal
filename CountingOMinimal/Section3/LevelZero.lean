/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# `Space 0` has no cells: the level-0 instances of the §3 interface are false

Follows the argument of `tonysf/lean-OMIN` (v4.30.0-rc1); the Lean code was written for this
repository: see `NOTICE`.
-/
import CountingOMinimal.Section3.Capstone
import CountingOMinimal.Section3.OCHpc
import CountingOMinimal.Section3.GoodLocus2

open Set Function
open scoped Topology

namespace CountingOMinimal
noncomputable section

variable {S : OMinStructure}

/-! ## 1. The refutations -/

/-- **`RefinedBase S 0` is false.**  Instantiate the target set at `univ` (definable) and read off
the cover clause: it produces a member of the partition, which would be a cell of `Space 0`. -/
theorem not_refinedBase_zero (S : OMinStructure) : ¬ RefinedBase S 0 := by
  intro h
  obtain ⟨D, hD, -, -⟩ := h ∅ ∅ univ (by simp) (by simp) (definable_univ S 0)
  obtain ⟨C, hC, -⟩ := hD.2.2.1 (fun i => i.elim0)
  obtain ⟨d, hd⟩ := hD.1 C hC
  exact isCell_zero_false (S := S) hd

/-- **`RefinedCD S 0` is false**, being a spelling of `RefinedBase S 0`. -/
theorem not_refinedCD_zero (S : OMinStructure) : ¬ RefinedCD S 0 :=
  fun h => not_refinedBase_zero S (refinedBase_of_refinedCD (S := S) h)

/-- **`CellDecomposition S 0` is false.** -/
theorem not_cellDecomposition_zero (S : OMinStructure) : ¬ CellDecomposition S 0 := by
  intro h
  obtain ⟨D, hD⟩ := h univ (definable_univ S 0)
  obtain ⟨C, hC, -⟩ := hD.2.2.1 (fun i => i.elim0)
  obtain ⟨d, hd⟩ := hD.1 C hC
  exact isCell_zero_false (S := S) hd

/-- **`CellDecompositionFam S 0` is false** (the empty family already forces a covered partition). -/
theorem not_cellDecompositionFam_zero (S : OMinStructure) : ¬ CellDecompositionFam S 0 := by
  intro h
  obtain ⟨D, hcell, -, hcov, -⟩ := h ∅ (by simp)
  obtain ⟨C, hC, -⟩ := hcov (fun i => i.elim0)
  obtain ⟨d, hd⟩ := hcell C hC
  exact isCell_zero_false (S := S) hd

/-- The graph of the constant function `0` on `Space 0`, as a subset of `Space 1`. -/
theorem graphOn_zero_space_zero :
    graphOn (fun _ : Space 0 => (0 : ℝ)) = {p : Space (0 + 1) | lastCoord p = 0} := by
  ext p
  simp [graphOn, eq_comm]

theorem definable_graphOn_zero_space_zero (S : OMinStructure) :
    S.Definable (0 + 1) (graphOn (fun _ : Space 0 => (0 : ℝ))) := by
  rw [graphOn_zero_space_zero]
  exact definable_coord_eq_const (S := S) (Fin.last 0) (0 : ℝ)

/-- **`PiecewiseContinuity S 0` is false**: the partition demanded for the constant function `0`
would have to contain a cell of `Space 0`. -/
theorem not_piecewiseContinuity_zero (S : OMinStructure) : ¬ PiecewiseContinuity S 0 := by
  intro h
  obtain ⟨D, hcell, -, hcov, -⟩ := h (fun _ : Space 0 => (0 : ℝ))
    (definable_graphOn_zero_space_zero S)
  obtain ⟨C, hC, -⟩ := hcov (fun i => i.elim0)
  obtain ⟨d, hd⟩ := hcell C hC
  exact isCell_zero_false (S := S) hd

/-! ## 2. The all-`m` forms are uninhabited -/

/-- **`∀ m, RefinedBase S m` is uninhabited** — the hypothesis of `Capstone.lean`'s
`theorem36Hypothesis_of_uniformFiniteness`, `h313_of_uniformFiniteness` and
`lemma_4_1_of_uniformFiniteness`. -/
theorem not_forall_refinedBase (S : OMinStructure) : ¬ (∀ m : ℕ, RefinedBase S m) :=
  fun h => not_refinedBase_zero S (h 0)

/-- **`∀ m, RefinedCD S m` is uninhabited** — the hypothesis `hCD` of an earlier draft's
`hasUniformFiniteness_all_of_dense_normal` (not kept in the repository). -/
theorem not_forall_refinedCD (S : OMinStructure) : ¬ (∀ m : ℕ, RefinedCD S m) :=
  fun h => not_refinedCD_zero S (h 0)

/-- **`∀ m, PiecewiseContinuity S m` is uninhabited.** -/
theorem not_forall_piecewiseContinuity (S : OMinStructure) :
    ¬ (∀ m : ℕ, PiecewiseContinuity S m) :=
  fun h => not_piecewiseContinuity_zero S (h 0)

/-- **`∀ m, CellDecompositionFam S m` is uninhabited.** -/
theorem not_forall_cellDecompositionFam (S : OMinStructure) :
    ¬ (∀ m : ℕ, CellDecompositionFam S m) :=
  fun h => not_cellDecompositionFam_zero S (h 0)

/-! ## 3. What *is* true at level `0`

`UF_0` is in the tree.  The open-subset-continuity clause survives at `0` because it
existentially produces an open subset, and every nonempty subset of the one-point space `Space 0`
is everything: no cell is involved. -/

/-- **`OpenSubsetContinuityOC S 0`** — the `m = 0` instance of open-subset continuity, which unlike
the cell-partition clauses is not false: `Space 0` is a point, so `V := univ` works and every
function on `Space 0` is continuous. -/
theorem openSubsetContinuityOC_zero (S : OMinStructure) : OpenSubsetContinuityOC S 0 := by
  intro U f hU hf hUo hUne
  obtain ⟨x₀, hx₀⟩ := hUne
  have hsub : ∀ a b : Space 0, a = b := fun a b => by funext i; exact i.elim0
  refine ⟨U, subset_rfl, hU, hUo, ⟨x₀, hx₀⟩, ?_⟩
  have hconst : f = fun _ => f x₀ := by
    funext y
    exact congrArg f (hsub y x₀)
  rw [hconst]
  exact continuousOn_const

end
end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.not_refinedBase_zero
#print axioms CountingOMinimal.not_refinedCD_zero
#print axioms CountingOMinimal.not_cellDecomposition_zero
#print axioms CountingOMinimal.not_cellDecompositionFam_zero
#print axioms CountingOMinimal.not_piecewiseContinuity_zero
#print axioms CountingOMinimal.not_forall_refinedBase
#print axioms CountingOMinimal.not_forall_refinedCD
#print axioms CountingOMinimal.not_forall_piecewiseContinuity
#print axioms CountingOMinimal.not_forall_cellDecompositionFam
#print axioms CountingOMinimal.openSubsetContinuityOC_zero
