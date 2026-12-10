/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Lemmas 2 and 3, and Lemma 4.1 modulo `CD`/`OC`

Part of the cell-preservation / `CellRefine` chain of `docs/plan.md` §5o-octies;
swarm `smxdhmcy3` member `m4` (lemmas 2 and 3).
-/
import CountingOMinimal.Section3.CR.IvlStep
import CountingOMinimal.Section3.CR.M4Compose

open Set Function Filter Topology
namespace CountingOMinimal
noncomputable section
variable {S : OMinStructure}

/-- **Lemma 2 of the four**: every cell of `S` carries a chart which is definable and which sends
cells of `Space d` to cells of `Space n`.  No hypotheses. -/
theorem IsCell.isCellImg : ∀ {n d : ℕ} {C : Set (Space n)}, IsCell S n C d → IsCellImg S n d C :=
  IsCell.isCellImg_of (fun hab => hinterval_isCellImg hab)
    (fun hf hgr ih => hgraph_isCellImg hf hgr ih)
    (fun hf hg hfd hgd hfg ih => ivl_isCellImg hf hg hfd hgd hfg ih)

/-- **Lemma 2 of the four**, in m1's `PreservesCells` form. -/
theorem lemma_2_cell_preservation :
    ∀ {n d : ℕ} {C : Set (Space n)}, IsCell S n C d →
      ∃ c : CellChart n d C, S.Definable (d + n) (graphOf c.φ) ∧ PreservesCells S c := by
  intro n d C hC
  obtain ⟨c, hd, hp⟩ := IsCell.isCellImg hC
  exact ⟨c, hd, hp⟩

/-- **Lemma 3 of the four**: `CellRefine S n` from piecewise continuity at the positive levels
strictly below `n` (`PiecewiseContinuity S 0` is false, see `LevelZero.lean`; the cells of
index `0` are handled directly by `cellRefine_of_pc_lt`).  No hypotheses. -/
theorem cellRefine_of_pc_lt_all {n : ℕ}
    (h : ∀ d' : ℕ, 1 ≤ d' → d' < n → PiecewiseContinuity S d') : CellRefine S n :=
  CountingOMinimal.cellRefine_of_pc_lt (fun hC => IsCell.isCellImg hC) h

/-- **Piecewise continuity at every positive level**, from the tree's cell decomposition and
open-subset continuity at every positive level (those are `CD_n`/`OC_n`, unconditional in the
tree at `n ≤ 3` only; at general `n` the tree derives them from `PiecewiseContinuity S n`, which
is the other direction of the known cycle, so they enter as hypotheses here). -/
theorem piecewiseContinuity_all
    (hcd : ∀ k : ℕ, 1 ≤ k → CellDecomposition S k)
    (hoc : ∀ k : ℕ, 1 ≤ k → OpenSubsetContinuityOC S k) :
    ∀ n : ℕ, 1 ≤ n → PiecewiseContinuity S n :=
  piecewiseContinuity_all_of_cd_oc hcd hoc (fun hC => IsCell.isCellImg hC)

/-- The same in the form the downstream chain consumes. -/
theorem piecewiseContinuity_succ_all
    (hcd : ∀ k : ℕ, 1 ≤ k → CellDecomposition S k)
    (hoc : ∀ k : ℕ, 1 ≤ k → OpenSubsetContinuityOC S k) :
    ∀ m : ℕ, PiecewiseContinuity S (m + 1) :=
  fun m => piecewiseContinuity_all hcd hoc (m + 1) (by omega)

/-- **Theorem 3.6** in every dimension. -/
theorem theorem36Hypothesis
    (hcd : ∀ k : ℕ, 1 ≤ k → CellDecomposition S k)
    (hoc : ∀ k : ℕ, 1 ≤ k → OpenSubsetContinuityOC S k) : Theorem36Hypothesis S :=
  theorem36Hypothesis_of_piecewiseContinuity_succ (piecewiseContinuity_succ_all hcd hoc)

/-- **Lemma 4.1** (Barroero--Widmer, §4). -/
theorem lemma_4_1
    (hcd : ∀ k : ℕ, 1 ≤ k → CellDecomposition S k)
    (hoc : ∀ k : ℕ, 1 ≤ k → OpenSubsetContinuityOC S k)
    {m n : ℕ} (Z : Set (Space (m + n))) (hZ : S.IsDefinableFamily Z) :
    ∃ M : ℕ, ∀ (T : Space m) (Ψ : Space n →ₗ[ℝ] Space n),
      IsDavenportConstant M (Ψ '' fiber Z T) :=
  lemma_4_1_of_piecewiseContinuity_succ Z hZ (piecewiseContinuity_succ_all hcd hoc)

end
end CountingOMinimal

#print axioms CountingOMinimal.IsCell.isCellImg
#print axioms CountingOMinimal.lemma_2_cell_preservation
#print axioms CountingOMinimal.cellRefine_of_pc_lt_all
#print axioms CountingOMinimal.piecewiseContinuity_all
#print axioms CountingOMinimal.theorem36Hypothesis
#print axioms CountingOMinimal.lemma_4_1
