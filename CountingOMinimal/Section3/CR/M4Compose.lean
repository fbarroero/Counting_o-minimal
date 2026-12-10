/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Composition of the `ivl` and `graph` steps

Part of the cell-preservation / `CellRefine` chain of `docs/plan.md` §5o-octies;
swarm `smxdhmcy3` member `m4` (lemmas 2 and 3).
-/
import CountingOMinimal.Section3.CR.M1Bridge
import CountingOMinimal.Section3.CR.M4Bridge
import CountingOMinimal.Section3.CR.GraphCase

open Set Function Filter Topology
namespace CountingOMinimal
noncomputable section
variable {S : OMinStructure}

/-! ## 1. The `interval` step (m1's chart), in m4's `IsCellImg` shape -/

theorem hinterval_isCellImg {a b : EReal} (hab : a < b) :
    IsCellImg S 1 1 {x : Space 1 | a < (x 0 : EReal) ∧ (x 0 : EReal) < b} :=
  ⟨intervalChart a b hab, intervalChart_definable a b hab, intervalChart_preserves a b hab⟩

/-! ## 2. The `graph` step (this member's chart), in m4's `IsCellImg` shape -/

theorem hgraph_isCellImg {n d : ℕ} {X : Set (Space n)} {f : Space n → ℝ}
    (hf : ContinuousOn f X)
    (hgr : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)})
    (ih : IsCellImg S n d X) :
    IsCellImg S (n + 1) d {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)} := by
  obtain ⟨c', hd, hp⟩ := ih
  obtain ⟨c, hdef, hpres⟩ := graph_step f c' hf hgr hd hp
  exact ⟨c, hdef, hpres⟩

/-- The `ivl` step in m4's `IsCellImg` shape: the single hypothesis that remains. -/
abbrev IvlStepImg (S : OMinStructure) : Prop :=
  ∀ {n d : ℕ} {X : Set (Space n)} {f g : Space n → EReal},
    (hf : ContinuousOn f X) → (hg : ContinuousOn g X) →
    (hfd : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
      f (init p) = (lastCoord p : EReal)}) →
    (hgd : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
      g (init p) = (lastCoord p : EReal)}) →
    (hfg : ∀ x ∈ X, f x < g x) →
    IsCellImg S n d X →
    IsCellImg S (n + 1) (d + 1) {p : Space (n + 1) | init p ∈ X ∧
      f (init p) < (lastCoord p : EReal) ∧ (lastCoord p : EReal) < g (init p)}

/-! ## 3. Lemma 2 modulo `ivl`, and lemma 3 on top of it -/

/-- **Lemma 2 of the four, modulo the `ivl` constructor.** -/
theorem IsCell.isCellImg_of_ivl (hivl : IvlStepImg S) :
    ∀ {n d : ℕ} {C : Set (Space n)}, IsCell S n C d → IsCellImg S n d C :=
  IsCell.isCellImg_of (fun hab => hinterval_isCellImg hab)
    (fun hf hgr ih => hgraph_isCellImg hf hgr ih) hivl

/-- **Lemma 2 at a fixed level**, in the `CellChartImage` shape of m4's lemma 3. -/
theorem cellChartImage_of_ivl (hivl : IvlStepImg S) (n : ℕ) : CellChartImage S n :=
  fun hC => IsCell.isCellImg_of_ivl hivl hC

/-- **Lemma 3 of the four**, modulo the `ivl` constructor: `CellRefine S n` from piecewise
continuity at the positive levels below `n`. -/
theorem cellRefine_of_pc_lt_of_ivl (hivl : IvlStepImg S) {n : ℕ}
    (h : ∀ d', 1 ≤ d' → d' < n → PiecewiseContinuity S d') : CellRefine S n :=
  cellRefine_of_pc_lt (cellChartImage_of_ivl hivl n) h

/-- **Piecewise continuity at every positive level**, modulo the `ivl` constructor and the tree's
cell decomposition and open-subset continuity at every positive level.  (`CD_n` is unconditional
in the tree at `n = 1, 2, 3` only; at general `n` the tree derives it from `PiecewiseContinuity S n`
through `CellDecompositionFam`/`RefinedBase`, which is the other direction of the cycle, so it is
taken as an input here — exactly as m4's `piecewiseContinuity_all_of_cd_oc` does.) -/
theorem piecewiseContinuity_all_of_ivl (hivl : IvlStepImg S)
    (hcd : ∀ k : ℕ, 1 ≤ k → CellDecomposition S k)
    (hoc : ∀ k : ℕ, 1 ≤ k → OpenSubsetContinuityOC S k) :
    ∀ n : ℕ, 1 ≤ n → PiecewiseContinuity S n :=
  piecewiseContinuity_all_of_cd_oc hcd hoc (fun hC => IsCell.isCellImg_of_ivl hivl hC)

/-- **Theorem 3.6 in every dimension**, modulo the `ivl` constructor of lemma 2. -/
theorem theorem36Hypothesis_of_ivl (hivl : IvlStepImg S)
    (hcd : ∀ k : ℕ, 1 ≤ k → CellDecomposition S k)
    (hoc : ∀ k : ℕ, 1 ≤ k → OpenSubsetContinuityOC S k) : Theorem36Hypothesis S :=
  theorem36Hypothesis_of_piecewiseContinuity_succ
    (fun m => piecewiseContinuity_all_of_ivl hivl hcd hoc (m + 1) (by omega))

/-- **Lemma 4.1** (Barroero--Widmer, §4), modulo the `ivl` constructor of lemma 2. -/
theorem lemma_4_1_of_ivl (hivl : IvlStepImg S)
    (hcd : ∀ k : ℕ, 1 ≤ k → CellDecomposition S k)
    (hoc : ∀ k : ℕ, 1 ≤ k → OpenSubsetContinuityOC S k)
    {m n : ℕ} (Z : Set (Space (m + n))) (hZ : S.IsDefinableFamily Z) :
    ∃ M : ℕ, ∀ (T : Space m) (Ψ : Space n →ₗ[ℝ] Space n),
      IsDavenportConstant M (Ψ '' fiber Z T) :=
  lemma_4_1_of_piecewiseContinuity_succ Z hZ
    (fun k => piecewiseContinuity_all_of_ivl hivl hcd hoc (k + 1) (by omega))

end
end CountingOMinimal

#print axioms CountingOMinimal.hinterval_isCellImg
#print axioms CountingOMinimal.hgraph_isCellImg
#print axioms CountingOMinimal.IsCell.isCellImg_of_ivl
#print axioms CountingOMinimal.cellChartImage_of_ivl
#print axioms CountingOMinimal.cellRefine_of_pc_lt_of_ivl
#print axioms CountingOMinimal.piecewiseContinuity_all_of_ivl
#print axioms CountingOMinimal.theorem36Hypothesis_of_ivl
#print axioms CountingOMinimal.lemma_4_1_of_ivl
