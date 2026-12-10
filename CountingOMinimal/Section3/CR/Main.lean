/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Lemma 4: the strong induction, and Lemma 4.1 with no hypotheses

Part of the cell-preservation / `CellRefine` chain of `docs/plan.md` §5o-octies;
swarm `smxdhmcy3` member `m4` (lemmas 2 and 3).
-/
import CountingOMinimal.Section3.Regress2
import CountingOMinimal.Section3.ContinuityDim
import CountingOMinimal.Section4.Uniform
import CountingOMinimal.Section3.CR.Close

open Set Function
open scoped Topology

namespace CountingOMinimal
noncomputable section
variable {S : OMinStructure}

/-! ## 1. S4: the good locus is definable, from the tree's bad locus

`GFD.badLocus A = {x | ∃ t, snocPt x t ∈ nonNormalRel A}` is definable
(`GFD.definable_badLocus`), and its complement *is* the good locus (`GFD.not_bad_iff`). -/

theorem definable_goodLocus_normalHeightG {m : ℕ} {B : Set (Space (m + 1))}
    (hB : S.Definable (m + 1) B) :
    S.Definable m {x : Space m | ∀ t ∈ Icc (-1 : ℝ) 1, GFD.NormalHeightG B x t} := by
  have hcomp : S.Definable m (GFD.badLocus B)ᶜ :=
    S.definable_compl m (GFD.definable_badLocus S hB)
  have hset : (GFD.badLocus B)ᶜ = {x : Space m | ∀ t ∈ Icc (-1 : ℝ) 1, GFD.NormalHeightG B x t} := by
    ext x
    exact GFD.not_bad_iff
  rwa [hset] at hcomp

/-! ## 2. The level-local uniform-finiteness step, S4 discharged

The tree's `hasUniformFiniteness_of_chainStep` asks for `OC_m`, the definability of the good locus
at `m`, a single-set cell decomposition at `m` and `UF` at all smaller levels.  Section 1 removes
the second hypothesis, so the step depends on the *previous* levels only. -/

theorem hasUniformFiniteness_of_oc_cd {m : ℕ} (hoc : OpenSubsetContinuityOC S m)
    (hcd : CellDecomposition S m) (hlower : ∀ d, d < m → HasUniformFiniteness S d) :
    HasUniformFiniteness S m :=
  hasUniformFiniteness_of_chainStep (S := S) m hoc
    (fun {_B} hB => definable_goodLocus_normalHeightG (S := S) hB) hcd hlower

/-! ## 3. The simultaneous induction -/

/-- `P k`: cell decomposition, open-subset continuity, piecewise continuity and uniform finiteness
at level `k`.  All four are needed: `UF_k` is the input of the `k → k+1` cell-decomposition step,
`PC_k` is the input of the `k → k+1` refined-base step, and `PC_{k+1}` is the input of `CellRefine`
at every higher level. -/
def P (S : OMinStructure) (k : ℕ) : Prop :=
  CellDecomposition S k ∧ OpenSubsetContinuityOC S k ∧ PiecewiseContinuity S k ∧
    HasUniformFiniteness S k

theorem P_one : P S 1 :=
  ⟨cellDecomposition_of_piecewiseContinuity (S := S) piecewiseContinuity_one,
   openSubsetContinuityOC_one_via_step S, piecewiseContinuity_one, hasUniformFiniteness_one⟩

/-- **The induction: `P k` at every positive level.**  Strong induction; the step from `P j` to
`P (j+1)` cites only level `j`, level `j+1` and lemma 3 at level `j+1` (which needs `PC_d` for
`d ≤ j`). -/
theorem P_all_pos : ∀ k : ℕ, 1 ≤ k → P S k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rcases Nat.lt_or_ge k 2 with hlt | hge
    · -- `k = 1`
      have hk1 : k = 1 := by omega
      rw [hk1]
      exact P_one
    · -- `k = j + 1` with `j ≥ 1`: everything at level `k` comes from level `j`
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hj : 1 ≤ j := by omega
      have hprev : P S j := ih j (by omega) hj
      have hCDprev : CellDecomposition S j := hprev.1
      have hOCprev : OpenSubsetContinuityOC S j := hprev.2.1
      have hPCprev : PiecewiseContinuity S j := hprev.2.2.1
      have hUFprev : HasUniformFiniteness S j := hprev.2.2.2
      -- (1) `RefinedBase j` from `PC_j` (FamAdapt)
      have hRB : RefinedBase S j := refinedBase_of_piecewiseContinuity hPCprev
      -- (2) `CD_{j+1}` from `RefinedBase j` and `UF_j` (CellDecomp3)
      have hCD : CellDecomposition S (j + 1) := fun A hA =>
        cellDecomposition_succ_of_uniformFiniteness_all (S := S) (m := j) hRB hUFprev hA
      -- (3) `OC_{j+1}` from `OC_j` and `CD_{j+1}` (OCStep)
      have hOC : OpenSubsetContinuityOC S (j + 1) := openSubsetContinuityOC_succ hOCprev hCD
      -- (4) `CellRefine (j+1)` from lemma 3, using `PC_d` for `1 ≤ d < j+1`
      have href : CellRefine S (j + 1) :=
        cellRefine_of_pc_lt_all (S := S) (n := j + 1)
          (fun d' h1 h2 => (ih d' (by omega) h1).2.2.1)
      -- (5) `PC_{j+1}` from `CD_{j+1}`, `OC_{j+1}` and `CellRefine (j+1)` (PCStep)
      have hPC : PiecewiseContinuity S (j + 1) :=
        piecewiseContinuity_of_cellRefine hCD hOC href
      -- (6) `UF_{j+1}` from `OC_{j+1}`, `CD_{j+1}` and `UF_{≤j}` (Section 2)
      have hUF : HasUniformFiniteness S (j + 1) := by
        refine hasUniformFiniteness_of_oc_cd hOC hCD (fun d hd => ?_)
        rcases Nat.eq_zero_or_pos d with h0 | hpos
        · subst h0; exact hasUniformFiniteness_zero
        · exact (ih d (by omega) hpos).2.2.2
      exact ⟨hCD, hOC, hPC, hUF⟩

/-! ## 4. The targets -/

/-- **THE TARGET**: piecewise continuity at every positive level, no hypotheses. -/
theorem piecewiseContinuity_succ_unconditional : ∀ m : ℕ, PiecewiseContinuity S (m + 1) :=
  fun m => (P_all_pos (m + 1) (by omega)).2.2.1

/-- Uniform finiteness at every level (`UF_0` is the tree's `hasUniformFiniteness_zero`). -/
theorem hasUniformFiniteness_all_unconditional : ∀ m : ℕ, HasUniformFiniteness S m := by
  intro m
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0; exact hasUniformFiniteness_zero
  · exact (P_all_pos m hpos).2.2.2

/-- Cell decomposition (Theorem 3.6) at every positive level, no hypotheses. -/
theorem cellDecomposition_pos_unconditional : ∀ k : ℕ, 1 ≤ k → CellDecomposition S k :=
  fun k hk => (P_all_pos k hk).1

/-- Open-subset continuity (Coste's Exercise 2.13) at every positive level, no hypotheses. -/
theorem openSubsetContinuityOC_pos_unconditional :
    ∀ k : ℕ, 1 ≤ k → OpenSubsetContinuityOC S k :=
  fun k hk => (P_all_pos k hk).2.1

/-- **Theorem 3.6 in every dimension**, no hypotheses. -/
theorem theorem36Hypothesis_unconditional : Theorem36Hypothesis S :=
  theorem36Hypothesis_of_piecewiseContinuity_succ (S := S) piecewiseContinuity_succ_unconditional

/-- **Lemma 4.1** (Barroero--Widmer, §4), no hypotheses beyond the definable family: the Davenport
constant is uniform in `T` and in the endomorphism `Ψ`. -/
theorem lemma_4_1_unconditional {m n : ℕ} (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) :
    ∃ M : ℕ, ∀ (T : Space m) (Ψ : Space n →ₗ[ℝ] Space n),
      IsDavenportConstant M (Ψ '' fiber Z T) :=
  lemma_4_1_of_piecewiseContinuity_succ (S := S) Z hZ piecewiseContinuity_succ_unconditional

/-- **Lemma 4.1 along the independent §4 route**: from `∀ k, HasUniformFiniteness S k` alone
(`Section4/Uniform.lean`, `lemma_4_1_of_uniformFiniteness_alone`), which uses no cell decomposition.  This
is a cross-check of `lemma_4_1_unconditional` against a second, independent proof. -/
theorem lemma_4_1_via_uniformFiniteness {m n : ℕ} (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) :
    ∃ M : ℕ, ∀ (T : Space m) (Ψ : Space n →ₗ[ℝ] Space n),
      IsDavenportConstant M (Ψ '' fiber Z T) :=
  lemma_4_1_of_uniformFiniteness_alone (S := S) Z hZ hasUniformFiniteness_all_unconditional

/-! ## 5. Cross-checks: the derived statements are the tree's own low-level theorems

The induction starts at `k = 1`, so `CD_2`, `OC_2`, `PC_2`, `UF_2`, `CD_3`, `OC_3`, `PC_3` are
*derived* here, not assumed.  The tree proves several of them independently; the two lists below
are the same propositions, so the induction agrees with every independent value the tree has. -/

example : PiecewiseContinuity S 2 := piecewiseContinuity_succ_unconditional 1
example : HasUniformFiniteness S 2 := hasUniformFiniteness_all_unconditional 2
example : CellDecomposition S 3 := cellDecomposition_pos_unconditional 3 (by omega)
example : OpenSubsetContinuityOC S 3 := openSubsetContinuityOC_pos_unconditional 3 (by omega)
example : ∀ k : ℕ, 1 ≤ k → CellDecomposition S k := cellDecomposition_pos_unconditional
example : ∀ k : ℕ, 1 ≤ k → OpenSubsetContinuityOC S k := openSubsetContinuityOC_pos_unconditional

example : PiecewiseContinuity S 2 := piecewiseContinuity_two_free
example : HasUniformFiniteness S 2 := hasUniformFiniteness_two_free
example : CellDecomposition S 3 := cellDecomposition_three S
example : OpenSubsetContinuityOC S 3 := openSubsetContinuityOC_three S

/-- `lemma_4_1` in exactly the shape of the statement layer
(`CountingOMinimal/Section4.lean`, `CountingOMinimal.Statement.lemma_4_1`), with no
`hcd`/`hoc` hypotheses. -/
example {m n : ℕ} (S : OMinStructure) (Z : Set (Space (m + n))) (hZ : S.IsDefinableFamily Z) :
    ∃ M : ℕ, ∀ (T : Space m) (Ψ : Space n →ₗ[ℝ] Space n),
      IsDavenportConstant M (Ψ '' fiber Z T) :=
  lemma_4_1_unconditional (S := S) Z hZ

/-- Theorem 3.6 in the shape of the statement layer, (`∀ n ≥ 1`, every definable set has an
adapted cell partition). -/
example {n : ℕ} (hn : 0 < n) {A : Set (Space n)} (hA : S.IsDefinable n A) :
    ∃ D : Finset (Set (Space n)), IsCellPartitionAdapted S n D A :=
  cellDecomposition_pos_unconditional n hn A hA

end
end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.definable_goodLocus_normalHeightG
#print axioms CountingOMinimal.hasUniformFiniteness_of_oc_cd
#print axioms CountingOMinimal.P_one
#print axioms CountingOMinimal.P_all_pos
#print axioms CountingOMinimal.piecewiseContinuity_succ_unconditional
#print axioms CountingOMinimal.hasUniformFiniteness_all_unconditional
#print axioms CountingOMinimal.cellDecomposition_pos_unconditional
#print axioms CountingOMinimal.openSubsetContinuityOC_pos_unconditional
#print axioms CountingOMinimal.theorem36Hypothesis_unconditional
#print axioms CountingOMinimal.lemma_4_1_unconditional
#print axioms CountingOMinimal.lemma_4_1_via_uniformFiniteness
