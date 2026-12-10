/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import Mathlib
import CountingOMinimal.Davenport.Defs
import CountingOMinimal.Basic
import CountingOMinimal.Section2.Chain
import CountingOMinimal.Section4
import CountingOMinimal.Section6.Unconditional

/-!
# §7 of Barroero--Widmer: the closed-fibre case of Theorem 1.3, over an arbitrary o-minimal
structure

§7's first paragraph is the special case of Theorem 1.3 in which the fibres `Z_T` are closed (so,
being bounded, compact).  In the paper this is where Lemma 4.1 is applied: it gives one Davenport
constant `M_Z` for every `T` and every endomorphism `Ψ`, so that Lemma 2.1 (the lattice-point
count) applies uniformly in `T` and in `Λ`; Proposition 6.1 then bounds `V'_j` by `B_Z · V_j`, and
Lemmas 2.2 and 2.4 turn the `V_j` of a basis-parallelepiped into the `V_j` of `Z_T` with the
`2^j/B_j` constants.  The numerical assembly is `Section2/Chain.lean`'s
`exists_uniform_mainSum_bound`.

This file proves that case for a family definable in an **arbitrary** `OMinStructure` — nothing is
assumed about `S` beyond Definition 1.2 — so it applies verbatim to the paper's o-minimal setting
and to the semialgebraic one.  The family is *not* required to be `IsSemialgebraic`.

Statement: `CountingOMinimal.theorem_1_3_closed_fibres_ominimal`
(`Section7.lean`'s `theorem_1_3_closed_fibres` is the same statement with `IsSemialgebraic` in
place of `S.IsDefinableFamily`).

Provenance: swarm `smxg8y5j6`, member m6; recompiled and axiom-checked by the coordinator
(`[propext, Classical.choice, Quot.sound]`).
-/

noncomputable section

open MeasureTheory Set Module
open scoped BigOperators

namespace CountingOMinimal

/-- The closed-fibre case of Theorem 1.3, for a family definable in an arbitrary
o-minimal structure.  The constant is independent of both the lattice and the parameter. -/
theorem theorem_1_3_closed_fibres_ominimal {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (S : OMinStructure) (Z : Set (Space (m + n))) (hZ : S.IsDefinableFamily Z)
    (hbdd : BoundedFibers Z) (hcl : ∀ T : Space m, closure (fiber Z T) = fiber Z T) :
    ∃ c : ℝ, ∀ (Λ : Lattice n) (T : Space m),
      |(Λ.count (fiber Z T) : ℝ) - volume.real (fiber Z T) / Λ.covol| ≤
        c * mainSum Λ (fiber Z T) := by
  classical
  obtain ⟨M, hM⟩ := Statement.lemma_4_1 S Z hZ

  -- Proposition 6.1, with its constants collected into one function.
  let B₀ : ℕ → ℝ := fun j =>
    if hjn : j ≤ n - 1 then
      Classical.choose (proposition_6_1_unconditional S m n j Z hZ hbdd hjn)
    else 0
  have hB₀_nonneg : ∀ j : ℕ, j < n → 0 ≤ B₀ j := by
    intro j hj
    have hjn : j ≤ n - 1 := by omega
    simp only [B₀, hjn, ↓reduceDIte]
    exact (Classical.choose_spec
      (proposition_6_1_unconditional S m n j Z hZ hbdd hjn)).1
  have hB₀ : ∀ (T : Space m) (j : ℕ), j < n →
      V' n (fiber Z T) j ≤ B₀ j * V n (fiber Z T) j := by
    intro T j hj
    have hjn : j ≤ n - 1 := by omega
    simp only [B₀, hjn, ↓reduceDIte]
    have h := (Classical.choose_spec
      (proposition_6_1_unconditional S m n j Z hZ hbdd hjn)).2 T
    simpa only [hcl T] using h

  let B : ℝ := ∑ j ∈ Finset.range n, B₀ j
  have hB_nonneg : 0 ≤ B := by
    exact Finset.sum_nonneg fun j hj => hB₀_nonneg j (Finset.mem_range.mp hj)
  have hB : ∀ (T : Space m) (j : ℕ), j < n →
      V' n (fiber Z T) j ≤ B * V n (fiber Z T) j := by
    intro T j hj
    have hjB : B₀ j ≤ B := by
      dsimp only [B]
      exact Finset.single_le_sum
        (fun k hk => hB₀_nonneg k (Finset.mem_range.mp hk)) (Finset.mem_range.mpr hj)
    exact (hB₀ T j hj).trans
      (mul_le_mul_of_nonneg_right hjB (Statement.V_nonneg (fiber Z T) j))

  have hDcpt : ∀ T : Space m, IsCompact (fiber Z T) := by
    intro T
    rw [Metric.isCompact_iff_isClosed_bounded]
    exact ⟨closure_eq_iff_isClosed.mp (hcl T), hbdd T⟩

  -- Lemma 2.4, with its constants collected into one function.
  let c : ℕ → ℝ := fun j =>
    if h : 1 ≤ j ∧ j < n then Classical.choose (Statement.lemma_2_4 (n := n) j h.1 h.2)
    else 1
  have hcpos : ∀ j, 0 < c j := by
    intro j
    by_cases h : 1 ≤ j ∧ j < n
    · simp only [c, h, ↓reduceDIte]
      exact (Classical.choose_spec (Statement.lemma_2_4 (n := n) j h.1 h.2)).1
    · simp only [c, h, ↓reduceDIte]
      norm_num
  have hL24 : ∀ j : ℕ, 1 ≤ j → j < n → ∀ (T : Space m) (Λ : Lattice n)
      (b : Basis (Fin n) ℝ (Space n)),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) →
      (∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i) →
      IsCompact (fiber Z T) → ∀ I : Finset (Fin n), I.card = j →
        Statement.volDI b (fiber Z T) I ≤ c j * V' n (fiber Z T) j := by
    intro j hj hjn T Λ b hΛ hCass hD I hI
    have hc : c j = Classical.choose (Statement.lemma_2_4 (n := n) j hj hjn) := by
      simp only [c, hj, hjn, and_self, ↓reduceDIte]
    rw [hc]
    exact (Classical.choose_spec (Statement.lemma_2_4 (n := n) j hj hjn)).2
      Λ b hΛ hCass (fiber Z T) hD I hI

  obtain ⟨C, hC_nonneg, hC⟩ := Statement.exists_uniform_mainSum_bound
    M (fun T : Space m => fiber Z T) hDcpt c hcpos B hB_nonneg
    (fun T Λ b hΛ hD hDavenport =>
      Statement.lemma_2_1 Λ b hΛ M (fiber Z T) hD hDavenport)
    (fun T Λ b hΛ hCass hD j hj hjn =>
      Statement.lemma_2_2 Λ b hΛ hCass (fiber Z T) hD j hj hjn)
    hL24 hB Statement.exists_cassels_basis
    (fun T Λ b hΛ => hM T (b.equivFun : Space n →ₗ[ℝ] Space n))
  exact ⟨C, hC⟩

end CountingOMinimal

#print axioms CountingOMinimal.theorem_1_3_closed_fibres_ominimal
