/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import Mathlib
import CountingOMinimal.Davenport.Defs
import CountingOMinimal.Davenport.Main
import CountingOMinimal.Basic
import CountingOMinimal.Section3.CR.Main

/-!
# Section 4 of Barroero–Widmer: the paper's Lemma 4.1, proved

§4 of the paper contains the unnumbered definition "`h` is a Davenport constant for `D`" and
Lemma 4.1, and nothing else.

* The definition is `CountingOMinimal.IsDavenportConstant` in `Basic.lean`: it is the
  paper's conditions (1) and (2) of Theorem 1.1, i.e. `Davenport.Conditions`, whose equivalence
  with the literal pair of conditions is `Davenport.Conditions.iff_pair`.
* Lemma 4.1 is the theorem below, in the paper's quantifier order `∃ M, ∀ T, ∀ Ψ`.

Following the convention of `Section2.lean`, this file states the paper's claim and
imports its proof rather than carrying a `sorry`: the proof is
`CountingOMinimal.lemma_4_1_unconditional` (`Section3/CR/Main.lean`), which has no hypotheses
beyond the definable family.

The §4 proofs themselves are in `CountingOMinimal/Section4/`, and `lake build` compiles both:

* `Section4/Reduction.lean` and `Extras/Alternatives/Section4/PaperRoute.lean` — the paper's own route:
  `lemma_4_1_proof` from the component clause `h313` of Corollary 3.13, and
  `lemma_4_1_of_section3`, which discharges `h313` from the (proved) `corollary_3_13`;
* `Section4/Uniform.lean` — a second, independent proof from uniform finiteness of finite fibres
  alone (`lemma_4_1_of_uniformFiniteness_alone`), with no cell decomposition anywhere, and the
  equivalence `uniformFiniteness_iff_componentBound` showing that no weaker §3 input can give
  Lemma 4.1.

A third route, from `Theorem36Hypothesis`, is `lemma_4_1_of_theorem36` in
`Section3/Corollary313.lean`.  All four have the same statement and the same clean axiom print,
`[propext, Classical.choice, Quot.sound]`.
-/


open MeasureTheory Set Module

namespace CountingOMinimal.Statement

noncomputable section

/-! ## Lemma 4.1 -/

/-- **Lemma 4.1** (Barroero–Widmer).  Let `Z ⊆ ℝ^{m+n}` be a definable family (in the o-minimal
structure `S` of Definition 1.2).  There exists a natural number `M = M_Z`, depending only on `Z`,
such that for every `T ∈ ℝ^m` and every endomorphism `Ψ` of `ℝⁿ` the number `M` is a Davenport
constant for `Ψ(Z_T)`.

The quantifier order is the paper's and is essential: `M` is chosen first and is uniform in `T`
and in `Ψ` — `∃ M, ∀ T, ∀ Ψ`, never `∀ T, ∃ M`.  `M` is a natural number (a number of intervals),
and `Ψ` ranges over *all* linear endomorphisms of `ℝⁿ`, not only the invertible ones. -/
theorem lemma_4_1 {m n : ℕ} (S : OMinStructure) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) :
    ∃ M : ℕ, ∀ (T : Space m) (Ψ : Space n →ₗ[ℝ] Space n),
      IsDavenportConstant M (Ψ '' fiber Z T) :=
  lemma_4_1_unconditional (S := S) Z hZ

end

end CountingOMinimal.Statement

/-! ## Axiom audit -/

#print axioms CountingOMinimal.Statement.lemma_4_1
