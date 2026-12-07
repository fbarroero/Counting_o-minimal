/-
Copyright: TBD (the repository has no licence or copyright holder yet).
-/
import Mathlib
import CountingOMinimal.Davenport.Defs
import CountingOMinimal.Davenport.Main
import CountingOMinimal.Statement.Basic
import CountingOMinimal.Section3.CR.Main

/-!
# Section 4 of Barroero–Widmer: the paper's Lemma 4.1, proved

§4 of the paper contains the unnumbered definition "`h` is a Davenport constant for `D`" and
Lemma 4.1, and nothing else.

* The definition is `CountingOMinimal.IsDavenportConstant` in `Statement/Basic.lean`: it is the
  paper's conditions (1) and (2) of Theorem 1.1, i.e. `Davenport.Conditions`, whose equivalence
  with the literal pair of conditions is `Davenport.Conditions.iff_pair`.
* Lemma 4.1 is the theorem below, in the paper's quantifier order `∃ M, ∀ T, ∀ Ψ`.

Following the convention of `Statement/Section2.lean`, this file states the paper's claim and
imports its proof rather than carrying a `sorry`: the proof is
`CountingOMinimal.lemma_4_1_unconditional` (`Section3/CR/Main.lean`), which has no hypotheses
beyond the definable family.  There is a second, independent proof that does not use cell
decomposition at all — `CountingOMinimal.lemma_4_1_of_uniformFiniteness_alone`
(`Section4Uniform.lean`), from uniform finiteness of finite fibres alone — and a third from
`Theorem36Hypothesis` (`Section3/Corollary313.lean`).  All three have the same statement and the
same clean axiom print.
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
