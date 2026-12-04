/-
Copyright: TBD (the repository has no licence or copyright holder yet).
-/
import Mathlib
import CountingOMinimal.Davenport.Defs
import CountingOMinimal.Davenport.Main
import CountingOMinimal.Statement.Basic

/-!
# Section 4 of Barroero–Widmer: statements, against the merged interface

This is the merge-ready form of `Statement/Section4.lean`: it imports the interface file
`CountingOMinimal/Statement/Basic.lean` (direction d1 of the swarm) and states Lemma 4.1 for the
o-minimal structure `S : OMinStructure` of that file, whose `Definable` field is Definition 1.2.

`Statement/Section4.lean` is the self-contained version of the same statement: it elaborates with
nothing but `Mathlib` and `CountingOMinimal.Davenport`, which that file must do while
`Basic.lean` is not yet in the tree; it uses an opaque predicate in place of `S.Definable`.

§4 contains, besides this lemma, only the unnumbered definition "`h` is a Davenport constant for
`D`", which is `CountingOMinimal.IsDavenportConstant` in `Basic.lean` (the paper's conditions (1)
and (2) of Theorem 1.1 are `Davenport.Conditions`, see `Davenport.Conditions.iff_pair`).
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
      IsDavenportConstant M (Ψ '' fiber Z T) := by
  sorry

end

end CountingOMinimal.Statement
