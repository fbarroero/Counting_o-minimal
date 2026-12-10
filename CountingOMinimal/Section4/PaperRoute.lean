/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import Mathlib
import CountingOMinimal.Basic
import CountingOMinimal.Section3
import CountingOMinimal.Section4.Reduction

/-!
# §4 of Barroero--Widmer: Lemma 4.1 by the paper's own route

The paper proves Lemma 4.1 from Corollary 3.13 (`n = 1`): the fibre bound of Corollary 3.13 gives
Davenport's condition on every line section, and the lines through a point give the uniform
Davenport constant.  `Section4/Reduction.lean` carries that argument as `lemma_4_1_proof`, with the
component bound of Corollary 3.13 as an explicit hypothesis `h313`; this file discharges it from
the statement layer's `corollary_3_13`, which is now proved.

This module exists separately because the discharge is the one place that needs the §3 **statement**
file, and `Section3.lean` imports §3's proofs, some of which import `Section4/Reduction.lean`.
Keeping the discharge here keeps both files acyclic.  The published route to Lemma 4.1 itself is
`lemma_4_1_unconditional` (`Section3/CR/Main.lean`), which does not go through Corollary 3.13.
-/

noncomputable section

open Set Function
open scoped BigOperators

namespace CountingOMinimal

/-- `lemma_4_1_proof` with the remaining §3 hypothesis discharged from the assumed §3 statement
layer: this is the paper's Lemma 4.1 itself, conditional only on `corollary_3_13` (still
`sorry`-ed in `Section3.lean`), hence with `sorryAx` in its axiom print.  Lemma 3.1 (iv)
is no longer cited: it is proved. -/
theorem lemma_4_1_of_section3 {m n : ℕ} (S : OMinStructure) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) :
    ∃ M : ℕ, ∀ (T : Space m) (Ψ : Space n →ₗ[ℝ] Space n),
      IsDavenportConstant M (Ψ '' fiber Z T) :=
  lemma_4_1_proof S Z hZ
    (fun {k} W hW => by
      obtain ⟨M, hM⟩ := corollary_3_13 (S := S) (m := k) (n := 1) (by norm_num) hW
      exact ⟨M, fun a => (hM a).2⟩)



end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.lemma_4_1_of_section3
