/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Basic
import CountingOMinimal.Davenport.Defs

/-!
# §6: the supremum of (6.3), as a definition module

`orthSupH` is the right-hand side of Lemma 6.2's inequality (6.3),
`sup_{φ ∈ O_n(ℝ)} H^j(Z'_{(φ,T)})` read through `·.toReal`.

It lives here rather than in the statement file `Section6.lean`, so that the §6 proof modules can
import it **without** importing the statement file — which is what lets `Section6.lean` import its own
proofs in turn (the §5r pattern), and hence have no `sorry` at all.
-/

namespace CountingOMinimal

open MeasureTheory Set Function

noncomputable section

/-- The right-hand side of Lemma 6.2 (6.3): `sup_{φ ∈ O_n(ℝ)} H^j(Z'_{(φ,T)})`, as a real number, the
supremum being taken over the points `φ` of the **definable** family `Z'` that happen to lie in
`O_n(ℝ)`. -/
def orthSupH {m n : ℕ} (Z' : Set (Space (n * n + m + n))) (j : ℕ) (T : Space m) : ℝ :=
  sSup {t : ℝ | ∃ φ : End n, φ ∈ orthogonalGroup n ∧ t = (H n j (fiber Z' (pair φ T))).toReal}

end

end CountingOMinimal
