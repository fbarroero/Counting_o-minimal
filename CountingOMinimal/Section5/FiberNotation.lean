/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Basic

/-!
# §5: the multiplicity notation (5.1) and the paper's `a_I`

`fiberCount I A y` is the multiplicity `N(π_I | A, y) = |{x ∈ A : π_I(x) = y}|` of the coordinate
projection, as `ℕ∞` (`0` on the empty fibre, `⊤` on an infinite one), and
`fiberIntegral I A = ∫ N(π_I | A, y) dL^{#I} y` is the paper's `a_I(A)`.

These are the only definitions that were written in `Section5Area.lean` — the §5 statement file —
and moving them here lets the statement file import the *proofs* of its own items (the §5r pattern),
which is what discharges `eq_5_2` (proved in `Section5/Equation52.lean`).
-/
namespace CountingOMinimal

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory

noncomputable section

-- MERGE: interface — new definition of this file (§5, (5.1)): candidate for
-- `Basic.lean`.
/-- **(5.1)**: for `A ⊆ ℝⁿ`, `I ⊆ {1, …, n}` and `y ∈ ℝ^I`, the multiplicity
`N(π_I | A, y) = |{x ∈ A : π_I(x) = y}| = |π_I⁻¹(y) ∩ A|` of the coordinate projection `π_I`
over `y`, as a cardinal number in `ℕ∞` — the paper's `N` is allowed to be infinite, and
`Set.encard` is its honest value (`0` for the empty fiber, `⊤` for an infinite one).  For the
`(H^j, j)`-rectifiable sets of Theorem 5.7, `y ↦ N(π_I|A, y)` is finite almost everywhere
(Federer's theorem, of which Theorem 5.7 is the quantitative form). -/
noncomputable def fiberCount {n : ℕ} (I : Finset (Fin n)) (A : Set (Space n)) (y : I → ℝ) : ℕ∞ :=
  (A ∩ {x | I.restrict x = y}).encard

-- MERGE: interface — new definition of this file (§5, the paper's `a_I`): candidate for
-- `Basic.lean`.
/-- The paper's `a_I(A) = ∫ N(π_I | A, y) dL^j y`: the integral of the multiplicity (5.1) of the
coordinate projection `π_I` against `j`-dimensional Lebesgue measure `L^j`, `j = #I`.  The
integral is taken over `I → ℝ`, which is `ℝ^j`, and is written as a real number exactly as
`volume.real` is: as the `.toReal` of its `ℝ≥0∞` integral.  It is finite for the
`(H^j, j)`-rectifiable sets of Theorem 5.7, so `.toReal` does not lose information there. -/
noncomputable def fiberIntegral {n : ℕ} (I : Finset (Fin n)) (A : Set (Space n)) : ℝ :=
  (∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞) ∂volume).toReal

end
end CountingOMinimal
