/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import Mathlib
import CountingOMinimal.Section2.MinkowskiSharp

/-!
# Minkowski's second theorem in `∃ N₀` form, from the sharp theorem

`MinkowskiSharp` gives `∏ i, λᵢ(Λ) ≤ (2ⁿ / Bₙ) · covol Λ`, of which the `∃ N₀` form is the case
`N₀ = 2ⁿ/Bₙ`.  This file is therefore all that survives of the crude rounding induction
(`MinkowskiTransport` + `MinkowskiFinal` + the eight files of its infrastructure, ~3 200 lines):
the constant is not merely replaced by a better one, it is *unnecessary*, because every statement
the induction produced was an `∃ N₀` with `N₀` unspecified.

`CountingOMinimal.exists_minkowski_second_unconditional` keeps its name and its exact statement,
which is what `Statement/Section2.lean`'s `lemma_2_4` and `section2_mainSum_bound_unconditional`
consume.
-/

open MeasureTheory Set Module

namespace CountingOMinimal
namespace Retire

noncomputable section

/-- The `∃ N₀` form of Minkowski's second theorem at rank `n`. -/
abbrev Conclusion (n : ℕ) : Prop :=
  ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ Λ : Lattice n,
    (∏ i : Fin n, Λ.successiveMin i) ≤ N₀ * Λ.covol

/-- **Sharp Minkowski II implies the `∃ N₀` form**, with the explicit constant `2ⁿ/Bₙ`. -/
theorem conclusion_holds (n : ℕ) (hn : 0 < n) : Conclusion n :=
  ⟨(2 : ℝ) ^ n / unitBallVolume n, div_pos (by positivity) (unitBallVolume_pos n),
    fun Λ => minkowskiSharp n hn Λ⟩

end

end Retire

/-- Minkowski's second theorem in the `∃ N₀` form, under the invariant name. -/
theorem exists_minkowski_second_unconditional (n : ℕ) (hn : 0 < n) :
    ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ Λ : Lattice n,
      (∏ i : Fin n, Λ.successiveMin i) ≤ N₀ * Λ.covol :=
  Retire.conclusion_holds n hn

#print axioms CountingOMinimal.exists_minkowski_second_unconditional

end CountingOMinimal
