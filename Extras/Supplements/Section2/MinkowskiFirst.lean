/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import Mathlib
import CountingOMinimal.Section2.Foundation
import CountingOMinimal.Section2.MinkowskiSharp
import Extras.Supplements.Section2.MinkowskiSecondLower

/-!
# Minkowski's first theorem, from the second

`λ₁ⁿ · Bₙ ≤ 2ⁿ · det Λ`: immediate from the two halves of Minkowski's second theorem
(`Extras/Supplements/Section2/MinkowskiSecondLower.lean`, `Section2/MinkowskiSecondUpper.lean`), since
`λ₁ ≤ λ_i` for every `i` makes `λ₁ⁿ ≤ λ₀ ⋯ λ_{n-1}`.

This replaces `Section2/Blichfeldt.lean` (336 lines, deleted in `62a57fd`), which proved the same inequality by the
Blichfeldt pigeonhole. That pigeonhole is the counting prototype behind Davenport's folding
argument, but §2 never uses it: with both halves of the second theorem in the tree, the first
theorem is a corollary, and the pigeonhole argument belongs to the history of the subject rather
than to the dependency graph.
-/

open MeasureTheory Set Module

namespace CountingOMinimal

noncomputable section

variable {n : ℕ}

/-- **Minkowski's first theorem**, in the sharp form: `λ₁ⁿ · Bₙ ≤ 2ⁿ · det Λ`. -/
theorem successiveMin_zero_pow_mul_unitBallVolume_le (hn : 0 < n) (Λ : Lattice n) :
    Λ.successiveMin ⟨0, hn⟩ ^ n * unitBallVolume n ≤ (2 : ℝ) ^ n * Λ.covol := by
  haveI : NeZero n := ⟨hn.ne'⟩
  have hB : 0 < unitBallVolume n := unitBallVolume_pos n
  have hprod : Λ.successiveMin ⟨0, hn⟩ ^ n ≤ ∏ i : Fin n, Λ.successiveMin i := by
    have hconst : (∏ _i : Fin n, Λ.successiveMin ⟨0, hn⟩)
        = Λ.successiveMin ⟨0, hn⟩ ^ n := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← hconst]
    exact Finset.prod_le_prod₀ (f := fun _ : Fin n => Λ.successiveMin ⟨0, hn⟩)
      (fun i _ => (successiveMin_pos Λ ⟨0, hn⟩).le)
      (fun i _ => successiveMin_mono Λ (Fin.zero_le i))
  have hsharp := minkowskiSharp n hn Λ
  have hkey : Λ.successiveMin ⟨0, hn⟩ ^ n * unitBallVolume n
      ≤ ((2 : ℝ) ^ n / unitBallVolume n * Λ.covol) * unitBallVolume n :=
    mul_le_mul_of_nonneg_right (hprod.trans hsharp) hB.le
  have hsimp : ((2 : ℝ) ^ n / unitBallVolume n * Λ.covol) * unitBallVolume n
      = (2 : ℝ) ^ n * Λ.covol := by
    field_simp
  linarith [hkey, hsimp]

end

end CountingOMinimal
