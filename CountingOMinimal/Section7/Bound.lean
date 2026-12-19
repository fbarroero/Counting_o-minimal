/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Basic.Lattice

/-!
# The uniform estimate of Theorem 1.3

Keeping the constant explicit lets the reduction add the constants for the closure
and the frontier. Both estimates hold for the same lattice and parameter.
-/

noncomputable section

open MeasureTheory Set

namespace CountingOMinimal

/-- A single constant controls the lattice discrepancy of every fibre of `Z`. -/
def HasCountingBound {m n : ℕ} (Z : Set (Space (m + n))) (c : ℝ) : Prop :=
  ∀ (Λ : Lattice n) (T : Space m),
    |(Λ.count (fiber Z T) : ℝ) - volume.real (fiber Z T) / Λ.covol| ≤
      c * mainSum Λ (fiber Z T)

end CountingOMinimal
