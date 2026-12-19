/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section7

/-!
# Barroero–Widmer, Theorem 1.3 for definable families

This module uses an arbitrary `OMinStructure`. It can be imported without the
construction of the semialgebraic structure or the proof of Tarski–Seidenberg.

The estimate is uniform in the lattice and the parameter. The constant may
depend on the family. When `n > 0` the zeroth term is one, even for an empty
fibre, by the conventions for `V` and the empty product in `Lattice.lambdaProd`.
-/

noncomputable section

open MeasureTheory Set

namespace CountingOMinimal

/-- Theorem 1.3 with a nonnegative constant in all dimensions.
For `m = 0` the parameter space is a singleton, so this also covers a single
bounded definable set. For `n = 0` the sum is empty and the estimate is exact. -/
theorem exists_countingBound {m n : ℕ} (S : OMinStructure)
    (Z : Set (Space (m + n))) (hZ : S.IsDefinableFamily Z) (hbdd : BoundedFibers Z) :
    ∃ c : ℝ, 0 ≤ c ∧ HasCountingBound Z c :=
  exists_countingBound_of_compact S (exists_countingBound_compact S) Z hZ hbdd

/-- The counting estimate for a single bounded definable set, uniform in the lattice. -/
theorem exists_countingBound_set {n : ℕ} (S : OMinStructure) {A : Set (Space n)}
    (hA : S.Definable n A) (hb : Bornology.IsBounded A) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ Λ : Lattice n,
      |(Λ.count A : ℝ) - volume.real A / Λ.covol| ≤ c * mainSum Λ A := by
  let Z := {p : Space (0 + n) | snd (m := 0) (n := n) p ∈ A}
  have hf (T : Space 0) : fiber Z T = A := by ext x; simp [Z]
  obtain ⟨c, hc, bound⟩ := exists_countingBound S Z (definable_cylSnd S 0 hA)
    (fun T => by rw [hf]; exact hb)
  exact ⟨c, hc, fun Λ => by simpa only [hf] using bound Λ 0⟩

set_option linter.unusedVariables false in
/-- **Theorem 1.3** in the notation and positive dimensions of the paper.
For every bounded-fibre definable family, one constant bounds the absolute
difference between the lattice count and the fibre volume divided by the
covolume, in units of `mainSum`. -/
theorem theorem_1_3_unconditional {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (S : OMinStructure) (Z : Set (Space (m + n))) (hZ : S.Definable (m + n) Z)
    (hbdd : BoundedFibers Z) :
    ∃ c : ℝ, ∀ (Λ : Lattice n) (T : Space m),
      |(Λ.count (fiber Z T) : ℝ) - volume.real (fiber Z T) / Λ.covol| ≤
        c * mainSum Λ (fiber Z T) := by
  obtain ⟨c, _, hc⟩ := exists_countingBound S Z hZ hbdd
  exact ⟨c, hc⟩

end CountingOMinimal

#print axioms CountingOMinimal.exists_countingBound
#print axioms CountingOMinimal.theorem_1_3_unconditional
