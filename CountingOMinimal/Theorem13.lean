/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Theorem13.OMinimal
import CountingOMinimal.Theorem13.Semialgebraic
import CountingOMinimal.Theorem13.SemialgebraicStructure

/-!
# Barroero–Widmer, Theorem 1.3

* `exists_countingBound` gives a nonnegative constant in all dimensions.
* `theorem_1_3_unconditional` is the paper’s statement for an arbitrary o-minimal structure.
* `theorem_1_3` specializes it to `semialgebraicStructure`, whose definable sets are
  semialgebraic by definition.

Import `CountingOMinimal.Theorem13.OMinimal` for the first two results alone.
The proof of the third uses Tarski–Seidenberg to construct the structure.
-/

noncomputable section

open MeasureTheory Set

namespace CountingOMinimal

/-- Semialgebraic families are definable in any witness of `Nonempty OMinStructure`
by the standing assumption in Definition 1.2. -/
theorem theorem_1_3_of_nonempty_structure (h : Nonempty OMinStructure)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (Z : Set (Space (m + n))) (hZ : IsSemialgebraic (m + n) Z) (hbdd : BoundedFibers Z) :
    ∃ c : ℝ, ∀ (Λ : Lattice n) (T : Space m),
      |(Λ.count (fiber Z T) : ℝ) - volume.real (fiber Z T) / Λ.covol| ≤
        c * mainSum Λ (fiber Z T) := by
  obtain ⟨S⟩ := h
  exact theorem_1_3_unconditional hm hn S Z (S.semialgebraic _ hZ) hbdd

/-- **Theorem 1.3 for semialgebraic families.** One constant works for every
lattice `Λ` and parameter `T`. In `mainSum`, the numerator in dimension `j` is the
sum of all coordinate projection volumes and the denominator is the product
of the first `j` successive minima. The zeroth summand is one. -/
theorem theorem_1_3 {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (Z : Set (Space (m + n))) (hZ : IsSemialgebraic (m + n) Z) (hbdd : BoundedFibers Z) :
    ∃ c : ℝ, ∀ (Λ : Lattice n) (T : Space m),
      |(Λ.count (fiber Z T) : ℝ) - volume.real (fiber Z T) / Λ.covol| ≤
        c * mainSum Λ (fiber Z T) :=
  theorem_1_3_unconditional hm hn semialgebraicStructure Z hZ hbdd

end CountingOMinimal

#print axioms CountingOMinimal.theorem_1_3_of_nonempty_structure
#print axioms CountingOMinimal.theorem_1_3
