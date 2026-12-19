/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Basic

/-!
# Semialgebraic sets in an arbitrary o-minimal structure

`allStructures` describes the sets definable in every structure. For the
counting theorem, any one structure suffices because every structure
contains the semialgebraic sets.
-/

noncomputable section

open MeasureTheory Set

namespace CountingOMinimal

/-- The intersection of all o-minimal structures: `A` is definable if it is definable in every
o-minimal structure.  This is an o-minimal structure whenever the type `OMinStructure` is
inhabited: every closure property of Definition 1.2 is inherited pointwise, o-minimality is read
off any one member, and the semialgebraic sets are definable in each member. -/
noncomputable def allStructures (h : Nonempty OMinStructure) : OMinStructure where
  Definable := fun n A => ∀ S : OMinStructure, S.Definable n A
  definable_empty := fun n S => S.definable_empty n
  definable_compl := fun n _A hA S => S.definable_compl n (hA S)
  definable_union := fun n _A _B hA hB S => S.definable_union n (hA S) (hB S)
  definable_cons := fun n _A hA S => S.definable_cons n (hA S)
  definable_snoc := fun n _A hA S => S.definable_snoc n (hA S)
  definable_eq := fun n i j S => S.definable_eq n i j
  definable_proj := fun n _A hA S => S.definable_proj n (hA S)
  definable_point := fun r S => S.definable_point r
  definable_lt := fun S => S.definable_lt
  ominimal := fun A hA => (Classical.arbitrary OMinStructure).ominimal A (hA _)
  semialgebraic := fun n _A hA S => S.semialgebraic n hA

/-- Every semialgebraic set is definable in the intersection of all o-minimal structures, because
it is definable in every o-minimal structure (the `semialgebraic` field of Definition 1.2). -/
theorem allStructures_definable_semialgebraic (h : Nonempty OMinStructure) {n : ℕ}
    {A : Set (Space n)} (hA : IsSemialgebraic n A) : (allStructures h).Definable n A :=
  fun S => S.semialgebraic n hA

/-- A general counting theorem specializes to semialgebraic families as soon
as one o-minimal structure is available. -/
theorem theorem_1_3_of_general_semialgebraic
    (hgen : ∀ {m n : ℕ}, 0 < m → 0 < n → ∀ (S : OMinStructure) (Z : Set (Space (m + n))),
      S.IsDefinableFamily Z → BoundedFibers Z →
      ∃ c : ℝ, ∀ (Λ : Lattice n) (T : Space m),
        |(Λ.count (fiber Z T) : ℝ) - volume.real (fiber Z T) / Λ.covol| ≤ c * mainSum Λ (fiber Z T))
    (h : Nonempty OMinStructure) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (Z : Set (Space (m + n))) (hZ : IsSemialgebraic (m + n) Z) (hbdd : BoundedFibers Z) :
    ∃ c : ℝ, ∀ (Λ : Lattice n) (T : Space m),
      |(Λ.count (fiber Z T) : ℝ) - volume.real (fiber Z T) / Λ.covol| ≤ c * mainSum Λ (fiber Z T) := by
  obtain ⟨S⟩ := h
  exact hgen hm hn S Z (S.semialgebraic _ hZ) hbdd

end CountingOMinimal
