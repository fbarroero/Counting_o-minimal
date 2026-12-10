/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import Mathlib
import CountingOMinimal.Davenport.Defs
import CountingOMinimal.Basic

/-!
# Theorem 1.3 in its semialgebraic form: the exact reduction, and where Tarski--Seidenberg enters

`CountingOMinimal/Theorem13.lean` states the paper's Theorem 1.3 twice: `theorem_1_3_unconditional`
for a definable family in an arbitrary o-minimal structure `S`, and `theorem_1_3` for a
**semialgebraic** family `Z`, with no `S` in sight.

The second form is not deduced from the first by pure logic, because the interface
`CountingOMinimal.OMinStructure` is a structure: an instance has to be exhibited, and
`CountingOMinimal.semialgebraicStructure` (`Theorem13/SemialgebraicStructure.lean`) supplies it.
Before that file existed the argument below applied —
`IsSemialgebraic` is an inductive predicate (polynomial zero sets and negativity sets, closed under
the boolean operations), it is *not* shown to be an o-minimal structure, and no `OMinStructure`
whose `Definable` contains the semialgebraic sets is constructed anywhere.  Supplying one is
exactly the classical theorem that the semialgebraic sets form an o-minimal structure, i.e.
Tarski--Seidenberg plus o-minimality in dimension one.

What this file proves is that this is the **only** missing input:

`theorem_1_3_of_general_semialgebraic` — the semialgebraic form of Theorem 1.3 follows from

* Theorem 1.3 for an arbitrary `S : OMinStructure` (with no reparameterization hypothesis), and
* `Nonempty OMinStructure`, i.e. that at least one o-minimal structure exists.

The passage is the **intersection of all o-minimal structures**,
`allStructures : Nonempty OMinStructure → OMinStructure`, whose definable sets are those definable
in every o-minimal structure.  Each of Definition 1.2's closure properties is `∀ S`-introduced, so
the intersection is an o-minimal structure as soon as the index type is nonempty: o-minimality is
inherited from any single member (the set is then a finite union of intervals), and every
semialgebraic set is definable in every member, by the `semialgebraic` field of the interface.
Hence every semialgebraic `Z` is definable in `allStructures h`, and the general form applies.

So the semialgebraic Theorem 1.3 is reduced to one statement about the existence of an o-minimal
structure, and nothing else.  Axiom print: `[propext, Classical.choice, Quot.sound]`.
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

/-- **Theorem 1.3, semialgebraic form, from the general form.**  If Theorem 1.3 holds for an
arbitrary o-minimal structure (with no reparameterization hypothesis), then it holds for
semialgebraic `Z`, provided at least one o-minimal structure exists.

The hypothesis `hgen` is `theorem_1_3_unconditional`'s conclusion;
`h : Nonempty OMinStructure` is the only other input, and supplying it is Tarski--Seidenberg. -/
theorem theorem_1_3_of_general_semialgebraic
    (hgen : ∀ {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (S : OMinStructure) (Z : Set (Space (m + n))),
      S.IsDefinableFamily Z → BoundedFibers Z →
      ∃ c : ℝ, ∀ (Λ : Lattice n) (T : Space m),
        |(Λ.count (fiber Z T) : ℝ) - volume.real (fiber Z T) / Λ.covol| ≤ c * mainSum Λ (fiber Z T))
    (h : Nonempty OMinStructure) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (Z : Set (Space (m + n))) (hZ : IsSemialgebraic (m + n) Z) (hbdd : BoundedFibers Z) :
    ∃ c : ℝ, ∀ (Λ : Lattice n) (T : Space m),
      |(Λ.count (fiber Z T) : ℝ) - volume.real (fiber Z T) / Λ.covol| ≤ c * mainSum Λ (fiber Z T) :=
  hgen hm hn (allStructures h) Z (allStructures_definable_semialgebraic h hZ) hbdd

end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.allStructures_definable_semialgebraic
#print axioms CountingOMinimal.theorem_1_3_of_general_semialgebraic
