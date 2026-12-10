/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section6.Reduction

/-!
# Boundedness transfer: a family whose fibres lie in the fibres of a bounded family has bounded fibres.  This is what turns (6.2) into the boundedness Lemma 5.8 needs.


-/

namespace CountingOMinimal

open MeasureTheory Set Function

noncomputable section

/-- Boundedness of fibres is inherited by a family whose fibres are contained in
fibres of a bounded family, after an arbitrary reparametrization. -/
theorem boundedFibers_of_fiber_subset {p m n : ℕ}
    {Z : Set (Space (m + n))} {Z' : Set (Space (p + n))}
    (r : Space p → Space m) (hb : BoundedFibers Z)
    (hsub : ∀ P : Space p, fiber Z' P ⊆ fiber Z (r P)) :
    BoundedFibers Z' := by
  intro P
  exact (hb (r P)).subset (hsub P)

/-- The boundedness hypothesis needed when Lemma 5.8 is applied to the set `Z'`
of Lemma 6.2 follows directly from (6.2), uniformly in all parameters `(φ,T)`. -/
theorem boundedFibers_section6_of_subset {m n : ℕ}
    {Z : Set (Space (m + n))} {Z' : Set (Space (n * n + m + n))}
    (hb : BoundedFibers Z)
    (hsub : ∀ (φ : End n) (T : Space m),
      fiber Z' (pair φ T) ⊆ fiber Z T) :
    BoundedFibers Z' := by
  intro P
  have hP : pair (fst (m := n * n) (n := m) P)
      (snd (m := n * n) (n := m) P) = P := by
    funext i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp [pair, fst]
    · simp [pair, snd]
  rw [← hP]
  exact (hb (snd P)).subset (hsub (fst P) (snd P))

#print axioms CountingOMinimal.boundedFibers_of_fiber_subset
#print axioms CountingOMinimal.boundedFibers_section6_of_subset

end

end CountingOMinimal
