/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# `beta` and the good-height set: the assembly of the density argument

Follows the argument of `tonysf/lean-OMIN` (v4.30.0-rc1); the Lean code was written for this
repository: see `NOTICE`.
-/
import CountingOMinimal.Section3.GoodLocusDensity.Interior

open Set Function
open scoped Topology

namespace CountingOMinimal
namespace GFD

noncomputable section

variable {m : ℕ}
variable {S : OMinStructure}

/-! ## 1. `β` is definable on the bad locus -/

theorem dRealOn_beta (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) : DRealOn S m (badLocus A) (beta A) := by
  have h := definable_betaGraph (S := S) (m := m) hA
  rw [betaGraph_eq] at h
  exact h

/-! ## 2. The set where `β x` is a fibre height, and its indicator -/

/-- `{x | β x` is a height of the fibre of `A` over `x`}. -/
def goodHeightSet (A : Set (Space (m + 1))) : Set (Space m) :=
  {x | snocPt x (beta A x) ∈ A}

@[simp] theorem init_pair_one (x : Space m) (z : Space 1) : init (pair x z) = x := by
  funext i
  exact Fin.append_left x z i

@[simp] theorem lastCoord_pair_one (x : Space m) (z : Space 1) :
    lastCoord (pair x z) = z 0 := Fin.append_right x z (0 : Fin 1)

theorem definable_goodHeightSet (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) :
    S.Definable m (goodHeightSet A ∩ badLocus A) := by
  have h1 : S.Definable (m + 1) {p : Space (m + 1) | p ∈ betaGraph A ∧ p ∈ A} :=
    lemma_3_1_i_proof S (definable_betaGraph (S := S) (m := m) hA) hA
  have h2 := definable_projLast S 1 h1
  have hset : {x : Space m | ∃ z : Space 1,
      pair x z ∈ {p : Space (m + 1) | p ∈ betaGraph A ∧ p ∈ A}} = goodHeightSet A ∩ badLocus A := by
    ext x
    constructor
    · rintro ⟨z, hz1, hz2⟩
      have hbad : x ∈ badLocus A := by
        have h := hz1
        rw [betaGraph_eq, mem_ofPred_eq, init_pair_one] at h
        exact h.1
      refine ⟨?_, hbad⟩
      show snocPt x (beta A x) ∈ A
      have hval : beta A x = z 0 := by
        have h := hz1
        rw [betaGraph_eq, mem_ofPred_eq] at h
        have h3 := h.2
        rwa [init_pair_one, lastCoord_pair_one] at h3
      have hz2' : snocPt x (z 0) ∈ A := by
        have hpe : pair x z = snocPt x (z 0) := by
          rw [← pair_one_snocPt, show (fun _ : Fin 1 => z 0) = z from mk1_eta z]
        rwa [hpe] at hz2
      rwa [hval]
    · rintro ⟨hxA, hxbad⟩
      refine ⟨mk1 (beta A x), ?_, ?_⟩
      · rw [betaGraph_eq, mem_ofPred_eq]
        exact ⟨by rw [init_pair_one]; exact hxbad,
          by rw [init_pair_one, lastCoord_pair_one, mk1_apply]⟩
      · have hpe : pair x (mk1 (beta A x)) = snocPt x (beta A x) := by
          simpa [mk1] using pair_one_snocPt x (beta A x)
        rwa [hpe]
  rw [← hset]
  exact h2

end
end GFD
end CountingOMinimal
