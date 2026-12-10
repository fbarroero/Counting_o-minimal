/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Reduction of the uniform component bound to uniform finiteness of the boundary family

The headline target of §3 of Barroero--Widmer for `n = 1` is

  `∃ M, ∀ a, ENat.card (ConnectedComponents ↥(W_a)) ≤ M`

for a definable family `W ⊆ ℝ^{k+1}` of subsets of `ℝ`.  This file proves that the
headline follows from the *single* remaining input

  `∃ M, ∀ a, #(bd (W_a)) ≤ M`

i.e. that the boundary family `bdFam W` — which is definable by `definable_bdFam` — has
uniformly finite fibres.  The ingredients are

* `card_connectedComponents_le_frontier` (`Components.lean`): for every `S ⊆ ℝ`,
  `#(components of S) ≤ #(frontier S) + 1`;
* `frontier_eq_bdSet`: the order form of the frontier used in `Boundary.lean`;
* `card_connectedComponents_spaceOne`: `Space 1 = Fin 1 → ℝ` and `ℝ` have the same
  connected components (the coordinate projection is a homeomorphism), so the fibre
  `W_a ⊆ ℝ^1` and the real fibre `{t : ℝ | (a,t) ∈ W}` have the same number of
  components.

Nothing here uses cell decomposition, the monotonicity theorem, or any `sorry`ed
statement of the statement layer.
-/
import CountingOMinimal.Section3.Boundary

open Set Function
open scoped Topology

namespace CountingOMinimal
noncomputable section

/-! ## 1. `Space 1` versus `ℝ` -/

/-- `Space 1 = Fin 1 → ℝ` is homeomorphic to `ℝ`, by evaluation at the unique
coordinate. -/
def homeoSpaceOne : Space 1 ≃ₜ ℝ := Homeomorph.piUnique (fun _ : Fin 1 => ℝ)

theorem homeoSpaceOne_apply (x : Space 1) : homeoSpaceOne x = x 0 := rfl

/-- A subset of `Space 1`, read as a subset of `ℝ`. -/
def realView (A : Set (Space 1)) : Set ℝ := {t : ℝ | (fun _ : Fin 1 => t) ∈ A}

/-- `fun _ => t` is the identity of `Space 1` on its only coordinate. -/
theorem spaceOne_ext {x : Space 1} : (fun _ : Fin 1 => x 0) = x := by
  funext i
  fin_cases i
  rfl

def subHomeo (A : Set (Space 1)) : ↥A ≃ₜ ↥(realView A) :=
  Homeomorph.subtype (p := fun x : Space 1 => x ∈ A)
    (q := fun t : ℝ => (fun _ : Fin 1 => t) ∈ A) homeoSpaceOne fun x => by
      have hx : (fun _ : Fin 1 => homeoSpaceOne x) = x := by
        rw [homeoSpaceOne_apply, spaceOne_ext]
      show x ∈ A ↔ (fun _ : Fin 1 => homeoSpaceOne x) ∈ A
      rw [hx]

/-- **Components of a subset of `Space 1` are those of the corresponding subset of `ℝ`.** -/
theorem card_connectedComponents_spaceOne (A : Set (Space 1)) :
    ENat.card (ConnectedComponents ↥A) = ENat.card (ConnectedComponents ↥(realView A)) := by
  have hfib : ∀ y : ↥(realView A),
      IsConnected ((subHomeo A : ↥A → ↥(realView A)) ⁻¹' {y}) := by
    intro y
    have h1 : (subHomeo A : ↥A → ↥(realView A)) ⁻¹' {y} = {(subHomeo A).symm y} := by
      ext z
      simp only [mem_preimage, mem_singleton_iff]
      exact ⟨fun h => (subHomeo A).injective (by simpa using h),
        fun h => by rw [h]; simp⟩
    rw [h1]
    exact isConnected_singleton
  have h := ((subHomeo A).isQuotientMap).isCoinducing.connectedComponentsHomeomorph hfib
  exact ENat.card_congr h.toEquiv

/-! ## 2. The frontier in order form, and the real fibre of a family -/

theorem frontier_eq_bdSet (T : Set ℝ) : frontier T = bdSet T :=
  Set.ext fun _ => mem_frontier_iff_Ioo

/-- `pair a x = snocPt a (x 0)` for a `1`-dimensional second argument. -/
theorem pair_snocPt_one {m : ℕ} (T : Space m) (x : Space 1) : pair T x = snocPt T (x 0) := by
  conv_lhs => rw [← snocPt_init_last x]
  rw [pair_snocPt, pair_zero]
  rfl

theorem realView_fiber {k : ℕ} (W : Set (Space (k + 1))) (a : Space k) :
    realView (fiber W a) = fibreReal W a := by
  ext t
  simp only [realView, mem_setOf_eq, mem_fiber, fibreReal]
  rw [pair_snocPt_one]

/-! ## 3. The reduction -/

/-- `Space 1`-fibres and real fibres have the same number of boundary points. -/
theorem encard_spaceOne_preimage (T : Set ℝ) :
    ({x : Space 1 | x 0 ∈ T} : Set (Space 1)).encard = T.encard := by
  have himg : (fun x : Space 1 => x 0) '' {x : Space 1 | x 0 ∈ T} = T := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro ht
      exact ⟨fun _ => t, ht, rfl⟩
  have hinj : Set.InjOn (fun x : Space 1 => x 0) {x : Space 1 | x 0 ∈ T} := by
    intro x _ y _ h
    funext i
    fin_cases i
    exact h
  have h := Set.InjOn.encard_image hinj
  rw [himg] at h
  exact h.symm

/-- The fibre of the boundary family at `a` is the set of boundary points of `W_a`. -/
theorem fiber_bdFam {k : ℕ} (W : Set (Space (k + 1))) (a : Space k) :
    fiber (bdFam W) a = {x : Space 1 | x 0 ∈ bdSet (fibreReal W a)} := by
  ext x
  simp only [mem_fiber, mem_bdFam, mem_ofPred_eq, fibreReal, pair_snocPt_one,
    init_snocPt, lastCoord_snocPt]

/-- **The reduction.**  If the boundary family of `W` has uniformly finite fibres, then
the number of connected components of the fibres of `W` is uniformly bounded.

`bd (W_a)` is a finite set for every `a` when `W` is definable (a definable subset of `ℝ`
is a finite union of intervals, so it has finitely many boundary points), and the family
`{(a,t) : t ∈ bd(W_a)}` is itself definable (`definable_bdFam`).  So the hypothesis is
exactly step (2) of the task's skeleton — uniform finiteness for definable families with
finite fibres — applied to the boundary family. -/
theorem uniform_component_bound_of_boundary {k : ℕ} {W : Set (Space (k + 1))}
    (hfin : ∃ M : ℕ, ∀ a : Space k, (fiber (bdFam W) a).encard ≤ M) :
    ∃ M : ℕ, ∀ a : Space k, ENat.card (ConnectedComponents ↥(fiber W a)) ≤ M := by
  obtain ⟨M, hM⟩ := hfin
  refine ⟨M + 1, fun a => ?_⟩
  have h1 : ENat.card (ConnectedComponents ↥(fiber W a)) =
      ENat.card (ConnectedComponents ↥(fibreReal W a)) := by
    rw [← realView_fiber W a]
    exact card_connectedComponents_spaceOne (fiber W a)
  have h2 : (fiber (bdFam W) a).encard = (bdSet (fibreReal W a)).encard := by
    rw [fiber_bdFam]
    exact encard_spaceOne_preimage _
  calc ENat.card (ConnectedComponents ↥(fiber W a))
      = ENat.card (ConnectedComponents ↥(fibreReal W a)) := h1
    _ ≤ (frontier (fibreReal W a)).encard + 1 := card_connectedComponents_le_frontier _
    _ = (bdSet (fibreReal W a)).encard + 1 := by rw [frontier_eq_bdSet]
    _ = (fiber (bdFam W) a).encard + 1 := by rw [h2]
    _ ≤ ((M + 1 : ℕ) : ℕ∞) := by
        simpa [add_comm] using add_le_add_right (hM a) 1

/-- **`h313` of `CountingOMinimal/Section4/Reduction.lean`** from uniform finiteness of the boundary
family.  This is the exact shape in which §4 consumes Corollary 3.13 (one-dimensional
fibres): plugging a proof of the boundary bound into `uniform_component_bound_of_boundary`
makes the paper's Lemma 4.1 unconditional. -/
theorem h313_of_boundary (S : OMinStructure)
    (hbd : ∀ {k : ℕ} (W : Set (Space (k + 1))), S.Definable (k + 1) W →
      ∃ M : ℕ, ∀ a : Space k, (fiber (bdFam W) a).encard ≤ M) :
    ∀ {k : ℕ} (W : Set (Space (k + 1))), S.Definable (k + 1) W →
      ∃ M : ℕ, ∀ a : Space k, ENat.card (ConnectedComponents ↥(fiber W a)) ≤ M :=
  fun W hW => uniform_component_bound_of_boundary (hbd W hW)

end
end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.card_connectedComponents_spaceOne
#print axioms CountingOMinimal.frontier_eq_bdSet
#print axioms CountingOMinimal.fiber_bdFam
#print axioms CountingOMinimal.encard_spaceOne_preimage
#print axioms CountingOMinimal.uniform_component_bound_of_boundary
#print axioms CountingOMinimal.h313_of_boundary
