/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# The base case of the uniform component bound, and unions of order-convex sets

Two results:

* `card_components_le_of_union`: a subset of `ℝ` that is the union of `h` order-convex
  sets has at most `h` connected components.  This is the combinatorial content of the
  interface's o-minimality axiom (`OMinStructure.ominimal`), and is reusable wherever a
  definable subset of `ℝ` has to be bounded in terms of the number of intervals in a
  decomposition.
* `uniform_component_bound_zero`: **the headline `uniform_component_bound` at `k = 0`**,
  with no unproved hypothesis.  This is the only case of the headline that follows from
  one-dimensional o-minimality alone (for `k ≥ 1` the missing input is uniform finiteness
  of definable families with finite fibres; see `Reduction.lean`).
-/
import CountingOMinimal.Section3.FrontierReduction

open Set Function
open scoped Topology

namespace CountingOMinimal
noncomputable section

/-- **A union of `h` order-convex subsets of `ℝ` has at most `h` connected components.** -/
theorem card_components_le_of_union {T : Set ℝ} {h : ℕ} {I : Fin h → Set ℝ}
    (hIconv : ∀ k, (I k).OrdConnected) (hIeq : T = ⋃ k, I k) :
    ENat.card (ConnectedComponents ↥T) ≤ h := by
  classical
  -- each nonempty `I i` lies in a single component of `T`, so it maps to one
  let φ : {i : Fin h // ∃ x, x ∈ I i} → ConnectedComponents ↥T := fun i =>
    ConnectedComponents.mk ⟨i.2.choose,
      by rw [hIeq]; exact mem_iUnion_of_mem i.1 i.2.choose_spec⟩
  have hsurj : Function.Surjective φ := by
    intro C
    obtain ⟨x, hx⟩ := cSet_nonempty T C
    have hxT : x ∈ T := cSet_subset T C hx
    have hu : x ∈ ⋃ k, I k := by rw [← hIeq]; exact hxT
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp hu
    have hne : ∃ y, y ∈ I i₀ := ⟨x, hi₀⟩
    refine ⟨⟨i₀, hne⟩, ?_⟩
    -- `I i₀` is a preconnected subset of `T` meeting the component `C`, so it lies in `C`
    have hsub : I i₀ ⊆ T := by
      rw [hIeq]
      exact subset_iUnion I i₀
    have hsubC : I i₀ ⊆ cSet T C :=
      subset_cSet_of_ordConnected (hIconv i₀) hsub hi₀ hx
    have hmem : hne.choose ∈ cSet T C := hsubC hne.choose_spec
    have h1 : ((⟨hne.choose, cSet_subset T C hmem⟩ : ↥T) : ConnectedComponents ↥T) = C :=
      (mem_cSet_iff (cSet_subset T C hmem)).mp hmem
    exact h1
  choose g hg using hsurj
  have hinj : Function.Injective g := by
    intro C D hCD
    rw [← hg C, ← hg D, hCD]
  have h2 : ENat.card {i : Fin h // ∃ x, x ∈ I i} ≤ (h : ℕ∞) := by
    refine le_trans (ENat.card_le_card_of_injective (f := Subtype.val) Subtype.val_injective) ?_
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  exact le_trans (ENat.card_le_card_of_injective hinj) h2

/-- `snocPt` with a `0`-dimensional first argument is the constant function. -/
theorem snocPt_zero (a : Space 0) (t : ℝ) : snocPt a t = fun _ : Fin 1 => t := by
  funext i
  rw [snocPt, dite_eq_right]
  simp

/-- The real view of a fibre over `Space 0` is the set itself. -/
theorem realView_fiber_zero {W : Set (Space (0 + 1))} (a : Space 0) :
    realView (fiber W a) = {t : ℝ | (fun _ : Fin 1 => t) ∈ W} := by
  ext t
  simp only [realView, mem_ofPred_eq, mem_fiber, pair_snocPt_one]
  rw [← snocPt_zero a t]

/-- **The headline at `k = 0`**: a definable subset of `ℝ` has a uniform bound on the
number of connected components of its (single) fibre. -/
theorem uniform_component_bound_zero (S : OMinStructure) {W : Set (Space (0 + 1))}
    (hW : S.Definable (0 + 1) W) :
    ∃ M : ℕ, ∀ a : Space 0, ENat.card (ConnectedComponents ↥(fiber W a)) ≤ M := by
  obtain ⟨h, I, hIconv, hIeq⟩ := S.ominimal W hW
  refine ⟨h, fun a => ?_⟩
  rw [card_connectedComponents_spaceOne, realView_fiber_zero a]
  exact card_components_le_of_union hIconv hIeq

end
end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.card_components_le_of_union
#print axioms CountingOMinimal.realView_fiber_zero
#print axioms CountingOMinimal.uniform_component_bound_zero
