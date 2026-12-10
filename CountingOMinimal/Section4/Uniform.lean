/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §4 of Barroero--Widmer from *uniform finiteness* alone

The paper's §4 is the definition of a Davenport constant and Lemma 4.1:

  for a definable family `Z ⊆ ℝ^{m+n}` there is `M = M_Z ∈ ℕ`, depending only on `Z`, such
  that for every `T ∈ ℝ^m` and every endomorphism `Ψ` of `ℝⁿ` the number `M` is a Davenport
  constant for `Ψ(Z_T)`.

Both proofs already in the tree obtain it from §3's **cell decomposition**:
`CountingOMinimal/Section4/Reduction.lean`'s `lemma_4_1_proof` takes Corollary 3.13's component clause
for one-dimensional fibres as a hypothesis, and `Section3/Corollary313.lean`'s
`lemma_4_1_of_theorem36` takes `Theorem36Hypothesis`.  `Section3/Capstone.lean` then reduced
that hypothesis to two dimension-indexed inputs, `∀ m, HasUniformFiniteness S m` *and*
`∀ m, RefinedBase S m` (`lemma_4_1_of_uniformFiniteness`).

This file removes the second one.  **§4 needs no decomposition theorem at all**, only uniform
finiteness of *finite-fibre* families:

  `lemma_4_1_of_uniformFiniteness_alone :
     (∀ k, HasUniformFiniteness S k) → ∃ M, ∀ T Ψ, IsDavenportConstant M (Ψ '' Z_T)`

The route is short and does not go through cells.  Write `W_a = fiber W a ⊆ ℝ` for the fibre
of a definable `W ⊆ ℝ^{k+1}`, and let `bd(W_a)` be its boundary.

* `bd(W_a)` is finite: a definable subset of `ℝ` is a finite union of intervals and points
  (`OMinStructure.ominimal`), so it has at most `2 * h` boundary points
  (`bdSet_encard_le_of_definable`, `Section3/FiniteBoundary.lean`).
* The boundary family `bdFam W = {(a,t) : t ∈ bd(W_a)}` is definable
  (`definable_bdFam`, `Section3/Boundary.lean`).
* Hence `HasUniformFiniteness S k` *applied to the boundary family* gives
  `∃ M, ∀ a, #(bd(W_a)) ≤ M` — which is the one input
  `uniform_component_bound_of_boundary` of `Section3/FrontierReduction.lean` asks for.

The counting step in that reduction is `card_connectedComponents_le_frontier`
(`Section3/Frontier.lean`), valid for **every** `S ⊆ ℝ`: the components of `S` are counted by
the points of its frontier, `#components(S) ≤ #(frontier S) + 1`.  Its proof is where the
uniformity comes from: a fibre with `n` boundary points has at most `n + 1` components, and the
boundary count is what the uniform finiteness hypothesis bounds.

Consequently the remaining §3 obligation of §4 is exactly `∀ k, HasUniformFiniteness S k` —
uniform finiteness of families with finite fibres — and nothing else: no cell decomposition,
no `RefinedBase`, no piecewise continuity.  (`HasUniformFiniteness S 0` and `S 1` are already
proved: `hasUniformFiniteness_zero`, `hasUniformFiniteness_one`.)

No `sorry`, no `axiom`, no `native_decide`.
-/
import CountingOMinimal.Section4.Reduction
import CountingOMinimal.Section3.CellDecomp3
import CountingOMinimal.Section3.FiniteBoundary
import CountingOMinimal.Section3.FrontierReduction

open Set Function
open scoped Topology

namespace CountingOMinimal
noncomputable section

variable {S : OMinStructure}

/-! ## 1. The boundary family has finite fibres -/

/-- **The fibres of the boundary family are finite.**  A definable subset of `ℝ` is a finite
union of order-convex sets, hence has at most `2 * h` boundary points
(`bdSet_encard_le_of_definable`); pulling back along the homeomorphism `Space 1 ≃ ℝ` gives the
claim for `bdFam W`. -/
theorem bdFam_fiber_finite {k : ℕ} {W : Set (Space (k + 1))} (hW : S.Definable (k + 1) W)
    (a : Space k) : (fiber (bdFam W) a).Finite := by
  obtain ⟨h, hh⟩ := bdSet_encard_le_of_definable S (lemma_3_1_vi_proof (S := S) hW a)
  have hb : (bdSet (fibreReal W a)).encard ≤ (2 * h : ℕ) := by
    rw [← realView_fiber W a]
    exact hh
  have hlt : (bdSet (fibreReal W a)).encard < ⊤ :=
    lt_of_le_of_lt hb (by exact_mod_cast ENat.natCast_lt_top (2 * h))
  have hfin : (bdSet (fibreReal W a)).Finite := Set.encard_lt_top_iff.mp hlt
  rw [fiber_bdFam]
  exact hfin.preimage (fun x _ y _ h => by funext i; fin_cases i; exact h)

/-! ## 2. Uniform finiteness of finite fibres bounds the boundary uniformly -/

/-- **The boundary bound at a fixed parameter dimension**, which is the exact hypothesis of
`uniform_component_bound_of_boundary`: uniformity in `a` of `#(bd(W_a))`.  It is
`HasUniformFiniteness S k` applied to the boundary family, whose fibres are finite by
`bdFam_fiber_finite`. -/
theorem exists_boundary_bound_at {k : ℕ} (hUF : HasUniformFiniteness S k) :
    ∀ (W : Set (Space (k + 1))), S.Definable (k + 1) W →
      ∃ M : ℕ, ∀ a : Space k, (fiber (bdFam W) a).encard ≤ M := by
  intro W hW
  obtain ⟨M, hM⟩ := hUF (definable_bdFam S hW) (fun a => bdFam_fiber_finite (S := S) hW a)
  refine ⟨M, fun a => ?_⟩
  have : Finite ↥(fiber (bdFam W) a) := (bdFam_fiber_finite (S := S) hW a).to_subtype
  rw [← Set.coe_ncard_eq_encard]
  exact_mod_cast hM a

/-- **The boundary bound at every parameter dimension.**  §4 consumes only the instance at the
parameter dimension `k`, but the family of §4 ranges over all `k`, so this is the form used
below. -/
theorem exists_boundary_bound_of_uniformFiniteness
    (hUF : ∀ m : ℕ, HasUniformFiniteness S m) :
    ∀ {k : ℕ} (W : Set (Space (k + 1))), S.Definable (k + 1) W →
      ∃ M : ℕ, ∀ a : Space k, (fiber (bdFam W) a).encard ≤ M :=
  fun W hW => exists_boundary_bound_at (S := S) (hUF _) W hW

/-! ## 3. The component bound of Corollary 3.13 for one-dimensional fibres -/

/-- **`h313` of `CountingOMinimal/Section4/Reduction.lean` at one base dimension**, from the single instance
`HasUniformFiniteness S k`: the component bound for the fibres of a definable
`W ⊆ ℝ^{k+1}` uses only uniform finiteness at the parameter dimension. -/
theorem uniform_component_bound_of_uniformFiniteness_at (k : ℕ)
    (hUF : HasUniformFiniteness S k) :
    ∀ (W : Set (Space (k + 1))), S.Definable (k + 1) W →
      ∃ M : ℕ, ∀ a : Space k, ENat.card (ConnectedComponents ↥(fiber W a)) ≤ M :=
  fun W hW => uniform_component_bound_of_boundary (exists_boundary_bound_at (S := S) hUF W hW)

/-- **`h313` of `CountingOMinimal/Section4/Reduction.lean`**, from uniform finiteness alone.  Compare
`Capstone.h313_of_uniformFiniteness`, which additionally needs `∀ m, RefinedBase S (m + 1)`. -/
theorem uniform_component_bound_of_uniformFiniteness
    (hUF : ∀ m : ℕ, HasUniformFiniteness S m) :
    ∀ {k : ℕ} (W : Set (Space (k + 1))), S.Definable (k + 1) W →
      ∃ M : ℕ, ∀ a : Space k, ENat.card (ConnectedComponents ↥(fiber W a)) ≤ M :=
  h313_of_boundary S (exists_boundary_bound_of_uniformFiniteness (S := S) hUF)

/-! ## 4. Lemma 4.1 -/

/-- **Lemma 4.1** (Barroero--Widmer, §4): a definable family has a Davenport constant for every
image `Ψ(Z_T)` of every fibre under every endomorphism, uniformly in `T` and `Ψ`.

`M` is chosen before `T` and `Ψ` (`∃ M, ∀ T, ∀ Ψ`), as in the paper, and does not depend on the
lattice or on any Cassels basis.  The only hypothesis is uniform finiteness of finite fibres at
every base dimension; no cell decomposition is used. -/
theorem lemma_4_1_of_uniformFiniteness_alone {m n : ℕ} (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (hUF : ∀ k : ℕ, HasUniformFiniteness S k) :
    ∃ M : ℕ, ∀ (T : Space m) (Ψ : Space n →ₗ[ℝ] Space n),
      IsDavenportConstant M (Ψ '' fiber Z T) :=
  lemma_4_1_proof S Z hZ (uniform_component_bound_of_uniformFiniteness (S := S) hUF)

/-! ## 5. The reduction is lossless

The component clause of Corollary 3.13 for one-dimensional fibres over `Space k` is *equivalent*
to uniform finiteness of finite fibres over `Space k` (one direction is §3, the other is: a finite
subset of a `T1` space is discrete, so its components are its points).  So §4's remaining §3
obligation is exactly `∀ k, HasUniformFiniteness S k`: no weaker statement suffices. -/

/-- **A finite subset of a `T1` space has as many connected components as points.**  `↥s` is then
a finite `T1` space, hence discrete, hence totally disconnected. -/
theorem encard_connectedComponents_of_finite {α : Type*} [TopologicalSpace α] [T1Space α]
    {s : Set α} (hs : s.Finite) : ENat.card (ConnectedComponents ↥s) = s.encard := by
  have : Finite ↥s := hs.to_subtype
  have : TotallyDisconnectedSpace ↥s := inferInstance
  have hbij : Function.Bijective (fun x : ↥s => (⟦x⟧ : ConnectedComponents ↥s)) := by
    refine ⟨fun x y h => ?_, fun C => ?_⟩
    · have h1 : connectedComponent x = connectedComponent y := Quotient.exact h
      rw [connectedComponent_eq_singleton, connectedComponent_eq_singleton] at h1
      simpa using h1
    · obtain ⟨x, hx⟩ := Quot.exists_rep C
      exact ⟨x, hx⟩
  calc ENat.card (ConnectedComponents ↥s)
      = ENat.card ↥s := ENat.card_congr (Equiv.ofBijective _ hbij).symm
    _ = s.encard := ENat.card_coe_set_eq s

/-- **The component bound at level `k` is equivalent to uniform finiteness at level `k`.**  The
forward direction is the boundary reduction of §2; the converse applies the component bound to a
family with finite fibres, where the components are the points. -/
theorem uniformFiniteness_iff_componentBound (k : ℕ) :
    HasUniformFiniteness S k ↔
      ∀ (W : Set (Space (k + 1))), S.Definable (k + 1) W →
        ∃ M : ℕ, ∀ a : Space k,
          ENat.card (ConnectedComponents ↥(fiber W a)) ≤ (M : ENat) := by
  refine ⟨fun hUF W hW => uniform_component_bound_of_uniformFiniteness_at k hUF W hW,
    fun h A hA hfin => ?_⟩
  obtain ⟨M, hM⟩ := h A hA
  refine ⟨M, fun x => ?_⟩
  have : Finite ↥(fiber A x) := (hfin x).to_subtype
  have hcard : ENat.card (ConnectedComponents ↥(fiber A x)) = ((fiber A x).ncard : ENat) := by
    rw [encard_connectedComponents_of_finite (hfin x), Set.coe_ncard_eq_encard]
  have hx := hM x
  rw [hcard] at hx
  exact_mod_cast hx

end
end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.bdFam_fiber_finite
#print axioms CountingOMinimal.exists_boundary_bound_at
#print axioms CountingOMinimal.exists_boundary_bound_of_uniformFiniteness
#print axioms CountingOMinimal.uniform_component_bound_of_uniformFiniteness_at
#print axioms CountingOMinimal.uniform_component_bound_of_uniformFiniteness
#print axioms CountingOMinimal.lemma_4_1_of_uniformFiniteness_alone
#print axioms CountingOMinimal.encard_connectedComponents_of_finite
#print axioms CountingOMinimal.uniformFiniteness_iff_componentBound
