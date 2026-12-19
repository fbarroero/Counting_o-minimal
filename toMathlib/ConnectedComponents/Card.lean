/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import Mathlib.Data.Set.Card
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Separation.Basic

/-!
# Counting connected components

The number of components of a union of preconnected sets is at most the
cardinality of the indexing type. For totally disconnected spaces, counting
components is the same as counting points.
-/

open Set Function

/-- Choose one covering set through a representative of each component.
Two components choosing the same set must agree by preconnectedness. -/
theorem ENat.card_connectedComponents_iUnion_le {X ι : Type*} [TopologicalSpace X]
    (J : ι → Set X) (hpre : ∀ i, IsPreconnected (J i)) :
    ENat.card (ConnectedComponents ↥(⋃ i, J i)) ≤ ENat.card ι := by
  classical
  let s := ⋃ i, J i
  have hrep : ∀ c : ConnectedComponents ↥s, ∃ x : ↥s, ConnectedComponents.mk x = c :=
    ConnectedComponents.surjective_coe
  choose x hx using hrep
  have hmem (c : ConnectedComponents ↥s) : ∃ i, (x c : X) ∈ J i := mem_iUnion.mp (x c).2
  choose k hk using hmem
  refine ENat.card_le_card_of_injective (f := k) ?_
  intro a b hab
  have hb : (x b : X) ∈ J (k a) := hab.symm ▸ hk b
  have h : (x b : X) ∈ connectedComponentIn s (x a : X) :=
    (hpre _).subset_connectedComponentIn (hk a) (subset_iUnion J _) hb
  rw [connectedComponentIn_eq_image (F := s) (x a).2] at h
  obtain ⟨y, hy, heq⟩ := h
  have hyb : y = x b := Subtype.ext heq
  rw [hyb] at hy
  exact (hx a).symm.trans ((ConnectedComponents.coe_eq_coe'.mpr hy).symm.trans (hx b))

/-- Each component of a totally disconnected space consists of a single point. -/
theorem ENat.card_connectedComponents_eq {X : Type*} [TopologicalSpace X]
    [TotallyDisconnectedSpace X] : ENat.card (ConnectedComponents X) = ENat.card X := by
  symm
  refine ENat.card_congr (Equiv.ofBijective ConnectedComponents.mk
    ⟨?_, ConnectedComponents.surjective_coe⟩)
  intro x y hxy
  have hx : x ∈ connectedComponent y := ConnectedComponents.coe_eq_coe'.mp hxy
  simpa only [connectedComponent_eq_singleton, mem_singleton_iff] using hx
