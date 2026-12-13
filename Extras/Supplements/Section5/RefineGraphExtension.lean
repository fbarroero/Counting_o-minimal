/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: C¹ refinement of a base adapted to a defining function, from restricted graph definability

Paper context: §5, Proposition 5.6.  `BandStep.c1RefinedBase_pos_all_proved` produces a C¹ cell
partition for a *total* definable function; the finiteness arguments have only a function on a base
cell, given by definability of its graph restricted to the base.  This file bridges that:

`PlanarGraphAssembly.exists_c1_cellPartitionAdapted_of_definableOn` — for a definable `X ⊆ Space n`
and `F` whose graph restricted to `X` is definable, there is a cell partition of `X` adapted to the
graph of `F` on which `F` is `C¹` (zero-extension `extendReal X F`, the landed all-dimension C¹
refinement, and restriction back through `extendReal_of_mem`).  Planar specialization included.

Provenance: swarm `smxena9sl`, member m5; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section3.C1Band

namespace CountingOMinimal

open Set Function
open scoped NNReal ENNReal

noncomputable section

/-- A C1 refined cell partition for a function known definable only by its restricted
graph.  The global-graph input of `C1RefinedBase` is supplied by its zero extension. -/
theorem exists_c1_cellPartitionAdapted_of_definableOn
    (S : OMinStructure) {n : ℕ} (hn : 1 ≤ n)
    {X : Set (Space n)} {F : Space n → ℝ}
    (hXdef : S.Definable n X)
    (hFd : S.Definable (n + 1)
      {q | init q ∈ X ∧ lastCoord q = F (init q)}) :
    ∃ D : Finset (Set (Space n)),
      IsCellPartitionAdapted S n D X ∧
        ∀ C ∈ D, C ⊆ X → ContDiffOn ℝ 1 F C := by
  classical
  have hD : DRealOn S n X F := (dRealOn_iff (S := S)).2 hFd
  let G : Space n → ℝ := extendReal X F
  have hGd : S.Definable (n + 1) (graphOn G) :=
    definable_graphOn_extendReal hXdef hD
  obtain ⟨D, hDadapted, -, hcont⟩ :=
    BandStep.c1RefinedBase_pos_all_proved S n hn
      (∅ : Finset (Set (Space n))) {G} X
      (by simp) (by simpa using hGd) hXdef
  refine ⟨D, hDadapted, ?_⟩
  intro C hC hCX
  exact (hcont C hC G (Finset.mem_singleton_self G)).congr
    (fun x hx => (extendReal_of_mem (hCX hx)).symm)

/-- Planar interface for the graph-cell assembly. -/
theorem exists_c1_cellPartitionAdapted_plane_of_definableOn
    (S : OMinStructure) {X : Set (Space 2)} {F : Space 2 → ℝ}
    (hXdef : S.Definable 2 X)
    (hFd : S.Definable 3
      {q | init q ∈ X ∧ lastCoord q = F (init q)}) :
    ∃ D : Finset (Set (Space 2)),
      IsCellPartitionAdapted S 2 D X ∧
        ∀ C ∈ D, C ⊆ X → ContDiffOn ℝ 1 F C :=
  exists_c1_cellPartitionAdapted_of_definableOn S (by omega) hXdef hFd

end
end CountingOMinimal

#print axioms CountingOMinimal.exists_c1_cellPartitionAdapted_of_definableOn
#print axioms CountingOMinimal.exists_c1_cellPartitionAdapted_plane_of_definableOn
