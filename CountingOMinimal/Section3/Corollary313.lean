/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Barroero--Widmer, Corollary 3.13 for `n = 1`, from cell decomposition

Paper: F. Barroero and M. Widmer, *Counting Lattice Points and O-Minimal Structures*,
IMRN 2014 (18), 4932--4957, §3.

The task: for a definable family `W ⊆ ℝ^{k+1}` of subsets of `ℝ`, the number of connected
components of the fibres `W_a` (`a ∈ ℝ^k`) is bounded by a constant `M` depending on `W` only,

  `∃ M, ∀ a : Space k, ENat.card (ConnectedComponents ↥(fiber W a)) ≤ M`.

The paper derives this from cell decomposition (Theorem 3.6): take a decomposition `D` of
`ℝ^{k+1}` partitioning `W`; at each parameter `a` the fibre `W_a` is the union of the fibres
`C_a = fiber C a`, `C ∈ D`, and each `C_a` is a cell of `ℝ` (Proposition 3.12), hence
connected (Lemma 3.4), so `W_a` is a union of at most `|D|` connected sets and therefore has
at most `|D|` connected components.

**This file proves that reduction, and nothing else: it needs no o-minimality, no
monotonicity theorem and no definable choice.**  The single remaining input is Theorem 3.6
(cell decomposition), which the paper cites from van den Dries, *Tame Topology*, 3.2.11.

## Contents

* `init_pair_one`, `lastCoord_pair_one`, `pair_of_space_zero`: the coordinate bookkeeping for the
  fibre `fiber C a ⊆ ℝ` of a set `C ⊆ ℝ^{k+1}`.
* `isPreconnected_fiber_graph`, `isPreconnected_fiber_ivl`, `isPreconnected_fiber_isCell`:
  **the fibre of a cell at a parameter is empty, a point, or an open interval** (in particular
  preconnected).  This is the sharp form of Proposition 3.12 for `n = 1`; note that neither
  the continuity of `f`, `g` (which `IsCell.graph`/`IsCell.ivl` carry) nor Lemma 3.4 is
  needed, because the fibre is not merely connected but *computed*.
* `isCell_fiber_graph`, `isCell_fiber_ivl`, `isCell_fiber_isCell` (Proposition 3.12, `n = 1`):
  the fibre of a cell is a cell.
* `ENat.card_connectedComponents_biUnion_le`: **a union of a finite family of preconnected
  sets has at most as many connected components as the family has members.**
* `uniform_component_bound_of_cellFamily`: the component bound from a finite family of cells
  covering `W`, each either inside `W` or disjoint from it (this is what Theorem 3.6 +
  Definition 3.5 provide).
* `uniform_component_bound_of_isDecomposition`: the same from the interface's
  `IsDecomposition` + `Partitions`, for `0 < k`.
* `one_dim_component_bound`: the `k = 0` case, discharged outright from the o-minimality
  axiom.
* `uniform_component_bound_of_theorem_3_6`: **the headline**, with Theorem 3.6 as an explicit
  hypothesis.

No `sorry`, no `axiom`, no `native_decide`.
-/
import Mathlib
import CountingOMinimal.Basic
import CountingOMinimal.Section3Defs
import CountingOMinimal.Section3.Cells
import CountingOMinimal.Section3.Elementary
import CountingOMinimal.Section4.Reduction

open Set Filter Topology

namespace CountingOMinimal

variable {S : OMinStructure}

/-! ## Coordinate bookkeeping

The fibre of `C ⊆ ℝ^{k+1}` at `a ∈ ℝ^k` is `fiber C a = {x ∈ ℝ : (a,x) ∈ C}`; the two
computations `init (a, x) = a`, `lastCoord (a, x) = x 0` are what makes the cell constructors
of Definition 3.3 evaluate at a parameter. -/

theorem init_pair_one {m : ℕ} (a : Space m) (x : Space 1) : init (pair a x) = a := by
  funext i
  have h : (Fin.castSucc i : Fin (m + 1)) = Fin.castAdd 1 i := Fin.ext rfl
  rw [init, h, pair, Fin.append_left]

theorem lastCoord_pair_one {m : ℕ} (a : Space m) (x : Space 1) : lastCoord (pair a x) = x 0 := by
  have h : (Fin.last m : Fin (m + 1)) = Fin.natAdd m (0 : Fin 1) := Fin.ext (by simp)
  rw [lastCoord, h, pair, Fin.append_right]

theorem pair_of_space_zero (a : Space 0) (x : Space 1) : pair a x = x := by
  funext i
  have h : i = Fin.natAdd 0 i := Fin.ext (by simp)
  conv_lhs => rw [h]
  rw [pair, Fin.append_right]

/-! ## The fibres of a cell

For a cell `C ⊆ ℝ^{k+1}` the fibre `C_a` is: empty, if `a` is not in the projection of `C`;
the singleton `{f a}`, in the graph case; the open interval `(f a, g a)`, in the `ivl` case;
and in the base cases (`k = 0`) all of `C`, a point or an interval.  All of these are
preconnected, and the first three are cells of `ℝ` in the sense of Definition 3.3. -/

theorem isPreconnected_fiber_graph {N : ℕ} {X : Set (Space N)} {f : Space N → ℝ} (a : Space N) :
    IsPreconnected (fiber {p : Space (N + 1) | init p ∈ X ∧ lastCoord p = f (init p)} a) := by
  by_cases ha : a ∈ X
  · have h : fiber {p : Space (N + 1) | init p ∈ X ∧ lastCoord p = f (init p)} a
        = {x : Space 1 | x 0 = f a} := by
      ext x
      simp only [mem_fiber, mem_ofPred_eq, init_pair_one, lastCoord_pair_one]
      simp [ha]
    rw [h]
    exact isPreconnected_point_cell
  · have h : fiber {p : Space (N + 1) | init p ∈ X ∧ lastCoord p = f (init p)} a = ∅ := by
      ext x
      simp only [mem_fiber, mem_ofPred_eq, init_pair_one, lastCoord_pair_one, mem_empty_iff_false]
      simp [ha]
    rw [h]
    exact isPreconnected_empty

theorem isPreconnected_fiber_ivl {N : ℕ} {X : Set (Space N)} {f g : Space N → EReal}
    (hfg : ∀ x ∈ X, f x < g x) (a : Space N) :
    IsPreconnected (fiber {p : Space (N + 1) | init p ∈ X ∧
      f (init p) < ((lastCoord p : ℝ) : EReal) ∧ ((lastCoord p : ℝ) : EReal) < g (init p)} a) := by
  by_cases ha : a ∈ X
  · have h : fiber {p : Space (N + 1) | init p ∈ X ∧
        f (init p) < ((lastCoord p : ℝ) : EReal) ∧ ((lastCoord p : ℝ) : EReal) < g (init p)} a
        = {x : Space 1 | f a < ((x 0 : ℝ) : EReal) ∧ ((x 0 : ℝ) : EReal) < g a} := by
      ext x
      simp only [mem_fiber, mem_ofPred_eq, init_pair_one, lastCoord_pair_one]
      simp [ha]
    rw [h]
    exact (isConnected_interval_cell (hfg a ha)).2
  · have h : fiber {p : Space (N + 1) | init p ∈ X ∧
        f (init p) < ((lastCoord p : ℝ) : EReal) ∧ ((lastCoord p : ℝ) : EReal) < g (init p)} a
        = ∅ := by
      ext x
      simp only [mem_fiber, mem_ofPred_eq, init_pair_one, lastCoord_pair_one, mem_empty_iff_false]
      simp [ha]
    rw [h]
    exact isPreconnected_empty

/-- **The fibre of a cell `C ⊆ ℝ^{k+1}` at `a ∈ ℝ^k` is preconnected.** -/
theorem isPreconnected_fiber_isCell {N : ℕ} {C : Set (Space (N + 1))} {d : ℕ}
    (hC : IsCell S (N + 1) C d) (a : Space N) : IsPreconnected (fiber C a) := by
  cases hC with
  | point r =>
    have h : fiber {x : Space (0 + 1) | x 0 = r} a = {x : Space 1 | x 0 = r} := by
      ext x
      simp only [mem_fiber, mem_ofPred_eq]
      rw [pair_of_space_zero a]
    rw [h]
    exact isPreconnected_point_cell
  | interval lo hi hlt =>
    have h : fiber {x : Space (0 + 1) | lo < (x 0 : EReal) ∧ (x 0 : EReal) < hi} a
        = {x : Space 1 | lo < (x 0 : EReal) ∧ (x 0 : EReal) < hi} := by
      ext x
      simp only [mem_fiber, mem_ofPred_eq]
      rw [pair_of_space_zero a]
    rw [h]
    exact (isConnected_interval_cell hlt).2
  | graph hX hf hd => exact isPreconnected_fiber_graph a
  | ivl hX hf hg hfd hgd hfg => exact isPreconnected_fiber_ivl hfg a

/-- **Proposition 3.12** for `n = 1`, graph case: the fibre of a graph cell at a parameter in
its projection is a point-cell. -/
theorem isCell_fiber_graph {N : ℕ} {X : Set (Space N)} {f : Space N → ℝ} {a : Space N}
    (ha : a ∈ X) :
    ∃ d' : ℕ,
      IsCell S 1 (fiber {p : Space (N + 1) | init p ∈ X ∧ lastCoord p = f (init p)} a) d' := by
  refine ⟨0, ?_⟩
  have h : fiber {p : Space (N + 1) | init p ∈ X ∧ lastCoord p = f (init p)} a
      = {x : Space 1 | x 0 = f a} := by
    ext x
    simp only [mem_fiber, mem_ofPred_eq, init_pair_one, lastCoord_pair_one]
    simp [ha]
  rw [h]
  exact IsCell.point (f a)

/-- **Proposition 3.12** for `n = 1`, `ivl` case: the fibre of a region cell at a parameter in
its projection is an interval-cell. -/
theorem isCell_fiber_ivl {N : ℕ} {X : Set (Space N)} {f g : Space N → EReal} {a : Space N}
    (ha : a ∈ X) (hfg : ∀ x ∈ X, f x < g x) :
    ∃ d' : ℕ, IsCell S 1 (fiber {p : Space (N + 1) | init p ∈ X ∧
      f (init p) < ((lastCoord p : ℝ) : EReal) ∧
      ((lastCoord p : ℝ) : EReal) < g (init p)} a) d' := by
  refine ⟨1, ?_⟩
  have h : fiber {p : Space (N + 1) | init p ∈ X ∧
      f (init p) < ((lastCoord p : ℝ) : EReal) ∧
      ((lastCoord p : ℝ) : EReal) < g (init p)} a
      = {x : Space 1 | f a < ((x 0 : ℝ) : EReal) ∧ ((x 0 : ℝ) : EReal) < g a} := by
    ext x
    simp only [mem_fiber, mem_ofPred_eq, init_pair_one, lastCoord_pair_one]
    simp [ha]
  rw [h]
  exact IsCell.interval (f a) (g a) (hfg a ha)

/-- **Proposition 3.12** (Barroero--Widmer), first claim, in the case `n = 1`: if `C ⊆ ℝ^{k+1}`
is a cell and the fibre `C_a` is nonempty, then `C_a` is a cell of `ℝ`. -/
theorem isCell_fiber_isCell {N : ℕ} {C : Set (Space (N + 1))} {d : ℕ}
    (hC : IsCell S (N + 1) C d) {a : Space N} (ha : ∃ x : Space 1, pair a x ∈ C) :
    ∃ d' : ℕ, IsCell S 1 (fiber C a) d' := by
  cases hC with
  | point r =>
    refine ⟨0, ?_⟩
    have h : fiber {x : Space (0 + 1) | x 0 = r} a = {x : Space 1 | x 0 = r} := by
      ext x
      simp only [mem_fiber, mem_ofPred_eq]
      rw [pair_of_space_zero a]
    rw [h]
    exact IsCell.point r
  | interval lo hi hlt =>
    refine ⟨1, ?_⟩
    have h : fiber {x : Space (0 + 1) | lo < (x 0 : EReal) ∧ (x 0 : EReal) < hi} a
        = {x : Space 1 | lo < (x 0 : EReal) ∧ (x 0 : EReal) < hi} := by
      ext x
      simp only [mem_fiber, mem_ofPred_eq]
      rw [pair_of_space_zero a]
    rw [h]
    exact IsCell.interval lo hi hlt
  | graph hX hf hd =>
    obtain ⟨x, hx⟩ := ha
    simp only [mem_ofPred_eq] at hx
    rw [init_pair_one] at hx
    exact isCell_fiber_graph hx.1
  | ivl hX hf hg hfd hgd hfg =>
    obtain ⟨x, hx⟩ := ha
    simp only [mem_ofPred_eq] at hx
    rw [init_pair_one] at hx
    exact isCell_fiber_ivl hx.1 hfg

/-! ## A finite union of preconnected sets -/

theorem isPreconnected_subtype_preimage {α : Type*} [TopologicalSpace α] {X A : Set α}
    (hAX : A ⊆ X) (hA : IsPreconnected A) : IsPreconnected {z : ↥X | z.val ∈ A} := by
  have h : {z : ↥X | z.val ∈ A} = (fun z : ↥A => (⟨z.val, hAX z.2⟩ : ↥X)) '' univ := by
    ext z
    constructor
    · intro hz
      exact ⟨⟨z.val, hz⟩, trivial, Subtype.ext rfl⟩
    · rintro ⟨w, -, hw⟩
      rw [← hw]
      exact w.2
  rw [h]
  have hA' : PreconnectedSpace ↥A := isPreconnected_iff_preconnectedSpace.mp hA
  exact (isPreconnected_univ (α := ↥A)).image _ (by fun_prop)

/-- **A union of a finite family of preconnected sets has at most as many connected
components as the family has members.**  (Each component contains a point of at least one
member, and each member lies in a single component.) -/
theorem ENat.card_connectedComponents_biUnion_le {α : Type*} [TopologicalSpace α]
    {ι : Type*} (s : Finset ι) (A : ι → Set α) (hA : ∀ i ∈ s, IsPreconnected (A i)) :
    ENat.card (ConnectedComponents ↥(⋃ i ∈ s, A i)) ≤ (s.card : ENat) := by
  classical
  set X : Set α := ⋃ i ∈ s, A i with hX
  have hmem : ∀ z : ↥X, ∃ i ∈ s, z.val ∈ A i := by
    intro z
    have hz : z.val ∈ ⋃ i ∈ s, A i := z.2
    simpa only [mem_iUnion, exists_prop] using hz
  let rep : ConnectedComponents ↥X → ↥X := fun c =>
    Classical.choose (ConnectedComponents.surjective_coe c)
  have rep_spec : ∀ c, (rep c : ConnectedComponents ↥X) = c := fun c =>
    Classical.choose_spec (ConnectedComponents.surjective_coe c)
  let Φ : ConnectedComponents ↥X → ↥s := fun c =>
    ⟨(hmem (rep c)).choose, (hmem (rep c)).choose_spec.1⟩
  have hΦ : Function.Injective Φ := by
    intro c c' hcc
    have hval : (hmem (rep c)).choose = (hmem (rep c')).choose := congrArg Subtype.val hcc
    set i : ι := (hmem (rep c)).choose with hi
    have his : i ∈ s := (hmem (rep c)).choose_spec.1
    have hy : (rep c).val ∈ A i := (hmem (rep c)).choose_spec.2
    have hy' : (rep c').val ∈ A i := by
      have := (hmem (rep c')).choose_spec.2
      rwa [← hval] at this
    have hpre : IsPreconnected {z : ↥X | z.val ∈ A i} :=
      isPreconnected_subtype_preimage (fun z hz => by
        have : z ∈ ⋃ i ∈ s, A i := mem_biUnion his hz
        simpa only [hX, mem_iUnion] using this) (hA i his)
    have hc : ((rep c' : ↥X) : ConnectedComponents ↥X) = (rep c) :=
      ConnectedComponents.coe_eq_coe'.mpr (hpre.subset_connectedComponent hy hy')
    exact (rep_spec c).symm.trans (hc.symm.trans (rep_spec c'))
  calc ENat.card (ConnectedComponents ↥X) ≤ ENat.card ↥s := ENat.card_le_card_of_injective hΦ
    _ = (Fintype.card ↥s : ENat) := ENat.card_eq_coe_fintype_card
    _ = (s.card : ENat) := by rw [Fintype.card_coe]

/-- **The topological core of Corollary 3.13.**  If a set `W` is covered by a finite family of
preconnected sets, each of them either inside `W` or disjoint from it, then `W` has at most
`s.card` connected components.  (Cells are one source of such a family; any finite family of
preconnected definable pieces would do.) -/
theorem ENat.card_connectedComponents_le_card_of_preconnected_cover {α : Type*}
    [TopologicalSpace α] {ι : Type*} (s : Finset ι) (A : ι → Set α) {W : Set α}
    (hsub : W ⊆ ⋃ i ∈ s, A i) (hpart : ∀ i ∈ s, A i ⊆ W ∨ Disjoint (A i) W)
    (hpre : ∀ i ∈ s, IsPreconnected (A i)) :
    ENat.card (ConnectedComponents ↥W) ≤ (s.card : ENat) := by
  classical
  set s' : Finset ι := s.filter (fun i => A i ⊆ W) with hs'
  have hW : W = ⋃ i ∈ s', A i := by
    refine le_antisymm ?_ ?_
    · intro x hx
      obtain ⟨i, hi, hxi⟩ : ∃ i ∈ s, x ∈ A i := by
        simpa only [mem_iUnion, exists_prop] using hsub hx
      exact mem_biUnion (Finset.mem_filter.2 ⟨hi, by
        rcases hpart i hi with h | h
        · exact h
        · exact absurd hx (Set.disjoint_left.1 h hxi)⟩) hxi
    · refine iUnion₂_subset fun i hi => ?_
      exact (Finset.mem_filter.1 hi).2
  rw [hW]
  refine le_trans (ENat.card_connectedComponents_biUnion_le s' A (fun i hi => ?_)) ?_
  · exact hpre i (Finset.mem_filter.1 hi).1
  · exact ENat.natCast_le_natCast.2 (Finset.card_filter_le s (fun i => A i ⊆ W))

/-! ## The component bound from a finite adapted family of cells -/

/-- **Corollary 3.13 (`n = 1`), combinatorial form.**  Let `D` be a finite family of cells of
`ℝ^{k+1}` which covers `W` and partitions it (every cell is either inside `W` or disjoint from
it).  Then every fibre `W_a` has at most `D.card` connected components.

This is exactly what Theorem 3.6 + Definition 3.5 give, and all that the paper's proof of
Corollary 3.13 uses. -/
theorem uniform_component_bound_of_cellFamily {k : ℕ} {W : Set (Space (k + 1))}
    (D : Finset (Set (Space (k + 1))))
    (hcell : ∀ C ∈ D, ∃ d : ℕ, IsCell S (k + 1) C d)
    (hsub : ∀ p ∈ W, ∃ C ∈ D, p ∈ C)
    (hpart : Partitions D W) :
    ∀ a : Space k, ENat.card (ConnectedComponents ↥(fiber W a)) ≤ (D.card : ENat) := by
  classical
  intro a
  -- the cells that lie inside `W` cover `W` and cover nothing else
  set D' : Finset (Set (Space (k + 1))) := D.filter (fun C => C ⊆ W) with hD'
  have hWeq : fiber W a = ⋃ C ∈ (D' : Set (Set (Space (k + 1)))), fiber C a := by
    ext x
    rw [mem_fiber]
    constructor
    · intro hxW
      obtain ⟨C, hCD, hxC⟩ := hsub _ hxW
      have hCW : C ⊆ W := by
        rcases hpart C hCD with h | h
        · exact h
        · exact absurd hxW (Set.disjoint_left.1 h hxC)
      refine mem_biUnion (s := (D' : Set (Set (Space (k + 1)))) ) ?_ hxC
      simp only [hD', Finset.mem_coe, Finset.mem_filter]
      exact ⟨hCD, hCW⟩
    · intro hx
      simp only [mem_iUnion, exists_prop] at hx
      obtain ⟨C, hC, hxC⟩ := hx
      rw [mem_fiber] at hxC
      rw [hD'] at hC
      exact (Finset.mem_filter.1 hC).2 hxC
  rw [hWeq, Finset.set_biUnion_coe]
  have hpre : ∀ C ∈ D', IsPreconnected (fiber C a) := by
    intro C hC
    rw [hD'] at hC
    obtain ⟨hCD, -⟩ := Finset.mem_filter.1 hC
    obtain ⟨d, hd⟩ := hcell C hCD
    exact isPreconnected_fiber_isCell hd a
  refine le_trans (ENat.card_connectedComponents_biUnion_le D' (fun C => fiber C a) hpre) ?_
  exact ENat.natCast_le_natCast.2 (Finset.card_filter_le D (fun C => C ⊆ W))

/-- **Corollary 3.13 (`n = 1`), from a decomposition.**  If `D` is a decomposition of
`ℝ^{k+1}` (Definition 3.5) partitioning `W`, then `M = D.card` bounds the number of connected
components of every fibre.  The hypothesis `0 < k` is the paper's implicit `n ≥ 1`
(fidelity note 2 of the statement layer); for `k = 0` see `one_dim_component_bound`. -/
theorem uniform_component_bound_of_isDecomposition {k : ℕ} (hk : 0 < k)
    {W : Set (Space (k + 1))} {D : Finset (Set (Space (k + 1)))}
    (hD : IsDecomposition S (k + 1) D) (hpart : Partitions D W) :
    ∀ a : Space k, ENat.card (ConnectedComponents ↥(fiber W a)) ≤ (D.card : ENat) := by
  cases hD with
  | cut a ha => omega
  | succ hcell hcover hdisj hproj =>
    exact uniform_component_bound_of_cellFamily D hcell (fun p _ => hcover p) hpart

/-- **Corollary 3.13 (`n = 1`), cell clause.**  From a finite family of pairwise disjoint cells
covering `W`, each either inside `W` or disjoint from it — the data of an adapted decomposition —
every fibre `W_a` is partitioned into at most `D.card` cells of `ℝ`.

This is the paper's "`S_a` can be partitioned into at most `M_S` cells", for `n = 1`. -/
theorem cell_partition_fiber {k : ℕ} {W : Set (Space (k + 1))}
    (D : Finset (Set (Space (k + 1))))
    (hcell : ∀ C ∈ D, ∃ d : ℕ, IsCell S (k + 1) C d)
    (hdisj : ∀ C ∈ D, ∀ C' ∈ D, C ≠ C' → Disjoint C C')
    (hsub : ∀ p ∈ W, ∃ C ∈ D, p ∈ C)
    (hpart : Partitions D W) (a : Space k) :
    ∃ E : Finset (Set (Space 1)),
      (∀ C ∈ E, ∃ d : ℕ, IsCell S 1 C d) ∧ IsPartitionOf E (fiber W a) ∧ E.card ≤ D.card := by
  classical
  -- the cells inside `W` with nonempty fibre at `a`
  set D' : Finset (Set (Space (k + 1))) := D.filter (fun C => C ⊆ W ∧ (fiber C a).Nonempty)
    with hD'
  refine ⟨D'.image (fun C => fiber C a), ?_, ?_, ?_⟩
  · -- each member is a cell of `ℝ`
    intro C hC
    obtain ⟨C₀, hC₀, rfl⟩ := Finset.mem_image.1 hC
    rw [hD'] at hC₀
    obtain ⟨hC₀D, hC₀W, hC₀ne⟩ := Finset.mem_filter.1 hC₀
    obtain ⟨d, hd⟩ := hcell C₀ hC₀D
    exact isCell_fiber_isCell hd hC₀ne
  · -- the members partition the fibre
    refine ⟨?_, ?_, ?_⟩
    · -- each is inside the fibre
      intro C hC
      obtain ⟨C₀, hC₀, rfl⟩ := Finset.mem_image.1 hC
      rw [hD'] at hC₀
      obtain ⟨-, hC₀W, -⟩ := Finset.mem_filter.1 hC₀
      intro x hx
      exact hC₀W hx
    · -- pairwise disjoint
      intro C hC C' hC' hne'
      obtain ⟨C₀, hC₀, rfl⟩ := Finset.mem_image.1 hC
      obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.1 hC'
      rw [hD'] at hC₀ hC₁
      obtain ⟨hC₀D, -⟩ := Finset.mem_filter.1 hC₀
      obtain ⟨hC₁D, -⟩ := Finset.mem_filter.1 hC₁
      by_cases h01 : C₀ = C₁
      · exact absurd (by rw [h01]) hne'
      · have hdj : Disjoint C₀ C₁ := hdisj C₀ hC₀D C₁ hC₁D h01
        rw [Set.disjoint_left] at hdj ⊢
        rintro x hx hx'
        exact hdj hx hx'
    · -- the members cover the fibre
      intro x hx
      have hxW : pair a x ∈ W := hx
      obtain ⟨C₀, hC₀D, hxC₀⟩ := hsub _ hxW
      have hC₀W : C₀ ⊆ W := by
        rcases hpart C₀ hC₀D with h | h
        · exact h
        · exact absurd hxW (Set.disjoint_left.1 h hxC₀)
      refine mem_iUnion.2 ⟨fiber C₀ a, mem_iUnion.2 ⟨Finset.mem_image.2 ⟨C₀, ?_, rfl⟩, hxC₀⟩⟩
      rw [hD']
      exact Finset.mem_filter.2 ⟨hC₀D, hC₀W, ⟨x, hxC₀⟩⟩
  · -- at most `D.card` members
    refine le_trans (Finset.card_image_le) ?_
    rw [hD']
    exact Finset.card_filter_le D _

/-- **Corollary 3.13 (`n = 1`) from a decomposition**: both clauses — the cell partition of each
fibre and the component bound — with `M = D.card`. -/
theorem corollary_3_13_one {k : ℕ} (hk : 0 < k) {W : Set (Space (k + 1))}
    {D : Finset (Set (Space (k + 1)))} (hD : IsDecomposition S (k + 1) D)
    (hpart : Partitions D W) :
    ∃ M : ℕ, ∀ a : Space k,
      (∃ E : Finset (Set (Space 1)),
          (∀ C ∈ E, ∃ d : ℕ, IsCell S 1 C d) ∧ IsPartitionOf E (fiber W a) ∧ E.card ≤ M) ∧
        ENat.card (ConnectedComponents ↥(fiber W a)) ≤ (M : ENat) := by
  cases hD with
  | cut a ha => omega
  | succ hcell hcover hdisj hproj =>
    exact ⟨D.card, fun a =>
      ⟨cell_partition_fiber D hcell hdisj (fun p _ => hcover p) hpart a,
       uniform_component_bound_of_cellFamily D hcell (fun p _ => hcover p) hpart a⟩⟩

/-- **Corollary 3.13 (`n = 1`) from Theorem 3.6**, in the shape of the statement layer's
`corollary_3_13` (both conjuncts, with `M` chosen before `a`). -/
theorem corollary_3_13_one_of_theorem_3_6
    (h36 : ∀ (n : ℕ), 0 < n → ∀ (A : Set (Space n)), S.Definable n A →
      ∃ D : Finset (Set (Space n)), IsDecomposition S n D ∧ Partitions D A)
    {k : ℕ} (hk : 0 < k) {Z : Set (Space (k + 1))} (hZ : S.IsDefinableFamily Z) :
    ∃ M : ℕ, ∀ a : Space k,
      (∃ D : Finset (Set (Space 1)),
          (∀ C ∈ D, ∃ d : ℕ, IsCell S 1 C d) ∧ IsPartitionOf D (fiber Z a) ∧ D.card ≤ M) ∧
        ENat.card (ConnectedComponents ↥(fiber Z a)) ≤ (M : ENat) := by
  obtain ⟨D, hD, hpart⟩ := h36 (k + 1) (by omega) Z hZ
  exact corollary_3_13_one hk hD hpart

/-! ## The base case `k = 0`: the component bound from o-minimality -/

/-- The canonical bijection `ℝ → ℝ¹`, `t ↦ (t)`. -/
def phiOne : ℝ → Space 1 := fun t _ => t

theorem phiOne_injective : Function.Injective phiOne := by
  intro s t h
  have := congrFun h 0
  simpa [phiOne] using this

theorem phiOne_surjective (x : Space 1) : phiOne (x 0) = x := by
  funext j
  rw [Subsingleton.elim j 0]
  rfl

/-- A definable subset of `ℝ` has at most `h` connected components, where `h` is the Davenport
constant of the o-minimality axiom.  (This is the only place where o-minimality is used.) -/
theorem one_dim_component_bound {W : Set (Space (0 + 1))} (hW : S.Definable (0 + 1) W) :
    ∃ M : ℕ, ∀ a : Space 0, ENat.card (ConnectedComponents ↥(fiber W a)) ≤ (M : ENat) := by
  obtain ⟨h, I, hI, hWeq⟩ := S.ominimal W hW
  refine ⟨h, fun a => ?_⟩
  -- `W` is the union of the at most `h` intervals `I i`, transported to `Space 1`
  have hfib : fiber W a = ⋃ i ∈ (Finset.univ : Finset (Fin h)), phiOne '' (I i) := by
    ext x
    rw [mem_fiber, pair_of_space_zero a]
    constructor
    · intro hxW
      have h1 : x 0 ∈ ⋃ k, I k := by
        rw [← hWeq]
        have hx' : phiOne (x 0) ∈ W := by
          rw [phiOne_surjective x]
          exact hxW
        exact hx'
      obtain ⟨i, hi⟩ := mem_iUnion.1 h1
      exact mem_biUnion (s := ((Finset.univ : Finset (Fin h)) : Set (Fin h)))
        (by simp) ⟨x 0, hi, phiOne_surjective x⟩
    · intro hx
      simp only [mem_iUnion, exists_prop] at hx
      obtain ⟨i, -, y, hy, hxy⟩ := hx
      have h1 : y ∈ ⋃ k, I k := mem_iUnion.2 ⟨i, hy⟩
      rw [← hWeq] at h1
      rwa [← hxy]
  rw [hfib]
  have hpre : ∀ i ∈ (Finset.univ : Finset (Fin h)), IsPreconnected (phiOne '' (I i)) := by
    intro i _
    exact (hI i).isPreconnected.image _ (continuous_pi (fun _ => continuous_id)).continuousOn
  refine le_trans (ENat.card_connectedComponents_biUnion_le _ _ hpre) ?_
  simp

/-- **The headline bound, with Theorem 3.6 (cell decomposition) as an explicit hypothesis.**

`h36` is the paper's Theorem 3.6 as stated in `CountingOMinimal/Section3.lean`
(for every `n ≥ 1`, every definable `A ⊆ ℝⁿ` admits a decomposition of `ℝⁿ` partitioning it).
Given it, the definable family `W ⊆ ℝ^{k+1}` has uniformly bounded fibres. -/
theorem uniform_component_bound_of_theorem_3_6
    (h36 : ∀ (n : ℕ), 0 < n → ∀ (A : Set (Space n)), S.Definable n A →
      ∃ D : Finset (Set (Space n)), IsDecomposition S n D ∧ Partitions D A) :
    ∀ {k : ℕ} {W : Set (Space (k + 1))}, S.Definable (k + 1) W →
      ∃ M : ℕ, ∀ a : Space k, ENat.card (ConnectedComponents ↥(fiber W a)) ≤ (M : ENat) := by
  intro k W hW
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    exact one_dim_component_bound hW
  · obtain ⟨D, hD, hpart⟩ := h36 (k + 1) (by omega) W hW
    exact ⟨D.card, uniform_component_bound_of_isDecomposition hk hD hpart⟩

end CountingOMinimal

/-! ## The hypothesis `h313` of `CountingOMinimal/Section4/Reduction.lean`

§4 carries the component clause of Corollary 3.13 for one-dimensional fibres as the hypothesis
`h313`.  The theorem above *is* `h313`, with Theorem 3.6 as the only missing input; this
discharges `h313` and hence the paper's Lemma 4.1 down to Theorem 3.6. -/

namespace CountingOMinimal

variable {S : OMinStructure}

/-- `h313` of §4, from Theorem 3.6. -/
theorem h313_of_theorem_3_6
    (h36 : ∀ (n : ℕ), 0 < n → ∀ (A : Set (Space n)), S.Definable n A →
      ∃ D : Finset (Set (Space n)), IsDecomposition S n D ∧ Partitions D A) :
    ∀ {k : ℕ} (W : Set (Space (k + 1))), S.Definable (k + 1) W →
      ∃ M : ℕ, ∀ a : Space k, ENat.card (ConnectedComponents ↥(fiber W a)) ≤ M := by
  intro k W hW
  exact uniform_component_bound_of_theorem_3_6 (S := S) h36 hW

/-- **Lemma 4.1** (Barroero--Widmer, §4) with Theorem 3.6 as the only missing input: for a
definable family `Z ⊆ ℝ^{m+n}` there is `M = M_Z` such that for every `T ∈ ℝ^m` and every
endomorphism `Ψ` of `ℝⁿ`, `M` is a Davenport constant for `Ψ(Z_T)`.

Compare `lemma_4_1_proof` in `CountingOMinimal/Section4/Reduction.lean`, which carries `h313` as a
hypothesis; here it is discharged from Theorem 3.6. -/
theorem lemma_4_1_of_theorem_3_6 {m n : ℕ} (S : OMinStructure) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z)
    (h36 : ∀ (N : ℕ), 0 < N → ∀ (A : Set (Space N)), S.Definable N A →
      ∃ D : Finset (Set (Space N)), IsDecomposition S N D ∧ Partitions D A) :
    ∃ M : ℕ, ∀ (T : Space m) (Ψ : Space n →ₗ[ℝ] Space n),
      IsDavenportConstant M (Ψ '' fiber Z T) :=
  lemma_4_1_proof S Z hZ (fun {_} W hW => h313_of_theorem_3_6 (S := S) h36 W hW)

/-! ## Coordinate bookkeeping for a general fibre -/

theorem init_pair_gen {m n : ℕ} (a : Space m) (x : Space (n + 1)) :
    init (pair (m := m) (n := n + 1) a x : Space ((m + n) + 1)) =
      pair (m := m) (n := n) a (init x) := by
  funext i
  simp only [init, pair, Fin.append_apply, Fin.val_castSucc]
  split_ifs with h <;> congr 1

theorem lastCoord_pair_gen {m n : ℕ} (a : Space m) (x : Space (n + 1)) :
    lastCoord (pair (m := m) (n := n + 1) a x : Space ((m + n) + 1)) = lastCoord x := by
  simp only [lastCoord, pair, Fin.append_apply]
  split_ifs with h
  · exact absurd h (by simp)
  · congr 1
    exact Fin.ext (by simp)

theorem continuous_pair_left {m n : ℕ} (a : Space m) : Continuous (fun y : Space n => pair a y) := by
  refine continuous_pi (fun i => ?_)
  by_cases h : (i : ℕ) < m
  · have hc : (fun y : Space n => (pair a y) i) = fun _ => a ⟨i.1, h⟩ := by
      funext y
      exact Fin.append_left _ _ ⟨i.1, h⟩
    rw [hc]
    exact continuous_const
  · have hc : (fun y : Space n => (pair a y) i) = fun y => y ⟨i.1 - m, by omega⟩ := by
      funext y
      rw [pair, Fin.append_apply, dite_eq_right h]
    rw [hc]
    exact continuous_apply _

/-- A subsingleton set is preconnected. -/
theorem isPreconnected_of_subsingleton {α : Type*} [TopologicalSpace α] {s : Set α}
    [Subsingleton α] : IsPreconnected s := by
  rcases s.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h]; exact isPreconnected_empty
  · have h' : s = {x} := by
      refine Set.eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => Subsingleton.elim y x⟩
    rw [h']; exact isPreconnected_singleton

end CountingOMinimal

namespace CountingOMinimal

variable {S : OMinStructure}

/-! ## The graph and region cases of the fibre computation, general fibre dimension -/

/-- The fibre of a graph cell over a preconnected fibre is preconnected: it is the graph of
`y ↦ f (a, y)` over the fibre of the base cell. -/
theorem isPreconnected_fiber_graph_gen {m n : ℕ} {X : Set (Space (m + n))}
    {f : Space (m + n) → ℝ} (hf : ContinuousOn f X) {a : Space m}
    (hF : IsPreconnected (fiber X a)) :
    IsPreconnected (fiber (m := m) (n := n + 1)
      {p : Space ((m + n) + 1) | init p ∈ X ∧ lastCoord p = f (init p)} a) := by
  have hset : fiber (m := m) (n := n + 1)
      {p : Space ((m + n) + 1) | init p ∈ X ∧ lastCoord p = f (init p)} a
      = (fun y : Space n => snocPt y (f (pair a y))) '' (fiber X a) := by
    ext x
    simp only [mem_fiber, mem_image]
    constructor
    · intro hx
      refine ⟨init x, ?_, ?_⟩
      · rw [← init_pair_gen a x]
        exact hx.1
      · rw [← init_pair_gen a x, ← hx.2, lastCoord_pair_gen a x]
        exact snocPt_init_last x
    · rintro ⟨y, hy, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [pair_snocPt, init_snocPt]
        exact hy
      · rw [pair_snocPt, lastCoord_snocPt, init_snocPt]
  rw [hset]
  have hfy : ContinuousOn (fun y : Space n => f (pair a y)) (fiber X a) :=
    hf.comp (continuous_pair_left a).continuousOn (fun y hy => hy)
  exact hF.image _ (continuous_snocPt.comp_continuousOn (continuousOn_id.prodMk hfy))

/-- The fibre of a region cell over a preconnected fibre is preconnected: it is the region
between `y ↦ f (a, y)` and `y ↦ g (a, y)` over the fibre of the base cell. -/
theorem isPreconnected_fiber_ivl_gen {m n : ℕ} {X : Set (Space (m + n))}
    {f g : Space (m + n) → EReal} (hf : ContinuousOn f X) (hg : ContinuousOn g X)
    (hfg : ∀ x ∈ X, f x < g x) {a : Space m} (hF : IsPreconnected (fiber X a)) :
    IsPreconnected (fiber (m := m) (n := n + 1)
      {p : Space ((m + n) + 1) | init p ∈ X ∧
        f (init p) < ((lastCoord p : ℝ) : EReal) ∧
        ((lastCoord p : ℝ) : EReal) < g (init p)} a) := by
  have hset : fiber (m := m) (n := n + 1)
      {p : Space ((m + n) + 1) | init p ∈ X ∧
        f (init p) < ((lastCoord p : ℝ) : EReal) ∧
        ((lastCoord p : ℝ) : EReal) < g (init p)} a
      = (fun p : Space n × ℝ => snocPt p.1 p.2) ''
        {p : Space n × ℝ | p.1 ∈ fiber X a ∧
          f (pair a p.1) < ((p.2 : ℝ) : EReal) ∧ ((p.2 : ℝ) : EReal) < g (pair a p.1)} := by
    ext x
    simp only [mem_fiber, mem_image, Prod.exists]
    constructor
    · intro hx
      refine ⟨init x, lastCoord x, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [← init_pair_gen a x]
        exact hx.1
      · rw [← init_pair_gen a x, ← lastCoord_pair_gen a x]
        exact hx.2.1
      · rw [← init_pair_gen a x, ← lastCoord_pair_gen a x]
        exact hx.2.2
      · exact snocPt_init_last x
    · rintro ⟨y, t, ⟨hy, h1, h2⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [pair_snocPt, init_snocPt]
        exact hy
      · rw [pair_snocPt, init_snocPt, lastCoord_snocPt]
        exact h1
      · rw [pair_snocPt, init_snocPt, lastCoord_snocPt]
        exact h2
  rw [hset]
  have hfy : ContinuousOn (fun y : Space n => f (pair a y)) (fiber X a) :=
    hf.comp (continuous_pair_left a).continuousOn (fun y hy => hy)
  have hgy : ContinuousOn (fun y : Space n => g (pair a y)) (fiber X a) :=
    hg.comp (continuous_pair_left a).continuousOn (fun y hy => hy)
  exact (isPreconnected_region hF hfy hgy (fun y hy => hfg _ hy)).image _
    continuous_snocPt.continuousOn

/-! ## Proposition 3.12 for an arbitrary fibre dimension -/

/-- **The fibre of a cell along any coordinate split is preconnected.**  For a cell
`C ⊆ ℝ^N`, an identification `e : N = m + n` of the ambient space with `ℝ^m × ℝ^n` and a
parameter `a ∈ ℝ^m`, the fibre of `C` over `a` is preconnected. -/
theorem isPreconnected_fiber_isCell_gen :
    ∀ (n : ℕ), ∀ (m : ℕ) {N : ℕ} {C : Set (Space N)} {d : ℕ}, IsCell S N C d →
      ∀ (e : N = m + n) (a : Space m), IsPreconnected (fiber (e ▸ C) a) := by
  intro n
  induction n with
  | zero =>
    intro m N C d hC e a
    -- the fibre lies in `Space 0`
    exact isPreconnected_of_subsingleton
  | succ n ih =>
    intro m N C d hC e a
    cases hC with
    | point r =>
      have hm : m = 0 := by omega
      have hn : n = 0 := by omega
      subst hm
      subst hn
      rw [Subsingleton.elim e rfl]
      have h : fiber (m := 0) (n := 0 + 1) {x : Space 1 | x 0 = r} a
          = {x : Space 1 | x 0 = r} := by
        ext x
        simp only [mem_fiber, mem_ofPred_eq]
        have hx : (pair (m := 0) (n := 0 + 1) a x) 0 = x 0 := by
          simp [pair, Fin.append_apply]
        rw [hx]
      rw [h]
      exact isPreconnected_point_cell
    | interval lo hi hlt =>
      have hm : m = 0 := by omega
      have hn : n = 0 := by omega
      subst hm
      subst hn
      rw [Subsingleton.elim e rfl]
      have h : fiber (m := 0) (n := 0 + 1)
          {x : Space 1 | lo < (x 0 : EReal) ∧ (x 0 : EReal) < hi} a
          = {x : Space 1 | lo < (x 0 : EReal) ∧ (x 0 : EReal) < hi} := by
        ext x
        simp only [mem_fiber, mem_ofPred_eq]
        have hx : (pair (m := 0) (n := 0 + 1) a x) 0 = x 0 := by
          simp [pair, Fin.append_apply]
        rw [hx]
      rw [h]
      exact (isConnected_interval_cell hlt).2
    | @graph N' X dd f hX hf hd =>
      have he : N' = m + n := by
        have h2 : N' + 1 = m + (n + 1) := e
        omega
      subst he
      rw [Subsingleton.elim e rfl]
      exact isPreconnected_fiber_graph_gen hf (ih m hX rfl a)
    | @ivl N' X dd f g hX hf hg hfd hgd hfg =>
      have he : N' = m + n := by
        have h2 : N' + 1 = m + (n + 1) := e
        omega
      subst he
      rw [Subsingleton.elim e rfl]
      exact isPreconnected_fiber_ivl_gen hf hg hfg (ih m hX rfl a)


/-! ## Two membership computations and the set-builder forms of a fibre -/

/-- `pair a x`, `x ∈ ℝ^{n+1}`, is the `snocPt` of `(a, init x)` and `lastCoord x`; this presents
it with the ambient dimension syntactically of the form `N + 1`. -/
theorem pair_eq_snocPt_gen {m n : ℕ} (a : Space m) (x : Space (n + 1)) :
    ((pair (m := m) (n := n + 1) a x : Space (m + (n + 1))) : Space ((m + n) + 1)) =
      snocPt (pair a (init x)) (lastCoord x) := by
  conv_lhs => rw [← snocPt_init_last (z := x)]
  rw [pair_snocPt]

theorem mem_graph_set {m n : ℕ} {X : Set (Space (m + n))} {f : Space (m + n) → ℝ} (a : Space m)
    (x : Space (n + 1)) :
    ((snocPt (pair a (init x)) (lastCoord x) : Space ((m + n) + 1)) ∈
        {p : Space ((m + n) + 1) | init p ∈ X ∧ lastCoord p = f (init p)}) ↔
      (pair a (init x) ∈ X ∧ lastCoord x = f (pair a (init x))) := by
  simp only [Set.mem_ofPred_eq, init_snocPt, lastCoord_snocPt]

theorem mem_graphEReal_set {m n : ℕ} {X : Set (Space (m + n))} {f : Space (m + n) → EReal}
    (a : Space m) (x : Space (n + 1)) :
    ((snocPt (pair a (init x)) (lastCoord x) : Space ((m + n) + 1)) ∈
        {p : Space ((m + n) + 1) | init p ∈ X ∧
          f (init p) = ((lastCoord p : ℝ) : EReal)}) ↔
      (pair a (init x) ∈ X ∧ f (pair a (init x)) = ((lastCoord x : ℝ) : EReal)) := by
  simp only [Set.mem_ofPred_eq, init_snocPt, lastCoord_snocPt]

theorem fiber_graphEReal_eq {m n : ℕ} {X : Set (Space (m + n))} {f : Space (m + n) → EReal}
    (a : Space m) :
    fiber (m := m) (n := n + 1)
        {p : Space ((m + n) + 1) | init p ∈ X ∧
          f (init p) = ((lastCoord p : ℝ) : EReal)} a
      = {p : Space (n + 1) | init p ∈ fiber X a ∧
          f (pair a (init p)) = ((lastCoord p : ℝ) : EReal)} := by
  ext x
  rw [mem_fiber, pair_eq_snocPt_gen a x]
  exact mem_graphEReal_set a x

theorem mem_ivl_set {m n : ℕ} {X : Set (Space (m + n))} {f g : Space (m + n) → EReal}
    (a : Space m) (x : Space (n + 1)) :
    ((snocPt (pair a (init x)) (lastCoord x) : Space ((m + n) + 1)) ∈
        {p : Space ((m + n) + 1) | init p ∈ X ∧
          f (init p) < ((lastCoord p : ℝ) : EReal) ∧
          ((lastCoord p : ℝ) : EReal) < g (init p)}) ↔
      (pair a (init x) ∈ X ∧ f (pair a (init x)) < ((lastCoord x : ℝ) : EReal) ∧
        ((lastCoord x : ℝ) : EReal) < g (pair a (init x))) := by
  simp only [Set.mem_ofPred_eq, init_snocPt, lastCoord_snocPt]

theorem fiber_graph_eq {m n : ℕ} {X : Set (Space (m + n))} {f : Space (m + n) → ℝ}
    (a : Space m) :
    fiber (m := m) (n := n + 1)
        {p : Space ((m + n) + 1) | init p ∈ X ∧ lastCoord p = f (init p)} a
      = {p : Space (n + 1) | init p ∈ fiber X a ∧ lastCoord p = f (pair a (init p))} := by
  ext x
  rw [mem_fiber, pair_eq_snocPt_gen a x]
  exact mem_graph_set a x

theorem fiber_ivl_eq {m n : ℕ} {X : Set (Space (m + n))} {f g : Space (m + n) → EReal}
    (a : Space m) :
    fiber (m := m) (n := n + 1)
        {p : Space ((m + n) + 1) | init p ∈ X ∧
          f (init p) < ((lastCoord p : ℝ) : EReal) ∧
          ((lastCoord p : ℝ) : EReal) < g (init p)} a
      = {p : Space (n + 1) | init p ∈ fiber X a ∧
          f (pair a (init p)) < ((lastCoord p : ℝ) : EReal) ∧
          ((lastCoord p : ℝ) : EReal) < g (pair a (init p))} := by
  ext x
  rw [mem_fiber, pair_eq_snocPt_gen a x]
  exact mem_ivl_set a x

/-! ## Proposition 3.12, first claim, for an arbitrary fibre dimension -/

/-- **Proposition 3.12** (Barroero--Widmer), first claim: the fibre of a cell along any
coordinate split is a cell, provided it is nonempty. -/
theorem isCell_fiber_isCell_gen :
    ∀ (n : ℕ), 0 < n → ∀ (m : ℕ) {N : ℕ} {C : Set (Space N)} {d : ℕ}, IsCell S N C d →
      ∀ (e : N = m + n) (a : Space m), (fiber (e ▸ C) a).Nonempty →
        ∃ d' : ℕ, IsCell S n (fiber (e ▸ C) a) d' := by
  intro n
  induction n with
  | zero => intro hn; exact absurd hn (Nat.lt_irrefl 0)
  | succ n ih =>
    intro hn m N C d hC e a hne
    cases hC with
    | point r =>
      have hm : m = 0 := by omega
      have hn0 : n = 0 := by omega
      subst hm
      subst hn0
      rw [Subsingleton.elim e rfl] at hne ⊢
      have h : fiber (m := 0) (n := 0 + 1) {x : Space 1 | x 0 = r} a
          = {x : Space 1 | x 0 = r} := by
        ext y
        simp only [mem_fiber, mem_ofPred_eq]
        have hy : (pair (m := 0) (n := 0 + 1) a y) 0 = y 0 := by
          simp [pair, Fin.append_apply]
        rw [hy]
      rw [h]
      exact ⟨0, IsCell.point r⟩
    | interval lo hi hlt =>
      have hm : m = 0 := by omega
      have hn0 : n = 0 := by omega
      subst hm
      subst hn0
      rw [Subsingleton.elim e rfl] at hne ⊢
      have h : fiber (m := 0) (n := 0 + 1)
          {x : Space 1 | lo < (x 0 : EReal) ∧ (x 0 : EReal) < hi} a
          = {x : Space 1 | lo < (x 0 : EReal) ∧ (x 0 : EReal) < hi} := by
        ext y
        simp only [mem_fiber, mem_ofPred_eq]
        have hy : (pair (m := 0) (n := 0 + 1) a y) 0 = y 0 := by
          simp [pair, Fin.append_apply]
        rw [hy]
      rw [h]
      exact ⟨1, IsCell.interval lo hi hlt⟩
    | @graph N' X dd f hX hf hd =>
      rcases Nat.eq_zero_or_pos n with rfl | hnpos
      · -- fibre dimension 1: the fibre is a point
        have he : N' = m := by
          have h2 : N' + 1 = m + (0 + 1) := e
          omega
        subst N'
        rw [Subsingleton.elim e rfl] at hne ⊢
        obtain ⟨x, hx⟩ := hne
        have hx0 : ((pair (m := m) (n := 0 + 1) a x : Space (m + (0 + 1))) :
            Space ((m + 0) + 1)) ∈ {p : Space ((m + 0) + 1) | init p ∈ X ∧
              lastCoord p = f (init p)} := hx
        rw [pair_eq_snocPt_gen a x] at hx0
        have hx' : (pair a (init x) ∈ X ∧ lastCoord x = f (pair a (init x))) :=
          (mem_graph_set a x).1 hx0
        rw [pair_zero a (init x)] at hx'
        refine ⟨0, ?_⟩
        have h : fiber (m := m) (n := 0 + 1)
            {p : Space ((m + 0) + 1) | init p ∈ X ∧ lastCoord p = f (init p)} a
            = {y : Space 1 | y 0 = f a} := by
          ext y
          rw [mem_fiber, pair_eq_snocPt_gen a y, mem_graph_set a y, pair_zero a (init y)]
          exact ⟨fun h => h.2, fun h => ⟨hx'.1, h⟩⟩
        rw [h]
        exact IsCell.point (f a)
      · -- fibre dimension `n+1`, `n > 0`: the fibre is the graph over the fibre of `X`
        have he : N' = m + n := by
          have h2 : N' + 1 = m + (n + 1) := e
          omega
        subst N'
        rw [Subsingleton.elim e rfl] at hne ⊢
        obtain ⟨x, hx⟩ := hne
        have hx0 : ((pair (m := m) (n := n + 1) a x : Space (m + (n + 1))) :
            Space ((m + n) + 1)) ∈ {p : Space ((m + n) + 1) | init p ∈ X ∧
              lastCoord p = f (init p)} := hx
        rw [pair_eq_snocPt_gen a x] at hx0
        have hx' : (pair a (init x) ∈ X ∧ lastCoord x = f (pair a (init x))) :=
          (mem_graph_set a x).1 hx0
        obtain ⟨d', hd'⟩ := ih hnpos m hX rfl a ⟨init x, hx'.1⟩
        have hdef : S.Definable (n + 1)
            (fiber (m := m) (n := n + 1)
              {p : Space ((m + n) + 1) | init p ∈ X ∧ lastCoord p = f (init p)} a) :=
          lemma_3_1_vi_proof (m := m) (n := n + 1) S hd a
        rw [fiber_graph_eq a] at hdef ⊢
        exact ⟨d', IsCell.graph hd' (hf.comp (continuous_pair_left a).continuousOn
          (fun y hy => hy)) hdef⟩
    | @ivl N' X dd f g hX hf hg hfd hgd hfg =>
      rcases Nat.eq_zero_or_pos n with rfl | hnpos
      · have he : N' = m := by
          have h2 : N' + 1 = m + (0 + 1) := e
          omega
        subst N'
        rw [Subsingleton.elim e rfl] at hne ⊢
        obtain ⟨x, hx⟩ := hne
        have hx0 : ((pair (m := m) (n := 0 + 1) a x : Space (m + (0 + 1))) :
            Space ((m + 0) + 1)) ∈ {p : Space ((m + 0) + 1) | init p ∈ X ∧
              f (init p) < ((lastCoord p : ℝ) : EReal) ∧
              ((lastCoord p : ℝ) : EReal) < g (init p)} := hx
        rw [pair_eq_snocPt_gen a x] at hx0
        have hx' : (pair a (init x) ∈ X ∧
            f (pair a (init x)) < ((lastCoord x : ℝ) : EReal) ∧
            ((lastCoord x : ℝ) : EReal) < g (pair a (init x))) :=
          (mem_ivl_set a x).1 hx0
        rw [pair_zero a (init x)] at hx'
        refine ⟨1, ?_⟩
        have h : fiber (m := m) (n := 0 + 1)
            {p : Space ((m + 0) + 1) | init p ∈ X ∧
              f (init p) < ((lastCoord p : ℝ) : EReal) ∧
              ((lastCoord p : ℝ) : EReal) < g (init p)} a
            = {y : Space 1 | f a < ((y 0 : ℝ) : EReal) ∧ ((y 0 : ℝ) : EReal) < g a} := by
          ext y
          rw [mem_fiber, pair_eq_snocPt_gen a y, mem_ivl_set a y, pair_zero a (init y)]
          exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨hx'.1, h.1, h.2⟩⟩
        rw [h]
        exact IsCell.interval (f a) (g a) (hfg a hx'.1)
      · have he : N' = m + n := by
          have h2 : N' + 1 = m + (n + 1) := e
          omega
        subst N'
        rw [Subsingleton.elim e rfl] at hne ⊢
        obtain ⟨x, hx⟩ := hne
        have hx0 : ((pair (m := m) (n := n + 1) a x : Space (m + (n + 1))) :
            Space ((m + n) + 1)) ∈ {p : Space ((m + n) + 1) | init p ∈ X ∧
              f (init p) < ((lastCoord p : ℝ) : EReal) ∧
              ((lastCoord p : ℝ) : EReal) < g (init p)} := hx
        rw [pair_eq_snocPt_gen a x] at hx0
        have hx' : (pair a (init x) ∈ X ∧
            f (pair a (init x)) < ((lastCoord x : ℝ) : EReal) ∧
            ((lastCoord x : ℝ) : EReal) < g (pair a (init x))) :=
          (mem_ivl_set a x).1 hx0
        obtain ⟨d', hd'⟩ := ih hnpos m hX rfl a ⟨init x, hx'.1⟩
        have hfd' : S.Definable (n + 1)
            (fiber (m := m) (n := n + 1)
              {p : Space ((m + n) + 1) | init p ∈ X ∧
                f (init p) = ((lastCoord p : ℝ) : EReal)} a) :=
          lemma_3_1_vi_proof (m := m) (n := n + 1) S hfd a
        have hgd' : S.Definable (n + 1)
            (fiber (m := m) (n := n + 1)
              {p : Space ((m + n) + 1) | init p ∈ X ∧
                g (init p) = ((lastCoord p : ℝ) : EReal)} a) :=
          lemma_3_1_vi_proof (m := m) (n := n + 1) S hgd a
        rw [fiber_graphEReal_eq a] at hfd' hgd'
        rw [fiber_ivl_eq a] at ⊢
        exact ⟨d' + 1, IsCell.ivl hd' (hf.comp (continuous_pair_left a).continuousOn
          (fun y hy => hy)) (hg.comp (continuous_pair_left a).continuousOn
          (fun y hy => hy)) hfd' hgd' (fun y hy => hfg _ hy)⟩

/-! ## Corollary 3.13 in all fibre dimensions: the component bound -/

/-- **Corollary 3.13, component clause, all fibre dimensions.**  A finite family of cells of
`ℝ^{m+n}` covering `W ⊆ ℝ^{m+n}` and partitioning it (`Partitions`, i.e. each cell is inside `W`
or disjoint from it) bounds the number of connected components of every fibre `W_a`,
`a ∈ ℝ^m`, by the number of cells. -/
theorem uniform_component_bound_of_cellFamily_gen {m n : ℕ} {W : Set (Space (m + n))}
    (D : Finset (Set (Space (m + n))))
    (hcell : ∀ C ∈ D, ∃ d : ℕ, IsCell S (m + n) C d)
    (hsub : ∀ p ∈ W, ∃ C ∈ D, p ∈ C)
    (hpart : Partitions D W) :
    ∀ a : Space m, ENat.card (ConnectedComponents ↥(fiber W a)) ≤ (D.card : ENat) := by
  classical
  intro a
  set D' : Finset (Set (Space (m + n))) := D.filter (fun C => C ⊆ W) with hD'
  have hWeq : fiber W a = ⋃ C ∈ (D' : Set (Set (Space (m + n)))), fiber C a := by
    ext x
    rw [mem_fiber]
    constructor
    · intro hxW
      obtain ⟨C, hCD, hxC⟩ := hsub _ hxW
      have hCW : C ⊆ W := by
        rcases hpart C hCD with h | h
        · exact h
        · exact absurd hxW (Set.disjoint_left.1 h hxC)
      refine mem_biUnion (s := (D' : Set (Set (Space (m + n))))) ?_ hxC
      simp only [hD', Finset.mem_coe, Finset.mem_filter]
      exact ⟨hCD, hCW⟩
    · intro hx
      simp only [mem_iUnion, exists_prop] at hx
      obtain ⟨C, hC, hxC⟩ := hx
      rw [mem_fiber] at hxC
      rw [hD'] at hC
      exact (Finset.mem_filter.1 hC).2 hxC
  rw [hWeq, Finset.set_biUnion_coe]
  have hpre : ∀ C ∈ D', IsPreconnected (fiber C a) := by
    intro C hC
    rw [hD'] at hC
    obtain ⟨hCD, -⟩ := Finset.mem_filter.1 hC
    obtain ⟨d, hd⟩ := hcell C hCD
    exact isPreconnected_fiber_isCell_gen n m hd rfl a
  refine le_trans (ENat.card_connectedComponents_biUnion_le D' (fun C => fiber C a) hpre) ?_
  exact ENat.natCast_le_natCast.2 (Finset.card_filter_le D (fun C => C ⊆ W))

/-! ## Corollary 3.13 in all fibre dimensions: the cell partition clause -/

/-- **Corollary 3.13, cell clause, all fibre dimensions.**  A finite family of pairwise disjoint
cells of `ℝ^{m+n}` covering `W` and partitioning it gives, for each `a ∈ ℝ^m`, a partition of the
fibre `W_a ⊆ ℝ^n` into at most `D.card` cells. -/
theorem cell_partition_fiber_gen {m n : ℕ} (hn : 0 < n) {W : Set (Space (m + n))}
    (D : Finset (Set (Space (m + n))))
    (hcell : ∀ C ∈ D, ∃ d : ℕ, IsCell S (m + n) C d)
    (hdisj : ∀ C ∈ D, ∀ C' ∈ D, C ≠ C' → Disjoint C C')
    (hsub : ∀ p ∈ W, ∃ C ∈ D, p ∈ C)
    (hpart : Partitions D W) (a : Space m) :
    ∃ E : Finset (Set (Space n)),
      (∀ C ∈ E, ∃ d : ℕ, IsCell S n C d) ∧ IsPartitionOf E (fiber W a) ∧ E.card ≤ D.card := by
  classical
  set D' : Finset (Set (Space (m + n))) := D.filter (fun C => C ⊆ W ∧ (fiber C a).Nonempty)
    with hD'
  refine ⟨D'.image (fun C => fiber C a), ?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨C₀, hC₀, rfl⟩ := Finset.mem_image.1 hC
    rw [hD'] at hC₀
    obtain ⟨hC₀D, hC₀W, hC₀ne⟩ := Finset.mem_filter.1 hC₀
    obtain ⟨d, hd⟩ := hcell C₀ hC₀D
    exact isCell_fiber_isCell_gen n hn m hd rfl a hC₀ne
  · refine ⟨?_, ?_, ?_⟩
    · intro C hC
      obtain ⟨C₀, hC₀, rfl⟩ := Finset.mem_image.1 hC
      rw [hD'] at hC₀
      obtain ⟨-, hC₀W, -⟩ := Finset.mem_filter.1 hC₀
      intro x hx
      exact hC₀W hx
    · intro C hC C' hC' hne'
      obtain ⟨C₀, hC₀, rfl⟩ := Finset.mem_image.1 hC
      obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.1 hC'
      rw [hD'] at hC₀ hC₁
      obtain ⟨hC₀D, -⟩ := Finset.mem_filter.1 hC₀
      obtain ⟨hC₁D, -⟩ := Finset.mem_filter.1 hC₁
      by_cases h01 : C₀ = C₁
      · exact absurd (by rw [h01]) hne'
      · have hdj : Disjoint C₀ C₁ := hdisj C₀ hC₀D C₁ hC₁D h01
        rw [Set.disjoint_left] at hdj ⊢
        rintro x hx hx'
        exact hdj hx hx'
    · intro x hx
      have hxW : pair a x ∈ W := hx
      obtain ⟨C₀, hC₀D, hxC₀⟩ := hsub _ hxW
      have hC₀W : C₀ ⊆ W := by
        rcases hpart C₀ hC₀D with h | h
        · exact h
        · exact absurd hxW (Set.disjoint_left.1 h hxC₀)
      refine mem_iUnion.2 ⟨fiber C₀ a, mem_iUnion.2 ⟨Finset.mem_image.2 ⟨C₀, ?_, rfl⟩, hxC₀⟩⟩
      rw [hD']
      exact Finset.mem_filter.2 ⟨hC₀D, hC₀W, ⟨x, hxC₀⟩⟩
  · refine le_trans (Finset.card_image_le) ?_
    rw [hD']
    exact Finset.card_filter_le D _

/-! ## The form of Theorem 3.6 consumed below -/

/-- A finite family of cells of `ℝ^n` that *partitions* `ℝ^n` (cover and pairwise disjoint) and
partitions `A` (each member inside `A` or disjoint from it).

This is Theorem 3.6's conclusion with Definition 3.5's partition properties made explicit.  The
cover and the disjointness of the members are exactly the fields of `IsDecomposition.succ`; for
`n = 1` (`IsDecomposition.cut`, i.e. `cellsOfCut`) they are the elementary facts that the cut
collection partitions `ℝ`, which I did not formalize. -/
def IsCellPartitionAdapted (S : OMinStructure) (n : ℕ) (D : Finset (Set (Space n)))
    (A : Set (Space n)) : Prop :=
  (∀ C ∈ D, ∃ d : ℕ, IsCell S n C d) ∧
    (∀ C ∈ D, ∀ C' ∈ D, C ≠ C' → Disjoint C C') ∧
      (∀ p : Space n, ∃ C ∈ D, p ∈ C) ∧ Partitions D A

/-- **Theorem 3.6** (cell decomposition), in the exact form consumed below: for every `n ≥ 1` and
every definable `A ⊆ ℝⁿ` there is a finite family of pairwise disjoint cells covering `ℝⁿ` and
partitioning `A`. -/
def Theorem36Hypothesis (S : OMinStructure) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (A : Set (Space n)), S.Definable n A →
    ∃ D : Finset (Set (Space n)), IsCellPartitionAdapted S n D A

/-- A decomposition of `ℝ^{n+1}` gives an adapted cell partition (the `succ` constructor carries
the cover and the disjointness).  Only the base case `n = 0` of Theorem 3.6 (`cellsOfCut`) is not
covered by `IsDecomposition`. -/
theorem isCellPartitionAdapted_of_isDecomposition {N : ℕ} {D : Finset (Set (Space N))}
    {A : Set (Space N)} (hD : IsDecomposition S N D) (hpart : Partitions D A)
    (hN : 1 < N) : IsCellPartitionAdapted S N D A := by
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  cases hD with
  | cut a ha => omega
  | succ hcell hcover hdisj hproj => exact ⟨hcell, hdisj, hcover, hpart⟩

/-- **Corollary 3.13 for all `m, n`, both clauses, from Theorem 3.6.**  For a definable family
`Z ⊆ ℝ^{m+n}` there is `M` such that every fibre `Z_a` (`a ∈ ℝ^m`) is partitioned into at most
`M` cells of `ℝⁿ` and has at most `M` connected components. -/
theorem corollary_3_13_gen (h36 : Theorem36Hypothesis S) {m n : ℕ} (hn : 0 < n)
    {Z : Set (Space (m + n))} (hZ : S.IsDefinableFamily Z) :
    ∃ M : ℕ, ∀ a : Space m,
      (∃ D : Finset (Set (Space n)),
          (∀ C ∈ D, ∃ d : ℕ, IsCell S n C d) ∧ IsPartitionOf D (fiber Z a) ∧ D.card ≤ M) ∧
        ENat.card (ConnectedComponents ↥(fiber Z a)) ≤ (M : ENat) := by
  obtain ⟨D, hcell, hdisj, hcov, hpart⟩ := h36 (m + n) (by omega) Z hZ
  refine ⟨D.card, fun a => ⟨?_, ?_⟩⟩
  · exact cell_partition_fiber_gen hn D hcell hdisj (fun p _ => hcov p) hpart a
  · exact uniform_component_bound_of_cellFamily_gen D hcell (fun p _ => hcov p) hpart a

/-- The hypothesis `h313` of `CountingOMinimal/Section4/Reduction.lean`, from Theorem 3.6 (in the form
`Theorem36Hypothesis`), in every parameter dimension. -/
theorem h313_of_theorem36 (h36 : Theorem36Hypothesis S) :
    ∀ {k : ℕ} (W : Set (Space (k + 1))), S.Definable (k + 1) W →
      ∃ M : ℕ, ∀ a : Space k, ENat.card (ConnectedComponents ↥(fiber W a)) ≤ M := by
  intro k W hW
  obtain ⟨D, hcell, hdisj, hcov, hpart⟩ := h36 (k + 1) (by omega) W hW
  exact ⟨D.card, uniform_component_bound_of_cellFamily D hcell (fun p _ => hcov p) hpart⟩

/-- **Lemma 4.1** (Barroero--Widmer, §4), from Theorem 3.6 in the form `Theorem36Hypothesis`. -/
theorem lemma_4_1_of_theorem36 {m n : ℕ} (S : OMinStructure) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (h36 : Theorem36Hypothesis S) :
    ∃ M : ℕ, ∀ (T : Space m) (Ψ : Space n →ₗ[ℝ] Space n),
      IsDavenportConstant M (Ψ '' fiber Z T) :=
  lemma_4_1_proof S Z hZ (fun {_} W hW => h313_of_theorem36 (S := S) h36 W hW)



end CountingOMinimal

#print axioms CountingOMinimal.init_pair_one
#print axioms CountingOMinimal.lastCoord_pair_one
#print axioms CountingOMinimal.pair_of_space_zero
#print axioms CountingOMinimal.isPreconnected_fiber_graph
#print axioms CountingOMinimal.isPreconnected_fiber_ivl
#print axioms CountingOMinimal.isPreconnected_fiber_isCell
#print axioms CountingOMinimal.isCell_fiber_graph
#print axioms CountingOMinimal.isCell_fiber_ivl
#print axioms CountingOMinimal.isCell_fiber_isCell
#print axioms CountingOMinimal.isPreconnected_subtype_preimage
#print axioms CountingOMinimal.ENat.card_connectedComponents_biUnion_le
#print axioms CountingOMinimal.ENat.card_connectedComponents_le_card_of_preconnected_cover
#print axioms CountingOMinimal.uniform_component_bound_of_cellFamily
#print axioms CountingOMinimal.uniform_component_bound_of_isDecomposition
#print axioms CountingOMinimal.cell_partition_fiber
#print axioms CountingOMinimal.corollary_3_13_one
#print axioms CountingOMinimal.corollary_3_13_one_of_theorem_3_6
#print axioms CountingOMinimal.phiOne
#print axioms CountingOMinimal.phiOne_injective
#print axioms CountingOMinimal.phiOne_surjective
#print axioms CountingOMinimal.one_dim_component_bound
#print axioms CountingOMinimal.uniform_component_bound_of_theorem_3_6
#print axioms CountingOMinimal.h313_of_theorem_3_6
#print axioms CountingOMinimal.lemma_4_1_of_theorem_3_6
#print axioms CountingOMinimal.init_pair_gen
#print axioms CountingOMinimal.lastCoord_pair_gen
#print axioms CountingOMinimal.continuous_pair_left
#print axioms CountingOMinimal.isPreconnected_of_subsingleton
#print axioms CountingOMinimal.isPreconnected_fiber_graph_gen
#print axioms CountingOMinimal.isPreconnected_fiber_ivl_gen
#print axioms CountingOMinimal.isPreconnected_fiber_isCell_gen
#print axioms CountingOMinimal.pair_eq_snocPt_gen
#print axioms CountingOMinimal.mem_graph_set
#print axioms CountingOMinimal.mem_graphEReal_set
#print axioms CountingOMinimal.fiber_graphEReal_eq
#print axioms CountingOMinimal.mem_ivl_set
#print axioms CountingOMinimal.fiber_graph_eq
#print axioms CountingOMinimal.fiber_ivl_eq
#print axioms CountingOMinimal.isCell_fiber_isCell_gen
#print axioms CountingOMinimal.uniform_component_bound_of_cellFamily_gen
#print axioms CountingOMinimal.cell_partition_fiber_gen
#print axioms CountingOMinimal.IsCellPartitionAdapted
#print axioms CountingOMinimal.Theorem36Hypothesis
#print axioms CountingOMinimal.isCellPartitionAdapted_of_isDecomposition
#print axioms CountingOMinimal.corollary_3_13_gen
#print axioms CountingOMinimal.h313_of_theorem36
#print axioms CountingOMinimal.lemma_4_1_of_theorem36
