/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section6.Coordinates
import CountingOMinimal.Section3.DimCell

/-!
# The graph case of van den Dries 4.1.3(iv): if a cell is contained in the graph of a function over `A`, then its index is at most the dimension of `A` — because such a cell has injective

`init` and therefore cannot be an `ivl` cell.  This is `dim_graphOnSet_le`, the piece of dimension
theory the tree was missing; §6 needs it for the Skolem graph.
-/

open Set Function

namespace CountingOMinimal

noncomputable section

variable {S : OMinStructure}

/-- A cell on which removing the last coordinate is injective is a graph
cell.  Its base has the same index and is its image under `init`. -/
theorem IsCell.exists_base_of_injOn_init {m e : ℕ} {C : Set (Space (m + 1))}
    (hm : 0 < m) (hC : IsCell S (m + 1) C e) (hinj : InjOn init C) :
    ∃ X : Set (Space m), IsCell S m X e ∧ init '' C = X := by
  rcases IsCell.exists_base hm hC with
    ⟨X, dX, f, hX, he, hCeq⟩ | ⟨X, dX, f, g, hX, he, hfg, hCeq⟩
  · refine ⟨X, ?_, ?_⟩
    · rwa [he]
    · rw [hCeq, init_image_graph]
  · exfalso
    obtain ⟨x, hx⟩ := IsCell.nonempty hX
    obtain ⟨t₁, t₂, ht₁, ht₁', ht₂, ht₂', htt⟩ := exists_two_between_EReal (hfg x hx)
    have hp₁ : snocPt x t₁ ∈ C := by
      rw [hCeq]
      exact snocPt_mem_ivlCell hx ht₁ ht₁'
    have hp₂ : snocPt x t₂ ∈ C := by
      rw [hCeq]
      exact snocPt_mem_ivlCell hx ht₂ ht₂'
    have heq : snocPt x t₁ = snocPt x t₂ :=
      hinj hp₁ hp₂ (by rw [init_snocPt, init_snocPt])
    have := congrArg lastCoord heq
    rw [lastCoord_snocPt, lastCoord_snocPt] at this
    exact (ne_of_lt htt) this

@[simp] theorem fst_pair_init {m r : ℕ} (p : Space (m + (r + 1))) :
    pair (fst (m := m) (n := r + 1) p) (init (snd (m := m) (n := r + 1) p)) = init p :=
  (Prop314.init_eq_pair_fst_init_snd p).symm

/-- If a cell is contained in the graph of a function, its vertical fibres
are singletons. -/
theorem injOn_init_of_subset_graphOnSet {m r : ℕ} {A : Set (Space m)}
    {f : Space m → Space (r + 1)} {C : Set (Space (m + (r + 1)))}
    (hsub : C ⊆ graphOnSet f A) : InjOn init C := by
  intro p hp q hq hpq
  have hp' := hsub hp
  have hq' := hsub hq
  simp only [graphOnSet, mem_ofPred_eq] at hp' hq'
  have hfst : fst (m := m) (n := r + 1) p = fst (m := m) (n := r + 1) q := by
    have h := congrArg (fun x : Space (m + r) => fst (m := m) (n := r) x) hpq
    simpa only [Prop314.fst_init] using h
  have hsnd : snd (m := m) (n := r + 1) p = snd (m := m) (n := r + 1) q := by
    rw [hp'.2, hq'.2, hfst]
  calc
    p = pair (fst (m := m) (n := r + 1) p) (snd (m := m) (n := r + 1) p) :=
      (pair_fst_snd (m := m) (n := r + 1) p).symm
    _ = pair (fst (m := m) (n := r + 1) q) (snd (m := m) (n := r + 1) q) := by
      rw [hfst, hsnd]
    _ = q := pair_fst_snd (m := m) (n := r + 1) q

/-- Cells contained in a graph project, after dropping all output
coordinates, to a cell of the *same* index contained in the domain. -/
theorem exists_cell_subset_domain_of_subset_graphOnSet {m : ℕ} (hm : 0 < m) :
    ∀ (r e : ℕ) (A : Set (Space m)) (f : Space m → Space r) (C : Set (Space (m + r))),
      IsCell S (m + r) C e → C ⊆ graphOnSet f A →
      ∃ D : Set (Space m), IsCell S m D e ∧ D ⊆ A := by
  intro r
  induction r with
  | zero =>
      intro e A f C hC hsub
      refine ⟨C, hC, ?_⟩
      intro x hx
      have hx' := hsub hx
      simp only [graphOnSet, mem_ofPred_eq] at hx'
      have hxx : fst (m := m) (n := 0) x = x := by
        funext i
        rfl
      have hxA : fst (m := m) (n := 0) x ∈ A := hx'.1
      rwa [hxx] at hxA
  | succ r ih =>
      intro e A f C hC hsub
      let g : Space m → Space r := fun x => init (f x)
      have hC' : IsCell S ((m + r) + 1) C e := hC
      have hinj' : InjOn (init (n := m + r)) C := by
        simpa only [Nat.add_assoc] using injOn_init_of_subset_graphOnSet hsub
      obtain ⟨X, hX, hCX⟩ := IsCell.exists_base_of_injOn_init (m := m + r)
        (Nat.add_pos_left hm r) hC' hinj'
      have hXsub : X ⊆ graphOnSet g A := by
        intro x hx
        rw [← hCX] at hx
        obtain ⟨p, hp, rfl⟩ := hx
        have hp' := hsub hp
        simp only [graphOnSet, mem_ofPred_eq] at hp' ⊢
        refine ⟨hp'.1, ?_⟩
        rw [Prop314.snd_init, Prop314.fst_init]
        exact congrArg init hp'.2
      obtain ⟨D, hD, hDA⟩ := ih e A g X hX hXsub
      exact ⟨D, hD, hDA⟩

/-- The dimension of a graph is at most that of its domain.  No definability
of `f` is needed for this cell-index argument. -/
theorem dim_graphOnSet_le {m r : ℕ} (hm : 0 < m) (A : Set (Space m))
    (f : Space m → Space r) :
    dim S (m + r) (graphOnSet f A) ≤ dim S m A := by
  refine dim_le_of_cells fun C e hC hsub => ?_
  obtain ⟨D, hD, hDA⟩ := exists_cell_subset_domain_of_subset_graphOnSet hm r e A f C hC hsub
  exact le_dim_of_cell hD hDA

end
end CountingOMinimal

#print axioms CountingOMinimal.IsCell.exists_base_of_injOn_init
#print axioms CountingOMinimal.dim_graphOnSet_le
