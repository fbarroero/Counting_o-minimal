/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section6.GraphDim
import CountingOMinimal.Section6.DimImageLowIndex
import CountingOMinimal.Section3.CellFibre
import CountingOMinimal.Section6.OrthogonalMeasure
import CountingOMinimal.Section5.Lemma54Projections

/-!
# §3: `DimImageLowerBoundPos` by graph decomposition (independent second proof)

`Section6/DimImageFull.lean` proves `DimImageLowerBoundPos` through Coste's interior-image lemma.
This file proves the same theorem along an independent route, kept the way the two Minkowski proofs
are:

* `exists_cell_fst_image_of_subset_graphOnSet` — a cell inside a graph projects to a cell of the
  domain of the same index;
* `exists_cell_index_ge_of_finite_cover` — a cell of index `e` admits **no finite cover by cells of
  lower index**;
* `exists_cell_index_ge_of_subset_graphOnSet_cell` — hence a cell inside the graph of an injection
  yields a cell of index `≥ e` in the image;
* `CoordinateSwapDimLower` — the block-swap step (dimension is not lost under swapping the source and
  target blocks), proved via the Hausdorff-measure route of `Section6/OrthogonalMeasure.lean`
  (`H_coordMap_swap_image_ne_zero`) and `coordinateSwapDimLower_proved`;
* `dimImageLowerBoundPos_of_coordinateSwapDimLower`, and
  **`dimImageLowerBoundPos_graphDecomposition (S) : DimImageLowerBoundPos S`**.

So the tree now carries two independent proofs of van den Dries 4.1.3(iv) in the positive-target
form.
-/

namespace CountingOMinimal

open Set Function
noncomputable section

/-- The full source projection of a cell contained in a graph is a cell of the
same index.  This strengthens `exists_cell_subset_domain_of_subset_graphOnSet`
by retaining the projection equality. -/
theorem exists_cell_fst_image_of_subset_graphOnSet {S : OMinStructure} {m : ℕ} (hm : 0 < m) :
    ∀ (r e : ℕ) (A : Set (Space m)) (f : Space m → Space r) (C : Set (Space (m + r))),
      IsCell S (m + r) C e → C ⊆ graphOnSet f A →
      ∃ D : Set (Space m), IsCell S m D e ∧ fst '' C = D ∧ D ⊆ A := by
  intro r
  induction r with
  | zero =>
      intro e A f C hC hsub
      refine ⟨C, hC, ?_, ?_⟩
      · ext x
        constructor
        · rintro ⟨p, hp, rfl⟩
          have hpeq : fst (m := m) (n := 0) p = p := by
            funext i
            rfl
          rwa [hpeq]
        · intro hx
          refine ⟨x, hx, ?_⟩
          funext i
          rfl
      · intro x hx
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
      obtain ⟨D, hD, hXD, hDA⟩ := ih e A g X hX hXsub
      refine ⟨D, hD, ?_, hDA⟩
      rw [← hXD, ← hCX, image_image]
      apply Set.image_congr
      intro p _
      exact Prop314.fst_init p

end
end CountingOMinimal

#print axioms CountingOMinimal.exists_cell_fst_image_of_subset_graphOnSet

namespace CountingOMinimal

open Set Function
noncomputable section

/-- A cell cannot be covered by finitely many cells all of strictly smaller index. -/
theorem exists_cell_index_ge_of_finite_cover (S : OMinStructure) :
    ∀ {n : ℕ} {C : Set (Space n)} {e : ℕ}, IsCell S n C e →
      ∀ (D : Finset (Set (Space n))),
        (∀ B ∈ D, ∃ d : ℕ, IsCell S n B d) →
        (∀ x ∈ C, ∃ B ∈ D, x ∈ B) →
        ∃ B ∈ D, ∃ d : ℕ, IsCell S n B d ∧ e ≤ d := by
  intro n
  induction n with
  | zero =>
      intro C e hC
      exact (isCell_zero_false (S := S) hC).elim
  | succ m ih =>
      intro C e hC D hcell hcover
      by_cases hm0 : m = 0
      · subst m
        by_cases he0 : e = 0
        · obtain ⟨x, hx⟩ := IsCell.nonempty hC
          obtain ⟨B, hBD, hxB⟩ := hcover x hx
          obtain ⟨d, hd⟩ := hcell B hBD
          exact ⟨B, hBD, d, hd, by omega⟩
        · have he1 : e = 1 := by
            have := IsCell.index_le hC
            omega
          by_contra hno
          push_neg at hno
          have hBfin : ∀ B ∈ D, B.Finite := by
            intro B hBD
            obtain ⟨d, hd⟩ := hcell B hBD
            have hd0 : d = 0 := by
              have hBd := hno B hBD d hd
              have hle := IsCell.index_le hd
              omega
            have hd0cell : IsCell S 1 B 0 := by simpa [hd0] using hd
            exact (IsCell.subsingleton_of_index_zero hd0cell).finite
          have hcoverU : C ⊆ ⋃ B ∈ (D : Set (Set (Space 1))), B := by
            intro x hx
            obtain ⟨B, hBD, hxB⟩ := hcover x hx
            exact Set.mem_iUnion.mpr ⟨B, Set.mem_iUnion.mpr ⟨hBD, hxB⟩⟩
          have hfin : C.Finite := (D.finite_toSet.biUnion hBfin).subset hcoverU
          have := IsCell.index_eq_zero_of_finite S hC hfin
          omega
      · have hm : 0 < m := Nat.pos_of_ne_zero hm0
        classical
        choose! d hd using hcell
        have hbase := fun B hBD => dim_init_of_isCell (S := S) hm (hd B hBD)
        choose! X dX hX hInit hrel using hbase
        rcases IsCell.exists_base hm hC with
          ⟨Xc, dXc, f, hXc, he, hCeq⟩ | ⟨Xc, dXc, f, g, hXc, he, hfg, hCeq⟩
        · have hCinit : init '' C = Xc := by rw [hCeq, init_image_graph]
          have hcoverBase : ∀ x ∈ Xc, ∃ B ∈ D, x ∈ X B := by
            intro x hx
            have hx' : x ∈ init '' C := by rw [hCinit]; exact hx
            obtain ⟨p, hp, rfl⟩ := hx'
            obtain ⟨B, hBD, hpB⟩ := hcover p hp
            refine ⟨B, hBD, ?_⟩
            have hxB : init p ∈ init '' B := ⟨p, hpB, rfl⟩
            rwa [hInit B hBD] at hxB
          obtain ⟨Y, hYD, dY, hY, hge⟩ := ih hXc (D.image X)
            (by
              intro Y hY
              obtain ⟨B, hBD, rfl⟩ := Finset.mem_image.mp hY
              exact ⟨dX B, hX B hBD⟩)
            (by
              intro x hx
              obtain ⟨B, hBD, hxB⟩ := hcoverBase x hx
              exact ⟨X B, Finset.mem_image.mpr ⟨B, hBD, rfl⟩, hxB⟩)
          obtain ⟨B, hBD, rfl⟩ := Finset.mem_image.mp hYD
          have hdY : dY = dX B := Nat.le_antisymm
            (IsCell.index_le_of_subset hY (hX B hBD) subset_rfl)
            (IsCell.index_le_of_subset (hX B hBD) hY subset_rfl)
          have hrel' := hrel B hBD
          exact ⟨B, hBD, d B, hd B hBD, by omega⟩
        · have hCinit : init '' C = Xc := by rw [hCeq, init_image_ivl hfg]
          have hcoverBase : ∀ x ∈ Xc, ∃ B ∈ D, x ∈ X B := by
            intro x hx
            have hx' : x ∈ init '' C := by rw [hCinit]; exact hx
            obtain ⟨p, hp, rfl⟩ := hx'
            obtain ⟨B, hBD, hpB⟩ := hcover p hp
            refine ⟨B, hBD, ?_⟩
            have hxB : init p ∈ init '' B := ⟨p, hpB, rfl⟩
            rwa [hInit B hBD] at hxB
          by_cases hgood : ∃ B, B ∈ D ∧ dXc + 1 ≤ d B
          · obtain ⟨B, hBD, hle⟩ := hgood
            exact ⟨B, hBD, d B, hd B hBD, by simpa [he] using hle⟩
          · exfalso
            have hlow : ∀ B ∈ D, d B < dXc + 1 := by
              intro B hBD
              by_contra hle
              exact hgood ⟨B, hBD, by omega⟩
            let L := D.filter (fun B => dX B < dXc)
            have hnotcover : ¬ ∀ x ∈ Xc, ∃ B ∈ L, x ∈ X B := by
              intro hc
              obtain ⟨Y, hYL, dY, hY, hge⟩ := ih hXc (L.image X)
                (by
                  intro Y hY
                  obtain ⟨B, hBL, rfl⟩ := Finset.mem_image.mp hY
                  exact ⟨dX B, hX B (Finset.mem_filter.mp hBL).1⟩)
                (by
                  intro x hx
                  obtain ⟨B, hBL, hxB⟩ := hc x hx
                  exact ⟨X B, Finset.mem_image.mpr ⟨B, hBL, rfl⟩, hxB⟩)
              obtain ⟨B, hBL, rfl⟩ := Finset.mem_image.mp hYL
              have hdY : dY = dX B := Nat.le_antisymm
                (IsCell.index_le_of_subset hY (hX B (Finset.mem_filter.mp hBL).1) subset_rfl)
                (IsCell.index_le_of_subset (hX B (Finset.mem_filter.mp hBL).1) hY subset_rfl)
              have hlt := (Finset.mem_filter.mp hBL).2
              omega
            push_neg at hnotcover
            obtain ⟨x, hxXc, hav⟩ := hnotcover
            have hfibre : ∀ B ∈ D, (fiber B x).Finite := by
              intro B hBD
              by_cases hlo : dX B < dXc
              · have hxnot : x ∉ X B := hav B (Finset.mem_filter.mpr ⟨hBD, hlo⟩)
                have hempty : fiber B x = ∅ := by
                  apply Set.eq_empty_iff_forall_notMem.mpr
                  intro u hu
                  have hp : pair x u ∈ B := mem_fiber.mp hu
                  have hxB : x ∈ init '' B := by
                    refine ⟨pair x u, hp, ?_⟩
                    simp only [init_pair_one]
                  rw [hInit B hBD] at hxB
                  exact hxnot hxB
                rw [hempty]
                exact Set.finite_empty
              · have hge : dXc ≤ dX B := le_of_not_gt hlo
                have hlt := hlow B hBD
                have hrel' := hrel B hBD
                have heq : d B = dX B := by omega
                rcases IsCell.exists_base hm (hd B hBD) with
                  ⟨Xb, dXb, φ, hXb, hdb, hBeq⟩ |
                  ⟨Xb, dXb, φ, ψ, hXb, hdb, hφψ, hBeq⟩
                · rw [hBeq]
                  exact (fiber_graph_subsingleton x).finite
                · have hXset : X B = Xb := by
                    rw [← hInit B hBD, hBeq, init_image_ivl hφψ]
                  have hidx : dX B = dXb := by
                    have hle₁ : dX B ≤ dXb :=
                      IsCell.index_le_of_subset (hX B hBD) hXb (by rw [hXset])
                    have hle₂ : dXb ≤ dX B :=
                      IsCell.index_le_of_subset hXb (hX B hBD) (by rw [hXset])
                    omega
                  omega
            have hsub : fiber C x ⊆ ⋃ B ∈ (D : Set (Set (Space (m + 1)))), fiber B x := by
              intro u hu
              have hp : pair x u ∈ C := mem_fiber.mp hu
              obtain ⟨B, hBD, hpB⟩ := hcover (pair x u) hp
              exact Set.mem_iUnion.mpr ⟨B, Set.mem_iUnion.mpr ⟨hBD, mem_fiber.mpr hpB⟩⟩
            have hfinite : (fiber C x).Finite :=
              (D.finite_toSet.biUnion hfibre).subset hsub
            have hinfinite : ¬ (fiber C x).Finite := by
              rw [hCeq]
              exact fiber_ivl_infinite hxXc hfg
            exact hinfinite hfinite

end
end CountingOMinimal

#print axioms CountingOMinimal.exists_cell_index_ge_of_finite_cover

namespace CountingOMinimal

open Set Function
noncomputable section

/-- A graph over an e-cell contains a cell of index at least e, already
inside the graph. -/
theorem exists_cell_index_ge_of_subset_graphOnSet_cell {S : OMinStructure}
    {m r : ℕ} (hm : 0 < m) {C : Set (Space m)} {e : ℕ} (hC : IsCell S m C e)
    (f : Space m → Space r) (hf : S.IsDefinableOn C f) :
    ∃ E : Set (Space (m + r)), ∃ d : ℕ,
      IsCell S (m + r) E d ∧ E ⊆ graphOnSet f C ∧ e ≤ d := by
  classical
  let Γ : Set (Space (m + r)) := graphOnSet f C
  obtain ⟨D, hDcell, hDdisj, hDcover, hDadapted⟩ :=
    cellDecomposition_pos_unconditional (S := S) (m + r) (by omega) Γ hf
  let D' := D.filter (fun E => E ⊆ Γ)
  let P := D'.image (fun E => fst '' E)
  have hPcell : ∀ B ∈ P, ∃ d : ℕ, IsCell S m B d := by
    intro B hB
    obtain ⟨E, hED', hEB⟩ := Finset.mem_image.mp hB
    obtain ⟨d, hE⟩ := hDcell E (Finset.mem_filter.mp hED').1
    obtain ⟨B', hB', hproj, hB'C⟩ := exists_cell_fst_image_of_subset_graphOnSet
      hm r d C f E hE (by
        intro p hp
        exact (Finset.mem_filter.mp hED').2 hp)
    exact ⟨d, hEB ▸ hproj ▸ hB'⟩
  have hCcover : ∀ x ∈ C, ∃ B ∈ P, x ∈ B := by
    intro x hx
    have hp : pair x (f x) ∈ Γ := by simp [Γ, graphOnSet, hx]
    obtain ⟨E, hED, hpE⟩ := hDcover (pair x (f x))
    have hEΓ : E ⊆ Γ := by
      rcases hDadapted E hED with h | h
      · exact h
      · exact False.elim (Set.disjoint_left.mp h hpE hp)
    have hED' : E ∈ D' := Finset.mem_filter.mpr ⟨hED, hEΓ⟩
    refine ⟨fst '' E, Finset.mem_image.mpr ⟨E, hED', rfl⟩, ?_⟩
    exact ⟨pair x (f x), hpE, by simp⟩
  obtain ⟨B, hBP, d, hB, hge⟩ := exists_cell_index_ge_of_finite_cover S hC P hPcell hCcover
  obtain ⟨E, hED', hEB⟩ := Finset.mem_image.mp hBP
  obtain ⟨dE, hE⟩ := hDcell E (Finset.mem_filter.mp hED').1
  obtain ⟨B', hB', hproj, hB'C⟩ := exists_cell_fst_image_of_subset_graphOnSet
    hm r dE C f E hE (by
      intro p hp
      exact (Finset.mem_filter.mp hED').2 hp)
  have hBB' : B = B' := by rw [← hEB, hproj]
  have hd : d = dE := Nat.le_antisymm
    (IsCell.index_le_of_subset hB (hBB' ▸ hB') subset_rfl)
    (IsCell.index_le_of_subset (hBB' ▸ hB') hB subset_rfl)
  exact ⟨E, dE, hE, (Finset.mem_filter.mp hED').2, by omega⟩

/-- The only coordinate-permutation input used by the graph proof of the
positive-target cell-image lower bound. -/
def CoordinateSwapDimLower (S : OMinStructure) : Prop :=
  ∀ {n k : ℕ}, 0 < k → ∀ (E : Set (Space (n + k))) (d : ℕ),
    IsCell S (n + k) E d →
      (d : WithBot ℕ) ≤ dim S (k + n) (coordMap (swapIdx k n) '' E)

/-- The cell-image lower bound follows from its block-swap special case. -/
theorem dimImageLowerBoundPos_of_coordinateSwapDimLower (S : OMinStructure)
    (hswap : CoordinateSwapDimLower S) : DimImageLowerBoundPos S := by
  intro n k hk C e hC g hg hinj
  have hn : 0 < n := by
    cases n with
    | zero => exact (isCell_zero_false (S := S) hC).elim
    | succ n => omega
  let B : Set (Space k) := g '' C
  have hbij : BijOn g C B := by
    refine ⟨?_, hinj, ?_⟩
    · intro x hx
      exact ⟨x, hx, rfl⟩
    · intro y hy
      obtain ⟨x, hx, hxy⟩ := hy
      exact ⟨x, hx, hxy⟩
  let Γ' : Set (Space (k + n)) :=
    graphOnSet (fun y => Function.invFunOn g C y) B
  have hΓ'def : S.Definable (k + n) Γ' := lemma_3_8_iii_invFunOn S hg hbij
  obtain ⟨E, d, hE, hEΓ, hed⟩ :=
    exists_cell_index_ge_of_subset_graphOnSet_cell hn hC g hg
  have hswapE : coordMap (swapIdx k n) '' E ⊆ Γ' := by
    rintro q ⟨p, hpE, rfl⟩
    have hpΓ := hEΓ hpE
    simp only [graphOnSet, mem_ofPred_eq] at hpΓ
    rw [← pair_fst_snd p, coordMap_swapIdx]
    simp only [fst_pair, snd_pair] at hpΓ ⊢
    have hspec : ∃ a ∈ C, g a = snd p := ⟨fst p, hpΓ.1, hpΓ.2.symm⟩
    have hmem := Function.invFunOn_mem hspec
    have heq := Function.invFunOn_eq hspec
    change pair (snd p) (fst p) ∈
      graphOnSet (fun y => Function.invFunOn g C y) B
    simp only [graphOnSet, mem_ofPred_eq, fst_pair, snd_pair]
    refine ⟨⟨fst p, hpΓ.1, hpΓ.2.symm⟩, ?_⟩
    exact (hinj hmem hpΓ.1 (heq.trans hpΓ.2)).symm
  have hlower : (d : WithBot ℕ) ≤ dim S (k + n) Γ' :=
    (hswap hk E d hE).trans (dim_mono hswapE)
  have hupper : dim S (k + n) Γ' ≤ dim S k B :=
    dim_graphOnSet_le (S := S) hk B (fun y => Function.invFunOn g C y)
  exact (by exact_mod_cast hed : (e : WithBot ℕ) ≤ (d : WithBot ℕ)).trans
    (hlower.trans hupper)

end
end CountingOMinimal

#print axioms CountingOMinimal.exists_cell_index_ge_of_subset_graphOnSet_cell
#print axioms CountingOMinimal.dimImageLowerBoundPos_of_coordinateSwapDimLower

namespace CountingOMinimal

open Set Function MeasureTheory
open scoped ENNReal NNReal MeasureTheory
noncomputable section

/-- The two block swaps are inverse as index maps. -/
theorem swapIdx_swapIdx_apply {n k : ℕ} (j : Fin (n + k)) :
    swapIdx k n (swapIdx n k j) = j := by
  by_cases hj : (j : ℕ) < n
  · rw [swapIdx_of_lt hj, swapIdx_of_ge (by simp)]
    apply Fin.ext
    simp
  · have hval : ((swapIdx n k j : Fin (k + n)) : ℕ) = (j : ℕ) - n := by
      rw [swapIdx_of_ge hj]
    have hj' : ((swapIdx n k j : Fin (k + n)) : ℕ) < k := by
      omega
    rw [swapIdx_of_lt hj']
    apply Fin.ext
    change n + ((swapIdx n k j : Fin (k + n)) : ℕ) = (j : ℕ)
    omega

/-- Block swapping sends a nonzero Hausdorff measure to a nonzero measure.
This is the 1-Lipschitz image bound applied to the inverse swap. -/
theorem H_coordMap_swap_image_ne_zero {n k d : ℕ} {E : Set (Space (n + k))}
    (hne : H (n + k) d E ≠ 0) : H (k + n) d (coordMap (swapIdx k n) '' E) ≠ 0 := by
  have hback := H_image_le_of_lipschitzOnWith_general
    (m := k + n) (n := n + k) (j := d)
    (B := coordMap (swapIdx k n) '' E)
    (lipschitzWith_coordMap (swapIdx n k)).lipschitzOnWith
  have hset : coordMap (swapIdx n k) '' (coordMap (swapIdx k n) '' E) = E := by
    rw [image_image]
    have hfun : (fun x => coordMap (swapIdx n k) (coordMap (swapIdx k n) x)) = id := by
      funext x j
      exact congrArg x (swapIdx_swapIdx_apply (n := n) (k := k) j)
    rw [hfun, image_id]
  intro hzero
  rw [hset, hzero] at hback
  have hEz : H (n + k) d E = 0 := by
    apply nonpos_iff_eq_zero.mp
    simpa using hback
  exact hne hEz

/-- The block-swap residual is proved by positivity of exact-dimensional
Hausdorff measure on cells. -/
theorem coordinateSwapDimLower_proved (S : OMinStructure) : CoordinateSwapDimLower S := by
  intro n k hk E d hE
  by_cases hd0 : d = 0
  · subst d
    obtain ⟨x, hx⟩ := IsCell.nonempty hE
    apply le_dim_of_cell (IsCell.singleton (coordMap (swapIdx k n) x) (by omega))
    intro y hy
    rw [mem_singleton_iff] at hy
    subst y
    exact ⟨x, hx, rfl⟩
  · have hd : 0 < d := Nat.pos_of_ne_zero hd0
    by_contra hlower
    have hlt : dim S (k + n) (coordMap (swapIdx k n) '' E) < (d : WithBot ℕ) :=
      lt_of_not_ge hlower
    have hdef : S.Definable (k + n) (coordMap (swapIdx k n) '' E) :=
      definable_coordMap_image S (swapIdx k n) (IsCell.definable S hE)
    have hnull : H (k + n) d (coordMap (swapIdx k n) '' E) = 0 :=
      H_eq_zero_of_dim_lt S hdef hd (by
        have hdle := IsCell.index_le hE
        omega) hlt
    exact H_coordMap_swap_image_ne_zero (H_cell_ne_zero hE) hnull

/-- The positive-target cell-image lower bound, by cellular decomposition of
its graph and transposition to the definable inverse graph. -/
theorem dimImageLowerBoundPos_graphDecomposition (S : OMinStructure) :
    DimImageLowerBoundPos S :=
  dimImageLowerBoundPos_of_coordinateSwapDimLower S (coordinateSwapDimLower_proved S)

end
end CountingOMinimal

#print axioms CountingOMinimal.swapIdx_swapIdx_apply
#print axioms CountingOMinimal.H_coordMap_swap_image_ne_zero
#print axioms CountingOMinimal.coordinateSwapDimLower_proved
#print axioms CountingOMinimal.dimImageLowerBoundPos_graphDecomposition
