/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Number of connected components of a subset of `ℝ`, uniformly in a parameter

The main result is `card_connectedComponents_le_frontier`:

  for **every** subset `S ⊆ ℝ` (definable or not),
      `ENat.card (ConnectedComponents ↥S) ≤ (frontier S).encard + 1`.

So the number of connected components of a fibre is bounded by `1 + #(boundary points)`.
Combined with `Boundary.lean` (the boundary family of a definable family is definable)
this reduces the paper's Corollary 3.13 at `n = 1` to the single remaining input: a
uniform bound on the finite fibres of the boundary family.

The proof is purely order-topological.  Each connected component of `S` is order-convex,
so distinct components are pairwise disjoint order-convex sets, hence linearly ordered.
For a component `C` bounded above, `sup C` is a boundary point of `S`:

* `sup C ∈ closure S` because points of `C` approach it (`csSup_mem_closure`);
* `sup C ∉ interior S`, since otherwise some `(l,u) ⊆ S` around `sup C` contains a point
  of `C`, so is a connected subset of `S` meeting `C`, so lies in `C`, giving a point of
  `C` above `sup C`.

The map `C ↦ sup C` is injective on bounded components (if `C` lies left of `D` and both
have supremum `u`, then `D = {u}`, and `C ∪ {u}` is a connected subset of `S` meeting `C`,
so `u ∈ C`; then `u ∈ C ∩ D = ∅`), and at most one component is unbounded above.  Hence
all components inject into `↥(frontier S) ⊕ Unit`.

Reference for the surrounding theory: L. van den Dries, *Tame Topology and O-Minimal
Structures*, CUP 1998, §3.1.  The argument here is self-contained.
-/
import CountingOMinimal.Section3.Elementary

open Set Function
open scoped Topology

namespace CountingOMinimal
noncomputable section

/-! ## 1. Order characterisations of the topology of `ℝ` -/

/-- Membership in the closure of a subset of `ℝ`, tested against open intervals. -/
theorem mem_closure_iff_Ioo {T : Set ℝ} {x : ℝ} :
    x ∈ closure T ↔ ∀ l u : ℝ, l < x → x < u → ∃ y ∈ T, l < y ∧ y < u := by
  rw [mem_closure_iff_nhds_basis (nhds_basis_Ioo x)]
  constructor
  · rintro h l u hl hu
    obtain ⟨y, hy, hy'⟩ := h (l, u) ⟨hl, hu⟩
    exact ⟨y, hy, hy'.1, hy'.2⟩
  · rintro h ⟨l, u⟩ ⟨hl, hu⟩
    obtain ⟨y, hy, h1, h2⟩ := h l u hl hu
    exact ⟨y, hy, h1, h2⟩

/-- Membership in the interior of a subset of `ℝ`. -/
theorem mem_interior_iff_Ioo {T : Set ℝ} {x : ℝ} :
    x ∈ interior T ↔ ∃ l u : ℝ, l < x ∧ x < u ∧ Ioo l u ⊆ T := by
  rw [mem_interior_iff_mem_nhds, mem_nhds_iff_exists_Ioo_subset]
  constructor
  · rintro ⟨l, u, ⟨hl, hu⟩, hsub⟩
    exact ⟨l, u, hl, hu, hsub⟩
  · rintro ⟨l, u, hl, hu, hsub⟩
    exact ⟨l, u, ⟨hl, hu⟩, hsub⟩

/-- Membership in the frontier of a subset of `ℝ`, tested against open intervals. -/
theorem mem_frontier_iff_Ioo {T : Set ℝ} {x : ℝ} :
    x ∈ frontier T ↔ ∀ l u : ℝ, l < x → x < u →
      (∃ y ∈ T, l < y ∧ y < u) ∧ (∃ y ∉ T, l < y ∧ y < u) := by
  rw [frontier_eq_closure_inter_closure, mem_inter_iff, mem_closure_iff_Ioo,
    mem_closure_iff_Ioo]
  constructor
  · rintro ⟨h1, h2⟩ l u hl hu
    refine ⟨h1 l u hl hu, ?_⟩
    obtain ⟨y, hy, hy1, hy2⟩ := h2 l u hl hu
    exact ⟨y, by simpa using hy, hy1, hy2⟩
  · intro h
    refine ⟨fun l u hl hu => (h l u hl hu).1, ?_⟩
    intro l u hl hu
    obtain ⟨y, hy1, hy2, hy3⟩ := (h l u hl hu).2
    exact ⟨y, by simpa using hy1, hy2, hy3⟩

/-! ## 2. Components of a subset of `ℝ` as order-convex sets -/

/-- The underlying set of a connected component of `S ⊆ ℝ`. -/
def cSet (S : Set ℝ) (C : ConnectedComponents ↥S) : Set ℝ :=
  Subtype.val '' {x : ↥S | (x : ConnectedComponents ↥S) = C}

theorem cSet_subset (S : Set ℝ) (C : ConnectedComponents ↥S) : cSet S C ⊆ S := by
  rintro _ ⟨x, -, rfl⟩
  exact x.2

theorem cSet_nonempty (S : Set ℝ) (C : ConnectedComponents ↥S) : (cSet S C).Nonempty := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
  exact ⟨x.1, x, rfl, rfl⟩

/-- The class of a point, read as a subset of `ℝ`. -/
theorem cSet_eq_image_connectedComponent {S : Set ℝ} {C : ConnectedComponents ↥S} {x : ↥S}
    (hx : (x : ConnectedComponents ↥S) = C) :
    cSet S C = Subtype.val '' connectedComponent x := by
  rw [cSet, ← hx, ← connectedComponents_preimage_singleton]
  rfl

/-- Membership in the component set is the class of the point. -/
theorem mem_cSet_iff {S : Set ℝ} {x : ℝ} (hxS : x ∈ S) {C : ConnectedComponents ↥S} :
    x ∈ cSet S C ↔ ((⟨x, hxS⟩ : ↥S) : ConnectedComponents ↥S) = C := by
  constructor
  · rintro ⟨z, hz, hzx⟩
    have hz' : ((⟨x, hxS⟩ : ↥S)) = z := Subtype.ext hzx.symm
    rw [hz']
    exact hz
  · intro h
    exact ⟨⟨x, hxS⟩, h, rfl⟩

theorem isPreconnected_cSet (S : Set ℝ) (C : ConnectedComponents ↥S) :
    IsPreconnected (cSet S C) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
  rw [cSet_eq_image_connectedComponent (C := _) (x := x) rfl]
  exact isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn

theorem ordConnected_cSet (S : Set ℝ) (C : ConnectedComponents ↥S) :
    (cSet S C).OrdConnected :=
  (isPreconnected_cSet S C).ordConnected

theorem disjoint_cSet {S : Set ℝ} {C D : ConnectedComponents ↥S} (h : C ≠ D) :
    Disjoint (cSet S C) (cSet S D) := by
  rw [Set.disjoint_left]
  rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hzy⟩
  exact h (by rw [← hx, ← hy, Subtype.ext hzy])

/-- Two disjoint nonempty order-convex subsets of `ℝ` are separated: all elements of one
are smaller than all elements of the other. -/
theorem ordConnected_separated_of_lt {C D : Set ℝ} (hC : C.OrdConnected)
    (hD : D.OrdConnected) (hdisj : Disjoint C D) {c d : ℝ} (hc : c ∈ C) (hd : d ∈ D)
    (hcd : c < d) : ∀ x ∈ C, ∀ y ∈ D, x < y := by
  have hdc : ∀ z, z ∈ C → z ∈ D → False := fun z h1 h2 => Set.disjoint_left.mp hdisj h1 h2
  intro x hx y hy
  by_contra hcon
  push_neg at hcon
  by_cases h : y ≤ c
  · exact hdc c hc (hD.out hy hd ⟨h, le_of_lt hcd⟩)
  · push_neg at h
    exact hdc y (hC.out hc hx ⟨le_of_lt h, hcon⟩) hy

theorem ordConnected_separated {C D : Set ℝ} (hC : C.OrdConnected) (hD : D.OrdConnected)
    (hc : C.Nonempty) (hd : D.Nonempty) (hdisj : Disjoint C D) :
    (∀ x ∈ C, ∀ y ∈ D, x < y) ∨ (∀ x ∈ C, ∀ y ∈ D, y < x) := by
  obtain ⟨c, hc⟩ := hc
  obtain ⟨d, hd⟩ := hd
  rcases lt_trichotomy c d with h | h | h
  · exact Or.inl (ordConnected_separated_of_lt hC hD hdisj hc hd h)
  · exact (Set.disjoint_left.mp hdisj hc (h ▸ hd)).elim
  · have h' := ordConnected_separated_of_lt hD hC hdisj.symm hd hc h
    exact Or.inr fun x hx y hy => h' y hy x hx

/-- Adjoining the supremum of a nonempty bounded-above order-convex set keeps it
order-convex. -/
theorem ordConnected_insert_csSup {C : Set ℝ} (hC : C.OrdConnected) (hne : C.Nonempty)
    (hb : BddAbove C) : (C ∪ {sSup C}).OrdConnected := by
  rw [Set.ordConnected_iff]
  intro x hx y hy hxy z hz
  have hx' : x ∈ C ∨ x = sSup C := by
    simpa only [mem_union, mem_singleton_iff, or_comm] using hx
  have hy' : y ∈ C ∨ y = sSup C := by
    simpa only [mem_union, mem_singleton_iff, or_comm] using hy
  have hzle : z ≤ sSup C := by
    rcases hy' with h | h
    · exact le_trans hz.2 (le_csSup hb h)
    · exact h ▸ hz.2
  by_cases hzu : z = sSup C
  · exact Or.inr hzu
  · refine Or.inl ?_
    have hlt : z < sSup C := lt_of_le_of_ne hzle hzu
    obtain ⟨c', hc', hc'z⟩ := (lt_csSup_iff hb hne).mp hlt
    have hxC : x ∈ C := by
      rcases hx' with h | h
      · exact h
      · exact absurd (le_antisymm hzle (h ▸ hz.1)) hzu
    exact hC.out hxC hc' ⟨hz.1, le_of_lt hc'z⟩

/-- A connected subset of `S` meeting a component `C` of `S` is contained in `C`. -/
theorem subset_cSet_of_ordConnected {S : Set ℝ} {C : ConnectedComponents ↥S} {T : Set ℝ}
    (hT : T.OrdConnected) (hTS : T ⊆ S) {x : ℝ} (hxT : x ∈ T) (hxC : x ∈ cSet S C) :
    T ⊆ cSet S C := by
  have hxS : x ∈ S := cSet_subset S C hxC
  have hclass : ((⟨x, hxS⟩ : ↥S) : ConnectedComponents ↥S) = C :=
    (mem_cSet_iff hxS).mp hxC
  have himg : Subtype.val '' (Subtype.val ⁻¹' T : Set ↥S) = T := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hy
      exact ⟨⟨y, hTS hy⟩, hy, rfl⟩
  have hpre : IsPreconnected (Subtype.val ⁻¹' T : Set ↥S) := by
    have hiff := (Topology.IsInducing.subtypeVal (t := S)).isPreconnected_image
      (s := (Subtype.val ⁻¹' T : Set ↥S)) (f := Subtype.val)
    rw [himg] at hiff
    exact hiff.mp hT.isPreconnected
  have hsub : (Subtype.val ⁻¹' T : Set ↥S) ⊆ connectedComponent (⟨x, hxS⟩ : ↥S) :=
    IsPreconnected.subset_connectedComponent hpre hxT
  intro y hy
  rw [cSet_eq_image_connectedComponent (C := C) (x := ⟨x, hxS⟩) hclass]
  exact ⟨⟨y, hTS hy⟩, hsub hy, rfl⟩

/-! ## 3. Suprema of bounded components are boundary points -/

theorem csSup_cSet_mem_closure (S : Set ℝ) (C : ConnectedComponents ↥S)
    (hb : BddAbove (cSet S C)) : sSup (cSet S C) ∈ closure S :=
  closure_mono (cSet_subset S C) (csSup_mem_closure (cSet_nonempty S C) hb)

theorem csSup_cSet_notMem_interior (S : Set ℝ) (C : ConnectedComponents ↥S)
    (hb : BddAbove (cSet S C)) : sSup (cSet S C) ∉ interior S := by
  intro hmem
  obtain ⟨l, u, hl, hu, hsub⟩ := mem_interior_iff_Ioo.mp hmem
  obtain ⟨c, hc, hcl⟩ := (lt_csSup_iff hb (cSet_nonempty S C)).mp hl
  have hcu : c < u := lt_of_le_of_lt (le_csSup hb hc) hu
  have hT := subset_cSet_of_ordConnected (S := S) (C := C) ordConnected_Ioo hsub
    (show c ∈ Ioo l u from ⟨hcl, hcu⟩) hc
  obtain ⟨y, hy1, hy2⟩ : ∃ y : ℝ, sSup (cSet S C) < y ∧ y < u := exists_between hu
  exact absurd (le_csSup hb (hT ⟨lt_trans hl hy1, hy2⟩)) (not_le.mpr hy1)

theorem csSup_cSet_mem_frontier (S : Set ℝ) (C : ConnectedComponents ↥S)
    (hb : BddAbove (cSet S C)) : sSup (cSet S C) ∈ frontier S := by
  rw [frontier_eq_closure_inter_closure, mem_inter_iff, closure_compl, mem_compl_iff]
  exact ⟨csSup_cSet_mem_closure S C hb, csSup_cSet_notMem_interior S C hb⟩

/-! ## 4. The number of components is at most the number of boundary points plus one -/

/-- If `C` lies entirely to the left of `D` and both have the same supremum, then `D` is
the singleton of that supremum. -/
theorem eq_singleton_of_separated_csSup {C D : Set ℝ} (hsep : ∀ x ∈ C, ∀ y ∈ D, x < y)
    (hCne : C.Nonempty) (hDne : D.Nonempty) (hbC : BddAbove C) (hbD : BddAbove D)
    (hsup : sSup C = sSup D) : D = {sSup C} := by
  have hsub : D ⊆ {sSup C} := by
    intro y hy
    simp only [mem_singleton_iff]
    refine le_antisymm ?_ (csSup_le hCne fun x hx => le_of_lt (hsep x hx y hy))
    rw [hsup]
    exact le_csSup hbD hy
  refine Subset.antisymm hsub ?_
  obtain ⟨d, hd⟩ := hDne
  rw [singleton_subset_iff, ← hsub hd]
  exact hd

/-- Two bounded components with the same supremum coincide. -/
theorem eq_of_csSup_cSet_eq {S : Set ℝ} {C D : ConnectedComponents ↥S}
    (hC : BddAbove (cSet S C)) (hD : BddAbove (cSet S D))
    (h : sSup (cSet S C) = sSup (cSet S D)) : C = D := by
  by_contra hne
  have hsep := ordConnected_separated (ordConnected_cSet S C) (ordConnected_cSet S D)
    (cSet_nonempty S C) (cSet_nonempty S D) (disjoint_cSet hne)
  -- if `cSet C` lies left of `cSet D` with the same supremum, the supremum is in both
  have key : ∀ {C D : ConnectedComponents ↥S}, (∀ x ∈ cSet S C, ∀ y ∈ cSet S D, x < y) →
      BddAbove (cSet S C) → BddAbove (cSet S D) →
      sSup (cSet S C) = sSup (cSet S D) → sSup (cSet S C) ∈ cSet S C ∩ cSet S D := by
    intro C D hsep' hC hD hsup'
    have hDsing := eq_singleton_of_separated_csSup hsep' (cSet_nonempty S C)
      (cSet_nonempty S D) hC hD hsup'
    have hsupD : sSup (cSet S C) ∈ cSet S D := by
      rw [hDsing]
      exact mem_singleton _
    have hsupS : sSup (cSet S C) ∈ S := cSet_subset S D hsupD
    have hord := ordConnected_insert_csSup (ordConnected_cSet S C) (cSet_nonempty S C) hC
    have hsubS : cSet S C ∪ {sSup (cSet S C)} ⊆ S := by
      rintro z (hz | hz)
      · exact cSet_subset S C hz
      · rw [mem_singleton_iff] at hz
        rw [hz]
        exact hsupS
    obtain ⟨c, hc⟩ := cSet_nonempty S C
    have hT := subset_cSet_of_ordConnected (S := S) (C := C) hord hsubS
      (x := c) (mem_union_left _ hc) hc
    exact ⟨hT (mem_union_right _ (mem_singleton _)), hsupD⟩
  rcases hsep with hsep | hsep
  · exact Set.disjoint_left.mp (disjoint_cSet hne) (key hsep hC hD h).1 (key hsep hC hD h).2
  · have h' : ∀ x ∈ cSet S D, ∀ y ∈ cSet S C, x < y := fun x hx y hy => hsep y hy x hx
    exact Set.disjoint_left.mp (disjoint_cSet hne) (key h' hD hC h.symm).2 (key h' hD hC h.symm).1

/-- At most one component of `S` is unbounded above. -/
theorem subsingleton_unbounded_cSet (S : Set ℝ) :
    Subsingleton {C : ConnectedComponents ↥S // ¬ BddAbove (cSet S C)} := by
  constructor
  rintro ⟨C, hC⟩ ⟨D, hD⟩
  have hCD : C = D := by
    by_contra hne
    have hsep := ordConnected_separated (ordConnected_cSet S C) (ordConnected_cSet S D)
      (cSet_nonempty S C) (cSet_nonempty S D) (disjoint_cSet hne)
    rcases hsep with hsep | hsep
    · obtain ⟨d, hd⟩ := cSet_nonempty S D
      exact hC ⟨d, fun x hx => le_of_lt (hsep x hx d hd)⟩
    · obtain ⟨c, hc⟩ := cSet_nonempty S C
      exact hD ⟨c, fun y hy => le_of_lt (hsep c hc y hy)⟩
  exact Subtype.ext hCD

/-- **The engine.**  For any `S ⊆ ℝ`, the number of connected components of `S` is at
most the number of boundary points of `S`, plus one. -/
theorem card_connectedComponents_le_frontier (S : Set ℝ) :
    ENat.card (ConnectedComponents ↥S) ≤ (frontier S).encard + 1 := by
  classical
  have hInj : Injective fun C : {C : ConnectedComponents ↥S // BddAbove (cSet S C)} =>
      (⟨sSup (cSet S C.1), csSup_cSet_mem_frontier S C.1 C.2⟩ : ↥(frontier S)) := by
    rintro ⟨C, hC⟩ ⟨D, hD⟩ heq
    have h2 : sSup (cSet S C) = sSup (cSet S D) := Subtype.ext_iff.mp heq
    have h3 := eq_of_csSup_cSet_eq hC hD h2
    subst h3
    rfl
  have hcard1 : ENat.card {C : ConnectedComponents ↥S // BddAbove (cSet S C)} ≤
      (frontier S).encard := by
    have h := ENat.card_le_card_of_injective hInj
    rwa [ENat.card_coe_set_eq] at h
  have hInj2 : Injective fun C : ConnectedComponents ↥S =>
      if h : BddAbove (cSet S C) then
        Sum.inl (⟨C, h⟩ : {C : ConnectedComponents ↥S // BddAbove (cSet S C)})
      else Sum.inr Unit.unit := by
    intro C D hCD
    simp only [] at hCD
    by_cases hC : BddAbove (cSet S C) <;> by_cases hD : BddAbove (cSet S D)
    · simpa only [dif_pos hC, dif_pos hD, Sum.inl.injEq, Subtype.mk.injEq] using hCD
    · rw [dif_pos hC, dif_neg hD] at hCD
      exact absurd hCD (by simp)
    · rw [dif_neg hC, dif_pos hD] at hCD
      exact absurd hCD (by simp)
    · exact congrArg Subtype.val ((subsingleton_unbounded_cSet S).elim ⟨C, hC⟩ ⟨D, hD⟩)
  have hpunit : ENat.card Unit = 1 := by
    rw [ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card]
    simp
  have hcard2 : ENat.card (ConnectedComponents ↥S) ≤
      ENat.card {C : ConnectedComponents ↥S // BddAbove (cSet S C)} + 1 := by
    have h := ENat.card_le_card_of_injective hInj2
    have hsplit : ENat.card
        ({C : ConnectedComponents ↥S // BddAbove (cSet S C)} ⊕ Unit) =
        ENat.card {C : ConnectedComponents ↥S // BddAbove (cSet S C)} + 1 := by
      rw [ENat.card_sum, hpunit]
    rwa [hsplit] at h
  calc ENat.card (ConnectedComponents ↥S)
      ≤ ENat.card {C : ConnectedComponents ↥S // BddAbove (cSet S C)} + 1 := hcard2
    _ ≤ (frontier S).encard + 1 := by gcongr

end
end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.mem_closure_iff_Ioo
#print axioms CountingOMinimal.mem_frontier_iff_Ioo
#print axioms CountingOMinimal.ordConnected_separated
#print axioms CountingOMinimal.ordConnected_insert_csSup
#print axioms CountingOMinimal.subset_cSet_of_ordConnected
#print axioms CountingOMinimal.csSup_cSet_mem_frontier
#print axioms CountingOMinimal.eq_of_csSup_cSet_eq
#print axioms CountingOMinimal.subsingleton_unbounded_cSet
#print axioms CountingOMinimal.card_connectedComponents_le_frontier
