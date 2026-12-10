/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Refinement in dimension 1: the cut collection of `IsDecomposition.cut` is a cell
# partition, and every definable subset of `ℝ` is adapted to a suitable cut

This file develops the dimension-one "refinement calculus" of §3 of Barroero--Widmer:

* `cutIvl`, `cutPt`, `cellsOfCut_eq`: the two kinds of member of the paper's cut
  collection `cellsOfCut a` (Definition 3.5 (1)).
* `cutIdx`, `cutIdx_spec`: the position of a real number among the cut points, which
  characterises the interval member containing it.
* `isCell_cutIvl`, `isCell_cutPt`: every member of `cellsOfCut a` is a cell of
  Definition 3.3 (`IsCell.point`, `IsCell.interval`).
* `cutIvl_disjoint`, `cutPt_disjoint`, `cutPt_notMem_cutIvl`, `cellsOfCut_cover`:
  the cut collection is a *partition* of `ℝ`.  (The repository notes in
  `Corollary313.lean` that these elementary facts were not formalised.)
* `isDecomposition_cellsOfCut`: `cellsOfCut a` is a decomposition in the sense of
  Definition 3.5, i.e. the `cut` constructor read backwards.
* `theorem36_one`: **the base case of Theorem 3.6** — for every definable
  `A ⊆ Space 1` there is a cut `a` with `Partitions (cellsOfCut a) A`, and hence an
  adapted cell partition in the form `IsCellPartitionAdapted` that
  `Corollary313.lean` consumes.
* `theorem36_one_family`: the same adapted to a *finite family* of definable sets
  (the refinement statement: cut at the union of the boundaries).
* `isCellPartitionAdapted_of_isDecomposition`: the `IsDecomposition` form implies the
  adapted cell partition form in **every** positive dimension (`Corollary313.lean`
  proves this only for `1 < N`).
-/
import CountingOMinimal.Section3.FiniteBoundary
import CountingOMinimal.Section3.Corollary313

open Set Function
open scoped Topology

namespace CountingOMinimal
noncomputable section

/-! ## 1. The members of the cut collection -/

/-- The open interval member of `cellsOfCut a` of index `i`: the interval in `ℝ` between the
`i`-th and the `(i+1)`-st cut point, with `⊥ = -∞` and `⊤ = +∞` at the ends. -/
def cutIvl {k : ℕ} (a : Fin k → ℝ) (i : Fin (k + 1)) : Set (Space 1) :=
  {x | decompEndLeft a i < (x 0 : EReal) ∧ (x 0 : EReal) < decompEndRight a i}

/-- The point member of `cellsOfCut a` of index `i`: the point `a i`. -/
def cutPt {k : ℕ} (a : Fin k → ℝ) (i : Fin k) : Set (Space 1) :=
  {x | x 0 = a i}

/-- The paper's displayed collection of Definition 3.5 (1) is the union of its two kinds of
member. -/
theorem cellsOfCut_eq {k : ℕ} (a : Fin k → ℝ) :
    cellsOfCut a = (Finset.univ.image (cutIvl a)) ∪ (Finset.univ.image (cutPt a)) := rfl

/-! ## 2. The endpoints of the cut intervals -/

section Endpoints

variable {k : ℕ} {a : Fin k → ℝ}

theorem decompEndLeft_eq_bot {i : Fin (k + 1)} (h : (i : ℕ) = 0) :
    decompEndLeft a i = ⊥ := by
  rw [decompEndLeft, dif_pos h]

theorem decompEndLeft_eq_coe {i : Fin (k + 1)} {m : ℕ} (h : (i : ℕ) = m + 1) :
    decompEndLeft a i = (a ⟨m, by omega⟩ : EReal) := by
  rw [decompEndLeft, dif_neg (by omega)]
  exact_mod_cast congrArg a (Fin.ext (by simp; omega))

theorem decompEndRight_eq_coe {i : Fin (k + 1)} (h : (i : ℕ) < k) :
    decompEndRight a i = (a ⟨i, h⟩ : EReal) := by
  rw [decompEndRight, dif_pos h]

theorem decompEndRight_eq_top {i : Fin (k + 1)} (h : (i : ℕ) = k) : decompEndRight a i = ⊤ := by
  rw [decompEndRight, dif_neg (by omega)]

end Endpoints

/-! ## 3. The cut index of a real number -/

/-- The number of cut points lying strictly below `t`. -/
def cutIdx {k : ℕ} (a : Fin k → ℝ) (t : ℝ) : Fin (k + 1) :=
  ⟨(Finset.univ.filter fun j : Fin k => a j < t).card, by
    have h := Finset.card_filter_le (Finset.univ : Finset (Fin k)) (fun j => a j < t)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    omega⟩

/-- **The defining property of the cut index**: the cut points below `t` are exactly the first
`cutIdx a t` of them. -/
theorem cutIdx_spec {a : Fin k → ℝ} (ha : StrictMono a) (t : ℝ) (j : Fin k) :
    a j < t ↔ (j : ℕ) < (cutIdx a t : ℕ) := by
  constructor
  · intro hj
    have hsub : Finset.Iic j ⊆ Finset.univ.filter (fun j' : Fin k => a j' < t) := by
      intro j' hj'
      simp only [Finset.mem_Iic] at hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact lt_of_le_of_lt (ha.monotone hj') hj
    have h := Finset.card_le_card hsub
    rw [Fin.card_Iic] at h
    have : (cutIdx a t : ℕ) = (Finset.univ.filter fun j' : Fin k => a j' < t).card := rfl
    omega
  · intro hj
    by_contra hcon
    push_neg at hcon
    have hsub : Finset.univ.filter (fun j' : Fin k => a j' < t) ⊆ Finset.Iio j := by
      intro j' hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
      simp only [Finset.mem_Iio]
      by_contra hlt
      push_neg at hlt
      exact absurd hj' (not_lt.mpr (le_trans hcon (ha.monotone hlt)))
    have h := Finset.card_le_card hsub
    rw [Fin.card_Iio] at h
    have hcard : (cutIdx a t : ℕ) = (Finset.univ.filter fun j' : Fin k => a j' < t).card := rfl
    omega

/-- Two elements of `Fin (k+1)` whose strict lower sets in `Fin k` agree are equal. -/
theorem fin_ext_of_lt_iff {i i' : Fin (k + 1)}
    (h : ∀ j : Fin k, (j : ℕ) < (i : ℕ) ↔ (j : ℕ) < (i' : ℕ)) : i = i' := by
  have hval : (i : ℕ) = (i' : ℕ) := by
    rcases lt_trichotomy (i : ℕ) (i' : ℕ) with hlt | heq | hgt
    · have hi' : (i : ℕ) < k := lt_of_lt_of_le hlt (by have := i'.isLt; omega)
      have hcontra := (h ⟨(i : ℕ), hi'⟩).mpr hlt
      simp only [Fin.val_mk] at hcontra
      omega
    · exact heq
    · have hi : (i' : ℕ) < k := lt_of_lt_of_le hgt (by have := i.isLt; omega)
      have hcontra := (h ⟨(i' : ℕ), hi⟩).mp hgt
      simp only [Fin.val_mk] at hcontra
      omega
  exact Fin.ext hval

/-! ## 4. Which points lie in which cut member -/

/-- A point of an open cut interval is not a cut point, and it has exactly `i` cut points below
it. -/
theorem cutIvl_prop {a : Fin k → ℝ} (ha : StrictMono a) {i : Fin (k + 1)} {x : Space 1}
    (h : x ∈ cutIvl a i) :
    x 0 ∉ range a ∧ ∀ j : Fin k, (a j < x 0 ↔ (j : ℕ) < (i : ℕ)) := by
  obtain ⟨hL, hR⟩ := h
  have hb : ∀ j : Fin k, (a j < x 0 ↔ (j : ℕ) < (i : ℕ)) := by
    intro j
    constructor
    · intro hj
      have hi : (i : ℕ) ≤ k := by have := i.isLt; omega
      rcases lt_or_eq_of_le hi with hik | hik
      · have h₁ : (x 0 : EReal) < (a ⟨(i : ℕ), hik⟩ : EReal) := by
          rw [decompEndRight_eq_coe hik] at hR; exact hR
        have h₂ : x 0 < a ⟨(i : ℕ), hik⟩ := EReal.coe_lt_coe_iff.mp h₁
        have h₃ : j < (⟨(i : ℕ), hik⟩ : Fin k) := ha.lt_iff_lt.mp (lt_trans hj h₂)
        exact h₃
      · rw [hik]; exact j.isLt
    · intro hj
      have h₁ : (a ⟨(i : ℕ) - 1, by omega⟩ : EReal) < (x 0 : EReal) := by
        rw [decompEndLeft_eq_coe (i := i) (m := (i : ℕ) - 1) (by omega)] at hL; exact hL
      have h₂ : a ⟨(i : ℕ) - 1, by omega⟩ < x 0 := EReal.coe_lt_coe_iff.mp h₁
      refine lt_of_le_of_lt (ha.monotone ?_) h₂
      simp only [Fin.le_def]; omega
  refine ⟨?_, hb⟩
  rintro ⟨j, hj⟩
  have hle : (i : ℕ) ≤ (j : ℕ) := by
    by_contra hcon
    push_neg at hcon
    have hlt := (hb j).mpr hcon
    rw [hj] at hlt
    exact absurd hlt (lt_irrefl _)
  have hik : (i : ℕ) < k := lt_of_le_of_lt hle j.isLt
  have hx : x 0 = a ⟨(i : ℕ), hik⟩ := by
    have hle' : x 0 ≤ a ⟨(i : ℕ), hik⟩ := by
      by_contra hcon
      push_neg at hcon
      exact absurd ((hb ⟨(i : ℕ), hik⟩).mp hcon) (lt_irrefl _)
    refine le_antisymm hle' ?_
    rw [← hj]
    exact ha.monotone (by simp only [Fin.le_def]; omega)
  have h₂ : (x 0 : EReal) < (a ⟨(i : ℕ), hik⟩ : EReal) := by
    rw [decompEndRight_eq_coe hik] at hR; exact hR
  rw [hx] at h₂
  exact absurd h₂ (lt_irrefl _)

/-- Conversely, a point which is not a cut point and has exactly `i` cut points below it lies in
the `i`-th open cut interval. -/
theorem mem_cutIvl_of {a : Fin k → ℝ} (ha : StrictMono a) {i : Fin (k + 1)} {x : Space 1}
    (hrange : x 0 ∉ range a) (hb : ∀ j : Fin k, (a j < x 0 ↔ (j : ℕ) < (i : ℕ))) :
    x ∈ cutIvl a i := by
  have hi : (i : ℕ) ≤ k := by have := i.isLt; omega
  constructor
  · rcases eq_or_ne (i : ℕ) 0 with hi0 | hi0
    · rw [decompEndLeft_eq_bot hi0]; exact EReal.bot_lt_coe _
    · rw [decompEndLeft_eq_coe (i := i) (m := (i : ℕ) - 1) (by omega)]
      refine EReal.coe_lt_coe_iff.mpr ?_
      exact (hb ⟨(i : ℕ) - 1, by omega⟩).mpr (by simp only [Fin.val_mk]; omega)
  · rcases lt_or_eq_of_le hi with hik | hik
    · rw [decompEndRight_eq_coe hik]
      refine EReal.coe_lt_coe_iff.mpr ?_
      have h1 : ¬ (a ⟨(i : ℕ), hik⟩ < x 0) := fun hlt =>
        absurd ((hb ⟨(i : ℕ), hik⟩).mp hlt) (lt_irrefl _)
      push_neg at h1
      refine lt_of_le_of_ne h1 ?_
      intro hcontra
      exact hrange ⟨_, hcontra.symm⟩
    · rw [decompEndRight_eq_top hik]; exact EReal.coe_lt_top _

/-- The interval member of index `i` consists exactly of the points which are not cut points and
which have exactly `i` cut points below them. -/
theorem mem_cutIvl_iff {a : Fin k → ℝ} (ha : StrictMono a) {i : Fin (k + 1)} {x : Space 1} :
    x ∈ cutIvl a i ↔ x 0 ∉ range a ∧ ∀ j : Fin k, (a j < x 0 ↔ (j : ℕ) < (i : ℕ)) :=
  ⟨cutIvl_prop ha, fun h => mem_cutIvl_of ha h.1 h.2⟩

/-- The members of the cut collection are exactly the open cut intervals and the cut points. -/
theorem mem_cellsOfCut {k : ℕ} {a : Fin k → ℝ} {C : Set (Space 1)} :
    C ∈ cellsOfCut a ↔ (∃ i, C = cutIvl a i) ∨ (∃ i, C = cutPt a i) := by
  rw [cellsOfCut_eq, Finset.mem_union]
  constructor
  · rintro (h | h)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
      exact Or.inl ⟨i, rfl⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
      exact Or.inr ⟨i, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)

/-- The real points of an open cut interval are the interval of `EReal` between its two
neighbouring cut points, so they are order-convex. -/
theorem ordConnected_realView_cutIvl {k : ℕ} {a : Fin k → ℝ} (i : Fin (k + 1)) :
    (realView (cutIvl a i)).OrdConnected := by
  have h : realView (cutIvl a i) =
      ((↑) : ℝ → EReal) ⁻¹' Ioo (decompEndLeft a i) (decompEndRight a i) := rfl
  rw [h]
  exact ordConnected_Ioo.preimage_mono EReal.coe_strictMono.monotone

/-- An open cut interval is nonempty. -/
theorem cutIvl_nonempty {k : ℕ} {a : Fin k → ℝ} (ha : StrictMono a) (i : Fin (k + 1)) :
    (cutIvl a i).Nonempty := by
  obtain ⟨t, ht1, ht2⟩ := nonempty_fiber_EReal (decompEndLeft_lt_decompEndRight a ha i)
  exact ⟨fun _ => t, ht1, ht2⟩

/-- Distinct open cut intervals are disjoint.  (The two intervals have different numbers of cut
points below any of their points.) -/
theorem cutIvl_disjoint {k : ℕ} {a : Fin k → ℝ} (ha : StrictMono a) {i i' : Fin (k + 1)}
    (h : i ≠ i') : Disjoint (cutIvl a i) (cutIvl a i') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  obtain ⟨-, hb⟩ := cutIvl_prop ha hx
  obtain ⟨-, hb'⟩ := cutIvl_prop ha hx'
  exact h (fin_ext_of_lt_iff fun j => (hb j).symm.trans (hb' j))

/-- Distinct cut points are distinct. -/
theorem cutPt_disjoint {k : ℕ} {a : Fin k → ℝ} (ha : StrictMono a) {i i' : Fin k}
    (h : i ≠ i') : Disjoint (cutPt a i) (cutPt a i') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  simp only [cutPt, mem_setOf_eq] at hx hx'
  exact h (ha.injective (hx.symm.trans hx'))

/-- A cut point is not in any open cut interval. -/
theorem cutPt_notMem_cutIvl {k : ℕ} {a : Fin k → ℝ} (ha : StrictMono a) (j : Fin k)
    (i : Fin (k + 1)) : (fun _ : Fin 1 => a j) ∉ cutIvl a i := by
  intro h
  exact (cutIvl_prop ha h).1 ⟨j, rfl⟩

/-- **The cut collection is a partition of `ℝ`**: the cover half.  Every point is a cut point or
lies in the open interval determined by the cut points below it. -/
theorem cellsOfCut_cover {k : ℕ} {a : Fin k → ℝ} (ha : StrictMono a) (x : Space 1) :
    ∃ C ∈ cellsOfCut a, x ∈ C := by
  by_cases h : x 0 ∈ range a
  · obtain ⟨j, hj⟩ := h
    exact ⟨cutPt a j, mem_cellsOfCut.mpr (Or.inr ⟨j, rfl⟩), by
      simp only [cutPt, mem_setOf_eq]; exact hj.symm⟩
  · exact ⟨cutIvl a (cutIdx a (x 0)), mem_cellsOfCut.mpr (Or.inl ⟨_, rfl⟩),
      mem_cutIvl_of ha h (cutIdx_spec ha (x 0))⟩

/-- **The cut collection is a partition of `ℝ`**: the disjointness half. -/
theorem cellsOfCut_disjoint {k : ℕ} {a : Fin k → ℝ} (ha : StrictMono a) :
    ∀ C ∈ cellsOfCut a, ∀ C' ∈ cellsOfCut a, C ≠ C' → Disjoint C C' := by
  intro C hC C' hC' hne
  rw [mem_cellsOfCut] at hC hC'
  rcases hC with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rcases hC' with ⟨i', rfl⟩ | ⟨i', rfl⟩
    · exact cutIvl_disjoint ha fun h => hne (by rw [h])
    · rw [Set.disjoint_left]
      intro x hx hx'
      have hx1 : x 0 = a i' := hx'
      have hxeq : x = (fun _ : Fin 1 => a i') := by
        funext j
        fin_cases j
        simpa using hx1
      rw [hxeq] at hx
      exact cutPt_notMem_cutIvl ha i' i hx
  · rcases hC' with ⟨i', rfl⟩ | ⟨i', rfl⟩
    · rw [Set.disjoint_left]
      intro x hx hx'
      have hx1 : x 0 = a i := hx
      have hxeq : x = (fun _ : Fin 1 => a i) := by
        funext j
        fin_cases j
        simpa using hx1
      rw [hxeq] at hx'
      exact cutPt_notMem_cutIvl ha i i' hx'
    · exact cutPt_disjoint ha fun h => hne (by rw [h])

/-! ## 5. The members of the cut collection are cells -/

theorem isCell_cutIvl (S : OMinStructure) {k : ℕ} {a : Fin k → ℝ} (ha : StrictMono a)
    (i : Fin (k + 1)) : IsCell S 1 (cutIvl a i) 1 :=
  IsCell.interval (decompEndLeft a i) (decompEndRight a i)
    (decompEndLeft_lt_decompEndRight a ha i)

theorem isCell_cutPt (S : OMinStructure) {k : ℕ} {a : Fin k → ℝ} (i : Fin k) :
    IsCell S 1 (cutPt a i) 0 :=
  IsCell.point (a i)

/-! ## 6. The boundary of a subset of `ℝ` separates it from its complement -/

/-- The real view of a set of points of `Space 1`. -/
theorem mem_realView {A : Set (Space 1)} {x : Space 1} : x 0 ∈ realView A ↔ x ∈ A := by
  rw [realView, mem_setOf_eq, spaceOne_ext]

/-- **Between a point of `T` and a point outside `T` there is a boundary point of `T`.** -/
theorem exists_mem_bdSet_Icc {T : Set ℝ} {z w : ℝ} (hzT : z ∈ T) (hwT : w ∉ T) (hzw : z < w) :
    ∃ β : ℝ, β ∈ Icc z w ∧ β ∈ bdSet T := by
  set W : Set ℝ := T ∩ Icc z w with hW
  have hWne : W.Nonempty := ⟨z, hzT, le_rfl, le_of_lt hzw⟩
  have hbdd : BddAbove W := ⟨w, fun b hb => hb.2.2⟩
  have hzβ : z ≤ sSup W := le_csSup hbdd ⟨hzT, le_rfl, le_of_lt hzw⟩
  have hβw : sSup W ≤ w := csSup_le hWne fun b hb => hb.2.2
  refine ⟨sSup W, ⟨hzβ, hβw⟩, ?_⟩
  intro l u hl hu
  have hl' : l < sSup W := hl
  constructor
  · obtain ⟨s, hsW, hls⟩ := exists_lt_of_lt_csSup hWne hl'
    exact ⟨s, hsW.1, hls, lt_of_le_of_lt (le_csSup hbdd hsW) hu⟩
  · by_cases hcase : sSup W < w
    · obtain ⟨s, hs1, hs2⟩ := exists_between (lt_min hu hcase)
      have hsW' : s ∈ Icc z w := ⟨le_trans hzβ (le_of_lt hs1), le_of_lt (lt_of_lt_of_le hs2 (min_le_right _ _))⟩
      refine ⟨s, ?_, lt_trans hl' hs1, lt_of_lt_of_le hs2 (min_le_left _ _)⟩
      intro hsT
      have : s ≤ sSup W := le_csSup hbdd ⟨hsT, hsW'⟩
      exact absurd this (not_le.mpr hs1)
    · push_neg at hcase
      have hβeq : sSup W = w := le_antisymm hβw hcase
      refine ⟨w, hwT, ?_, ?_⟩
      · rw [← hβeq]; exact hl
      · rw [← hβeq]; exact hu

/-- The boundary of a set and of its complement agree. -/
theorem bdSet_compl {T : Set ℝ} : bdSet Tᶜ = bdSet T := by
  ext t
  simp only [mem_bdSet, mem_compl_iff, not_not]
  constructor <;> intro h l u hl hu <;> exact ⟨(h l u hl hu).2, (h l u hl hu).1⟩

/-- The mirror image of `exists_mem_bdSet_Icc`: a boundary point between a point outside `T` and
a point of `T`. -/
theorem exists_mem_bdSet_Icc_of_notMem {T : Set ℝ} {z w : ℝ} (hzT : z ∉ T) (hwT : w ∈ T)
    (hzw : z < w) : ∃ β : ℝ, β ∈ Icc z w ∧ β ∈ bdSet T := by
  have h1 : z ∈ Tᶜ := hzT
  have h2 : w ∉ Tᶜ := fun h => h hwT
  obtain ⟨β, hβ, hb⟩ := exists_mem_bdSet_Icc (T := Tᶜ) h1 h2 hzw
  exact ⟨β, hβ, by rwa [bdSet_compl] at hb⟩

/-- **A connected subset of `ℝ` meeting neither `T` nor its boundary lies inside `T` or in its
complement.** -/
theorem subset_or_disjoint_of_ordConnected {T J : Set ℝ} (hJ : J.OrdConnected)
    (h : ∀ t ∈ J, t ∉ bdSet T) : J ⊆ T ∨ Disjoint J T := by
  by_cases hne : ∃ z ∈ J, z ∈ T
  · left
    obtain ⟨z, hzJ, hzT⟩ := hne
    intro w hwJ
    by_contra hwT
    rcases lt_trichotomy z w with hlt | heq | hgt
    · obtain ⟨β, hβJ, hβbd⟩ := exists_mem_bdSet_Icc (T := T) hzT hwT hlt
      exact h β (hJ.out hzJ hwJ hβJ) hβbd
    · exact hwT (heq ▸ hzT)
    · obtain ⟨β, hβJ, hβbd⟩ := exists_mem_bdSet_Icc_of_notMem (T := T) hwT hzT hgt
      exact h β (hJ.out hwJ hzJ hβJ) hβbd
  · right
    exact Set.disjoint_left.mpr fun z hzJ hzT => hne ⟨z, hzJ, hzT⟩

/-- **The cut collection cuts at the boundary of `A`**: if all boundary points of `A` are cut
points, then every member of the cut collection lies inside `A` or is disjoint from it. -/
theorem partitions_cellsOfCut {k : ℕ} {a : Fin k → ℝ} (ha : StrictMono a) {A : Set (Space 1)}
    (hE : bdSet (realView A) ⊆ range a) : Partitions (cellsOfCut a) A := by
  intro C hC
  rcases mem_cellsOfCut.mp hC with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · have hno : ∀ t ∈ realView (cutIvl a i), t ∉ bdSet (realView A) := by
      intro t ht hb
      have h1 : (fun _ : Fin 1 => t) ∈ cutIvl a i :=
        (mem_realView (A := cutIvl a i) (x := fun _ => t)).mpr ht
      exact (cutIvl_prop ha h1).1 (hE hb)
    rcases subset_or_disjoint_of_ordConnected (ordConnected_realView_cutIvl i) hno with h | h
    · left
      intro x hx
      exact (mem_realView).mp (h ((mem_realView).mpr hx))
    · right
      rw [Set.disjoint_left]
      intro x hx hxA
      exact Set.disjoint_left.mp h ((mem_realView).mpr hx) ((mem_realView).mpr hxA)
  · by_cases hmem : (fun _ : Fin 1 => a i) ∈ A
    · left
      intro x hx
      have hx' : x = (fun _ : Fin 1 => a i) := by
        funext j
        fin_cases j
        simpa [cutPt] using hx
      rwa [hx']
    · right
      rw [Set.disjoint_left]
      intro x hx hxA
      have hx' : x = (fun _ : Fin 1 => a i) := by
        funext j
        fin_cases j
        simpa [cutPt] using hx
      rw [hx'] at hxA
      exact hmem hxA

/-! ## 7. The base case: a cut at the boundary of a definable set of reals -/

/-- **For a definable `A ⊆ ℝ` there is a strictly increasing finite cut containing all boundary
points of `A`.** -/
theorem exists_cut_bdSet (S : OMinStructure) {A : Set (Space 1)} (hA : S.Definable 1 A) :
    ∃ (k : ℕ) (a : Fin k → ℝ), StrictMono a ∧ bdSet (realView A) ⊆ range a := by
  have hA' : S.Definable 1 {x : Space 1 | x 0 ∈ realView A} := by
    have hset : {x : Space 1 | x 0 ∈ realView A} = A := by
      ext x
      exact mem_realView
    rw [hset]; exact hA
  obtain ⟨h, hb⟩ := bdSet_encard_le_of_definable S hA'
  have hfin : (bdSet (realView A)).Finite := Set.finite_of_encard_le_coe hb
  refine ⟨hfin.toFinset.card, fun i => hfin.toFinset.orderEmbOfFin rfl i,
    (hfin.toFinset.orderEmbOfFin rfl).strictMono, ?_⟩
  have hr : Set.range (fun i : Fin hfin.toFinset.card => hfin.toFinset.orderEmbOfFin rfl i)
      = (hfin.toFinset : Set ℝ) := by
    rw [← Finset.range_orderEmbOfFin (s := hfin.toFinset) (k := hfin.toFinset.card)]
  intro t ht
  rw [hr]
  exact hfin.coe_toFinset.symm ▸ ht

/-- **The base case of Theorem 3.6**, in the form `Theorem36Hypothesis` consumes: every definable
`A ⊆ ℝ` has an adapted cell partition, namely the cut at its boundary points. -/
theorem theorem36_one (S : OMinStructure) {A : Set (Space 1)} (hA : S.Definable 1 A) :
    ∃ D : Finset (Set (Space 1)), IsCellPartitionAdapted S 1 D A := by
  obtain ⟨k, a, ha, hE⟩ := exists_cut_bdSet S hA
  exact ⟨cellsOfCut a, fun C hC => by
      rcases mem_cellsOfCut.mp hC with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact ⟨1, isCell_cutIvl S ha i⟩
      · exact ⟨0, isCell_cutPt S i⟩,
    cellsOfCut_disjoint ha, cellsOfCut_cover ha, partitions_cellsOfCut ha hE⟩

/-- **The base case of Theorem 3.6** in the paper-literal form `theorem_3_6`, `n = 1`: the cut
collection is a decomposition of `ℝ` (Definition 3.5 (1)) partitioning `A`. -/
theorem theorem_3_6_one (S : OMinStructure) {A : Set (Space 1)} (hA : S.Definable 1 A) :
    ∃ D : Finset (Set (Space 1)), IsDecomposition S 1 D ∧ Partitions D A := by
  obtain ⟨k, a, ha, hE⟩ := exists_cut_bdSet S hA
  exact ⟨cellsOfCut a, IsDecomposition.cut a ha, partitions_cellsOfCut ha hE⟩

/-- **The base case of Theorem 3.6, adapted to a finite family of definable sets.**  This is the
dimension-one refinement statement: cutting at the union of the boundaries adapts one cut to
every member of the family at once. -/
theorem theorem36_one_family (S : OMinStructure) {ι : Type*} [Fintype ι]
    (A : ι → Set (Space 1)) (hA : ∀ i, S.Definable 1 (A i)) :
    ∃ D : Finset (Set (Space 1)),
      (∀ C ∈ D, ∃ d : ℕ, IsCell S 1 C d) ∧
        (∀ C ∈ D, ∀ C' ∈ D, C ≠ C' → Disjoint C C') ∧
          (∀ x : Space 1, ∃ C ∈ D, x ∈ C) ∧ (∀ i, Partitions D (A i)) := by
  have hfin : ∀ i, (bdSet (realView (A i))).Finite := by
    intro i
    have hA' : S.Definable 1 {x : Space 1 | x 0 ∈ realView (A i)} := by
      have hset : {x : Space 1 | x 0 ∈ realView (A i)} = A i := by
        ext x
        exact mem_realView
      rw [hset]; exact hA i
    obtain ⟨h, hb⟩ := bdSet_encard_le_of_definable S hA'
    exact Set.finite_of_encard_le_coe hb
  have hunion : (⋃ i, bdSet (realView (A i))).Finite := Set.finite_iUnion hfin
  have hcov : ∀ i, bdSet (realView (A i)) ⊆ ((hunion.toFinset : Finset ℝ) : Set ℝ) := by
    intro i
    rw [hunion.coe_toFinset]
    exact Set.subset_iUnion (fun i => bdSet (realView (A i))) i
  have hr : Set.range (fun i : Fin hunion.toFinset.card =>
      hunion.toFinset.orderEmbOfFin rfl i) = (hunion.toFinset : Set ℝ) := by
    rw [← Finset.range_orderEmbOfFin (s := hunion.toFinset) (k := hunion.toFinset.card)]
  have ha : StrictMono (fun i : Fin hunion.toFinset.card =>
      hunion.toFinset.orderEmbOfFin rfl i) :=
    (hunion.toFinset.orderEmbOfFin rfl).strictMono
  refine ⟨cellsOfCut (fun i : Fin hunion.toFinset.card => hunion.toFinset.orderEmbOfFin rfl i),
    ?_, cellsOfCut_disjoint ha, cellsOfCut_cover ha, ?_⟩
  · intro C hC
    rcases mem_cellsOfCut.mp hC with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨1, isCell_cutIvl S ha i⟩
    · exact ⟨0, isCell_cutPt S i⟩
  · intro i
    refine partitions_cellsOfCut ha ?_
    intro t ht
    rw [hr]
    exact hcov i ht

/-! ## 8. The interface between the two forms of Theorem 3.6 -/

/-- **The `IsDecomposition` form of Theorem 3.6 implies the adapted cell partition form in every
positive dimension.**  (`Corollary313.lean` proves this for `1 < N`; the missing case `N = 1` is
the cut collection, which `cellsOfCut_cover` and `cellsOfCut_disjoint` supply.) -/
theorem isCellPartitionAdapted_of_isDecomposition_all (S : OMinStructure) {N : ℕ} (hN : 0 < N)
    {D : Finset (Set (Space N))} {A : Set (Space N)} (hD : IsDecomposition S N D)
    (hpart : Partitions D A) : IsCellPartitionAdapted S N D A := by
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  cases hD with
  | cut a ha =>
      refine ⟨?_, cellsOfCut_disjoint ha, cellsOfCut_cover ha, hpart⟩
      intro C hC
      rcases mem_cellsOfCut.mp hC with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact ⟨1, isCell_cutIvl S ha i⟩
      · exact ⟨0, isCell_cutPt S i⟩
  | succ hcell hcover hdisj hproj => exact ⟨hcell, hdisj, hcover, hpart⟩

/-- **Theorem 3.6 in the paper's form gives `Theorem36Hypothesis`**, hence Corollary 3.13 and
Lemma 4.1 through `Corollary313.lean`.  This is one half of the bridge between the two forms of
Theorem 3.6 that the repository's statement layer and proof layer use. -/
theorem theorem36Hypothesis_of_isDecomposition (S : OMinStructure)
    (h : ∀ (n : ℕ), 0 < n → ∀ (A : Set (Space n)), S.Definable n A →
      ∃ D : Finset (Set (Space n)), IsDecomposition S n D ∧ Partitions D A) :
    Theorem36Hypothesis S := by
  intro n hn A hA
  obtain ⟨D, hD, hpart⟩ := h n hn A hA
  exact ⟨D, isCellPartitionAdapted_of_isDecomposition_all S hn hD hpart⟩

/-! ## 9. The one-dimensional normal form: a cell partition of `ℝ` is a cut collection -/

/-- The point cell at `r`. -/
def singl (r : ℝ) : Set (Space 1) := {x | x 0 = r}

/-- The open interval cell of `Space 1` with `EReal` endpoints. -/
def eivl (l u : EReal) : Set (Space 1) := {x | l < (x 0 : EReal) ∧ (x 0 : EReal) < u}

theorem singl_inj {r r' : ℝ} (h : singl r = singl r') : r = r' := by
  have hm : (fun _ : Fin 1 => r) ∈ singl r' := by
    rw [← h]
    exact rfl
  simpa [singl] using hm

/-- An open interval with `EReal` endpoints contains two distinct points. -/
theorem eivl_two_points {l u : EReal} (hlu : l < u) :
    ∃ s : Space 1, s ∈ eivl l u ∧ ∃ t : Space 1, t ∈ eivl l u ∧ s ≠ t := by
  obtain ⟨x, hx1, hx2⟩ := EReal.exists_between_coe_real hlu
  obtain ⟨y, hy1, hy2⟩ := EReal.exists_between_coe_real (show (x : EReal) < u from hx2)
  refine ⟨fun _ => x, ⟨hx1, hx2⟩, fun _ => y, ⟨lt_trans hx1 hy1, hy2⟩, ?_⟩
  intro hcon
  have hxy : x = y := congrFun hcon 0
  rw [hxy] at hy1
  exact absurd hy1 (lt_irrefl _)

/-- A cell of `Space 1` is a point or an open interval. -/
theorem isCell_one_cases {S : OMinStructure} {C : Set (Space 1)} {d : ℕ}
    (h : IsCell S 1 C d) :
    (∃ r : ℝ, C = singl r) ∨ (∃ l u : EReal, l < u ∧ C = eivl l u) := by
  cases h with
  | point r => exact Or.inl ⟨r, rfl⟩
  | interval l u hlu => exact Or.inr ⟨l, u, hlu, rfl⟩
  | graph hX _ _ => cases hX
  | ivl hX _ _ _ _ _ => cases hX

/-- The real points of an interval cell form an open set. -/
theorem isOpen_realView_eivl (l u : EReal) : IsOpen (realView (eivl l u)) := by
  rw [isOpen_iff_mem_nhds]
  intro t ht
  simp only [realView, eivl, mem_ofPred_eq] at ht
  obtain ⟨s, hs1, hs2⟩ := EReal.exists_between_coe_real ht.1
  obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real ht.2
  refine mem_nhds_iff_exists_Ioo_subset.mpr
    ⟨s, r, ⟨EReal.coe_lt_coe_iff.mp hs2, EReal.coe_lt_coe_iff.mp hr1⟩, ?_⟩
  rintro y ⟨hy1, hy2⟩
  simp only [realView, eivl, mem_ofPred_eq]
  exact ⟨lt_trans hs1 (EReal.coe_lt_coe_iff.mpr hy1),
    lt_trans (EReal.coe_lt_coe_iff.mpr hy2) hr2⟩

theorem ordConnected_realView_eivl (l u : EReal) : (realView (eivl l u)).OrdConnected := by
  have h : realView (eivl l u) = ((↑) : ℝ → EReal) ⁻¹' Ioo l u := rfl
  rw [h]
  exact ordConnected_Ioo.preimage_mono EReal.coe_strictMono.monotone

/-- The open interval of reals between two consecutive cut points, as a subset of `ℝ`. -/
def gapSetBC {k : ℕ} (a : Fin k → ℝ) (i : Fin (k + 1)) : Set ℝ :=
  {t : ℝ | decompEndLeft a i < (t : EReal) ∧ (t : EReal) < decompEndRight a i}

theorem cutIvl_eq_gapSet {k : ℕ} {a : Fin k → ℝ} (i : Fin (k + 1)) :
    cutIvl a i = {x : Space 1 | x 0 ∈ gapSetBC a i} := rfl

theorem mem_gapSet_iff {k : ℕ} {a : Fin k → ℝ} (ha : StrictMono a) {i : Fin (k + 1)} {t : ℝ} :
    t ∈ gapSetBC a i ↔ t ∉ range a ∧ ∀ j : Fin k, (a j < t ↔ (j : ℕ) < (i : ℕ)) := by
  have h := mem_cutIvl_iff (a := a) (i := i) ha (x := fun _ : Fin 1 => t)
  simpa [gapSetBC, cutIvl] using h

theorem gapSet_avoid_range {k : ℕ} {a : Fin k → ℝ} (ha : StrictMono a) (i : Fin (k + 1))
    (j : Fin k) : a j ∉ gapSetBC a i := by
  intro h
  exact ((mem_gapSet_iff ha).mp h).1 ⟨j, rfl⟩

theorem cutIdx_unique {k : ℕ} {a : Fin k → ℝ} (ha : StrictMono a) {i : Fin (k + 1)} {t : ℝ}
    (h : ∀ j : Fin k, (a j < t ↔ (j : ℕ) < (i : ℕ))) : cutIdx a t = i :=
  fin_ext_of_lt_iff fun j => (cutIdx_spec ha t j).symm.trans (h j)

theorem gapSet_disjoint {k : ℕ} {a : Fin k → ℝ} (ha : StrictMono a) {i i' : Fin (k + 1)}
    (h : i ≠ i') : Disjoint (gapSetBC a i) (gapSetBC a i') := by
  rw [Set.disjoint_left]
  intro t ht ht'
  refine h (fin_ext_of_lt_iff fun j => ?_)
  exact (((mem_gapSet_iff ha).mp ht).2 j).symm.trans (((mem_gapSet_iff ha).mp ht').2 j)

/-- The gap between two consecutive cut points is open. -/
theorem isOpen_gapSet {k : ℕ} (a : Fin k → ℝ) (i : Fin (k + 1)) : IsOpen (gapSetBC a i) := by
  rw [isOpen_iff_mem_nhds]
  intro t ht
  simp only [gapSetBC, mem_ofPred_eq] at ht
  obtain ⟨s, hs1, hs2⟩ := EReal.exists_between_coe_real ht.1
  obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real ht.2
  refine mem_nhds_iff_exists_Ioo_subset.mpr
    ⟨s, r, ⟨EReal.coe_lt_coe_iff.mp hs2, EReal.coe_lt_coe_iff.mp hr1⟩, ?_⟩
  rintro y ⟨hy1, hy2⟩
  simp only [gapSetBC, mem_ofPred_eq]
  exact ⟨lt_trans hs1 (EReal.coe_lt_coe_iff.mpr hy1),
    lt_trans (EReal.coe_lt_coe_iff.mpr hy2) hr2⟩

/-- The gap between two consecutive cut points is preconnected. -/
theorem isPreconnected_gapSet {k : ℕ} (a : Fin k → ℝ) (i : Fin (k + 1)) :
    IsPreconnected (gapSetBC a i) := by
  have h : gapSetBC a i =
      ((↑) : ℝ → EReal) ⁻¹' Ioo (decompEndLeft a i) (decompEndRight a i) := rfl
  rw [h]
  exact (ordConnected_Ioo (a := decompEndLeft a i) (b := decompEndRight a i)).preimage_mono
    EReal.coe_strictMono.monotone |>.isPreconnected

/-- **The one-dimensional normal form.**  A finite, pairwise disjoint family of nonempty cells of
`Space 1` covering `Space 1` (a cell partition of `ℝ`) is the cut collection of Definition 3.5
(1) for a suitable strictly increasing finite sequence of reals: the values of its point members,
in increasing order. -/
theorem exists_cellsOfCut_of_cellPartition (S : OMinStructure) {D : Finset (Set (Space 1))}
    (hcell : ∀ C ∈ D, ∃ d : ℕ, IsCell S 1 C d)
    (hne : ∀ C ∈ D, C.Nonempty)
    (hdisj : ∀ C ∈ D, ∀ C' ∈ D, C ≠ C' → Disjoint C C')
    (hcov : ∀ x : Space 1, ∃ C ∈ D, x ∈ C) :
    ∃ (k : ℕ) (a : Fin k → ℝ), StrictMono a ∧ D = cellsOfCut a := by
  classical
  have hcases : ∀ C ∈ D, (∃ r : ℝ, C = singl r) ∨ (∃ l u : EReal, l < u ∧ C = eivl l u) := by
    intro C hC
    obtain ⟨d, hd⟩ := hcell C hC
    exact isCell_one_cases hd
  -- the finite set of values of the point members
  let f : {C // C ∈ D} → ℝ := fun C =>
    if h : ∃ r, (C : Set (Space 1)) = singl r then h.choose else 0
  have hf_spec : ∀ (C : {C // C ∈ D}) (r : ℝ), (C : Set (Space 1)) = singl r → f C = r := by
    intro C r hr
    have h : ∃ r, (C : Set (Space 1)) = singl r := ⟨r, hr⟩
    show (if h' : ∃ r, (C : Set (Space 1)) = singl r then h'.choose else 0) = r
    rw [dif_pos h]
    exact singl_inj (h.choose_spec.symm.trans hr)
  let E : Finset ℝ := (D.attach.image f).filter (fun r => singl r ∈ D)
  have hE_spec : ∀ r : ℝ, r ∈ E ↔ singl r ∈ D := by
    intro r
    refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨⟨singl r, h⟩, Finset.mem_attach _ _, hf_spec ⟨singl r, h⟩ r rfl⟩, h⟩
  let a : Fin E.card → ℝ := fun i => E.orderEmbOfFin rfl i
  have ha : StrictMono a := (E.orderEmbOfFin rfl).strictMono
  have hrange : Set.range a = (E : Set ℝ) := by
    simpa [a] using Finset.range_orderEmbOfFin (s := E) (k := E.card) rfl
  -- gaps avoid the point values
  have hgap_avoid : ∀ (i : Fin (E.card + 1)) (z : ℝ), z ∈ gapSetBC a i → z ∉ (E : Set ℝ) := by
    intro i z hz
    rw [← hrange]
    exact ((mem_gapSet_iff ha).mp hz).1
  -- the real views of distinct members are disjoint
  have hreal_disj : ∀ C ∈ D, ∀ C' ∈ D, C ≠ C' → Disjoint (realView C) (realView C') := by
    intro C hC C' hC' hne
    rw [Set.disjoint_left]
    intro w hw hw'
    exact Set.disjoint_left.mp (hdisj C hC C' hC' hne)
      ((mem_realView).mpr hw) ((mem_realView).mpr hw')
  -- interval members avoid the point values
  have havoid : ∀ (C : Set (Space 1)), C ∈ D → (∃ l u : EReal, l < u ∧ C = eivl l u) →
      ∀ z : ℝ, z ∈ realView C → z ∉ (E : Set ℝ) := by
    intro C hC hInt z hz hzE
    obtain ⟨l, u, hlu, rfl⟩ := hInt
    have hp : singl z ∈ D := (hE_spec z).mp hzE
    rcases eq_or_ne (singl z) (eivl l u) with heq | hne'
    · obtain ⟨s, hs, s', hs', hss'⟩ := eivl_two_points hlu
      rw [← heq] at hs hs'
      have h1 : s 0 = z := hs
      have h2 : s' 0 = z := hs'
      have hst : s = s' := by
        funext j
        fin_cases j
        simpa using h1.trans h2.symm
      exact hss' hst
    · have hmem1 : (fun _ : Fin 1 => z) ∈ singl z := rfl
      exact Set.disjoint_left.mp (hdisj _ hp _ hC hne') hmem1 hz
  -- all points of an interval member have the same cut points below them
  have hsame_cut : ∀ (C : Set (Space 1)), C ∈ D → (∃ l u : EReal, l < u ∧ C = eivl l u) →
      ∀ z : ℝ, z ∈ realView C → ∀ w : ℝ, w ∈ realView C → ∀ j : Fin E.card,
        (a j < z ↔ a j < w) := by
    intro C hC hInt z hz w hw j
    obtain ⟨l, u, hlu, rfl⟩ := hInt
    have hconv : (realView (eivl l u)).OrdConnected := ordConnected_realView_eivl l u
    have haj : (a j : ℝ) ∉ realView (eivl l u) := fun hmem =>
      havoid _ hC ⟨l, u, hlu, rfl⟩ _ hmem (by rw [← hrange]; exact Set.mem_range_self j)
    constructor
    · intro hlt
      by_contra hcon
      push_neg at hcon
      exact haj (hconv.out hw hz ⟨hcon, le_of_lt hlt⟩)
    · intro hlt
      by_contra hcon
      push_neg at hcon
      exact haj (hconv.out hz hw ⟨hcon, le_of_lt hlt⟩)
  -- an interval member lies inside the gap determined by any of its points
  have hsub_gap : ∀ (C : Set (Space 1)), C ∈ D → (∃ l u : EReal, l < u ∧ C = eivl l u) →
      ∀ z : ℝ, z ∈ realView C → realView C ⊆ gapSetBC a (cutIdx a z) := by
    intro C hC hInt z hz w hw
    exact (mem_gapSet_iff ha).mpr ⟨by rw [hrange]; exact havoid C hC hInt w hw,
      fun j => (hsame_cut C hC hInt w hw z hz j).trans (cutIdx_spec ha z j)⟩
  -- conversely the gap determined by a point of an interval member lies inside it
  have hgap_sup : ∀ (C : Set (Space 1)), C ∈ D → (∃ l u : EReal, l < u ∧ C = eivl l u) →
      ∀ z : ℝ, z ∈ realView C → gapSetBC a (cutIdx a z) ⊆ realView C := by
    intro C hC hInt z hz
    obtain ⟨l, u, hlu, rfl⟩ := hInt
    set G : Set ℝ := gapSetBC a (cutIdx a z) with hG
    have hGopen : IsOpen G := isOpen_gapSet a _
    have hGpre : IsPreconnected G := isPreconnected_gapSet a _
    have hCopen : IsOpen (realView (eivl l u)) := isOpen_realView_eivl l u
    set V : Set ℝ := Set.iUnion (fun C' : {C' : Set (Space 1) // C' ∈ D ∧ C' ≠ eivl l u} =>
      (G ∩ realView (C' : Set (Space 1)))) with hV
    have hVopen : IsOpen V := by
      refine isOpen_iUnion fun C' => ?_
      rcases hcases C' C'.2.1 with ⟨r, hr⟩ | ⟨l', u', hlu', hr⟩
      · have hempty : G ∩ realView (C' : Set (Space 1)) = ∅ := by
          rw [hr]
          refine Set.eq_empty_iff_forall_notMem.mpr fun w hwn => ?_
          have hw2 : (fun _ : Fin 1 => w) ∈ singl r := hwn.2
          have hweq : w = r := by simpa [singl] using hw2
          exact hgap_avoid _ w hwn.1 (hweq ▸ (hE_spec r).mpr (hr ▸ C'.2.1))
        rw [hempty]
        exact isOpen_empty
      · rw [hr]
        exact hGopen.inter (isOpen_realView_eivl l' u')
    have hdisjV : Disjoint (G ∩ realView (eivl l u)) V := by
      rw [Set.disjoint_left]
      rintro w ⟨-, hwC⟩ hwV
      obtain ⟨C', hwC'⟩ := Set.mem_iUnion.mp hwV
      exact Set.disjoint_left.mp (hreal_disj _ C'.2.1 _ hC C'.2.2) hwC'.2 hwC
    have hcoverV : G ⊆ (G ∩ realView (eivl l u)) ∪ V := by
      intro w hw
      obtain ⟨C', hC'D, hC'w⟩ := hcov (fun _ : Fin 1 => w)
      have hw' : w ∈ realView C' := (mem_realView).mpr hC'w
      rcases eq_or_ne C' (eivl l u) with rfl | hne'
      · exact Or.inl ⟨hw, hw'⟩
      · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨C', hC'D, hne'⟩, hw, hw'⟩)
    have hzG : z ∈ G :=
      (mem_gapSet_iff ha).mpr ⟨by rw [hrange]; exact havoid _ hC ⟨l, u, hlu, rfl⟩ z hz,
        fun j => cutIdx_spec ha z j⟩
    have hnonempty : (G ∩ (G ∩ realView (eivl l u))).Nonempty := ⟨z, hzG, hzG, hz⟩
    have := hGpre.subset_left_of_subset_union (hGopen.inter hCopen) hVopen hdisjV hcoverV hnonempty
    exact fun w hw => (this hw).2
  -- every member of `D` is a member of the cut collection
  have hmem_mem : ∀ C ∈ D, C ∈ cellsOfCut a := by
    intro C hC
    rcases hcases C hC with ⟨r, hr⟩ | ⟨l, u, hlu, hr⟩
    · obtain ⟨i, hi⟩ := Set.mem_range.mp (show r ∈ Set.range a from by
        rw [hrange]; exact (hE_spec r).mpr (hr ▸ hC))
      refine mem_cellsOfCut.mpr (Or.inr ⟨i, ?_⟩)
      show C = {x : Space 1 | x 0 = a i}
      rw [hr, hi]
      rfl
    · obtain ⟨w, hw⟩ := hne C hC
      have hw' : w 0 ∈ realView C := (mem_realView).mpr hw
      have hLe : C = cutIvl a (cutIdx a (w 0)) := by
        ext x
        rw [show x ∈ C ↔ x 0 ∈ realView C from (mem_realView).symm,
          show x ∈ cutIvl a (cutIdx a (w 0)) ↔
            x 0 ∈ gapSetBC a (cutIdx a (w 0)) from (mem_realView).symm]
        exact ⟨fun hx => hsub_gap C hC ⟨l, u, hlu, hr⟩ _ hw' hx,
          fun hx => hgap_sup C hC ⟨l, u, hlu, hr⟩ _ hw' hx⟩
      exact mem_cellsOfCut.mpr (Or.inl ⟨_, hLe⟩)
  -- every member of the cut collection is a member of `D`
  have hmem_cells : ∀ C ∈ cellsOfCut a, C ∈ D := by
    intro C hC
    rcases mem_cellsOfCut.mp hC with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨x, hx⟩ := cutIvl_nonempty ha i
      have hxE : x 0 ∉ (E : Set ℝ) := by
        rw [← hrange]
        exact ((mem_cutIvl_iff ha).mp hx).1
      obtain ⟨C', hC'D, hC'x⟩ := hcov x
      have hxr : x 0 ∈ realView C' := (mem_realView).mpr hC'x
      have hC'int : ∃ l u : EReal, l < u ∧ C' = eivl l u := by
        rcases hcases C' hC'D with ⟨r, hr⟩ | h
        · exfalso
          have hxr' : x 0 = r := by
            have h2 : x 0 ∈ realView (singl r) := hr ▸ hxr
            simpa [realView, singl] using h2
          exact hxE (hxr' ▸ (hE_spec r).mpr (hr ▸ hC'D))
        · exact h
      have hCe : C' = cutIvl a (cutIdx a (x 0)) := by
        ext y
        rw [show y ∈ C' ↔ y 0 ∈ realView C' from (mem_realView).symm,
          show y ∈ cutIvl a (cutIdx a (x 0)) ↔
            y 0 ∈ gapSetBC a (cutIdx a (x 0)) from (mem_realView).symm]
        exact ⟨fun hy => hsub_gap C' hC'D hC'int _ hxr hy,
          fun hy => hgap_sup C' hC'D hC'int _ hxr hy⟩
      have hidx : cutIdx a (x 0) = i :=
        cutIdx_unique ha fun j => ((mem_cutIvl_iff ha).mp hx).2 j
      rw [← hidx, ← hCe]
      exact hC'D
    · have hai : a i ∈ (E : Set ℝ) := by
        rw [← hrange]; exact Set.mem_range_self i
      have h := (hE_spec (a i)).mp hai
      rwa [show cutPt a i = singl (a i) from rfl]
  exact ⟨E.card, a, ha, Finset.ext fun C => ⟨hmem_mem C, hmem_cells C⟩⟩

end

end CountingOMinimal

namespace CountingOMinimal
noncomputable section

/-! ## 10. Proposition 3.12, second claim, in fibre dimension one -/

/-- The structural facts about an `IsDecomposition`: its members are cells, they cover, and they
are pairwise disjoint.  (`IsDecomposition.succ` carries them; the `cut` case is the cut
collection, which is a cell partition of `ℝ` by §1.) -/
theorem isDecomposition_facts (S : OMinStructure) {N : ℕ} {D : Finset (Set (Space N))}
    (hD : IsDecomposition S N D) :
    (∀ C ∈ D, ∃ d : ℕ, IsCell S N C d) ∧ (∀ p : Space N, ∃ C ∈ D, p ∈ C) ∧
      (∀ C ∈ D, ∀ C' ∈ D, C ≠ C' → Disjoint C C') := by
  cases hD with
  | cut b hb =>
      refine ⟨?_, cellsOfCut_cover hb, cellsOfCut_disjoint hb⟩
      intro C hC
      rcases mem_cellsOfCut.mp hC with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact ⟨1, isCell_cutIvl S hb i⟩
      · exact ⟨0, isCell_cutPt S i⟩
  | succ hcell hcover hdisj hproj => exact ⟨hcell, hcover, hdisj⟩

/-- **Proposition 3.12** (Barroero--Widmer), second claim, in fibre dimension `1`: the fibre
collection `D_a` of a decomposition of `ℝ^{m+1}` at `a ∈ ℝ^m` is a decomposition of `ℝ`. -/
theorem proposition_3_12_decomposition_one (S : OMinStructure) {m : ℕ}
    {D : Finset (Set (Space (m + 1)))} (hD : IsDecomposition S (m + 1) D) (a : Space m) :
    IsDecomposition S 1 (fibreDecomp D a) := by
  classical
  obtain ⟨hcellD, hcoverD, hdisjD⟩ := isDecomposition_facts S hD
  have hmem : ∀ E ∈ fibreDecomp D a,
      ∃ C ∈ D, (∃ x : Space 1, pair a x ∈ C) ∧ E = fiber C a := by
    intro E hE
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hE
    exact ⟨C, (Finset.mem_filter.mp hC).1, (Finset.mem_filter.mp hC).2, rfl⟩
  have hcell : ∀ E ∈ fibreDecomp D a, ∃ d : ℕ, IsCell S 1 E d := by
    intro E hE
    obtain ⟨C, hCD, hneC, rfl⟩ := hmem E hE
    obtain ⟨d, hd⟩ := hcellD C hCD
    exact isCell_fiber_isCell_gen 1 (by omega) m hd rfl a hneC
  have hne : ∀ E ∈ fibreDecomp D a, E.Nonempty := by
    intro E hE
    obtain ⟨C, hCD, ⟨x, hx⟩, rfl⟩ := hmem E hE
    exact ⟨x, hx⟩
  have hdisj : ∀ E ∈ fibreDecomp D a, ∀ E' ∈ fibreDecomp D a, E ≠ E' → Disjoint E E' := by
    intro E hE E' hE' hne'
    obtain ⟨C, hCD, -, rfl⟩ := hmem E hE
    obtain ⟨C', hC'D, -, rfl⟩ := hmem E' hE'
    rcases eq_or_ne C C' with rfl | hCC'
    · exact absurd rfl hne'
    · rw [Set.disjoint_left]
      intro x hx hx'
      exact Set.disjoint_left.mp (hdisjD C hCD C' hC'D hCC') hx hx'
  have hcov : ∀ x : Space 1, ∃ E ∈ fibreDecomp D a, x ∈ E := by
    intro x
    obtain ⟨C, hCD, hCx⟩ := hcoverD (pair a x)
    exact ⟨fiber C a, Finset.mem_image.mpr
      ⟨C, Finset.mem_filter.mpr ⟨hCD, ⟨x, hCx⟩⟩, rfl⟩, hCx⟩
  obtain ⟨k, b, hb, hEq⟩ :=
    exists_cellsOfCut_of_cellPartition (S := S) hcell hne hdisj hcov
  rw [hEq]
  exact IsDecomposition.cut b hb

end

end CountingOMinimal

namespace CountingOMinimal
noncomputable section

/-! ## 11. Assembling a layered cell partition of a cylinder

The constructive half of the refinement: given a cell `X ⊆ Space n` and finitely many functions
`t 0 < t 1 < ⋯ < t (k-1)` on `X`, the graphs of the `t i`, the regions between consecutive ones
and the two unbounded regions form a cell partition of the cylinder `X × ℝ ⊆ Space (n+1)`.
This is the shape the induction step of Theorem 3.6 has to produce (the fibre description of a
definable set over a base cell), so it is the interface between the analytic engine
(`exists_breakpoints`, uniformity) and the cells of Definition 3.3. -/

/-- The left endpoint of the `j`-th region of the layered description. -/
def lvlL {n k : ℕ} (t : Fin k → Space n → ℝ) (j : Fin (k + 1)) : Space n → EReal :=
  fun x => decompEndLeft (fun i => t i x) j

/-- The right endpoint of the `j`-th region of the layered description. -/
def lvlR {n k : ℕ} (t : Fin k → Space n → ℝ) (j : Fin (k + 1)) : Space n → EReal :=
  fun x => decompEndRight (fun i => t i x) j

/-- The graph of the `i`-th function, over the base `X`. -/
def cylGraph {n k : ℕ} (X : Set (Space n)) (t : Fin k → Space n → ℝ) (i : Fin k) :
    Set (Space (n + 1)) :=
  {p | init p ∈ X ∧ lastCoord p = t i (init p)}

/-- The region between the `j`-th and the `(j+1)`-st level over the base `X`. -/
def cylRegion {n k : ℕ} (X : Set (Space n)) (t : Fin k → Space n → ℝ) (j : Fin (k + 1)) :
    Set (Space (n + 1)) :=
  {p | init p ∈ X ∧ lastCoord p ∈ gapSetBC (fun i => t i (init p)) j}

/-- The layered family of pieces over the base `X`. -/
def cylPieces {n k : ℕ} (X : Set (Space n)) (t : Fin k → Space n → ℝ) :
    Finset (Set (Space (n + 1))) :=
  ((Finset.univ : Finset (Fin k)).image (cylGraph X t)) ∪
    ((Finset.univ : Finset (Fin (k + 1))).image (cylRegion X t))

theorem mem_cylPieces {n k : ℕ} {X : Set (Space n)} {t : Fin k → Space n → ℝ}
    {C : Set (Space (n + 1))} :
    C ∈ cylPieces X t ↔ (∃ i, C = cylGraph X t i) ∨ (∃ j, C = cylRegion X t j) := by
  rw [cylPieces, Finset.mem_union]
  constructor
  · rintro (h | h)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
      exact Or.inl ⟨i, rfl⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h
      exact Or.inr ⟨j, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)

theorem mem_gapSet_cutIdx {k : ℕ} {a : Fin k → ℝ} (ha : StrictMono a) {s : ℝ}
    (hs : s ∉ range a) : s ∈ gapSetBC a (cutIdx a s) :=
  (mem_gapSet_iff ha).mpr ⟨hs, fun j => cutIdx_spec ha s j⟩

theorem continuousOn_lvlL {n k : ℕ} {X : Set (Space n)} {t : Fin k → Space n → ℝ}
    (hcont : ∀ i, ContinuousOn (t i) X) (j : Fin (k + 1)) : ContinuousOn (lvlL t j) X := by
  rcases eq_or_ne (j : ℕ) 0 with h | h
  · have hfun : lvlL t j = fun _ => (⊥ : EReal) := by
      funext x
      simp [lvlL, decompEndLeft, h]
    rw [hfun]
    exact continuousOn_const
  · have hfun : lvlL t j =
        fun x => ((t ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ x : ℝ) : EReal) := by
      funext x
      simp [lvlL, decompEndLeft, h]
    rw [hfun]
    exact continuous_coe_real_ereal.comp_continuousOn (hcont _)

theorem continuousOn_lvlR {n k : ℕ} {X : Set (Space n)} {t : Fin k → Space n → ℝ}
    (hcont : ∀ i, ContinuousOn (t i) X) (j : Fin (k + 1)) : ContinuousOn (lvlR t j) X := by
  rcases lt_or_eq_of_le (by have := j.isLt; omega : (j : ℕ) ≤ k) with h | h
  · have hfun : lvlR t j = fun x => ((t ⟨(j : ℕ), h⟩ x : ℝ) : EReal) := by
      funext x
      simp [lvlR, decompEndRight, dif_pos h]
    rw [hfun]
    exact continuous_coe_real_ereal.comp_continuousOn (hcont _)
  · have hfun : lvlR t j = fun _ => (⊤ : EReal) := by
      funext x
      simp [lvlR, decompEndRight, h]
    rw [hfun]
    exact continuousOn_const

theorem lvlL_lt_lvlR {n k : ℕ} {X : Set (Space n)} {t : Fin k → Space n → ℝ}
    (ht : ∀ x ∈ X, StrictMono (fun i => t i x)) {x : Space n} (hx : x ∈ X) (j : Fin (k + 1)) :
    lvlL t j x < lvlR t j x :=
  decompEndLeft_lt_decompEndRight (fun i => t i x) (ht x hx) j

/-- **The layered pieces of a cylinder cover it.** -/
theorem cylPieces_cover {n k : ℕ} {X : Set (Space n)} {t : Fin k → Space n → ℝ}
    (ht : ∀ x ∈ X, StrictMono (fun i => t i x)) {p : Space (n + 1)} (hp : init p ∈ X) :
    ∃ C ∈ cylPieces X t, p ∈ C := by
  by_cases h : ∃ i, lastCoord p = t i (init p)
  · obtain ⟨i, hi⟩ := h
    exact ⟨cylGraph X t i, mem_cylPieces.mpr (Or.inl ⟨i, rfl⟩), hp, hi⟩
  · push_neg at h
    have hout : lastCoord p ∉ range (fun i => t i (init p)) := fun hr => by
      obtain ⟨i, hi⟩ := hr
      exact h i hi.symm
    exact ⟨cylRegion X t (cutIdx (fun i => t i (init p)) (lastCoord p)),
      mem_cylPieces.mpr (Or.inr ⟨_, rfl⟩), hp,
      mem_gapSet_cutIdx (ht (init p) hp) hout⟩

/-- **The layered pieces of a cylinder are pairwise disjoint.** -/
theorem cylPieces_disjoint {n k : ℕ} {X : Set (Space n)} {t : Fin k → Space n → ℝ}
    (ht : ∀ x ∈ X, StrictMono (fun i => t i x)) :
    ∀ C ∈ cylPieces X t, ∀ C' ∈ cylPieces X t, C ≠ C' → Disjoint C C' := by
  intro C hC C' hC' hne
  rw [mem_cylPieces] at hC hC'
  rw [Set.disjoint_left]
  rintro p h1 h2
  rcases hC with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · rcases hC' with ⟨i', rfl⟩ | ⟨j, rfl⟩
    · obtain ⟨hx, h1⟩ := h1
      obtain ⟨-, h2⟩ := h2
      have heq : t i (init p) = t i' (init p) := h1.symm.trans h2
      exact hne (by rw [(ht (init p) hx).injective heq])
    · obtain ⟨hx, h1⟩ := h1
      obtain ⟨-, h2⟩ := h2
      rw [h1] at h2
      exact gapSet_avoid_range (ht (init p) hx) j i h2
  · rcases hC' with ⟨i', rfl⟩ | ⟨j', rfl⟩
    · obtain ⟨hx, h1⟩ := h1
      obtain ⟨-, h2⟩ := h2
      rw [h2] at h1
      exact gapSet_avoid_range (ht (init p) hx) j i' h1
    · obtain ⟨hx, h1⟩ := h1
      obtain ⟨-, h2⟩ := h2
      exact Set.disjoint_left.mp
        (gapSet_disjoint (ht (init p) hx) (fun h => hne (congrArg (cylRegion X t) h))) h1 h2

/-- **The layered pieces are cells** (of dimension `d` for the graphs, `d + 1` for the
regions), **they cover the cylinder and they are pairwise disjoint.** -/
theorem cylinder_cellPartition (S : OMinStructure) {n k d : ℕ} {X : Set (Space n)}
    {t : Fin k → Space n → ℝ} (hX : IsCell S n X d) (hcont : ∀ i, ContinuousOn (t i) X)
    (hdefG : ∀ i, S.Definable (n + 1) (cylGraph X t i))
    (hdefL : ∀ j, S.Definable (n + 1)
      {p : Space (n + 1) | init p ∈ X ∧ lvlL t j (init p) = (lastCoord p : EReal)})
    (hdefR : ∀ j, S.Definable (n + 1)
      {p : Space (n + 1) | init p ∈ X ∧ lvlR t j (init p) = (lastCoord p : EReal)})
    (ht : ∀ x ∈ X, StrictMono (fun i => t i x)) :
    (∀ C ∈ cylPieces X t, ∃ d' : ℕ, IsCell S (n + 1) C d') ∧
      (∀ C ∈ cylPieces X t, ∀ C' ∈ cylPieces X t, C ≠ C' → Disjoint C C') ∧
        (∀ p : Space (n + 1), init p ∈ X → ∃ C ∈ cylPieces X t, p ∈ C) := by
  refine ⟨?_, cylPieces_disjoint ht, fun p hp => cylPieces_cover ht hp⟩
  intro C hC
  rcases mem_cylPieces.mp hC with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨d, IsCell.graph hX (hcont i) (hdefG i)⟩
  · exact ⟨d + 1, IsCell.ivl hX (continuousOn_lvlL hcont j) (continuousOn_lvlR hcont j)
      (hdefL j) (hdefR j) (fun x hx => lvlL_lt_lvlR ht hx j)⟩

end

end CountingOMinimal

namespace CountingOMinimal
noncomputable section

/-! ## 12. Gluing per-base-cell partitions into a partition of the next dimension

The last bookkeeping step of the induction in Theorem 3.6: if the base space is partitioned into
cells `C` and, over each `C`, a cell partition of the cylinder `C × ℝ` is given, then the union of
those families is an adapted cell partition of `Space (n+1)`. -/

theorem glue_cellPartitions (S : OMinStructure) {n : ℕ} {D : Finset (Set (Space n))}
    {P : Set (Space n) → Finset (Set (Space (n + 1)))} {A : Set (Space (n + 1))}
    (hcellD : ∀ C ∈ D, ∃ d : ℕ, IsCell S n C d)
    (hdisjD : ∀ C ∈ D, ∀ C' ∈ D, C ≠ C' → Disjoint C C')
    (hcovD : ∀ x : Space n, ∃ C ∈ D, x ∈ C)
    (hcellP : ∀ C ∈ D, ∀ Q ∈ P C, ∃ d : ℕ, IsCell S (n + 1) Q d)
    (hdisjP : ∀ C ∈ D, ∀ Q ∈ P C, ∀ Q' ∈ P C, Q ≠ Q' → Disjoint Q Q')
    (hcovP : ∀ C ∈ D, ∀ p : Space (n + 1), init p ∈ C → ∃ Q ∈ P C, p ∈ Q)
    (hbaseP : ∀ C ∈ D, ∀ Q ∈ P C, ∀ p ∈ Q, init p ∈ C)
    (hpartP : ∀ C ∈ D, Partitions (P C) A) :
    IsCellPartitionAdapted S (n + 1) (D.attach.biUnion fun C => P (C : Set (Space n))) A := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨C, hC, hQC⟩ := Finset.mem_biUnion.mp hQ
    exact hcellP C C.2 Q hQC
  · intro Q hQ Q' hQ' hne
    obtain ⟨C, hC, hQC⟩ := Finset.mem_biUnion.mp hQ
    obtain ⟨C', hC', hQC'⟩ := Finset.mem_biUnion.mp hQ'
    rcases eq_or_ne C C' with heq | hne'
    · rw [← heq] at hQC'
      exact hdisjP C C.2 Q hQC Q' hQC' hne
    · rw [Set.disjoint_left]
      intro p hp hp'
      exact Set.disjoint_left.mp (hdisjD C C.2 C' C'.2 (fun h => hne' (Subtype.ext h)))
        (hbaseP C C.2 Q hQC p hp) (hbaseP C' C'.2 Q' hQC' p hp')
  · intro p
    obtain ⟨C, hCD, hpC⟩ := hcovD (init p)
    obtain ⟨Q, hQ, hpQ⟩ := hcovP C hCD p hpC
    exact ⟨Q, Finset.mem_biUnion.mpr ⟨⟨C, hCD⟩, Finset.mem_attach _ _, hQ⟩, hpQ⟩
  · intro Q hQ
    obtain ⟨C, hC, hQC⟩ := Finset.mem_biUnion.mp hQ
    exact hpartP C C.2 Q hQC

end

end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.mem_cutIvl_iff
#print axioms CountingOMinimal.cellsOfCut_cover
#print axioms CountingOMinimal.cellsOfCut_disjoint
#print axioms CountingOMinimal.subset_or_disjoint_of_ordConnected
#print axioms CountingOMinimal.partitions_cellsOfCut
#print axioms CountingOMinimal.exists_cut_bdSet
#print axioms CountingOMinimal.theorem36_one
#print axioms CountingOMinimal.theorem_3_6_one
#print axioms CountingOMinimal.theorem36_one_family
#print axioms CountingOMinimal.isCellPartitionAdapted_of_isDecomposition_all
#print axioms CountingOMinimal.theorem36Hypothesis_of_isDecomposition
#print axioms CountingOMinimal.isCell_one_cases
#print axioms CountingOMinimal.eivl_two_points
#print axioms CountingOMinimal.mem_gapSet_iff
#print axioms CountingOMinimal.isOpen_gapSet
#print axioms CountingOMinimal.isPreconnected_gapSet
#print axioms CountingOMinimal.exists_cellsOfCut_of_cellPartition
#print axioms CountingOMinimal.isDecomposition_facts
#print axioms CountingOMinimal.proposition_3_12_decomposition_one
#print axioms CountingOMinimal.mem_gapSet_cutIdx
#print axioms CountingOMinimal.continuousOn_lvlL
#print axioms CountingOMinimal.continuousOn_lvlR
#print axioms CountingOMinimal.cylPieces_cover
#print axioms CountingOMinimal.cylPieces_disjoint
#print axioms CountingOMinimal.cylinder_cellPartition
#print axioms CountingOMinimal.glue_cellPartitions
