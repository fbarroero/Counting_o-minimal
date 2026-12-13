/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Dimension of a cell, and the index calculus of `IsCell`

Barroero--Widmer, IMRN 2014, §3: Definition 3.3 (`IsCell`), Definition 3.7 (`dim`).

This file proves the interface between the *combinatorial* index `d` carried by a cell
(`IsCell S n C d`) and the *geometric* dimension `dim S n A` of Definition 3.7, namely

* `IsCell.index_le`: a cell of `ℝⁿ` has index at most `n`;
* `IsCell.index_le_of_subset`: **a cell contained in another cell has no larger index**
  (`C ⊆ C'` ⟹ `e ≤ d`), the geometric content behind van den Dries, *Tame Topology*, 4.1.3;
* `dim_cell`: `dim` of a cell is its index (the consistency statement promised by
  Definition 3.7: "on a cell of the interface's `IsCell` the two notions of dimension agree by
  construction");
* `dim_mono`, `dim_empty`, `dim_le_rank`, `dim_le_iff`: the `sSup` calculus of Definition 3.7,
  which turns `dim` bounds into statements about cells;
* `init_image_graph`, `init_image_ivl`, `dim_init_cell`: the projection of a cell along the
  last coordinate is its base cell, so its `dim` is the base index.

The remaining input for Lemma 3.8 (iv) — invariance of `dim` under a definable bijection — is
**not** a consequence of these lemmas alone: see the closing section for the exact statement
which is missing (van den Dries 4.1.3 (iv), `dim f(A) ≤ dim A` for definable `f`).

No `sorry`, no `axiom`, no `native_decide`.
-/
import Mathlib
import CountingOMinimal.Basic
import CountingOMinimal.Section3.Cells
import CountingOMinimal.Section3.CellsDefinable
import CountingOMinimal.Section3.Elementary

open Set

namespace CountingOMinimal

noncomputable section

variable {S : OMinStructure}

/-! ## 1. Elementary structure of cells -/

/-- There are no cells in `ℝ⁰`: the base case of `IsCell` is `ℝ¹`. -/
theorem isCell_zero_false {C : Set (Space 0)} {d : ℕ} (h : IsCell S 0 C d) : False := by
  cases h

/-- **A cell of `ℝⁿ` has index at most `n`.**  (Each `graph` step keeps the index, each `ivl`
step increases it by one and increases the ambient dimension by one.)  Hence the index set in
Definition 3.7 is bounded above by `n`, which is what makes `dim` well behaved. -/
theorem IsCell.index_le {n : ℕ} {C : Set (Space n)} {d : ℕ} (h : IsCell S n C d) : d ≤ n := by
  induction h with
  | point r => exact Nat.zero_le 1
  | interval a b hab => exact le_refl 1
  | graph hX hf hd ih => exact Nat.le_succ_of_le ih
  | ivl hX hf hg hfd hgd hfg ih => exact Nat.succ_le_succ ih

/-- Two distinct points of `ℝ` strictly between the `EReal` bounds `a < b`: the fibre of an
`ivl`-cell at a parameter of its base cell always has at least two elements. -/
theorem exists_two_between_EReal {a b : EReal} (h : a < b) :
    ∃ t₁ t₂ : ℝ, a < (t₁ : EReal) ∧ (t₁ : EReal) < b ∧ a < (t₂ : EReal) ∧
      (t₂ : EReal) < b ∧ t₁ < t₂ := by
  obtain ⟨t₁, h1, h2⟩ := EReal.exists_between_coe_real h
  obtain ⟨t₂, h3, h4⟩ := EReal.exists_between_coe_real h2
  exact ⟨t₁, t₂, h1, h2, h1.trans h3, h4, EReal.coe_lt_coe_iff.1 h3⟩

/-! ### Reading a cell over a base cell

The lemmas below are the only way the arguments of the `graph` and `ivl` constructors are used.
Keeping them separate means the inductions below never have to name the (implicit) defining
function of a cell produced by a `cases`. -/

/-- Membership in a `graph`-cell, unfolded. -/
theorem mem_graphCell_iff {m : ℕ} {X : Set (Space m)} {φ : Space m → ℝ} {p : Space (m + 1)} :
    p ∈ {q : Space (m + 1) | init q ∈ X ∧ lastCoord q = φ (init q)} ↔
      init p ∈ X ∧ lastCoord p = φ (init p) := Iff.rfl

/-- Membership in an `ivl`-cell, unfolded. -/
theorem mem_ivlCell_iff {m : ℕ} {X : Set (Space m)} {φ ψ : Space m → EReal}
    {p : Space (m + 1)} :
    p ∈ {q : Space (m + 1) | init q ∈ X ∧ φ (init q) < (lastCoord q : EReal) ∧
        (lastCoord q : EReal) < ψ (init q)} ↔
      init p ∈ X ∧ φ (init p) < (lastCoord p : EReal) ∧ (lastCoord p : EReal) < ψ (init p) :=
  Iff.rfl

/-- In a `graph`-cell over `X`, the base point of a member lies in `X`. -/
theorem graphCell_init_mem {m : ℕ} {X : Set (Space m)} {φ : Space m → ℝ} {p : Space (m + 1)}
    (hp : p ∈ {q : Space (m + 1) | init q ∈ X ∧ lastCoord q = φ (init q)}) : init p ∈ X :=
  hp.1

/-- In an `ivl`-cell over `X`, the base point of a member lies in `X`. -/
theorem ivlCell_init_mem {m : ℕ} {X : Set (Space m)} {φ ψ : Space m → EReal} {p : Space (m + 1)}
    (hp : p ∈ {q : Space (m + 1) | init q ∈ X ∧ φ (init q) < (lastCoord q : EReal) ∧
      (lastCoord q : EReal) < ψ (init q)}) : init p ∈ X :=
  hp.1

/-- Two members of a `graph`-cell over the same base point have the same last coordinate: the
vertical fibres of a `graph`-cell are singletons. -/
theorem graphCell_lastCoord_eq {m : ℕ} {X : Set (Space m)} {φ : Space m → ℝ}
    {p p' : Space (m + 1)}
    (hp : p ∈ {q : Space (m + 1) | init q ∈ X ∧ lastCoord q = φ (init q)})
    (hp' : p' ∈ {q : Space (m + 1) | init q ∈ X ∧ lastCoord q = φ (init q)})
    (h : init p = init p') : lastCoord p = lastCoord p' := by
  rw [hp.2, hp'.2, h]

/-- The point of a `graph`-cell over `x ∈ X`. -/
theorem snocPt_mem_graphCell {m : ℕ} {X : Set (Space m)} {φ : Space m → ℝ} {x : Space m}
    (hx : x ∈ X) :
    snocPt x (φ x) ∈ {q : Space (m + 1) | init q ∈ X ∧ lastCoord q = φ (init q)} := by
  rw [mem_graphCell_iff]
  simp only [init_snocPt, lastCoord_snocPt]
  exact ⟨hx, trivial⟩

/-- A point of an `ivl`-cell over `x ∈ X` at a height `t` in the fibre. -/
theorem snocPt_mem_ivlCell {m : ℕ} {X : Set (Space m)} {φ ψ : Space m → EReal} {x : Space m}
    {t : ℝ} (hx : x ∈ X) (h1 : φ x < (t : EReal)) (h2 : (t : EReal) < ψ x) :
    snocPt x t ∈ {q : Space (m + 1) | init q ∈ X ∧ φ (init q) < (lastCoord q : EReal) ∧
      (lastCoord q : EReal) < ψ (init q)} := by
  rw [mem_ivlCell_iff]
  simp only [init_snocPt, lastCoord_snocPt]
  exact ⟨hx, h1, h2⟩

/-! ### Structure of a cell in `ℝ^{m+1}` for `m > 0`

A cell of `ℝ^{m+1}` with `m > 0` is a graph or a region over a *base cell* of `ℝ^m`: the
point and interval constructors only produce cells of `ℝ¹`.  This is the extraction lemma used
by the induction below; it returns its data so that the defining functions have names. -/

theorem IsCell.exists_base {m : ℕ} (hm : 0 < m) {C : Set (Space (m + 1))} {d : ℕ}
    (h : IsCell S (m + 1) C d) :
    (∃ (X : Set (Space m)) (dX : ℕ) (φ : Space m → ℝ), IsCell S m X dX ∧ d = dX ∧
        C = {q : Space (m + 1) | init q ∈ X ∧ lastCoord q = φ (init q)}) ∨
      (∃ (X : Set (Space m)) (dX : ℕ) (φ ψ : Space m → EReal), IsCell S m X dX ∧ d = dX + 1 ∧
        (∀ x ∈ X, φ x < ψ x) ∧
        C = {q : Space (m + 1) | init q ∈ X ∧ φ (init q) < (lastCoord q : EReal) ∧
          (lastCoord q : EReal) < ψ (init q)}) := by
  cases h with
  | point r => omega
  | interval a b hab => omega
  | graph hX hf hd => exact Or.inl ⟨_, _, _, hX, rfl, rfl⟩
  | ivl hX hf hg hfd hgd hfg => exact Or.inr ⟨_, _, _, _, hX, rfl, hfg, rfl⟩

/-! ## 2. A cell contained in a cell has no larger index -/

/-- The base case `n = 1` of `index_le_of_subset`: a cell of `ℝ` is a point or a nondegenerate
interval, so a cell contained in a point is a point, and a nondegenerate interval cannot be
contained in a point. -/
theorem IsCell.index_le_of_subset_one {C C' : Set (Space 1)} {e d : ℕ}
    (hC : IsCell S 1 C e) (hC' : IsCell S 1 C' d) (hsub : C ⊆ C') : e ≤ d := by
  cases hC with
  | point r => exact Nat.zero_le d
  | interval a b hab =>
    cases hC' with
    | point r' =>
      obtain ⟨t₁, t₂, h1, h2, h3, h4, hlt⟩ := exists_two_between_EReal hab
      have hmem₁ : (fun _ : Fin 1 => t₁) ∈ {x : Space 1 | a < (x 0 : EReal) ∧
          (x 0 : EReal) < b} := ⟨h1, h2⟩
      have hmem₂ : (fun _ : Fin 1 => t₂) ∈ {x : Space 1 | a < (x 0 : EReal) ∧
          (x 0 : EReal) < b} := ⟨h3, h4⟩
      have h1' : t₁ = r' := hsub hmem₁
      have h2' : t₂ = r' := hsub hmem₂
      exact absurd (h1'.trans h2'.symm) (ne_of_lt hlt)
    | interval a' b' hab' => exact le_refl 1
    | graph hX' hf' hd' => exact (isCell_zero_false hX').elim
    | ivl hX' hf' hg' hfd' hgd' hfg' => exact (isCell_zero_false hX').elim
  | graph hX hf hd => exact (isCell_zero_false hX).elim
  | ivl hX hf hg hfd hgd hfg => exact (isCell_zero_false hX).elim

/-- **Monotonicity of the index under inclusion of cells.**  If `C` and `C'` are cells of `ℝⁿ`
with indices `e` and `d` and `C ⊆ C'`, then `e ≤ d`.

This is the geometric heart of the consistency of Definition 3.7: it says that a cell of
dimension `e` contains no cell of dimension `> e`.  The proof is the induction on `n` that the
constructors of `IsCell` invite: a cell of `ℝⁿ⁺¹` is a graph or a region over a *base cell*
`X ⊆ ℝⁿ`, its fibre over `x` is nonempty exactly when `x ∈ X`, and inclusion of cells forces
inclusion of the base cells (whence the induction hypothesis) together with a matching of the
kinds: a region cannot sit inside a graph, because its fibres have at least two points
(`exists_two_between_EReal`) while the vertical fibres of a graph are singletons
(`graphCell_lastCoord_eq`). -/
theorem IsCell.index_le_of_subset {n : ℕ} {C C' : Set (Space n)} {e d : ℕ}
    (hC : IsCell S n C e) (hC' : IsCell S n C' d) (hsub : C ⊆ C') : e ≤ d := by
  revert C C' e d
  induction n with
  | zero =>
    rintro C C' e d hC _ _
    exact (isCell_zero_false hC).elim
  | succ m ih =>
    rintro C C' e d hC hC' hsub
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact IsCell.index_le_of_subset_one hC hC' hsub
    · rcases IsCell.exists_base hm hC with
        ⟨X, dX, φ, hX, hd, hCeq⟩ | ⟨X, dX, φ, ψ, hX, hd, hφψ, hCeq⟩
      · -- `C` is a graph
        rcases IsCell.exists_base hm hC' with
          ⟨X', dX', φ', hX', hd', hC'eq⟩ | ⟨X', dX', φ', ψ', hX', hd', hφ'ψ', hC'eq⟩
        · -- `C'` is a graph: the base cells are nested
          have hXX' : X ⊆ X' := by
            intro x hx
            have hmem : snocPt x (φ x) ∈ C' := hsub (by rw [hCeq]; exact snocPt_mem_graphCell hx)
            rw [hC'eq] at hmem
            simpa using graphCell_init_mem hmem
          have key : dX ≤ dX' := ih hX hX' hXX'
          omega
        · -- `C'` is a region: same base inclusion, one dimension more
          have hXX' : X ⊆ X' := by
            intro x hx
            have hmem : snocPt x (φ x) ∈ C' := hsub (by rw [hCeq]; exact snocPt_mem_graphCell hx)
            rw [hC'eq] at hmem
            simpa using ivlCell_init_mem hmem
          have key : dX ≤ dX' := ih hX hX' hXX'
          omega
      · -- `C` is a region
        rcases IsCell.exists_base hm hC' with
          ⟨X', dX', φ', hX', hd', hC'eq⟩ | ⟨X', dX', φ', ψ', hX', hd', hφ'ψ', hC'eq⟩
        · -- `C'` is a graph: impossible, the vertical fibres of `C` have two points
          obtain ⟨x, hx⟩ := IsCell.nonempty hX
          obtain ⟨t₁, t₂, h1, h2, h3, h4, hlt⟩ := exists_two_between_EReal (hφψ x hx)
          have hm₁ : snocPt x t₁ ∈ C' := hsub (by rw [hCeq]; exact snocPt_mem_ivlCell hx h1 h2)
          have hm₂ : snocPt x t₂ ∈ C' := hsub (by rw [hCeq]; exact snocPt_mem_ivlCell hx h3 h4)
          rw [hC'eq] at hm₁ hm₂
          have hlast := graphCell_lastCoord_eq hm₁ hm₂ (by rw [init_snocPt, init_snocPt])
          rw [lastCoord_snocPt, lastCoord_snocPt] at hlast
          exact absurd hlast (ne_of_lt hlt)
        · -- `C` and `C'` are both regions
          have hXX' : X ⊆ X' := by
            intro x hx
            obtain ⟨t, ht⟩ := nonempty_fiber_EReal (hφψ x hx)
            have hmem : snocPt x t ∈ C' :=
              hsub (by rw [hCeq]; exact snocPt_mem_ivlCell hx ht.1 ht.2)
            rw [hC'eq] at hmem
            simpa using ivlCell_init_mem hmem
          have key : dX ≤ dX' := ih hX hX' hXX'
          omega

/-! ## 3. The dimension of a cell -/

/-- The index set of Definition 3.7 is bounded above by the ambient dimension. -/
theorem bddAbove_dimSet (n : ℕ) (A : Set (Space n)) :
    BddAbove {d : WithBot ℕ | ∃ (C : Set (Space n)) (k : ℕ),
      C ⊆ A ∧ S.Definable n C ∧ IsCell S n C k ∧ (k : WithBot ℕ) = d} :=
  ⟨(n : WithBot ℕ), by
    rintro x ⟨C, k, -, -, hk, rfl⟩
    exact_mod_cast IsCell.index_le hk⟩

/-- **The dimension of a cell is its index.**  This is the consistency statement of
Definition 3.7, and the reason the index `d` of `IsCell S n C d` deserves the name. -/
theorem dim_cell {n d : ℕ} {C : Set (Space n)} (hC : IsCell S n C d) :
    dim S n C = (d : WithBot ℕ) := by
  refine le_antisymm ?_ ?_
  · simp only [dim]
    refine csSup_le ⟨_, C, d, subset_rfl, IsCell.definable S hC, hC, rfl⟩ ?_
    rintro x ⟨C', k, hsub, -, hk, rfl⟩
    exact_mod_cast IsCell.index_le_of_subset hk hC hsub
  · simp only [dim]
    exact le_csSup (bddAbove_dimSet n C) ⟨C, d, subset_rfl, IsCell.definable S hC, hC, rfl⟩

/-- **`dim` is monotone.** -/
theorem dim_mono {n : ℕ} {A B : Set (Space n)} (hAB : A ⊆ B) : dim S n A ≤ dim S n B := by
  simp only [dim]
  by_cases h : ∃ (C : Set (Space n)) (k : ℕ), C ⊆ A ∧ S.Definable n C ∧ IsCell S n C k
  · obtain ⟨C₀, k₀, hsub₀, hdef₀, hk₀⟩ := h
    refine csSup_le_csSup (bddAbove_dimSet n B) ⟨(k₀ : WithBot ℕ), C₀, k₀, hsub₀, hdef₀, hk₀, rfl⟩ ?_
    rintro x ⟨C, k, hsub, hdef, hk, rfl⟩
    exact ⟨C, k, hsub.trans hAB, hdef, hk, rfl⟩
  · have hempty : {d : WithBot ℕ | ∃ (C : Set (Space n)) (k : ℕ),
        C ⊆ A ∧ S.Definable n C ∧ IsCell S n C k ∧ (k : WithBot ℕ) = d} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro x ⟨C, k, hsub, hdef, hk, -⟩
      exact h ⟨C, k, hsub, hdef, hk⟩
    rw [hempty, sSup_empty]
    exact bot_le

/-- The dimension of the empty set is `-∞`, as in Definition 3.7. -/
theorem dim_empty (n : ℕ) : dim S n (∅ : Set (Space n)) = ⊥ := by
  have hempty : {d : WithBot ℕ | ∃ (C : Set (Space n)) (k : ℕ),
      C ⊆ (∅ : Set (Space n)) ∧ S.Definable n C ∧ IsCell S n C k ∧
        (k : WithBot ℕ) = d} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨C, k, hsub, -, hk, -⟩
    obtain ⟨p, hp⟩ := IsCell.nonempty hk
    exact hsub hp
  simp only [dim]
  rw [hempty, sSup_empty]

/-- **`dim` is bounded by the ambient dimension.** -/
theorem dim_le_rank (n : ℕ) (A : Set (Space n)) : dim S n A ≤ (n : WithBot ℕ) := by
  simp only [dim]
  by_cases h : ∃ (C : Set (Space n)) (k : ℕ), C ⊆ A ∧ S.Definable n C ∧ IsCell S n C k
  · obtain ⟨C₀, k₀, hsub₀, hdef₀, hk₀⟩ := h
    exact csSup_le ⟨(k₀ : WithBot ℕ), C₀, k₀, hsub₀, hdef₀, hk₀, rfl⟩
      (by rintro x ⟨C, k, -, -, hk, rfl⟩; exact_mod_cast IsCell.index_le hk)
  · have hempty : {d : WithBot ℕ | ∃ (C : Set (Space n)) (k : ℕ),
        C ⊆ A ∧ S.Definable n C ∧ IsCell S n C k ∧ (k : WithBot ℕ) = d} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro x ⟨C, k, hsub, hdef, hk, -⟩
      exact h ⟨C, k, hsub, hdef, hk⟩
    rw [hempty, sSup_empty]
    exact bot_le

/-- **The `sSup` calculus of Definition 3.7.**  A bound on `dim` is exactly a bound on the
indices of the cells contained in the set.  This is the working form of Definition 3.7: it
converts every question about `dim` into a question about cells. -/
theorem dim_le_iff {n e : ℕ} {A : Set (Space n)} :
    dim S n A ≤ (e : WithBot ℕ) ↔ ∀ (C : Set (Space n)) (k : ℕ), IsCell S n C k → C ⊆ A → k ≤ e := by
  constructor
  · intro h C k hC hsub
    simp only [dim] at h
    have hmem : (k : WithBot ℕ) ∈ {d : WithBot ℕ | ∃ (C : Set (Space n)) (k : ℕ),
        C ⊆ A ∧ S.Definable n C ∧ IsCell S n C k ∧ (k : WithBot ℕ) = d} :=
      ⟨C, k, hsub, IsCell.definable S hC, hC, rfl⟩
    have hle : (k : WithBot ℕ) ≤ dim S n A := le_csSup (bddAbove_dimSet n A) hmem
    exact_mod_cast hle.trans h
  · intro h
    simp only [dim]
    by_cases hne : ∃ (C : Set (Space n)) (k : ℕ), C ⊆ A ∧ S.Definable n C ∧ IsCell S n C k
    · obtain ⟨C₀, k₀, hsub₀, hdef₀, hk₀⟩ := hne
      refine csSup_le ⟨(k₀ : WithBot ℕ), C₀, k₀, hsub₀, hdef₀, hk₀, rfl⟩ ?_
      rintro x ⟨C, k, hsub, -, hk, rfl⟩
      exact_mod_cast h C k hk hsub
    · have hempty : {d : WithBot ℕ | ∃ (C : Set (Space n)) (k : ℕ),
          C ⊆ A ∧ S.Definable n C ∧ IsCell S n C k ∧ (k : WithBot ℕ) = d} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro x ⟨C, k, hsub, hdef, hk, -⟩
        exact hne ⟨C, k, hsub, hdef, hk⟩
      rw [hempty, sSup_empty]
      exact bot_le

/-- **The `sSup` calculus, general form**: to bound `dim A` by an arbitrary `d : WithBot ℕ` it
suffices to bound the indices of the cells contained in `A`. -/
theorem dim_le_of_cells {n : ℕ} {A : Set (Space n)} {d : WithBot ℕ}
    (h : ∀ (C : Set (Space n)) (e : ℕ), IsCell S n C e → C ⊆ A → (e : WithBot ℕ) ≤ d) :
    dim S n A ≤ d := by
  simp only [dim]
  by_cases hne : ∃ (C : Set (Space n)) (k : ℕ), C ⊆ A ∧ S.Definable n C ∧ IsCell S n C k
  · obtain ⟨C₀, k₀, h1, h2, h3⟩ := hne
    refine csSup_le ⟨(k₀ : WithBot ℕ), C₀, k₀, h1, h2, h3, rfl⟩ ?_
    rintro x ⟨C, k, hsub, -, hk, rfl⟩
    exact h C k hk hsub
  · have hempty : {d : WithBot ℕ | ∃ (C : Set (Space n)) (k : ℕ),
        C ⊆ A ∧ S.Definable n C ∧ IsCell S n C k ∧ (k : WithBot ℕ) = d} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro x ⟨C, k, hsub, hdef, hk, -⟩
      exact hne ⟨C, k, hsub, hdef, hk⟩
    rw [hempty, sSup_empty]
    exact bot_le

/-- A cell of index `k` inside `A` forces `dim A ≥ k`: the `sSup` form of `le_csSup`. -/
theorem le_dim_of_cell {n : ℕ} {A : Set (Space n)} {C : Set (Space n)} {k : ℕ}
    (hC : IsCell S n C k) (hsub : C ⊆ A) : (k : WithBot ℕ) ≤ dim S n A := by
  simp only [dim]
  exact le_csSup (bddAbove_dimSet n A) ⟨C, k, hsub, IsCell.definable S hC, hC, rfl⟩

/-! ## 4. The projection of a cell is its base cell -/

/-- The projection of a `graph`-cell along the last coordinate is its base cell. -/
theorem init_image_graph {m : ℕ} {X : Set (Space m)} {φ : Space m → ℝ} :
    init '' {q : Space (m + 1) | init q ∈ X ∧ lastCoord q = φ (init q)} = X := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp.1
  · intro hx
    exact ⟨snocPt x (φ x), snocPt_mem_graphCell hx, init_snocPt x (φ x)⟩

/-- The projection of an `ivl`-cell along the last coordinate is its base cell. -/
theorem init_image_ivl {m : ℕ} {X : Set (Space m)} {φ ψ : Space m → EReal}
    (hφψ : ∀ x ∈ X, φ x < ψ x) :
    init '' {q : Space (m + 1) | init q ∈ X ∧ φ (init q) < (lastCoord q : EReal) ∧
        (lastCoord q : EReal) < ψ (init q)} = X := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp.1
  · intro hx
    obtain ⟨t, ht⟩ := nonempty_fiber_EReal (hφψ x hx)
    exact ⟨snocPt x t, snocPt_mem_ivlCell hx ht.1 ht.2, init_snocPt x t⟩

/-- **The projection of a cell is a cell of the base index**: `init '' C` has the dimension of
the base cell of `C`.  (Proposition 3.12's "projection" counterpart for cells.) -/
theorem dim_init_of_isCell {m : ℕ} (hm : 0 < m) {C : Set (Space (m + 1))} {d : ℕ}
    (h : IsCell S (m + 1) C d) :
    ∃ (X : Set (Space m)) (dX : ℕ), IsCell S m X dX ∧ init '' C = X ∧ (d = dX ∨ d = dX + 1) := by
  obtain (⟨X, dX, φ, hX, hd, hCeq⟩ | ⟨X, dX, φ, ψ, hX, hd, hφψ, hCeq⟩) := IsCell.exists_base hm h
  · refine ⟨X, dX, hX, ?_, Or.inl hd⟩
    rw [hCeq, init_image_graph]
  · refine ⟨X, dX, hX, ?_, Or.inr hd⟩
    rw [hCeq, init_image_ivl hφψ]

/-! ## 5. Points are cells, and `dim` of a point is `0` -/

/-- **Every point of `ℝⁿ` (`n ≥ 1`) is a `0`-dimensional cell**: iterated `graph` over a point of
`ℝ`, with constant defining function.  (For `n = 0` there are no cells at all, so the hypothesis
`0 < n` is needed.) -/
theorem IsCell.singleton : ∀ {n : ℕ} (p : Space n), 0 < n → IsCell S n ({p} : Set (Space n)) 0 := by
  intro n
  induction n with
  | zero => intro p hn; exact absurd hn (Nat.lt_irrefl 0)
  | succ m ih =>
    intro p hn
    cases m with
    | zero =>
      rw [show ({p} : Set (Space 1)) = {x : Space 1 | x 0 = p 0} from by
        ext x
        constructor
        · rintro rfl; rfl
        · intro h
          funext i
          rw [Subsingleton.elim i 0, h]]
      exact IsCell.point (p 0)
    | succ m' =>
      have hX : IsCell S (m' + 1) ({init p} : Set (Space (m' + 1))) 0 :=
        ih (init p) (Nat.succ_pos m')
      have hset : {q : Space ((m' + 1) + 1) | init q ∈ ({init p} : Set (Space (m' + 1))) ∧
          lastCoord q = lastCoord p} = ({p} : Set (Space ((m' + 1) + 1))) := by
        ext q
        constructor
        · rintro ⟨h1, h2⟩
          have h1' : init q = init p := h1
          have h2' : lastCoord q = lastCoord p := h2
          calc q = snocPt (init q) (lastCoord q) := (snocPt_init_lastCoord q).symm
            _ = snocPt (init p) (lastCoord p) := by rw [h1', h2']
            _ = p := snocPt_init_lastCoord p
        · rintro rfl
          exact ⟨rfl, rfl⟩
      have hd : S.Definable ((m' + 1) + 1) {q : Space ((m' + 1) + 1) |
          init q ∈ ({init p} : Set (Space (m' + 1))) ∧ lastCoord q = lastCoord p} := by
        rw [hset]
        exact definable_singleton (S := S) p
      rw [← hset]
      exact IsCell.graph (f := fun _ : Space (m' + 1) => lastCoord p) hX continuousOn_const hd

/-- **The dimension of a point of `ℝⁿ`, `n ≥ 1`, is `0`.** -/
theorem dim_singleton {n : ℕ} (p : Space n) (hn : 0 < n) :
    dim S n ({p} : Set (Space n)) = (0 : WithBot ℕ) := by
  rw [dim_cell (IsCell.singleton p hn)]
  rfl

/-! ## 6. Lemma 3.8 (iv) is false as literally stated

The statement layer's `lemma_3_8_iv`

  `n k : ℕ, A ⊆ ℝⁿ, B ⊆ ℝᵏ, f` definable on `A`, `BijOn f A B` ⟹ `dim S n A = dim S k B`

does **not** carry the paper's standing convention `n, k ≥ 1` (the interface's `IsCell` has no
cells in `ℝ⁰`, so `dim S 0 A = ⊥` for *every* `A ⊆ ℝ⁰`).  Consequently, for **every** o-minimal
structure `S`, the bijection `ℝ¹ ⊇ {0} → ℝ⁰` between a point of `ℝ¹` and the whole of `ℝ⁰` is a
counterexample: `dim S 1 {0} = 0` while `dim S 0 ℝ⁰ = ⊥`.

The corrected statement carries the paper's implicit convention on both sides, `0 < n` and
`0 < k`; see the closing discussion. -/

/-- There are no cells in `ℝ⁰`, so nothing has positive dimension there: `dim S 0 A = ⊥`. -/
theorem dim_space_zero (A : Set (Space 0)) : dim S 0 A = ⊥ := by
  have hempty : {d : WithBot ℕ | ∃ (C : Set (Space 0)) (k : ℕ),
      C ⊆ A ∧ S.Definable 0 C ∧ IsCell S 0 C k ∧ (k : WithBot ℕ) = d} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨C, k, -, -, hk, -⟩
    exact isCell_zero_false hk
  simp only [dim]
  rw [hempty, sSup_empty]

/-- The (unique) map `ℝ¹ → ℝ⁰`. -/
def toSpaceZero : Space 1 → Space 0 := fun _ => fun i => Fin.elim0 i

theorem graphOnSet_toSpaceZero :
    graphOnSet toSpaceZero {x : Space 1 | x 0 = 0} = {p : Space (1 + 0) | p 0 = 0} := by
  ext p
  constructor
  · rintro ⟨hp, -⟩
    have h2 : (fst p) 0 = p 0 := rfl
    show p 0 = 0
    rw [← h2]
    exact hp
  · intro hp
    refine ⟨?_, Subsingleton.elim _ _⟩
    have h2 : (fst p) 0 = p 0 := rfl
    show (fst p) 0 = 0
    rw [h2]
    exact hp

/-- The graph of `ℝ¹ ⊇ {0} → ℝ⁰` is the point `{0}`, which is definable. -/
theorem isDefinableOn_toSpaceZero (S : OMinStructure) :
    S.IsDefinableOn ({x : Space 1 | x 0 = 0}) toSpaceZero := by
  show S.Definable (1 + 0) (graphOnSet toSpaceZero {x : Space 1 | x 0 = 0})
  rw [graphOnSet_toSpaceZero]
  exact S.definable_point 0

theorem bijOn_toSpaceZero :
    BijOn toSpaceZero {x : Space 1 | x 0 = 0} (univ : Set (Space 0)) := by
  refine ⟨fun x _ => mem_univ _, ?_, ?_⟩
  · intro x hx y hy _
    funext i
    rw [Subsingleton.elim i 0, hx, hy]
  · intro y _
    exact ⟨fun _ => 0, rfl, Subsingleton.elim _ _⟩

/-- **Lemma 3.8 (iv) is false without the paper's convention `n, k ≥ 1`**: for every o-minimal
structure `S` there are definable `A ⊆ ℝ¹`, `B ⊆ ℝ⁰` with a definable bijection `A → B` and
`dim S 1 A ≠ dim S 0 B` (`0` against `⊥`). -/
theorem lemma_3_8_iv_false (S : OMinStructure) :
    ∃ (n k : ℕ) (A : Set (Space n)) (B : Set (Space k)) (f : Space n → Space k),
      S.IsDefinableOn A f ∧ BijOn f A B ∧ dim S n A ≠ dim S k B := by
  refine ⟨1, 0, {x : Space 1 | x 0 = 0}, univ, toSpaceZero,
    isDefinableOn_toSpaceZero S, bijOn_toSpaceZero, ?_⟩
  have h1 : dim S 1 ({x : Space 1 | x 0 = 0}) = (0 : WithBot ℕ) := dim_cell (IsCell.point 0)
  rw [h1, dim_space_zero]
  simp


/-! ## 7. The corrected Lemma 3.8 (iv), from van den Dries 4.1.3 (iv)

With the paper's convention `0 < n`, `0 < k`, dimension is invariant under a definable bijection.
The only input is the following statement, which is van den Dries, *Tame Topology and O-minimal
Structures*, 4.1.3 (iv) in the form the proof uses: **the image of a cell under a definable
injection has dimension at least the index of the cell**.  (The reverse inequality, for the
inverse map, is Lemma 3.8 (iii), already in the repository.) -/

/-- **The one missing statement for Lemma 3.8 (iv)**: images of cells under definable injections do
not lower the dimension.  This is the "cells cannot be compressed" half of van den Dries 4.1.3;
`IsCell.index_le_of_subset` is its trivial counterpart for inclusions.

**Careful**: as stated (with no hypothesis on the target dimension `k`) this is **false** — there
are no cells in `Space 0`, so a point of `Space 1` is a counterexample; see
`Extras/Counterexamples/Section3/DimImageRefutation.lean`'s `dimImageLowerBound_false`.  The usable form carries the
paper's convention `0 < k`, which `lemma_3_8_iv_of_dimImageLowerBound` already assumes. -/
def DimImageLowerBound (S : OMinStructure) : Prop :=
  ∀ {n k : ℕ} (C : Set (Space n)) (e : ℕ), IsCell S n C e → ∀ (g : Space n → Space k),
    S.IsDefinableOn C g → InjOn g C → (e : WithBot ℕ) ≤ dim S k (g '' C)

/-- **Lemma 3.8 (iv), corrected** (the paper's `0 < n`, `0 < k` made explicit), from
`DimImageLowerBound S`.  A definable bijection preserves `dim`. -/
theorem lemma_3_8_iv_of_dimImageLowerBound (h : DimImageLowerBound S)
    {n k : ℕ} (hn : 0 < n) (hk : 0 < k) {A : Set (Space n)} {B : Set (Space k)}
    {f : Space n → Space k} (hf : S.IsDefinableOn A f) (hbij : BijOn f A B) :
    dim S n A = dim S k B := by
  refine le_antisymm ?_ ?_
  · -- `dim A ≤ dim B`: every cell of `A` maps injectively into `B`
    refine dim_le_of_cells fun C e hC hCA => ?_
    have hCdef : S.IsDefinableOn C f :=
      lemma_3_8_ii_proof S hf (IsCell.nonempty hC) (IsCell.definable S hC) hCA
    have hinj : InjOn f C := fun x hx y hy hxy => hbij.injOn (hCA hx) (hCA hy) hxy
    have hle : (e : WithBot ℕ) ≤ dim S k (f '' C) := h C e hC f hCdef hinj
    refine le_trans hle (dim_mono ?_)
    rintro y ⟨x, hx, rfl⟩
    exact hbij.mapsTo (hCA hx)
  · -- `dim B ≤ dim A`: the same, for the canonical inverse of `f` (Lemma 3.8 (iii))
    refine dim_le_of_cells fun D e hD hDB => ?_
    have hDdef : S.IsDefinableOn D (fun y => Function.invFunOn f A y) :=
      lemma_3_8_ii_proof S (lemma_3_8_iii_invFunOn S hf hbij) (IsCell.nonempty hD)
        (IsCell.definable S hD) hDB
    have hinj : InjOn (fun y => Function.invFunOn f A y) D := by
      intro y hy y' hy' hcon
      have e1 : f (Function.invFunOn f A y) = y :=
        Function.invFunOn_eq (hbij.surjOn (hDB hy))
      have e2 : f (Function.invFunOn f A y') = y' :=
        Function.invFunOn_eq (hbij.surjOn (hDB hy'))
      have hcon' : Function.invFunOn f A y = Function.invFunOn f A y' := hcon
      rw [← e1, ← e2, hcon']
    have hle : (e : WithBot ℕ) ≤ dim S n ((fun y => Function.invFunOn f A y) '' D) :=
      h D e hD _ hDdef hinj
    refine le_trans hle (dim_mono ?_)
    rintro x ⟨y, hy, rfl⟩
    exact Function.invFunOn_mem (hbij.surjOn (hDB hy))


end

end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.isCell_zero_false
#print axioms CountingOMinimal.IsCell.index_le
#print axioms CountingOMinimal.exists_two_between_EReal
#print axioms CountingOMinimal.mem_graphCell_iff
#print axioms CountingOMinimal.mem_ivlCell_iff
#print axioms CountingOMinimal.graphCell_init_mem
#print axioms CountingOMinimal.ivlCell_init_mem
#print axioms CountingOMinimal.graphCell_lastCoord_eq
#print axioms CountingOMinimal.snocPt_mem_graphCell
#print axioms CountingOMinimal.snocPt_mem_ivlCell
#print axioms CountingOMinimal.IsCell.exists_base
#print axioms CountingOMinimal.IsCell.index_le_of_subset_one
#print axioms CountingOMinimal.IsCell.index_le_of_subset
#print axioms CountingOMinimal.bddAbove_dimSet
#print axioms CountingOMinimal.dim_cell
#print axioms CountingOMinimal.dim_mono
#print axioms CountingOMinimal.dim_empty
#print axioms CountingOMinimal.dim_le_rank
#print axioms CountingOMinimal.dim_le_iff
#print axioms CountingOMinimal.dim_le_of_cells
#print axioms CountingOMinimal.le_dim_of_cell
#print axioms CountingOMinimal.init_image_graph
#print axioms CountingOMinimal.init_image_ivl
#print axioms CountingOMinimal.dim_init_of_isCell
#print axioms CountingOMinimal.IsCell.singleton
#print axioms CountingOMinimal.dim_singleton
#print axioms CountingOMinimal.dim_space_zero
#print axioms CountingOMinimal.graphOnSet_toSpaceZero
#print axioms CountingOMinimal.isDefinableOn_toSpaceZero
#print axioms CountingOMinimal.bijOn_toSpaceZero
#print axioms CountingOMinimal.lemma_3_8_iv_false
#print axioms CountingOMinimal.DimImageLowerBound
#print axioms CountingOMinimal.lemma_3_8_iv_of_dimImageLowerBound
