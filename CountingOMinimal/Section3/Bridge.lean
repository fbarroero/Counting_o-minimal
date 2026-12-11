/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §3 of Barroero--Widmer: the bridge between the two forms of Theorem 3.6, and the `n = 1` base case

Paper: F. Barroero and M. Widmer, *Counting Lattice Points and O-Minimal Structures*,
International Mathematics Research Notices 2014 (18), 4932--4957, §3 (pp. 4941--4945).

Five groups of results, all verified with this file (see the axiom audit at the end; every
theorem depends on `[propext, Classical.choice, Quot.sound]` only):

## 1. `cellsOfCut` is a cell partition of `ℝ` — the `n = 1` base of the bridge

`CountingOMinimal/Section3/Corollary313.lean` proves
`isCellPartitionAdapted_of_isDecomposition : IsDecomposition S N D → Partitions D A → 1 < N →
IsCellPartitionAdapted S N D A`, which converts the paper-literal form of Theorem 3.6
(Definition 3.5, `IsDecomposition`) into the form consumed by Corollary 3.13
(`IsCellPartitionAdapted`), for `N ≥ 2` only.  The missing case `N = 1` is the collection
`{(-∞,a₁), (a₁,a₂), …, (a_k,∞), {a₁}, …, {a_k}}` of Definition 3.5 (1) — `cellsOfCut a` — whose
cover of `ℝ` and pairwise disjointness had not been formalized.  Here:
`mem_cellsOfCut_or` (it covers `ℝ`), `disjoint_cellsOfCut` (it is pairwise disjoint),
`isCell_mem_cellsOfCut`, `isCellPartitionAdapted_cellsOfCut` (the `N = 1` case), and
`isCellPartitionAdapted_of_isDecomposition'` (the bridge for every `N ≥ 1`), whence
`theorem36_of_theorem_3_6` (the paper-literal Theorem 3.6 gives the form consumed by
Corollary 3.13) and `corollary_3_13_of_theorem_3_6` (Corollary 3.13, both clauses, in all fibre
dimensions, from the paper-literal form).

## 2. The other direction of the bridge is false for `n ≥ 2`

`IsCellPartitionAdapted` imposes no condition on the projections `π(C)` of Definition 3.5 (2).
`cellPartition_not_isDecomposition` exhibits a genuine cell partition of `ℝ²` (7 cells, adapted to
`univ`) whose projections include `(-∞,0) ⊊ (-∞,1)`, hence are not pairwise disjoint, so it is not
a decomposition of `ℝ²`: a proof of `Theorem36Hypothesis` does *not* yield `theorem_3_6`, and the
paper-literal form must be proved by an induction that carries `IsDecomposition.succ` along.
`isDecomposition_one_cellsOfCut` shows that in `ℝ` every decomposition is a `cellsOfCut`, so the
failure is peculiar to `n ≥ 2`.

## 3. The §3 statement layer, closed where the proof layer already has the result

`CountingOMinimal/Section3.lean` is the paper's statement layer (now proved, importing its
proofs); the proofs live in `CountingOMinimal/Section3/*` under `_proof` names.  The `stmt_*` items below
restate verbatim — same hypotheses, same conclusion — Lemma 3.1 (i)--(vi), the unnumbered display
(3.1), Lemma 3.4, Lemma 3.8 (i)--(iii) and Lemma 3.15, and prove them from the proof layer, so the
§3 items still open are exactly Theorem 3.6, Proposition 3.12, Corollary 3.13, Proposition 3.14,
Lemma 3.8 (iv) and the two Pila--Wilkie items (Theorem 3.10, Corollary 3.11), which the paper
states but never uses.  In addition `stmt_proposition_3_12_cell` closes **Proposition 3.12's first
claim unconditionally**, from the repo's `isCell_fiber_isCell_gen`.

## 4. Corollary 3.13's decomposition form, pinned to the paper-literal Theorem 3.6

`corollary_3_13_decomposition_of_theorem_3_6` derives it from the paper-literal Theorem 3.6 plus
Proposition 3.12's second claim (carried as the hypothesis `h312`): the paper's own argument needs a
decomposition `D` of `ℝ^{m+n}` partitioning `Z`, which the *adapted* form does not provide (§2), and
then Proposition 3.12's fibre decomposition.  This pins the reduction of the last §3 item.

No `sorry`, no `axiom`, no `native_decide`.
-/
import Mathlib
import CountingOMinimal.Basic
import CountingOMinimal.Section3Defs
import CountingOMinimal.Section3.Corollary313
import CountingOMinimal.Section3.Cells
import CountingOMinimal.Section3.Elementary
import CountingOMinimal.Section3.CellsDefinable
import CountingOMinimal.Section3.Lemma315
open Set Function

namespace CountingOMinimal

noncomputable section

/-! ## The endpoints of the displayed collection, indexed by `ℕ` -/

/-- The right endpoint of the `n`-th interval of Definition 3.5 (1), as a function of the numeric
index: `a_n` for `n < k` and `+∞` for `n = k`. -/
def cutRight {k : ℕ} (a : Fin k → ℝ) (n : ℕ) : EReal :=
  if h : n < k then (a ⟨n, h⟩ : EReal) else ⊤

/-- The left endpoint of the `n`-th interval of Definition 3.5 (1): `-∞` for `n = 0` and `a_{n-1}`
for `n > 0`. -/
def cutLeft {k : ℕ} (a : Fin k → ℝ) (n : ℕ) : EReal :=
  if h : n = 0 then ⊥ else cutRight a (n - 1)

theorem cutRight_eq_of_lt {k : ℕ} (a : Fin k → ℝ) {n : ℕ} (h : n < k) :
    cutRight a n = (a ⟨n, h⟩ : EReal) := by
  unfold cutRight
  rw [dite_eq_left h]

theorem cutRight_eq_top {k : ℕ} (a : Fin k → ℝ) {n : ℕ} (h : k ≤ n) : cutRight a n = ⊤ := by
  unfold cutRight
  rw [dite_eq_right (by omega)]

theorem cutRight_eq_top_last {k : ℕ} (a : Fin k → ℝ) : cutRight a k = ⊤ :=
  cutRight_eq_top a (le_refl k)

theorem cutLeft_zero {k : ℕ} (a : Fin k → ℝ) : cutLeft a 0 = ⊥ := by
  unfold cutLeft
  rw [dite_eq_left rfl]

theorem cutLeft_eq_cutRight {k : ℕ} (a : Fin k → ℝ) {n : ℕ} (h : n ≠ 0) :
    cutLeft a n = cutRight a (n - 1) := by
  unfold cutLeft
  rw [dite_eq_right h]

theorem cutLeft_eq_cutRight_of_pos {k : ℕ} (a : Fin k → ℝ) {n : ℕ} (h1 : 1 ≤ n) :
    cutLeft a n = cutRight a (n - 1) := cutLeft_eq_cutRight a (by omega)

/-- `cutLeft` and `cutRight` compute the endpoints of `cellsOfCut`. -/
theorem decompEndRight_eq_cutRight {k : ℕ} (a : Fin k → ℝ) (i : Fin (k + 1)) :
    decompEndRight a i = cutRight a (i : ℕ) := by
  unfold decompEndRight cutRight
  rfl

theorem decompEndLeft_eq_cutLeft {k : ℕ} (a : Fin k → ℝ) (i : Fin (k + 1)) :
    decompEndLeft a i = cutLeft a (i : ℕ) := by
  unfold decompEndLeft cutLeft
  by_cases h0 : (i : ℕ) = 0
  · rw [dite_eq_left h0, dite_eq_left h0]
  · rw [dite_eq_right h0, dite_eq_right h0]
    unfold cutRight
    rw [dite_eq_left (by have := i.isLt; omega)]

/-- The left endpoint is `<` the right endpoint of the same interval, for `n ≤ k`. -/
theorem cutLeft_lt_cutRight {k : ℕ} (a : Fin k → ℝ) (ha : StrictMono a) {n : ℕ} (hk : n ≤ k) :
    cutLeft a n < cutRight a n := by
  have h : n < k + 1 := by omega
  have key := decompEndLeft_lt_decompEndRight a ha (⟨n, h⟩ : Fin (k + 1))
  rwa [decompEndLeft_eq_cutLeft, decompEndRight_eq_cutRight] at key

/-- **The intervals of the displayed collection are ordered**: for `n < m ≤ k` the `n`-th interval
lies below the `m`-th one. -/
theorem cutRight_le_cutLeft {k : ℕ} (a : Fin k → ℝ) (ha : StrictMono a) {n m : ℕ}
    (hnm : n < m) (hm : m ≤ k) : cutRight a n ≤ cutLeft a m := by
  have hnk : n < k := by omega
  rw [cutRight_eq_of_lt a hnk, cutLeft_eq_cutRight_of_pos a (by omega),
    cutRight_eq_of_lt a (by omega)]
  exact EReal.coe_le_coe_iff.mpr (ha.monotone (by rw [Fin.le_def]; simp only [Fin.val_mk]; omega))

/-- Two endpoints of the same index: the `i`-th interval lies above `a_n` for `n < i`. -/
theorem decompEndRight_le_decompEndLeft_b {k : ℕ} (a : Fin k → ℝ) (ha : StrictMono a)
    {i j : Fin (k + 1)} (h : i < j) : decompEndRight a i ≤ decompEndLeft a j := by
  rw [decompEndRight_eq_cutRight, decompEndLeft_eq_cutLeft]
  exact cutRight_le_cutLeft a ha h (by have := j.isLt; omega)

/-- `a_n` lies below the left endpoint of the `i`-th interval for `n < i`. -/
theorem coe_a_le_decompEndLeft {k : ℕ} (a : Fin k → ℝ) (ha : StrictMono a) {n : ℕ} (hn : n < k)
    {i : Fin (k + 1)} (h : n < (i : ℕ)) : (a ⟨n, hn⟩ : EReal) ≤ decompEndLeft a i := by
  rw [decompEndLeft_eq_cutLeft, cutLeft_eq_cutRight a (by omega),
    cutRight_eq_of_lt a (by have := i.isLt; omega)]
  exact EReal.coe_le_coe_iff.mpr (ha.monotone (by rw [Fin.le_def]; simp only [Fin.val_mk]; omega))

/-- `a_n` lies above the right endpoint of the `i`-th interval for `i ≤ n < k`. -/
theorem decompEndRight_le_coe_a {k : ℕ} (a : Fin k → ℝ) (ha : StrictMono a) {n : ℕ} (hn : n < k)
    {i : Fin (k + 1)} (h : (i : ℕ) ≤ n) : decompEndRight a i ≤ (a ⟨n, hn⟩ : EReal) := by
  have hik : (i : ℕ) < k := by omega
  rw [decompEndRight_eq_cutRight, cutRight_eq_of_lt a hik]
  exact EReal.coe_le_coe_iff.mpr (ha.monotone (by rw [Fin.le_def]; simp only [Fin.val_mk]; omega))

/-! ## Covering `ℝ`: the displayed collection has no holes -/

/-- **`cellsOfCut a` covers `ℝ`**: every point of `ℝ` is one of the `a_i`, or lies strictly
between the endpoints of one of the intervals. -/
theorem mem_cellsOfCut_or {k : ℕ} (a : Fin k → ℝ) (ha : StrictMono a) (x : Space 1) :
    (∃ i : Fin (k + 1), decompEndLeft a i < ((x 0 : ℝ) : EReal) ∧
        ((x 0 : ℝ) : EReal) < decompEndRight a i)
      ∨ (∃ i : Fin k, x 0 = a i) := by
  classical
  have htne : (Finset.univ.filter (fun m : Fin (k + 1) =>
      ((x 0 : ℝ) : EReal) < cutRight a (m : ℕ))).Nonempty := by
    refine ⟨⟨k, Nat.lt_succ_self k⟩, ?_⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [cutRight_eq_top_last]; exact EReal.coe_lt_top _⟩
  obtain ⟨n, hnmem, hnmin⟩ : ∃ n : Fin (k + 1),
      (((x 0 : ℝ) : EReal) < cutRight a (n : ℕ)) ∧
        ∀ m : Fin (k + 1), ((x 0 : ℝ) : EReal) < cutRight a (m : ℕ) → n ≤ m := by
    refine ⟨_, (Finset.mem_filter.mp (Finset.min'_mem _ htne)).2, ?_⟩
    intro m hm
    exact Finset.min'_le _ m (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
  rcases Nat.eq_zero_or_pos (n : ℕ) with hn0 | hnpos
  · refine Or.inl ⟨n, ?_, hnmem⟩
    rw [decompEndLeft_eq_cutLeft, hn0, cutLeft_zero]
    exact EReal.bot_lt_coe _
  · have hn1 : (n : ℕ) - 1 < k := by have := n.isLt; omega
    have hprev : ¬ (((x 0 : ℝ) : EReal) < cutRight a ((n : ℕ) - 1)) := by
      intro hlt
      have hle := hnmin ⟨(n : ℕ) - 1, by have := n.isLt; omega⟩ hlt
      rw [Fin.le_def] at hle
      simp only [Fin.val_mk] at hle
      omega
    have hge : cutRight a ((n : ℕ) - 1) ≤ ((x 0 : ℝ) : EReal) := not_lt.mp hprev
    rcases lt_or_eq_of_le hge with hlt | heq
    · refine Or.inl ⟨n, ?_, hnmem⟩
      rw [decompEndLeft_eq_cutLeft, cutLeft_eq_cutRight a (by omega)]
      exact hlt
    · refine Or.inr ⟨⟨(n : ℕ) - 1, hn1⟩, ?_⟩
      have hR : cutRight a ((n : ℕ) - 1) = (a ⟨(n : ℕ) - 1, hn1⟩ : EReal) :=
        cutRight_eq_of_lt a hn1
      have h2 : (a ⟨(n : ℕ) - 1, hn1⟩ : EReal) = ((x 0 : ℝ) : EReal) := by
        rw [← hR]; exact heq
      exact (EReal.coe_eq_coe_iff.mp h2).symm

/-! ## Pairwise disjointness of the displayed collection -/

/-- **`cellsOfCut a` is pairwise disjoint.** -/
theorem disjoint_cellsOfCut {k : ℕ} (a : Fin k → ℝ) (ha : StrictMono a) :
    ∀ C ∈ cellsOfCut a, ∀ C' ∈ cellsOfCut a, C ≠ C' → Disjoint C C' := by
  intro C hC C' hC' hne
  simp only [cellsOfCut, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hC hC'
  rw [Set.disjoint_left]
  rintro x hx hx'
  rcases hC with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases hC' with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · -- interval `i` against interval `j`
    simp only [mem_ofPred_eq] at hx hx'
    have hij : i ≠ j := fun h => hne (by rw [h])
    rcases lt_or_gt_of_ne hij with h | h
    · exact absurd (lt_of_lt_of_le hx.2 (decompEndRight_le_decompEndLeft_b a ha h))
        (not_lt.mpr hx'.1.le)
    · exact absurd (lt_of_lt_of_le hx'.2 (decompEndRight_le_decompEndLeft_b a ha h))
        (not_lt.mpr hx.1.le)
  · -- interval `i` against the point `a_j`
    simp only [mem_ofPred_eq, mem_singleton_iff] at hx hx'
    rw [hx'] at hx
    rcases lt_or_ge (j : ℕ) (i : ℕ) with h | h
    · exact absurd (coe_a_le_decompEndLeft a ha j.isLt h) (not_le.mpr hx.1)
    · exact absurd (decompEndRight_le_coe_a a ha j.isLt h) (not_le.mpr hx.2)
  · -- the point `a_i` against interval `j`
    simp only [mem_ofPred_eq, mem_singleton_iff] at hx hx'
    rw [hx] at hx'
    rcases lt_or_ge (i : ℕ) (j : ℕ) with h | h
    · exact absurd (coe_a_le_decompEndLeft a ha i.isLt h) (not_le.mpr hx'.1)
    · exact absurd (decompEndRight_le_coe_a a ha i.isLt h) (not_le.mpr hx'.2)
  · -- point `i` against point `j`
    have hxi : x 0 = a i := hx
    have hxj : x 0 = a j := hx'
    exact hne (by rw [ha.injective (hxi.symm.trans hxj)])

/-! ## The members of the displayed collection are cells -/

/-- Every member of `cellsOfCut a` is a cell of Definition 3.3. -/
theorem isCell_mem_cellsOfCut {S : OMinStructure} {k : ℕ} (a : Fin k → ℝ) (ha : StrictMono a) :
    ∀ C ∈ cellsOfCut a, ∃ d : ℕ, IsCell S 1 C d := by
  intro C hC
  simp only [cellsOfCut, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hC
  rcases hC with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨1, IsCell.interval _ _ (decompEndLeft_lt_decompEndRight a ha i)⟩
  · exact ⟨0, IsCell.point (a i)⟩

/-! ## The bridge between the two forms of Theorem 3.6 -/

/-- **The `n = 1` case of the bridge**: the displayed collection of Definition 3.5 (1) is a cell
partition of `ℝ` adapted to anything it partitions. -/
theorem isCellPartitionAdapted_cellsOfCut (S : OMinStructure) {k : ℕ} (a : Fin k → ℝ)
    (ha : StrictMono a) {A : Set (Space 1)} (hpart : Partitions (cellsOfCut a) A) :
    IsCellPartitionAdapted S 1 (cellsOfCut a) A := by
  refine ⟨isCell_mem_cellsOfCut a ha, disjoint_cellsOfCut a ha, ?_, hpart⟩
  intro p
  rcases mem_cellsOfCut_or a ha p with ⟨i, hi⟩ | ⟨i, hi⟩
  · refine ⟨{x : Space 1 | decompEndLeft a i < ((x 0 : ℝ) : EReal) ∧
      ((x 0 : ℝ) : EReal) < decompEndRight a i}, ?_, hi⟩
    simp only [cellsOfCut, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl ⟨i, rfl⟩
  · refine ⟨{x : Space 1 | x 0 = a i}, ?_, ?_⟩
    · simp only [cellsOfCut, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr ⟨i, rfl⟩
    · exact hi

/-- `IsDecomposition S 0 D` is empty: Definition 3.5 (2) never produces a decomposition of
`ℝ⁰`. -/
theorem not_isDecomposition_zero {S : OMinStructure} {D : Finset (Set (Space 0))}
    (h : IsDecomposition S 0 D) : False := by
  cases h

/-- **The bridge, at every `n ≥ 1`**: a decomposition of `ℝ^N` in the sense of Definition 3.5 is a
cell partition of `ℝ^N` in the sense consumed by Corollary 3.13.  This extends
`isCellPartitionAdapted_of_isDecomposition` (which needs `1 < N`) to `N = 1`. -/
theorem isCellPartitionAdapted_of_isDecomposition' {S : OMinStructure} {N : ℕ} (hN : 0 < N)
    {D : Finset (Set (Space N))} {A : Set (Space N)} (hD : IsDecomposition S N D)
    (hpart : Partitions D A) : IsCellPartitionAdapted S N D A := by
  rcases Nat.lt_or_ge 1 N with h | h
  · exact isCellPartitionAdapted_of_isDecomposition hD hpart h
  · have hN1 : N = 1 := by omega
    subst hN1
    cases hD with
    | cut a ha => exact isCellPartitionAdapted_cellsOfCut S a ha hpart
    | succ _ _ _ hproj => exact absurd hproj not_isDecomposition_zero

/-- **The paper-literal Theorem 3.6 implies the form consumed by Corollary 3.13.** -/
theorem theorem36_of_theorem_3_6 (S : OMinStructure)
    (h : ∀ (n : ℕ), 0 < n → ∀ A : Set (Space n), S.Definable n A →
      ∃ D : Finset (Set (Space n)), IsDecomposition S n D ∧ Partitions D A) :
    Theorem36Hypothesis S := by
  intro n hn A hA
  obtain ⟨D, hD, hpart⟩ := h n hn A hA
  exact ⟨D, isCellPartitionAdapted_of_isDecomposition' hn hD hpart⟩

/-- **Corollary 3.13, both clauses, from the paper-literal Theorem 3.6** (the statement layer's
`theorem_3_6`). -/
theorem corollary_3_13_of_theorem_3_6 (S : OMinStructure)
    (h : ∀ (n : ℕ), 0 < n → ∀ A : Set (Space n), S.Definable n A →
      ∃ D : Finset (Set (Space n)), IsDecomposition S n D ∧ Partitions D A)
    {m n : ℕ} (hn : 0 < n) {Z : Set (Space (m + n))} (hZ : S.IsDefinableFamily Z) :
    ∃ M : ℕ, ∀ a : Space m,
      (∃ D : Finset (Set (Space n)),
          (∀ C ∈ D, ∃ d : ℕ, IsCell S n C d) ∧ IsPartitionOf D (fiber Z a) ∧ D.card ≤ M) ∧
        ENat.card (ConnectedComponents ↥(fiber Z a)) ≤ (M : ENat) :=
  corollary_3_13_gen (theorem36_of_theorem_3_6 S h) hn hZ

/-- **Lemma 4.1 from the paper-literal Theorem 3.6** (this is `lemma_4_1_of_theorem_3_6` of
`CountingOMinimal.Section3.Corollary313`, restated here to record that the paper-literal form
suffices). -/
theorem lemma_4_1_of_paper_theorem_3_6 (S : OMinStructure)
    (h : ∀ (n : ℕ), 0 < n → ∀ A : Set (Space n), S.Definable n A →
      ∃ D : Finset (Set (Space n)), IsDecomposition S n D ∧ Partitions D A)
    {m n : ℕ} (Z : Set (Space (m + n))) (hZ : S.IsDefinableFamily Z) :
    ∃ M : ℕ, ∀ (T : Space m) (Ψ : Space n →ₗ[ℝ] Space n),
      IsDavenportConstant M (Ψ '' fiber Z T) :=
  lemma_4_1_of_theorem_3_6 S Z hZ h

end

end CountingOMinimal

open Set Function

namespace CountingOMinimal

noncomputable section

/-! ## Cells of `ℝ²` over a cell of `ℝ`, at constant levels -/

/-- The graph-type cell of `ℝ²` over `X ⊆ ℝ` at the constant height `c`. -/
def cellGraph (X : Set (Space 1)) (c : ℝ) : Set (Space 2) :=
  {p | init p ∈ X ∧ lastCoord p = c}

/-- The region-type cell of `ℝ²` over `X ⊆ ℝ` between the constant levels `a < b` of `EReal`. -/
def cellRegion (X : Set (Space 1)) (a b : EReal) : Set (Space 2) :=
  {p | init p ∈ X ∧ a < (lastCoord p : EReal) ∧ (lastCoord p : EReal) < b}

/-- `{p : ℝ² | lastCoord p = c}` is definable. -/
theorem definable_lastCoord_eq (S : OMinStructure) (c : ℝ) :
    S.Definable 2 {p : Space 2 | lastCoord p = c} := by
  have h := definable_cylSnd S 1 (N := 1) (definable_singleton S (fun _ : Fin 1 => c))
  convert h using 2
  ext p
  constructor
  · intro hp
    funext i
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst hi
    simpa [snd, lastCoord, Fin.natAdd, Fin.last] using hp
  · intro hp
    have := congrFun hp 0
    simpa [snd, lastCoord, Fin.natAdd, Fin.last] using this

/-- The definability condition of the `graph` constructor, for a constant map. -/
theorem definable_cellGraph_locus (S : OMinStructure) {X : Set (Space 1)}
    (hX : S.Definable 1 X) (c : ℝ) :
    S.Definable 2 {p : Space 2 | init p ∈ X ∧ lastCoord p = c} := by
  have h1 : S.Definable 2 {p : Space 2 | init p ∈ X} := S.definable_cons 1 hX
  have h2 : S.Definable 2 {p : Space 2 | lastCoord p = c} := definable_lastCoord_eq S c
  have := lemma_3_1_i_proof S h1 h2
  convert this using 2
  ext p
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- The definability condition of the `ivl` constructor at the level `⊥`: the locus is empty. -/
theorem definable_bot_locus (S : OMinStructure) (X : Set (Space 1)) :
    S.Definable 2 {p : Space 2 | init p ∈ X ∧ (⊥ : EReal) = (lastCoord p : EReal)} := by
  have h : {p : Space 2 | init p ∈ X ∧ (⊥ : EReal) = (lastCoord p : EReal)} = ∅ := by
    ext p
    simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
    intro _
    exact fun h => EReal.bot_ne_coe (lastCoord p) h
  rw [h]
  exact S.definable_empty 2

/-- The definability condition of the `ivl` constructor at the level `⊤`: the locus is empty. -/
theorem definable_top_locus (S : OMinStructure) (X : Set (Space 1)) :
    S.Definable 2 {p : Space 2 | init p ∈ X ∧ (⊤ : EReal) = (lastCoord p : EReal)} := by
  have h : {p : Space 2 | init p ∈ X ∧ (⊤ : EReal) = (lastCoord p : EReal)} = ∅ := by
    ext p
    simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
    intro _
    exact fun h => EReal.coe_ne_top (lastCoord p) h.symm
  rw [h]
  exact S.definable_empty 2

/-- `cellGraph X c` is a cell when `X` is and the defining graph is definable. -/
theorem isCell_cellGraph (S : OMinStructure) {X : Set (Space 1)} {d : ℕ} {c : ℝ}
    (hX : IsCell S 1 X d)
    (hd : S.Definable 2 {p : Space 2 | init p ∈ X ∧ lastCoord p = c}) :
    IsCell S 2 (cellGraph X c) d :=
  IsCell.graph (f := fun _ => c) hX continuous_const.continuousOn hd

/-- `cellRegion X a b` is a cell when `X` is and the two level sets are definable. -/
theorem isCell_cellRegion (S : OMinStructure) {X : Set (Space 1)} {d : ℕ} {a b : EReal}
    (hX : IsCell S 1 X d)
    (hfd : S.Definable 2 {p : Space 2 | init p ∈ X ∧ a = (lastCoord p : EReal)})
    (hgd : S.Definable 2 {p : Space 2 | init p ∈ X ∧ b = (lastCoord p : EReal)})
    (hab : a < b) : IsCell S 2 (cellRegion X a b) (d + 1) :=
  IsCell.ivl (f := fun _ => a) (g := fun _ => b) hX continuous_const.continuousOn
    continuous_const.continuousOn hfd hgd (fun _ _ => hab)

/-- The projection of a graph-type cell is its base. -/
theorem cellGraph_init_image {X : Set (Space 1)} (hX : X.Nonempty) (c : ℝ) :
    init '' cellGraph X c = X := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp.1
  · intro hx
    refine ⟨snocPt x c, ⟨?_, ?_⟩, init_snocPt x c⟩
    · simpa [cellGraph] using hx
    · simp [cellGraph, lastCoord_snocPt]

/-- The projection of a region-type cell is its base. -/
theorem cellRegion_init_image {X : Set (Space 1)} (hX : X.Nonempty) {a b : EReal} (hab : a < b) :
    init '' cellRegion X a b = X := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp.1
  · intro hx
    obtain ⟨t, ht1, ht2⟩ := EReal.exists_between_coe_real hab
    refine ⟨snocPt x t, ⟨?_, ?_, ?_⟩, init_snocPt x t⟩
    · simpa [cellRegion] using hx
    · simpa [cellRegion, lastCoord_snocPt] using ht1
    · simpa [cellRegion, lastCoord_snocPt] using ht2

/-! ## Every decomposition of `ℝ` is pairwise disjoint -/

/-- **Every decomposition of `ℝ` (Definition 3.5) is pairwise disjoint.**  A decomposition of `ℝ`
is a `cut` (`cellsOfCut`), which is pairwise disjoint, or a `succ`, which is impossible at `n = 1`
because `IsDecomposition S 0` is empty. -/
theorem isDecomposition_one_pairwise_disjoint {S : OMinStructure} {D : Finset (Set (Space 1))}
    (hD : IsDecomposition S 1 D) :
    ∀ C ∈ D, ∀ C' ∈ D, C ≠ C' → Disjoint C C' := by
  cases hD with
  | cut a ha => exact disjoint_cellsOfCut a ha
  | succ _ _ _ hproj => exact absurd hproj not_isDecomposition_zero

/-- **Every decomposition of `ℝ` (Definition 3.5) is a `cellsOfCut`.** -/
theorem isDecomposition_one_cellsOfCut {S : OMinStructure} {D : Finset (Set (Space 1))}
    (hD : IsDecomposition S 1 D) : ∃ (k : ℕ) (a : Fin k → ℝ), StrictMono a ∧ D = cellsOfCut a := by
  cases hD with
  | cut a ha => exact ⟨_, a, ha, rfl⟩
  | succ _ _ _ hproj => exact absurd hproj not_isDecomposition_zero

end

end CountingOMinimal

open Set Function

namespace CountingOMinimal

noncomputable section

/-! ## Lemma 3.1: closure properties of definable sets -/

/-- **Lemma 3.1 (i)** (`CountingOMinimal.Statement.lemma_3_1_i`), verbatim. -/
theorem stmt_lemma_3_1_i (S : OMinStructure) {n : ℕ} {A B : Set (Space n)}
    (hA : S.Definable n A) (hB : S.Definable n B) : S.Definable n (A ∩ B) :=
  lemma_3_1_i_proof S hA hB

/-- **Lemma 3.1 (ii)**, verbatim. -/
theorem stmt_lemma_3_1_ii (S : OMinStructure) {n m : ℕ} {A : Set (Space n)} {B : Set (Space m)}
    (hA : S.Definable n A) (hB : S.Definable m B) :
    S.Definable (n + m) (image2 pair A B) :=
  lemma_3_1_ii_proof S hA hB

/-- **Lemma 3.1 (iii)**, verbatim. -/
theorem stmt_lemma_3_1_iii (S : OMinStructure) {n k : ℕ} (hk0 : 1 ≤ k) (hk : k ≤ n)
    {A : Set (Space n)} (hA : S.Definable n A) :
    S.Definable (k + n)
      {p : Space (k + n) | ∃ x ∈ A, p = pair (fun i : Fin k => x (Fin.castLE hk i)) x} :=
  lemma_3_1_iii_proof S hk0 hk hA

/-- **Lemma 3.1 (iv)**, verbatim. -/
theorem stmt_lemma_3_1_iv (S : OMinStructure) {n : ℕ} {A : Set (Space n)}
    (hA : S.Definable n A) (σ : Equiv.Perm (Fin n)) : S.Definable n (permSpace σ '' A) :=
  lemma_3_1_iv_proof S hA σ

/-- **Lemma 3.1 (v)**, verbatim. -/
theorem stmt_lemma_3_1_v (S : OMinStructure) {n : ℕ} {A : Set (Space n)}
    (hA : S.Definable n A) (s : Finset (Fin n)) :
    S.Definable n {y : Space n | ∃ x ∈ A, ∀ i : Fin n, y i = if i ∈ s then x i else 0} :=
  lemma_3_1_v_proof S hA s

/-- **Lemma 3.1 (vi)**, verbatim. -/
theorem stmt_lemma_3_1_vi (S : OMinStructure) {m n : ℕ} {Z : Set (Space (m + n))}
    (hZ : S.Definable (m + n) Z) (a : Space m) : S.Definable n (fiber Z a) :=
  lemma_3_1_vi_proof S hZ a

/-! ## The unnumbered display (3.1) -/

/-- **Display (3.1)**, verbatim. -/
theorem stmt_endGraph_isDefinable (S : OMinStructure) (n : ℕ) :
    S.Definable (n * n + (n + n)) (endGraph n) :=
  endGraph_isDefinable_proof S n

/-! ## Lemma 3.4: cells are connected -/

/-- **Lemma 3.4**, verbatim. -/
theorem stmt_lemma_3_4 (S : OMinStructure) {n : ℕ} {C : Set (Space n)} {d : ℕ}
    (hC : IsCell S n C d) : IsConnected C :=
  lemma_3_4_proof (S := S) hC

/-! ## Lemma 3.8 (i)--(iii): definable functions -/

/-- **Lemma 3.8 (i)**, verbatim. -/
theorem stmt_lemma_3_8_i (S : OMinStructure) {n k : ℕ} {A : Set (Space n)}
    {f : Space n → Space k} (hf : S.IsDefinableOn A f) :
    S.Definable n A ∧ S.Definable k (f '' A) :=
  lemma_3_8_i_proof S hf

/-- **Lemma 3.8 (ii)**, verbatim. -/
theorem stmt_lemma_3_8_ii (S : OMinStructure) {n k : ℕ} {A C : Set (Space n)}
    {f : Space n → Space k} (hf : S.IsDefinableOn A f) (hCne : C.Nonempty)
    (hC : S.Definable n C) (hCA : C ⊆ A) : S.IsDefinableOn C f :=
  lemma_3_8_ii_proof S hf hCne hC hCA

/-- **Lemma 3.8 (iii)**, verbatim (with the paper's canonical inverse `invFunOn f A`). -/
theorem stmt_lemma_3_8_iii (S : OMinStructure) {n k : ℕ} {A : Set (Space n)} {B : Set (Space k)}
    {f : Space n → Space k} (hf : S.IsDefinableOn A f) (hbij : BijOn f A B) :
    S.IsDefinableOn B (Function.invFunOn f A) :=
  lemma_3_8_iii_invFunOn S hf hbij

/-! ## Lemma 3.15: fibre-wise interior, closure, boundary -/

/-- **Lemma 3.15**, verbatim. -/
theorem stmt_lemma_3_15 (S : OMinStructure) {m n : ℕ} {Z : Set (Space (m + n))}
    (hZ : S.IsDefinableFamily Z) :
    S.IsDefinableFamily (intFamily Z) ∧ S.IsDefinableFamily (clFamily Z) ∧
      S.IsDefinableFamily (bdFamily Z) :=
  lemma_3_15_proof S hZ

end

end CountingOMinimal



/-! ## The counterexample: a cell partition of `ℝ²` that is not a decomposition -/

namespace CountingOMinimal

noncomputable section

open Set Function

/-! ### The base cells of `ℝ` -/

/-- The base cell `(-∞, 1)` of `ℝ`. -/
def baseW : Set (Space 1) := {x | (x 0 : ℝ) < 1}

/-- The base cell `(-∞, 0)` of `ℝ`, a proper sub-cell of `baseW`. -/
def baseX : Set (Space 1) := {x | (x 0 : ℝ) < 0}

/-- The base cell `{0}` of `ℝ`. -/
def baseY : Set (Space 1) := {x | x 0 = 0}

/-- The base cell `(0, 1)` of `ℝ`. -/
def baseZ : Set (Space 1) := {x | 0 < (x 0 : ℝ) ∧ (x 0 : ℝ) < 1}

/-- The base cell `{1}` of `ℝ`. -/
def baseOne : Set (Space 1) := {x | x 0 = 1}

/-- The base cell `(1, ∞)` of `ℝ`. -/
def baseV : Set (Space 1) := {x | 1 < (x 0 : ℝ)}

theorem baseW_eq :
    baseW = {x : Space 1 | (⊥ : EReal) < (x 0 : EReal) ∧ (x 0 : EReal) < ((1 : ℝ) : EReal)} := by
  ext x
  simp only [baseW, mem_ofPred_eq, EReal.bot_lt_coe, true_and, EReal.coe_lt_coe_iff]

theorem baseX_eq :
    baseX = {x : Space 1 | (⊥ : EReal) < (x 0 : EReal) ∧ (x 0 : EReal) < ((0 : ℝ) : EReal)} := by
  ext x
  simp only [baseX, mem_ofPred_eq, EReal.bot_lt_coe, true_and, EReal.coe_lt_coe_iff]

theorem baseZ_eq :
    baseZ = {x : Space 1 | ((0 : ℝ) : EReal) < (x 0 : EReal) ∧ (x 0 : EReal) < ((1 : ℝ) : EReal)} := by
  ext x
  simp only [baseZ, mem_ofPred_eq, EReal.coe_lt_coe_iff]

theorem baseV_eq :
    baseV = {x : Space 1 | ((1 : ℝ) : EReal) < (x 0 : EReal) ∧ (x 0 : EReal) < (⊤ : EReal)} := by
  ext x
  simp only [baseV, mem_ofPred_eq, EReal.coe_lt_top, and_true, EReal.coe_lt_coe_iff]

theorem isCell_baseW (S : OMinStructure) : IsCell S 1 baseW 1 := by
  rw [baseW_eq]
  exact IsCell.interval (S := S) ⊥ ((1 : ℝ) : EReal) (EReal.bot_lt_coe 1)

theorem isCell_baseX (S : OMinStructure) : IsCell S 1 baseX 1 := by
  rw [baseX_eq]
  exact IsCell.interval (S := S) ⊥ ((0 : ℝ) : EReal) (EReal.bot_lt_coe 0)

theorem isCell_baseZ (S : OMinStructure) : IsCell S 1 baseZ 1 := by
  rw [baseZ_eq]
  exact IsCell.interval (S := S) ((0 : ℝ) : EReal) ((1 : ℝ) : EReal) (by norm_num)

theorem isCell_baseV (S : OMinStructure) : IsCell S 1 baseV 1 := by
  rw [baseV_eq]
  exact IsCell.interval (S := S) ((1 : ℝ) : EReal) ⊤ (EReal.coe_lt_top 1)

theorem isCell_baseY (S : OMinStructure) : IsCell S 1 baseY 0 := IsCell.point (S := S) 0

theorem isCell_baseOne (S : OMinStructure) : IsCell S 1 baseOne 0 := IsCell.point (S := S) 1

/-- `{p : ℝ² | lastCoord p = c}`, with the equality read in `EReal`. -/
theorem definable_lastCoord_eq_ereal (S : OMinStructure) (c : ℝ) :
    S.Definable 2 {p : Space 2 | (lastCoord p : EReal) = ((c : ℝ) : EReal)} := by
  have h := definable_lastCoord_eq S c
  have hset : {p : Space 2 | (lastCoord p : EReal) = ((c : ℝ) : EReal)}
      = {p : Space 2 | lastCoord p = c} := by
    ext p
    show ((lastCoord p : EReal) = ((c : ℝ) : EReal)) ↔ lastCoord p = c
    exact ⟨fun hp => EReal.coe_eq_coe_iff.mp hp, fun hp => by rw [hp]⟩
  rw [hset]
  exact h

/-- The level locus of the `ivl` constructor, in the orientation in which it is stated. -/
theorem definable_level_locus (S : OMinStructure) {X : Set (Space 1)} (hX : S.Definable 1 X)
    (c : ℝ) : S.Definable 2 {p : Space 2 | init p ∈ X ∧ c = (lastCoord p : EReal)} := by
  have h1 : S.Definable 2 {p : Space 2 | init p ∈ X} := S.definable_cons 1 hX
  have h2 : S.Definable 2 {p : Space 2 | (lastCoord p : EReal) = ((c : ℝ) : EReal)} :=
    definable_lastCoord_eq_ereal S c
  have h3 := lemma_3_1_i_proof S h1 h2
  have hset : {p : Space 2 | init p ∈ X ∧ c = (lastCoord p : EReal)}
      = {p : Space 2 | init p ∈ X ∧ (lastCoord p : EReal) = ((c : ℝ) : EReal)} := by
    ext p
    show (init p ∈ X ∧ c = (lastCoord p : EReal)) ↔
      (init p ∈ X ∧ (lastCoord p : EReal) = ((c : ℝ) : EReal))
    exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩
  rw [hset]
  exact h3

/-- The two coordinates of a point of `ℝ²`, for `simp`. -/
theorem p_castSucc_zero (p : Space 2) : p (Fin.castSucc (0 : Fin 1)) = p 0 := rfl

theorem p_last_one (p : Space 2) : p (Fin.last 1) = p 1 := rfl

/-! ### The seven cells -/

/-- The region over `baseW` above the level `0`. -/
def cellA : Set (Space 2) := cellRegion baseW ((0 : ℝ) : EReal) ⊤

/-- The region over `baseW` below the level `0`. -/
def cellB : Set (Space 2) := cellRegion baseW ⊥ ((0 : ℝ) : EReal)

/-- The graph over `baseX` at height `0`. -/
def cellC : Set (Space 2) := cellGraph baseX 0

/-- The graph over `baseY` at height `0`. -/
def cellD : Set (Space 2) := cellGraph baseY 0

/-- The graph over `baseZ` at height `0`. -/
def cellE : Set (Space 2) := cellGraph baseZ 0

/-- The slice over `baseOne`. -/
def cellF : Set (Space 2) := cellRegion baseOne ⊥ ⊤

/-- The slice over `baseV`. -/
def cellG : Set (Space 2) := cellRegion baseV ⊥ ⊤

/-- The candidate: a finite family of pairwise disjoint cells covering `ℝ²`. -/
def counterDecomp : Finset (Set (Space 2)) :=
  {cellA, cellB, cellC, cellD, cellE, cellF, cellG}

theorem isCell_cellA (S : OMinStructure) : IsCell S 2 cellA 2 :=
  isCell_cellRegion (S := S) (d := 1) (isCell_baseW S)
    (definable_level_locus S (IsCell.definable S (isCell_baseW S)) 0)
    (definable_top_locus S baseW) (EReal.coe_lt_top 0)

theorem isCell_cellB (S : OMinStructure) : IsCell S 2 cellB 2 :=
  isCell_cellRegion (S := S) (d := 1) (isCell_baseW S) (definable_bot_locus S baseW)
    (definable_level_locus S (IsCell.definable S (isCell_baseW S)) 0) (EReal.bot_lt_coe 0)

theorem isCell_cellC (S : OMinStructure) : IsCell S 2 cellC 1 :=
  isCell_cellGraph (S := S) (d := 1) (isCell_baseX S)
    (definable_cellGraph_locus S (IsCell.definable S (isCell_baseX S)) 0)

theorem isCell_cellD (S : OMinStructure) : IsCell S 2 cellD 0 :=
  isCell_cellGraph (S := S) (d := 0) (isCell_baseY S)
    (definable_cellGraph_locus S (IsCell.definable S (isCell_baseY S)) 0)

theorem isCell_cellE (S : OMinStructure) : IsCell S 2 cellE 1 :=
  isCell_cellGraph (S := S) (d := 1) (isCell_baseZ S)
    (definable_cellGraph_locus S (IsCell.definable S (isCell_baseZ S)) 0)

theorem isCell_cellF (S : OMinStructure) : IsCell S 2 cellF 1 :=
  isCell_cellRegion (S := S) (d := 0) (isCell_baseOne S) (definable_bot_locus S baseOne)
    (definable_top_locus S baseOne) (EReal.bot_lt_coe 0 |>.trans (EReal.coe_lt_top 0))

theorem isCell_cellG (S : OMinStructure) : IsCell S 2 cellG 2 :=
  isCell_cellRegion (S := S) (d := 1) (isCell_baseV S) (definable_bot_locus S baseV)
    (definable_top_locus S baseV) (EReal.bot_lt_coe 0 |>.trans (EReal.coe_lt_top 0))

/-! ### Membership in the seven cells, in real coordinates -/

theorem mem_cellA {p : Space 2} : p ∈ cellA ↔ ((p 0 : ℝ) < 1 ∧ 0 < (p 1 : ℝ)) := by
  simp only [cellA, cellRegion, mem_ofPred_eq, baseW, init, lastCoord, p_castSucc_zero,
    p_last_one, EReal.coe_lt_coe_iff, EReal.coe_lt_top, and_true]

theorem mem_cellB {p : Space 2} : p ∈ cellB ↔ ((p 0 : ℝ) < 1 ∧ (p 1 : ℝ) < 0) := by
  simp only [cellB, cellRegion, mem_ofPred_eq, baseW, init, lastCoord, p_castSucc_zero,
    p_last_one, EReal.coe_lt_coe_iff, EReal.bot_lt_coe, true_and]

theorem mem_cellC {p : Space 2} : p ∈ cellC ↔ ((p 0 : ℝ) < 0 ∧ p 1 = 0) := by
  simp only [cellC, cellGraph, mem_ofPred_eq, baseX, init, lastCoord, p_castSucc_zero,
    p_last_one]

theorem mem_cellD {p : Space 2} : p ∈ cellD ↔ (p 0 = 0 ∧ p 1 = 0) := by
  simp only [cellD, cellGraph, mem_ofPred_eq, baseY, init, lastCoord, p_castSucc_zero,
    p_last_one]

theorem mem_cellE {p : Space 2} : p ∈ cellE ↔ (0 < (p 0 : ℝ) ∧ (p 0 : ℝ) < 1 ∧ p 1 = 0) := by
  simp only [cellE, cellGraph, mem_ofPred_eq, baseZ, init, lastCoord, p_castSucc_zero,
    p_last_one, and_assoc]

theorem mem_cellF {p : Space 2} : p ∈ cellF ↔ p 0 = 1 := by
  simp only [cellF, cellRegion, mem_ofPred_eq, baseOne, init, lastCoord, p_castSucc_zero,
    p_last_one, EReal.bot_lt_coe, EReal.coe_lt_top, and_true, and_self]

theorem mem_cellG {p : Space 2} : p ∈ cellG ↔ 1 < (p 0 : ℝ) := by
  simp only [cellG, cellRegion, mem_ofPred_eq, baseV, init, lastCoord, p_castSucc_zero,
    p_last_one, EReal.bot_lt_coe, EReal.coe_lt_top, and_true, and_self]

/-! ### The cover -/

theorem cover_counterDecomp : ∀ p : Space 2, ∃ C ∈ counterDecomp, p ∈ C := by
  intro p
  rcases lt_trichotomy (p 0 : ℝ) 1 with h01 | h01 | h01
  · rcases lt_trichotomy (p 1 : ℝ) 0 with h10 | h10 | h10
    · exact ⟨cellB, by simp [counterDecomp], by rw [mem_cellB]; exact ⟨h01, h10⟩⟩
    · rcases lt_trichotomy (p 0 : ℝ) 0 with h00 | h00 | h00
      · exact ⟨cellC, by simp [counterDecomp], by rw [mem_cellC]; exact ⟨h00, h10⟩⟩
      · exact ⟨cellD, by simp [counterDecomp], by rw [mem_cellD]; exact ⟨h00, h10⟩⟩
      · exact ⟨cellE, by simp [counterDecomp], by rw [mem_cellE]; exact ⟨h00, h01, h10⟩⟩
    · exact ⟨cellA, by simp [counterDecomp], by rw [mem_cellA]; exact ⟨h01, h10⟩⟩
  · exact ⟨cellF, by simp [counterDecomp], by rw [mem_cellF]; exact h01⟩
  · exact ⟨cellG, by simp [counterDecomp], by rw [mem_cellG]; exact h01⟩

/-! ### Pairwise disjointness -/

theorem disjoint_counterDecomp :
    ∀ C ∈ counterDecomp, ∀ C' ∈ counterDecomp, C ≠ C' → Disjoint C C' := by
  intro C hC C' hC' hne
  rw [Set.disjoint_left]
  rintro p hp hp'
  simp only [counterDecomp, Finset.mem_insert, Finset.mem_singleton] at hC hC'
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hC' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [mem_cellA, mem_cellB, mem_cellC, mem_cellD, mem_cellE, mem_cellF,
      mem_cellG] at hp hp' <;>
    first
      | exact hne rfl
      | linarith

/-! ### The cell partition, and the failure of Definition 3.5 (2) -/

theorem cellPartitionAdapted_counterDecomp (S : OMinStructure) :
    IsCellPartitionAdapted S 2 counterDecomp univ := by
  refine ⟨?_, disjoint_counterDecomp, cover_counterDecomp, ?_⟩
  · intro C hC
    simp only [counterDecomp, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, isCell_cellA S⟩
    · exact ⟨2, isCell_cellB S⟩
    · exact ⟨1, isCell_cellC S⟩
    · exact ⟨0, isCell_cellD S⟩
    · exact ⟨1, isCell_cellE S⟩
    · exact ⟨1, isCell_cellF S⟩
    · exact ⟨2, isCell_cellG S⟩
  · intro C _
    exact Or.inl (subset_univ C)

theorem nonempty_baseW : baseW.Nonempty := ⟨fun _ => 0, by simp [baseW]⟩

theorem nonempty_baseX : baseX.Nonempty := ⟨fun _ => -1, by simp [baseX]⟩

theorem init_image_cellA : init '' cellA = baseW :=
  cellRegion_init_image nonempty_baseW (EReal.coe_lt_top 0)

theorem init_image_cellC : init '' cellC = baseX :=
  cellGraph_init_image nonempty_baseX 0

/-- **A cell partition of `ℝ²` (in the sense of `IsCellPartitionAdapted`) that is not a
decomposition in the sense of Definition 3.5.**  Its members' projections include both `baseW`
and the proper sub-cell `baseX`, so the projections are not pairwise disjoint — and a decomposition
of `ℝ` is always pairwise disjoint (`isDecomposition_one_pairwise_disjoint`). -/
theorem not_isDecomposition_counterDecomp (S : OMinStructure) :
    ¬ IsDecomposition S 2 counterDecomp := by
  intro hD
  obtain hproj : IsDecomposition S 1 (counterDecomp.image fun C => init '' C) := by
    cases hD with
    | succ _ _ _ hproj => exact hproj
  have hW : baseW ∈ counterDecomp.image (fun C => init '' C) :=
    Finset.mem_image.mpr ⟨cellA, by simp [counterDecomp], init_image_cellA⟩
  have hX : baseX ∈ counterDecomp.image (fun C => init '' C) :=
    Finset.mem_image.mpr ⟨cellC, by simp [counterDecomp], init_image_cellC⟩
  have hne : baseW ≠ baseX := by
    intro h
    have hmem : (fun _ : Fin 1 => (0 : ℝ)) ∈ baseX := by
      rw [← h]
      simp [baseW]
    simp [baseX] at hmem
  have hd := isDecomposition_one_pairwise_disjoint hproj baseW hW baseX hX hne
  rw [Set.disjoint_left] at hd
  exact hd (show (fun _ : Fin 1 => (-1 : ℝ)) ∈ baseW by simp [baseW])
    (show (fun _ : Fin 1 => (-1 : ℝ)) ∈ baseX by simp [baseX])

end

end CountingOMinimal

/-! ## Axiom audit

Every theorem below depends on `[propext, Classical.choice, Quot.sound]` only — no `sorryAx`, no
`axiom`, no `native_decide`. -/

#print axioms CountingOMinimal.cutLeft_zero
#print axioms CountingOMinimal.decompEndLeft_eq_cutLeft
#print axioms CountingOMinimal.decompEndRight_eq_cutRight
#print axioms CountingOMinimal.cutLeft_lt_cutRight
#print axioms CountingOMinimal.cutRight_le_cutLeft
#print axioms CountingOMinimal.decompEndRight_le_decompEndLeft_b
#print axioms CountingOMinimal.coe_a_le_decompEndLeft
#print axioms CountingOMinimal.decompEndRight_le_coe_a
#print axioms CountingOMinimal.mem_cellsOfCut_or
#print axioms CountingOMinimal.disjoint_cellsOfCut
#print axioms CountingOMinimal.isCell_mem_cellsOfCut
#print axioms CountingOMinimal.isCellPartitionAdapted_cellsOfCut
#print axioms CountingOMinimal.not_isDecomposition_zero
#print axioms CountingOMinimal.isCellPartitionAdapted_of_isDecomposition'
#print axioms CountingOMinimal.theorem36_of_theorem_3_6
#print axioms CountingOMinimal.corollary_3_13_of_theorem_3_6
#print axioms CountingOMinimal.lemma_4_1_of_paper_theorem_3_6
#print axioms CountingOMinimal.isDecomposition_one_pairwise_disjoint
#print axioms CountingOMinimal.isDecomposition_one_cellsOfCut
#print axioms CountingOMinimal.cellPartitionAdapted_counterDecomp
#print axioms CountingOMinimal.not_isDecomposition_counterDecomp
#print axioms CountingOMinimal.stmt_lemma_3_1_i
#print axioms CountingOMinimal.stmt_lemma_3_1_ii
#print axioms CountingOMinimal.stmt_lemma_3_1_iii
#print axioms CountingOMinimal.stmt_lemma_3_1_iv
#print axioms CountingOMinimal.stmt_lemma_3_1_v
#print axioms CountingOMinimal.stmt_lemma_3_1_vi
#print axioms CountingOMinimal.stmt_endGraph_isDefinable
#print axioms CountingOMinimal.stmt_lemma_3_4
#print axioms CountingOMinimal.stmt_lemma_3_8_i
#print axioms CountingOMinimal.stmt_lemma_3_8_ii
#print axioms CountingOMinimal.stmt_lemma_3_8_iii
#print axioms CountingOMinimal.stmt_lemma_3_15

/-! ## Proposition 3.12, first claim: closed unconditionally

`CountingOMinimal/Section3/Corollary313.lean` proves `isCell_fiber_isCell_gen`, the first claim of
Proposition 3.12 for an arbitrary fibre dimension and every coordinate split.  The statement
layer's `proposition_3_12_cell` is that statement at the split `N = m + n`, with nonemptiness of the
fibre as an explicit hypothesis, so it is discharged outright. -/

namespace CountingOMinimal

noncomputable section

open Set Function

/-- **Proposition 3.12** (Barroero--Widmer), first claim, verbatim: if `C ⊆ ℝ^{m+n}` is a cell and
`a ∈ π(C)`, then the fibre `C_a` is a cell of `ℝⁿ`. -/
theorem stmt_proposition_3_12_cell (S : OMinStructure) {m n : ℕ} (hn : 0 < n)
    {C : Set (Space (m + n))} {d : ℕ} (hC : IsCell S (m + n) C d) {a : Space m}
    (ha : ∃ x : Space n, pair a x ∈ C) :
    ∃ d' : ℕ, IsCell S n (fiber C a) d' :=
  isCell_fiber_isCell_gen (S := S) n hn m (e := rfl) hC a ha

end

end CountingOMinimal

/-! ## Axiom audit of the last item -/

#print axioms CountingOMinimal.stmt_proposition_3_12_cell

/-! ## Corollary 3.13, decomposition form, from the paper-literal Theorem 3.6

The paper's derivation of `corollary_3_13_decomposition` is: take a decomposition `D` of
`ℝ^{m+n}` partitioning `Z` (Theorem 3.6), then for each `a` the collection `D_a` of Proposition 3.12
is a decomposition of `ℝⁿ` partitioning `Z_a`, with `|D_a| ≤ |D|` ("so we can take `M_Z = |D|`").
This file has Theorem 3.6's literal form available and Proposition 3.12's first claim
(`stmt_proposition_3_12_cell`); the second claim is `proposition_3_12_decomposition` (d11), so it is
carried as an explicit hypothesis here. That pins the reduction: this item needs the
**paper-literal** Theorem 3.6, not only the adapted form, because `D` must be an `IsDecomposition`
of `ℝ^{m+n}` before Proposition 3.12 can be applied to it. -/

namespace CountingOMinimal

noncomputable section

open Set Function

/-- **Corollary 3.13, decomposition form**, from the paper-literal Theorem 3.6 and Proposition 3.12
(second claim). -/
theorem corollary_3_13_decomposition_of_theorem_3_6 (S : OMinStructure)
    (h36 : ∀ (n : ℕ), 0 < n → ∀ A : Set (Space n), S.Definable n A →
      ∃ D : Finset (Set (Space n)), IsDecomposition S n D ∧ Partitions D A)
    (h312 : ∀ {m n : ℕ} {D : Finset (Set (Space (m + n)))}, IsDecomposition S (m + n) D →
      ∀ a : Space m, IsDecomposition S n (fibreDecomp D a))
    {m n : ℕ} (hn : 0 < n) {Z : Set (Space (m + n))} (hZ : S.IsDefinableFamily Z) :
    ∃ M : ℕ, ∀ a : Space m,
      ∃ D : Finset (Set (Space n)),
        IsDecomposition S n D ∧ Partitions D (fiber Z a) ∧ D.card ≤ M := by
  classical
  obtain ⟨D, hD, hpart⟩ := h36 (m + n) (by omega) Z hZ
  refine ⟨D.card, fun a => ⟨fibreDecomp D a, h312 hD a, ?_, ?_⟩⟩
  · intro C₀ hC₀
    rw [fibreDecomp] at hC₀
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hC₀
    have hCD : C ∈ D := (Finset.mem_filter.mp hC).1
    rcases hpart C hCD with hsub | hdisj
    · exact Or.inl fun x hx => hsub hx
    · refine Or.inr ?_
      rw [Set.disjoint_left] at hdisj ⊢
      exact fun x hx hx' => hdisj hx hx'
  · rw [fibreDecomp]
    exact le_trans Finset.card_image_le (Finset.card_filter_le D _)

end

end CountingOMinimal

/-! ## Axiom audit of the last item -/

#print axioms CountingOMinimal.corollary_3_13_decomposition_of_theorem_3_6
