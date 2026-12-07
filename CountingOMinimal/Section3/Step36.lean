/-
Copyright: TBD (the repository has no licence or copyright holder yet).

# The induction step of Theorem 3.6 (Barroero--Widmer)

Member m4 of swarm smdx04pvv, direction d4.

The paper (Theorem 3.6 = van den Dries, *Tame Topology*, Ch. 3, (2.11) (I)) decomposes `ℝⁿ⁺¹`
by first decomposing the projection `π(A) ⊆ ℝⁿ`, and then, over each base cell `C`, describing
the trace `A ∩ (C × ℝ)` by finitely many continuous definable "level" functions
`t 0 < ⋯ < t (k-1) : C → ℝ`, whose graphs and the regions between them the trace is a union of.

This file isolates the *combinatorial* half of that step, which is independent of o-minimality:

* `HasLayerDescr S C A` — the hypothesis on `A ⊆ Space (n+1)` over the base cell `C`: finitely
  many continuous definable level functions `t`, strictly increasing at each `x ∈ C`, such that
  every piece of the layered cylinder `cylPieces C t` (the graphs of the `t i` and the regions
  between consecutive ones, `BaseCase36.lean` §11) lies inside `A` or is disjoint from it.
  This is exactly the data the analytic engine (monotonicity, definable choice, uniformity)
  has to produce; it mentions neither uniform finiteness nor a component bound.

* `definable_lvlL`, `definable_lvlR` — the definability obligations of the region constructor
  (`IsCell.ivl`) follow from the definability of the graphs of the `t i`.

* `exists_isCellPartitionAdapted_succ` — **the step**: from
  (a) cell decomposition in `Space n` (as a hypothesis, the shape of `IsCellPartitionAdapted`),
  (b) the layer description over every cell of `Space n`,
  conclude cell decomposition in `Space (n+1)`.
  The glue is `glue_cellPartitions` and `cylinder_cellPartition` of `BaseCase36.lean`.

* `theorem36_two_of_intervalLayer` — `n = 2` from the `n = 1` base case (`theorem36_one`) plus
  the layer description over *interval* cells of `ℝ`.  The layer description over a *point*
  cell is proved outright (`hasLayerDescr_of_point`), from one-dimensional o-minimality
  (`exists_cut_bdSet`, `partitions_cellsOfCut`), so the interval case is the exact gap.

No `sorry`, no `axiom`, no `native_decide`.
-/
import CountingOMinimal.Section3.CellFibre
import CountingOMinimal.Section3.CellsDefinable
import CountingOMinimal.Section3.Theorem36Induction
import CountingOMinimal.Section3.BaseCase36

set_option linter.unusedVariables false

open Set Function
open scoped Topology

namespace CountingOMinimal
noncomputable section

variable {S : OMinStructure}

/-! ## 1. Definability bookkeeping -/

/-- Intersections of definable sets are definable. -/
theorem definable_inter' {n : ℕ} {A B : Set (Space n)}
    (hA : S.Definable n A) (hB : S.Definable n B) : S.Definable n (A ∩ B) := by
  have h := S.definable_compl n (S.definable_union n (S.definable_compl n hA)
    (S.definable_compl n hB))
  rwa [compl_union, compl_compl, compl_compl] at h

/-- The cylinder over a definable base is definable. -/
theorem definable_cylinder {n : ℕ} {C : Set (Space n)} (hC : S.Definable n C) :
    S.Definable (n + 1) {p : Space (n + 1) | init p ∈ C} :=
  S.definable_cons n hC

/-! ## 2. The layer description -/

/-- **The layer description of `A ⊆ Space (n+1)` over the base `C ⊆ Space n`.**

There are finitely many level functions `t 0, …, t (k-1) : C → ℝ`, each continuous on `C` and
with definable graph over `C`, strictly increasing at each point of `C`, such that every piece
of the layered cell family `cylPieces C t` is contained in `A` or disjoint from `A`.

The pieces of `cylPieces C t` cover the cylinder `C × ℝ` and are pairwise disjoint
(`cylPieces_cover`, `cylPieces_disjoint`), so for `A` contained in that cylinder this says
precisely that `A` is a union of pieces. -/
def HasLayerDescr (S : OMinStructure) {n : ℕ} (C : Set (Space n)) (A : Set (Space (n + 1))) :
    Prop :=
  ∃ (k : ℕ) (t : Fin k → Space n → ℝ),
    (∀ i, ContinuousOn (t i) C) ∧
      (∀ i, S.Definable (n + 1) (cylGraph C t i)) ∧
        (∀ x ∈ C, StrictMono (fun i => t i x)) ∧
          (∀ Q ∈ cylPieces C t, Q ⊆ A ∨ Disjoint Q A)

/-! ## 3. The definability obligations of the region constructor -/

/-- The lower level set of the region between `lvlL t j` and `lvlR t j` is definable as soon as
the graphs of the `t i` are.  (`lvlL t j` is either the constant `⊥` or one of the `t i`.) -/
theorem definable_lvlL {n k : ℕ} {X : Set (Space n)} {t : Fin k → Space n → ℝ}
    (hdefG : ∀ i, S.Definable (n + 1) (cylGraph X t i)) (j : Fin (k + 1)) :
    S.Definable (n + 1)
      {p : Space (n + 1) | init p ∈ X ∧ lvlL t j (init p) = (lastCoord p : EReal)} := by
  rcases eq_or_ne (j : ℕ) 0 with h0 | h0
  · have hempty : {p : Space (n + 1) | init p ∈ X ∧ lvlL t j (init p) = (lastCoord p : EReal)}
        = ∅ := by
      ext p
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro _
      have hbot : lvlL t j (init p) = ⊥ := by
        simp [lvlL, decompEndLeft, h0]
      rw [hbot]
      exact fun h => (EReal.bot_lt_coe (lastCoord p)).ne h
    rw [hempty]
    exact S.definable_empty (n + 1)
  · obtain ⟨m, hm⟩ : ∃ m, (j : ℕ) = m + 1 := ⟨(j : ℕ) - 1, by omega⟩
    have hfun : lvlL t j = fun x => ((t ⟨m, by omega⟩ x : ℝ) : EReal) := by
      funext x
      exact decompEndLeft_eq_coe (a := fun i => t i x) (i := j) (m := m) hm
    have hset : {p : Space (n + 1) | init p ∈ X ∧ lvlL t j (init p) = (lastCoord p : EReal)}
        = cylGraph X t ⟨m, by omega⟩ := by
      ext p
      simp only [cylGraph, mem_ofPred_eq, hfun, EReal.coe_eq_coe_iff, eq_comm]
    rw [hset]
    exact hdefG _

/-- The upper level set of the region between `lvlL t j` and `lvlR t j` is definable as soon as
the graphs of the `t i` are.  (`lvlR t j` is either the constant `⊤` or one of the `t i`.) -/
theorem definable_lvlR {n k : ℕ} {X : Set (Space n)} {t : Fin k → Space n → ℝ}
    (hdefG : ∀ i, S.Definable (n + 1) (cylGraph X t i)) (j : Fin (k + 1)) :
    S.Definable (n + 1)
      {p : Space (n + 1) | init p ∈ X ∧ lvlR t j (init p) = (lastCoord p : EReal)} := by
  rcases lt_or_eq_of_le (by have := j.isLt; omega : (j : ℕ) ≤ k) with hk | hk
  · have hfun : lvlR t j = fun x => ((t ⟨(j : ℕ), hk⟩ x : ℝ) : EReal) := by
      funext x
      exact decompEndRight_eq_coe (a := fun i => t i x) (i := j) hk
    have hset : {p : Space (n + 1) | init p ∈ X ∧ lvlR t j (init p) = (lastCoord p : EReal)}
        = cylGraph X t ⟨(j : ℕ), hk⟩ := by
      ext p
      simp only [cylGraph, mem_ofPred_eq, hfun, EReal.coe_eq_coe_iff, eq_comm]
    rw [hset]
    exact hdefG _
  · have hempty : {p : Space (n + 1) | init p ∈ X ∧ lvlR t j (init p) = (lastCoord p : EReal)}
        = ∅ := by
      ext p
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro _
      have htop : lvlR t j (init p) = ⊤ := by
        simp [lvlR, decompEndRight, hk]
      rw [htop]
      exact fun h => (EReal.coe_lt_top (lastCoord p)).ne h.symm
    rw [hempty]
    exact S.definable_empty (n + 1)

end
end CountingOMinimal

namespace CountingOMinimal
noncomputable section

variable {S : OMinStructure}

/-! ## 4. The pieces of the layered cylinder sit over its base -/

/-- Every piece of `cylPieces X t` lies over `X`. -/
theorem mem_cylPieces_init {n k : ℕ} {X : Set (Space n)} {t : Fin k → Space n → ℝ}
    {Q : Set (Space (n + 1))} (hQ : Q ∈ cylPieces X t) :
    Q ⊆ {p : Space (n + 1) | init p ∈ X} := by
  rcases mem_cylPieces.mp hQ with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact fun p hp => hp.1
  · exact fun p hp => hp.1

/-! ## 5. The induction step -/

/-- **The induction step of Theorem 3.6.**  If cell decomposition holds in `Space n`, and every
definable `A ⊆ Space (n+1)` that lies over a cell `C ⊆ Space n` admits a layer description over
`C`, then cell decomposition holds in `Space (n+1)`.

This is the combinatorial half of the step: the base is decomposed by hypothesis, the fibre
structure over each base cell is supplied by the layer description, and the two are glued by
`cylinder_cellPartition` and `glue_cellPartitions` (both in `BaseCase36.lean`). -/
theorem exists_isCellPartitionAdapted_succ {n : ℕ}
    (hbase : ∀ (A' : Set (Space n)), S.Definable n A' →
      ∃ D : Finset (Set (Space n)), IsCellPartitionAdapted S n D A')
    {A : Set (Space (n + 1))} (hA : S.Definable (n + 1) A)
    (hlayer : ∀ (C : Set (Space n)) (d : ℕ), IsCell S n C d →
      (C ⊆ {x : Space n | ∃ t : ℝ, snocPt x t ∈ A} ∨
        Disjoint C {x : Space n | ∃ t : ℝ, snocPt x t ∈ A}) →
      ∀ (A' : Set (Space (n + 1))),
      S.Definable (n + 1) A' → (∀ p ∈ A', init p ∈ C) → A' ⊆ A → HasLayerDescr S C A') :
    ∃ D : Finset (Set (Space (n + 1))), IsCellPartitionAdapted S (n + 1) D A := by
  classical
  -- the base projection of `A`
  have hproj : S.Definable n {x : Space n | ∃ t : ℝ, snocPt x t ∈ A} := S.definable_proj n hA
  obtain ⟨D, hcellD, hdisjD, hcovD, hpartD⟩ := hbase _ hproj
  -- the layer data, cell by cell
  have hex : ∀ C : {C // C ∈ D}, ∃ (d k : ℕ) (t : Fin k → Space n → ℝ),
      IsCell S n (C : Set (Space n)) d ∧
        (∀ i, ContinuousOn (t i) (C : Set (Space n))) ∧
          (∀ i, S.Definable (n + 1) (cylGraph (C : Set (Space n)) t i)) ∧
            (∀ x ∈ (C : Set (Space n)), StrictMono (fun i => t i x)) ∧
              (∀ Q ∈ cylPieces (C : Set (Space n)) t, Q ⊆ A ∨ Disjoint Q A) := by
    rintro ⟨C, hC⟩
    obtain ⟨d, hd⟩ := hcellD C hC
    have hCy : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ C} := definable_cylinder (S := S) (IsCell.definable S hd)
    have hAC : S.Definable (n + 1) (A ∩ {p : Space (n + 1) | init p ∈ C}) :=
      definable_inter' (S := S) hA hCy
    have hsub : ∀ p ∈ A ∩ {p : Space (n + 1) | init p ∈ C}, init p ∈ C := fun p hp => hp.2
    obtain ⟨k, t, hcont, hdefG, ht, hpart⟩ :=
      hlayer C d hd (hpartD C hC) _ hAC hsub (fun p hp => hp.1)
    refine ⟨d, k, t, hd, hcont, hdefG, ht, fun Q hQ => ?_⟩
    rcases hpart Q hQ with h | h
    · exact Or.inl fun p hp => (h hp).1
    · refine Or.inr ?_
      rw [Set.disjoint_left] at h ⊢
      intro p hpQ hpA
      exact h hpQ ⟨hpA, mem_cylPieces_init hQ hpQ⟩
  choose d k t hIsCell hcont hdefG hStrict hpartA using hex
  -- the per-cell piece families
  set P : Set (Space n) → Finset (Set (Space (n + 1))) :=
    fun C => if h : C ∈ D then cylPieces C (t ⟨C, h⟩) else ∅ with hP
  have hPmem : ∀ (C : Set (Space n)) (hC : C ∈ D), P C = cylPieces C (t ⟨C, hC⟩) := by
    intro C hC
    rw [hP]
    exact dite_eq_left hC
  refine ⟨D.attach.biUnion fun C => P (C : Set (Space n)), ?_⟩
  refine glue_cellPartitions S hcellD hdisjD hcovD ?_ ?_ ?_ ?_ ?_
  · -- each piece is a cell
    intro C hC Q hQ
    rw [hPmem C hC] at hQ
    exact (cylinder_cellPartition S (hIsCell ⟨C, hC⟩) (hcont ⟨C, hC⟩) (hdefG ⟨C, hC⟩)
      (definable_lvlL (S := S) (hdefG ⟨C, hC⟩)) (definable_lvlR (S := S) (hdefG ⟨C, hC⟩))
      (hStrict ⟨C, hC⟩)).1 Q hQ
  · -- the pieces over one cell are pairwise disjoint
    intro C hC Q hQ Q' hQ' hne
    rw [hPmem C hC] at hQ hQ'
    exact (cylinder_cellPartition S (hIsCell ⟨C, hC⟩) (hcont ⟨C, hC⟩) (hdefG ⟨C, hC⟩)
      (definable_lvlL (S := S) (hdefG ⟨C, hC⟩)) (definable_lvlR (S := S) (hdefG ⟨C, hC⟩))
      (hStrict ⟨C, hC⟩)).2.1 Q hQ Q' hQ' hne
  · -- the pieces over one cell cover the cylinder
    intro C hC p hp
    rw [hPmem C hC]
    exact (cylinder_cellPartition S (hIsCell ⟨C, hC⟩) (hcont ⟨C, hC⟩) (hdefG ⟨C, hC⟩)
      (definable_lvlL (S := S) (hdefG ⟨C, hC⟩)) (definable_lvlR (S := S) (hdefG ⟨C, hC⟩))
      (hStrict ⟨C, hC⟩)).2.2 p hp
  · -- each piece lies over its base cell
    intro C hC Q hQ p hp
    rw [hPmem C hC] at hQ
    exact mem_cylPieces_init hQ hp
  · -- the pieces over one cell are adapted to `A`
    intro C hC Q hQ
    rw [hPmem C hC] at hQ
    exact hpartA ⟨C, hC⟩ Q hQ

end
end CountingOMinimal

namespace CountingOMinimal
noncomputable section

variable {S : OMinStructure}

/-! ## 6. The layer description over a point cell, from one-dimensional o-minimality

Over a point cell `C = {x | x 0 = r}` a definable `A ⊆ Space (1+1)` lying over `C` is a
"vertical" copy of the definable set `T = fiber A c₀ ⊆ ℝ`.  One-dimensional o-minimality
(`exists_cut_bdSet`, `partitions_cellsOfCut`) cuts `ℝ` at the boundary of `T`, and the cut
collection is exactly the layered family over the point. -/

/-- `pair a (init x) = a` for a single trailing coordinate. -/
theorem pair_init_space_one {m : ℕ} (a : Space m) (x : Space 1) : pair a (init x) = a := by
  funext i
  show Fin.append a (init x) i = a i
  conv_lhs => rw [show i = Fin.castAdd 0 i from Fin.ext rfl]
  rw [Fin.append_left]

/-- The last coordinate of a point of `Space 1`. -/
theorem lastCoord_space_one {x : Space 1} : lastCoord x = x 0 := by
  rw [lastCoord, show (Fin.last 0 : Fin (0 + 1)) = (0 : Fin 1) from Fin.ext rfl]

/-- `pair a x = snocPt a (x 0)` for a single trailing coordinate. -/
theorem pair_space_one_snoc {m : ℕ} (a : Space m) (x : Space 1) :
    pair a x = snocPt a (x 0) := by
  rw [pair_eq_snocPt_gen (n := 0) a x, pair_init_space_one, lastCoord_space_one]

/-- A point of `Space 1` is determined by its coordinate. -/
theorem space_one_ext {x y : Space 1} (h : x 0 = y 0) : x = y := by
  funext i
  rw [Subsingleton.elim i 0]
  exact h

/-- A point of the point cell `{x | x 0 = r}` is the constant point. -/
theorem eq_const_of_mem_pointCell {r : ℝ} {x : Space 1} (hx : x ∈ {y : Space 1 | y 0 = r}) :
    x = fun _ : Fin 1 => r :=
  space_one_ext (by simpa using hx)

/-- **The layer description over a point cell.**  If the definable set `A ⊆ ℝ²` lies over the
point cell `C = {x | x 0 = r}`, then `A` admits a layer description over `C` by the constant
level functions given by the cut of `ℝ` at the boundary of its fibre.

This is the `n = 1`, dimension `0` half of the analytic input of the induction step, and it uses
one-variable o-minimality only (`exists_cut_bdSet`, `partitions_cellsOfCut`). -/
theorem hasLayerDescr_of_pointCell {r : ℝ} {A : Set (Space (1 + 1))}
    (hA : S.Definable (1 + 1) A)
    (_hsub : ∀ p ∈ A, init p ∈ {x : Space 1 | x 0 = r}) :
    HasLayerDescr S {x : Space 1 | x 0 = r} A := by
  classical
  -- one-dimensional o-minimality at the fibre over the point cell
  obtain ⟨k, a, ha, hbd⟩ := exists_cut_bdSet S (lemma_3_1_vi_proof S hA (fun _ : Fin 1 => r))
  have hpart : Partitions (cellsOfCut a) (fiber A (fun _ : Fin 1 => r)) :=
    partitions_cellsOfCut ha hbd
  -- the graph pieces are the vertical singletons
  have hgraph : ∀ i, cylGraph {x : Space 1 | x 0 = r} (fun i _ => a i) i
      = {snocPt (fun _ : Fin 1 => r) (a i)} := by
    intro i
    ext p
    constructor
    · rintro ⟨hin, hlast⟩
      rw [← snocPt_init_lastCoord p, eq_const_of_mem_pointCell hin,
        show lastCoord p = a i from hlast]
      exact rfl
    · intro hp
      rw [mem_singleton_iff] at hp
      subst hp
      exact ⟨rfl, by simp⟩
  -- membership along the vertical line
  have hkey : ∀ s : ℝ, snocPt (fun _ : Fin 1 => r) s ∈ A ↔
      (fun _ : Fin 1 => s) ∈ fiber A (fun _ : Fin 1 => r) := by
    intro s
    rw [mem_fiber, pair_space_one_snoc]
  -- the cut members are members of the cut collection
  have hcutPt_mem : ∀ i, cutPt a i ∈ cellsOfCut a := by
    intro i
    rw [cellsOfCut_eq]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hcutIvl_mem : ∀ j, cutIvl a j ∈ cellsOfCut a := by
    intro j
    rw [cellsOfCut_eq]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  refine ⟨k, fun i _ => a i, fun _ => continuousOn_const, ?_, ?_, ?_⟩
  · intro i
    rw [hgraph i]
    exact definable_singleton S _
  · intro x _
    exact ha
  · intro Q hQ
    rcases mem_cylPieces.mp hQ with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · -- the graph of the `i`-th level
      rw [hgraph i]
      have hmem : (fun _ : Fin 1 => a i) ∈ cutPt a i := by simp [cutPt]
      rcases hpart _ (hcutPt_mem i) with hsub' | hdisj'
      · left
        rintro p hp
        rw [mem_singleton_iff] at hp
        subst hp
        exact (hkey (a i)).mpr (hsub' hmem)
      · right
        rw [Set.disjoint_left]
        rintro p hp hpA
        rw [mem_singleton_iff] at hp
        subst hp
        exact Set.disjoint_left.mp hdisj' hmem ((hkey (a i)).mp hpA)
    · -- the region over the `j`-th gap
      have hcyl : ∀ p : Space (1 + 1), p ∈ cylRegion {x : Space 1 | x 0 = r} (fun i _ => a i) j →
          lastCoord p ∈ gapSetBC a j := fun p hp => hp.2
      rcases hpart _ (hcutIvl_mem j) with hsub' | hdisj'
      · left
        rintro p hp
        have hfib : (fun _ : Fin 1 => lastCoord p) ∈ fiber A (fun _ : Fin 1 => r) :=
          hsub' (hcyl p hp)
        have hmemA : snocPt (fun _ : Fin 1 => r) (lastCoord p) ∈ A :=
          (hkey (lastCoord p)).mpr hfib
        have hpe : p = snocPt (fun _ : Fin 1 => r) (lastCoord p) := by
          conv_lhs => rw [← snocPt_init_lastCoord p]
          rw [eq_const_of_mem_pointCell hp.1]
        rwa [← hpe] at hmemA
      · right
        rw [Set.disjoint_left]
        rintro p hp hpA
        have hpe : p = snocPt (fun _ : Fin 1 => r) (lastCoord p) := by
          conv_lhs => rw [← snocPt_init_lastCoord p]
          rw [eq_const_of_mem_pointCell hp.1]
        exact Set.disjoint_left.mp hdisj' (hcyl p hp) ((hkey (lastCoord p)).mp (hpe ▸ hpA))

end
end CountingOMinimal

namespace CountingOMinimal
noncomputable section

variable {S : OMinStructure}

/-! ## 7. Theorem 3.6 at `n = 2`, and the general assembly

`IntervalLayer` is the layer description for an interval base cell: the one remaining analytic
input for `n = 2` (the point case is `hasLayerDescr_of_pointCell`).  `theorem36_two_of_intervalLayer`
is Theorem 3.6 at `n = 2` from that input alone; `theorem36Hypothesis_of_layer` is the general
assembly, Theorem 3.6 in all dimensions from the layer description in all dimensions. -/

/-- **WARNING: this statement is FALSE**, for every o-minimal structure — see
`CountingOMinimal/Section3/LayerConst.lean`, `not_intervalLayer`.  A layer description over one
whole cell forces the fibre cardinality to be *constant* there
(`fibCard_eq_of_hasLayerDescr`), which fails for `{y = 0} ∪ {y = 1}` on one half of the base and
`{y = 0} ∪ {y = -1}` on the other: the count stays `2` but the two levels cannot be ordered and
continuous at once.  The theorems below that take `IntervalLayer` as a hypothesis are therefore
vacuously true; the correct hypothesis is the layer description over each cell of a *finite
partition* of the base (`FibreDecompositionGap` in `Section3/Theorem36Induction.lean`, and
`LayerConst`'s repaired form), which does imply `u1`
(`exists_fibCard_le_of_hasLayerDescr`).  Kept as stated because the reduction below is the correct
implication from a finite partition; only this single-cell specialisation is empty. -/
def IntervalLayer (S : OMinStructure) : Prop :=
  ∀ (l u : EReal) (hlu : l < u) (A : Set (Space (1 + 1))), S.Definable (1 + 1) A →
    (∀ p ∈ A, init p ∈ eivl l u) → HasLayerDescr S (eivl l u) A

/-- The layer description over every cell of `Space 1`: point cells are discharged by
`hasLayerDescr_of_pointCell`, interval cells are the hypothesis `IntervalLayer`. -/
theorem hasLayerDescr_of_isCell_one (hint : IntervalLayer S) {C : Set (Space 1)} {d : ℕ}
    (hd : IsCell S 1 C d) (A : Set (Space (1 + 1))) (hA : S.Definable (1 + 1) A)
    (hsub : ∀ p ∈ A, init p ∈ C) : HasLayerDescr S C A := by
  rcases isCell_one_cases hd with ⟨r, rfl⟩ | ⟨l, u, hlu, rfl⟩
  · exact hasLayerDescr_of_pointCell hA hsub
  · exact hint l u hlu A hA hsub

/-- **Theorem 3.6 at `n = 2`**, from the `n = 1` base case (`theorem36_one`) and the layer
description over interval cells. -/
theorem theorem36_two_of_intervalLayer (hint : IntervalLayer S) :
    ∀ (A : Set (Space 2)), S.Definable 2 A →
      ∃ D : Finset (Set (Space 2)), IsCellPartitionAdapted S 2 D A :=
  fun A hA =>
    exists_isCellPartitionAdapted_succ (S := S) (n := 1) (A := A) (hA := hA)
      (hbase := fun A' hA' => theorem36_one S hA')
      (hlayer := fun C d hd _ A hA hsub _ => hasLayerDescr_of_isCell_one hint hd A hA hsub)

/-- **Theorem 3.6 in every dimension**, from the layer description in every dimension.  The
induction runs over the dimension: `n = 1` is `theorem36_one`, and `n+1` is
`exists_isCellPartitionAdapted_succ` applied to the hypothesis at `n`. -/
theorem theorem36Hypothesis_of_layer
    (hlayer : ∀ (n : ℕ) (C : Set (Space n)) (d : ℕ), IsCell S n C d →
      ∀ (A : Set (Space (n + 1))), S.Definable (n + 1) A → (∀ p ∈ A, init p ∈ C) →
        HasLayerDescr S C A) :
    Theorem36Hypothesis S := by
  intro n
  induction n with
  | zero =>
    intro hn
    exact absurd hn (Nat.lt_irrefl 0)
  | succ m ih =>
    intro _ A hA
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      exact theorem36_one S hA
    · exact exists_isCellPartitionAdapted_succ (S := S) (n := m) (A := A) (hA := hA)
        (hbase := fun A' hA' => ih hm A' hA')
        (hlayer := fun C d hd _ A hA hsub _ => hlayer m C d hd A hA hsub)


/-! ## 9. The mechanism, sharpened: a layer description bounds the component count

The second half of the uniformity mechanism of the paper.  A layer description over a base cell
`C` is *literally* a finite list of pieces whose fibres at `x ∈ C` are nonempty and connected
(a point for a graph piece, an open interval for a region piece), and each piece is inside `A` or
away from it.  Hence the number of connected components of the fibre `A_x` is at most the number
of pieces — the same number for every `x ∈ C`.  Uniformity therefore comes from the *finiteness
of the decomposition*, not from a numerical bound on any fibre.

Consequently `IntervalLayer` (the remaining input at `n = 2`) is at least as strong as the
component bound of Corollary 3.13 over an interval base: it cannot be obtained without it. -/

/-- **A layer description bounds the connected components of the fibres**, uniformly on the
base cell. -/
theorem component_bound_of_layerDescr {n d : ℕ} {C : Set (Space n)}
    {A : Set (Space (n + 1))} (hC : IsCell S n C d) (h : HasLayerDescr S C A) :
    ∃ M : ℕ, ∀ x ∈ C,
      ENat.card (ConnectedComponents ↥(fiber A x)) ≤ (M : ENat) := by
  classical
  obtain ⟨k, t, hcont, hdefG, ht, hpart⟩ := h
  refine ⟨(cylPieces C t).card, fun x hx => ?_⟩
  have hcyl := cylinder_cellPartition S hC hcont hdefG (definable_lvlL (S := S) hdefG)
    (definable_lvlR (S := S) hdefG) ht
  refine ENat.card_connectedComponents_le_card_of_preconnected_cover (cylPieces C t)
    (fun Q => fiber Q x) ?_ ?_ ?_
  · -- the pieces cover the fibre
    intro p hp
    rw [mem_fiber] at hp
    obtain ⟨Q, hQ, hpQ⟩ := cylPieces_cover ht (p := pair x p) (by rw [init_pair_one]; exact hx)
    exact Set.mem_iUnion₂.mpr ⟨Q, hQ, by rw [mem_fiber]; exact hpQ⟩
  · -- each piece is inside `A` or away from it, fibre-wise
    intro Q hQ
    rcases hpart Q hQ with hsub | hdis
    · exact Or.inl fun u hu => by rw [mem_fiber]; exact hsub (by rwa [mem_fiber] at hu)
    · refine Or.inr (Set.disjoint_left.mpr fun u hu hu' => ?_)
      exact Set.disjoint_left.mp hdis (by rwa [mem_fiber] at hu) (by rwa [mem_fiber] at hu')
  · -- and each fibre of a piece is preconnected
    intro Q hQ
    exact isPreconnected_fiber_isCell (S := S) (hcyl.1 Q hQ).choose_spec x

/-! ## 10. Two assembly interfaces

`hasLayerDescr_of_disjoint` supplies the trivial layer description over a base cell that carries no
point of `A` (needed because the induction step decomposes the *whole* base, including the cells
outside the projection of `A`).  `hasLayerDescr_of_continuousLevels` is the last mile of any
extraction: continuous definable level functions that cover every fibre, with a membership
decision that is constant along the base cell, *are* a layer description. -/

/-- The empty level list describes a set that meets the cylinder over `C` in nothing. -/
theorem hasLayerDescr_of_disjoint {n : ℕ} {C : Set (Space n)} {A : Set (Space (n + 1))}
    (hdis : ∀ p ∈ A, init p ∉ C) : HasLayerDescr S C A := by
  classical
  refine ⟨0, fun i => Fin.elim0 i, ?_, ?_, ?_, ?_⟩
  · intro i; exact Fin.elim0 i
  · intro i; exact Fin.elim0 i
  · intro x _ i
    exact Fin.elim0 i
  · intro Q hQ
    rcases mem_cylPieces.mp hQ with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact absurd i.isLt (by omega)
    · refine Or.inr (Set.disjoint_left.mpr ?_)
      rintro p hpQ hpA
      exact hdis p hpA hpQ.1

/-- **The last mile of the extraction.**  If finitely many continuous definable level functions
`t i` strictly increase at each point of the base cell `C`, cover every fibre `A_x` (`A_x` is
contained in the set of their values), and each of their graphs is either entirely inside `A` or
entirely outside it, then they are a layer description of `A` over `C`.

The two remaining pieces of any extraction are therefore combinatorial: producing the levels
(the uniformity half) and refining `C` until the membership decision is constant. -/
theorem hasLayerDescr_of_continuousLevels {n k : ℕ} {C : Set (Space n)}
    {A : Set (Space (n + 1))} {t : Fin k → Space n → ℝ}
    (hcont : ∀ i, ContinuousOn (t i) C)
    (hdefG : ∀ i, S.Definable (n + 1) (cylGraph C t i))
    (hstrict : ∀ x ∈ C, StrictMono fun i => t i x)
    (hcover : ∀ x ∈ C, ∀ u : Space 1, pair x u ∈ A → ∃ i, u 0 = t i x)
    (hdec : ∀ i, (∀ x ∈ C, pair x (fun _ => t i x) ∈ A) ∨
      (∀ x ∈ C, pair x (fun _ => t i x) ∉ A)) :
    HasLayerDescr S C A := by
  classical
  refine ⟨k, t, hcont, hdefG, hstrict, ?_⟩
  intro Q hQ
  rcases mem_cylPieces.mp hQ with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · -- a graph piece: decided by the membership hypothesis
    rcases hdec i with h | h
    · refine Or.inl ?_
      rintro p hp
      obtain ⟨hxC, hlast⟩ := hp
      have hp_eq : p = pair (init p) (fun _ : Fin 1 => t i (init p)) := by
        conv_lhs => rw [← snocPt_init_lastCoord p]
        rw [hlast, pair_space_one_snoc]
      rw [hp_eq]
      exact h (init p) hxC
    · refine Or.inr (Set.disjoint_left.mpr ?_)
      rintro p ⟨hxC, hlast⟩ hpA
      have hp_eq : p = pair (init p) (fun _ : Fin 1 => t i (init p)) := by
        conv_lhs => rw [← snocPt_init_lastCoord p]
        rw [hlast, pair_space_one_snoc]
      exact h (init p) hxC (hp_eq ▸ hpA)
  · -- a region piece: it contains no level value, hence no point of the fibre
    refine Or.inr (Set.disjoint_left.mpr ?_)
    rintro p ⟨hxC, hgap⟩ hpA
    have hp_eq : p = pair (init p) (fun _ : Fin 1 => lastCoord p) := by
      conv_lhs => rw [← snocPt_init_lastCoord p]
      rw [pair_space_one_snoc]
    obtain ⟨i, hi⟩ := hcover (init p) hxC (fun _ : Fin 1 => lastCoord p) (hp_eq ▸ hpA)
    have hnot : lastCoord p ∉ Set.range (fun i => t i (init p)) :=
      ((mem_gapSet_iff (hstrict (init p) hxC)).mp hgap).1
    exact hnot ⟨i, hi.symm⟩

/-! ## 11. The induction step, refinement form

Any extraction of level functions from the one-variable monotonicity theorem produces them only
*piecewise* on the base cell: `exists_breakpoints` gives continuity on the subintervals between
finitely many breakpoints.  The step must therefore be allowed to refine the base cell first.
This is the form the analytic engine feeds. -/

/-- A layer description of `A ∩ (cylinder over C)` over a cell `C' ⊆ C` is a layer description
of `A` over `C'`. -/
theorem HasLayerDescr.of_inter_cyl {n : ℕ} {C C' : Set (Space n)} {A : Set (Space (n + 1))}
    (hC' : C' ⊆ C) (h : HasLayerDescr S C' (A ∩ {p : Space (n + 1) | init p ∈ C})) :
    HasLayerDescr S C' A := by
  obtain ⟨k, t, hcont, hdefG, hstrict, hadapt⟩ := h
  refine ⟨k, t, hcont, hdefG, hstrict, fun Q hQ => ?_⟩
  have hQcyl : Q ⊆ {p : Space (n + 1) | init p ∈ C'} := mem_cylPieces_init hQ
  rcases hadapt Q hQ with hsub | hdis
  · exact Or.inl fun p hp => (hsub hp).1
  · refine Or.inr (Set.disjoint_left.mpr ?_)
    rintro p hpQ hpA
    exact Set.disjoint_left.mp hdis hpQ ⟨hpA, hC' (hQcyl hpQ)⟩

/-- **The induction step of Theorem 3.6, refinement form.**  Cell decomposition in `Space n`, and
over each cell of `Space n` a *refinement* into finitely many cells each carrying a layer
description, give cell decomposition in `Space (n+1)`. -/
theorem exists_isCellPartitionAdapted_succ_refine {n : ℕ}
    (hbase : ∀ (A' : Set (Space n)), S.Definable n A' →
      ∃ D : Finset (Set (Space n)), IsCellPartitionAdapted S n D A')
    {A : Set (Space (n + 1))} (hA : S.Definable (n + 1) A)
    (hlayer : ∀ (C : Set (Space n)) (d : ℕ), IsCell S n C d →
      (C ⊆ {x : Space n | ∃ t : ℝ, snocPt x t ∈ A} ∨
        Disjoint C {x : Space n | ∃ t : ℝ, snocPt x t ∈ A}) →
      ∀ (A' : Set (Space (n + 1))),
      S.Definable (n + 1) A' → (∀ p ∈ A', init p ∈ C) → A' ⊆ A →
      ∃ Dc : Finset (Set (Space n)),
        (∀ C' ∈ Dc, ∃ d', IsCell S n C' d') ∧
        (∀ C' ∈ Dc, ∀ C'' ∈ Dc, C' ≠ C'' → Disjoint C' C'') ∧
        (∀ C' ∈ Dc, C' ⊆ C) ∧
        (∀ x ∈ C, ∃ C' ∈ Dc, x ∈ C') ∧
        (∀ C' ∈ Dc, HasLayerDescr S C' A')) :
    ∃ D : Finset (Set (Space (n + 1))), IsCellPartitionAdapted S (n + 1) D A := by
  classical
  have hproj : S.Definable n {x : Space n | ∃ t : ℝ, snocPt x t ∈ A} := S.definable_proj n hA
  obtain ⟨D, hcellD, hdisjD, hcovD, hpartD⟩ := hbase _ hproj
  -- the refinement of each base cell, with descriptions of `A` over the refined cells
  have hex1 : ∀ C : {C // C ∈ D}, ∃ Dc : Finset (Set (Space n)),
      (∀ C' ∈ Dc, ∃ d', IsCell S n C' d') ∧
      (∀ C' ∈ Dc, ∀ C'' ∈ Dc, C' ≠ C'' → Disjoint C' C'') ∧
      (∀ C' ∈ Dc, C' ⊆ (C : Set (Space n))) ∧
      (∀ x ∈ (C : Set (Space n)), ∃ C' ∈ Dc, x ∈ C') ∧
      (∀ C' ∈ Dc, HasLayerDescr S C' A) := by
    rintro ⟨C, hC⟩
    obtain ⟨d, hd⟩ := hcellD C hC
    have hCy : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ C} :=
      definable_cylinder (S := S) (IsCell.definable S hd)
    have hAC : S.Definable (n + 1) (A ∩ {p : Space (n + 1) | init p ∈ C}) :=
      definable_inter' (S := S) hA hCy
    have hsub : ∀ p ∈ A ∩ {p : Space (n + 1) | init p ∈ C}, init p ∈ C := fun p hp => hp.2
    obtain ⟨Dc, h1, h2, h3, h4, h5⟩ :=
      hlayer C d hd (hpartD C hC) _ hAC hsub (fun p hp => hp.1)
    exact ⟨Dc, h1, h2, h3, h4, fun C' hC' => (h5 C' hC').of_inter_cyl (h3 C' hC')⟩
  choose Dc hcellDc hdisjDc hsubDc hcovDc hdescDc using hex1
  -- the layer data of each refined cell
  have hex2 : ∀ p : (C : {C // C ∈ D}) × {C' // C' ∈ Dc C},
      ∃ (kk : ℕ) (t : Fin kk → Space n → ℝ),
        (∀ i, ContinuousOn (t i) (p.2 : Set (Space n))) ∧
        (∀ i, S.Definable (n + 1) (cylGraph (p.2 : Set (Space n)) t i)) ∧
        (∀ x ∈ (p.2 : Set (Space n)), StrictMono fun i => t i x) ∧
        (∀ Q ∈ cylPieces (p.2 : Set (Space n)) t, Q ⊆ A ∨ Disjoint Q A) := by
    rintro ⟨C, C'⟩
    exact hdescDc C C'.1 C'.2
  choose kk tk hcontk hdefGk hstrictk hadaptk using hex2
  -- the pieces of the cylinder over each refined cell are cells, disjoint, and cover
  have key : ∀ (C : Set (Space n)) (hC : C ∈ D) (C' : Set (Space n)) (hC' : C' ∈ Dc ⟨C, hC⟩),
      (∀ Q ∈ cylPieces C' (tk ⟨⟨C, hC⟩, ⟨C', hC'⟩⟩), ∃ d', IsCell S (n + 1) Q d') ∧
      (∀ Q ∈ cylPieces C' (tk ⟨⟨C, hC⟩, ⟨C', hC'⟩⟩),
        ∀ Q' ∈ cylPieces C' (tk ⟨⟨C, hC⟩, ⟨C', hC'⟩⟩), Q ≠ Q' → Disjoint Q Q') ∧
      (∀ p : Space (n + 1), init p ∈ C' →
        ∃ Q ∈ cylPieces C' (tk ⟨⟨C, hC⟩, ⟨C', hC'⟩⟩), p ∈ Q) := by
    intro C hC C' hC'
    obtain ⟨d', hd'⟩ := hcellDc ⟨C, hC⟩ C' hC'
    exact cylinder_cellPartition S hd' (hcontk ⟨⟨C, hC⟩, ⟨C', hC'⟩⟩) (hdefGk ⟨⟨C, hC⟩, ⟨C', hC'⟩⟩)
      (definable_lvlL (S := S) (hdefGk ⟨⟨C, hC⟩, ⟨C', hC'⟩⟩))
      (definable_lvlR (S := S) (hdefGk ⟨⟨C, hC⟩, ⟨C', hC'⟩⟩))
      (hstrictk ⟨⟨C, hC⟩, ⟨C', hC'⟩⟩)
  set P : Set (Space n) → Finset (Set (Space (n + 1))) :=
    fun C => if h : C ∈ D then
      (Dc ⟨C, h⟩).attach.biUnion (fun C' => cylPieces (C' : Set (Space n)) (tk ⟨⟨C, h⟩, C'⟩))
      else ∅ with hP
  have hPmem : ∀ (C : Set (Space n)) (hC : C ∈ D),
      P C = (Dc ⟨C, hC⟩).attach.biUnion
        (fun C' => cylPieces (C' : Set (Space n)) (tk ⟨⟨C, hC⟩, C'⟩)) := by
    intro C hC
    rw [hP]
    exact dite_eq_left hC
  refine ⟨D.attach.biUnion fun C => P (C : Set (Space n)), ?_⟩
  refine glue_cellPartitions S hcellD hdisjD hcovD ?_ ?_ ?_ ?_ ?_
  · -- each piece is a cell
    intro C hC Q hQ
    rw [hPmem C hC] at hQ
    obtain ⟨C', hC'mem, hQC'⟩ := Finset.mem_biUnion.mp hQ
    exact (key C hC C'.1 C'.2).1 Q hQC'
  · -- the pieces over one base cell are pairwise disjoint
    intro C hC Q hQ Q' hQ' hne
    rw [hPmem C hC] at hQ hQ'
    obtain ⟨C', -, hQC'⟩ := Finset.mem_biUnion.mp hQ
    obtain ⟨C'', -, hQ''⟩ := Finset.mem_biUnion.mp hQ'
    rcases eq_or_ne C' C'' with heq | hne'
    · rw [heq] at hQC'
      exact (key C hC C''.1 C''.2).2.1 Q hQC' Q' hQ'' hne
    · refine Set.disjoint_left.mpr ?_
      rintro q hq hq'
      exact Set.disjoint_left.mp
        (hdisjDc ⟨C, hC⟩ C'.1 C'.2 C''.1 C''.2 (fun h => hne' (Subtype.ext h)))
        (mem_cylPieces_init hQC' hq) (mem_cylPieces_init hQ'' hq')
  · -- the pieces cover the cylinder over each base cell
    intro C hC p hp
    rw [hPmem C hC]
    obtain ⟨C', hC'mem, hpC'⟩ := hcovDc ⟨C, hC⟩ (init p) hp
    obtain ⟨Q, hQ, hpQ⟩ := (key C hC C' hC'mem).2.2 p hpC'
    exact ⟨Q, Finset.mem_biUnion.mpr ⟨⟨C', hC'mem⟩, Finset.mem_attach _ _, hQ⟩, hpQ⟩
  · -- each piece lies over its base cell
    intro C hC Q hQ p hp
    rw [hPmem C hC] at hQ
    obtain ⟨C', -, hQC'⟩ := Finset.mem_biUnion.mp hQ
    exact hsubDc ⟨C, hC⟩ C'.1 C'.2 (mem_cylPieces_init hQC' hp)
  · -- the pieces are adapted to `A`
    intro C hC Q hQ
    rw [hPmem C hC] at hQ
    obtain ⟨C', -, hQC'⟩ := Finset.mem_biUnion.mp hQ
    exact hadaptk ⟨⟨C, hC⟩, C'⟩ Q hQC'

/-! ## 12. The exact residue: the extraction target, and `n = 2` from it

`IntervalExtraction` is the analytic content of the induction step at `n = 1` in the form the
step actually consumes: a refinement of the base cell into finitely many cells, each carrying a
layer description.  It is strictly weaker than `IntervalLayer` (the description is allowed to
depend on the refined cell), and everything after it is verified:
`exists_isCellPartitionAdapted_succ_refine` turns it into a cell partition of `ℝ²`, with
`hasLayerDescr_of_continuousLevels` supplying each description from continuous level data and
`hasLayerDescr_of_disjoint` the cells off `π(A)`. -/
def IntervalExtraction (S : OMinStructure) : Prop :=
  ∀ (C : Set (Space 1)) (d : ℕ), IsCell S 1 C d → ∀ (A : Set (Space (1 + 1))),
    S.Definable (1 + 1) A → (∀ p ∈ A, init p ∈ C) →
    ∃ Dc : Finset (Set (Space 1)),
      (∀ C' ∈ Dc, ∃ d', IsCell S 1 C' d') ∧
      (∀ C' ∈ Dc, ∀ C'' ∈ Dc, C' ≠ C'' → Disjoint C' C'') ∧
      (∀ C' ∈ Dc, C' ⊆ C) ∧
      (∀ x ∈ C, ∃ C' ∈ Dc, x ∈ C') ∧
      (∀ C' ∈ Dc, HasLayerDescr S C' A)

/-- The extraction target is weaker than the layer description over the whole cell. -/
theorem intervalExtraction_of_intervalLayer (h : IntervalLayer S) : IntervalExtraction S := by
  intro C d hd A hA hsub
  exact ⟨{C}, fun C' hC' => by
      rw [Finset.mem_singleton] at hC'
      rw [hC']; exact ⟨d, hd⟩,
    fun C' hC' C'' hC'' hne => by
      rw [Finset.mem_singleton] at hC' hC''
      exact absurd (hC'.trans hC''.symm) hne,
    fun C' hC' => by rw [Finset.mem_singleton] at hC'; rw [hC'],
    fun x hx => ⟨C, Finset.mem_singleton_self C, hx⟩,
    fun C' hC' => by
      rw [Finset.mem_singleton] at hC'
      rw [hC']
      exact hasLayerDescr_of_isCell_one h hd A hA hsub⟩

/-- **Theorem 3.6 at `n = 2` from the extraction target.** -/
theorem theorem36_two_of_extraction (hext : IntervalExtraction S) :
    ∀ (A : Set (Space 2)), S.Definable 2 A →
      ∃ D : Finset (Set (Space 2)), IsCellPartitionAdapted S 2 D A :=
  fun A hA =>
    exists_isCellPartitionAdapted_succ_refine (S := S) (n := 1) (A := A) (hA := hA)
      (hbase := fun A' hA' => theorem36_one S hA')
      (hlayer := fun C d hd _ A hA hsub _ => hext C d hd A hA hsub)

/-! ## 13. An unconditional instance: `n = 2` with finite projection

If the projection `π(A) ⊆ ℝ` of `A ⊆ ℝ²` is finite, then every cell of a decomposition of the base
that meets `π(A)` is a single point (a cell contained in a finite set is a point, since a
nondegenerate interval cell is infinite), and the cells disjoint from `π(A)` carry no point of `A`.
The layer description is then available on both kinds of cell — the point case by
`hasLayerDescr_of_pointCell`, the disjoint case by `hasLayerDescr_of_disjoint` — so the induction
step applies with no uniform-finiteness input at all.

This is the first unconditional instance of Theorem 3.6 at `n = 2` beyond the base case: it is the
`0`-dimensional-base case of the induction, proved end to end through the engine. -/

/-- A cell of `Space 1` contained in a finite set is a point. -/
theorem cell_one_point_of_subset_finite {C : Set (Space 1)} {d : ℕ} (hd : IsCell S 1 C d)
    {F : Set (Space 1)} (hF : F.Finite) (hCF : C ⊆ F) :
    ∃ r : ℝ, C = {x : Space 1 | x 0 = r} := by
  rcases isCell_one_cases hd with ⟨r, hr⟩ | ⟨l, u, hlu, hr⟩
  · exact ⟨r, hr⟩
  · exfalso
    rw [hr] at hCF
    have hfin : (eivl l u).Finite := hF.subset hCF
    have himg : (fun x : Space 1 => x 0) '' (eivl l u)
        = {t : ℝ | l < (t : EReal) ∧ (t : EReal) < u} := by
      ext t
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro ht
        exact ⟨fun _ => t, ht, rfl⟩
    have h2 : ((fun x : Space 1 => x 0) '' (eivl l u)).Finite := hfin.image _
    rw [himg] at h2
    exact infinite_fiber_EReal hlu h2

/-- **Theorem 3.6 at `n = 2` when the projection of `A` is finite**, unconditionally. -/
theorem theorem36_two_of_finite_projection {A : Set (Space 2)} (hA : S.Definable 2 A)
    (hfin : {x : Space 1 | ∃ t : ℝ, snocPt x t ∈ A}.Finite) :
    ∃ D : Finset (Set (Space 2)), IsCellPartitionAdapted S 2 D A := by
  classical
  refine exists_isCellPartitionAdapted_succ (S := S) (n := 1) (A := A) (hA := hA)
    (hbase := fun A' hA' => theorem36_one S hA') (hlayer := ?_)
  intro C d hd hpart A' hA' hsub hA'sub
  rcases hpart with hCsub | hCdis
  · -- a base cell inside the projection is a point
    obtain ⟨r, hr⟩ := cell_one_point_of_subset_finite hd hfin hCsub
    rw [hr] at hsub ⊢
    exact hasLayerDescr_of_pointCell hA' hsub
  · -- a base cell disjoint from the projection carries no point of `A`
    refine hasLayerDescr_of_disjoint (S := S) (C := C) ?_
    intro p hp
    have hmem : init p ∈ {x : Space 1 | ∃ t : ℝ, snocPt x t ∈ A} :=
      ⟨lastCoord p, by rw [snocPt_init_lastCoord]; exact hA'sub hp⟩
    intro hc
    exact Set.disjoint_left.mp hCdis hc hmem

/-! ## 14. Sorting the level functions

The enumeration of a fibre (definable choice, `Prop314`) produces finitely many definable functions
whose values cover each fibre, but in no particular order.  The layer description needs them
*strictly increasing* at each point of the base cell.  Once the comparison pattern
`e i x < e j x` is constant in `x` — which a refinement of the base cell by the finitely many
definable sets `{x : e i x < e j x}` achieves — the sorting is purely combinatorial: rank the
functions by the number of their fellows below them at a fixed sample point `x₀`, and enumerate the
attained ranks increasingly. -/

/-- **Sorting finitely many level functions.**  Given `e : Fin N → X → ℝ` and a sample point `x₀`,
there are `k` functions `t 0, …, t (k-1)`, each one of the `e i`, such that wherever the comparison
pattern of the `e i` agrees with the pattern at `x₀`, the `t m` are strictly increasing and their
values are exactly the values of the `e i`. -/
theorem exists_strictMono_levels {X : Type*} {N : ℕ} (e : Fin N → X → ℝ) (x₀ : X) :
    ∃ (k : ℕ) (σ : Fin k → Fin N),
      (∀ x : X, (∀ i j : Fin N, (e i x < e j x ↔ e i x₀ < e j x₀)) →
        StrictMono fun m => e (σ m) x) ∧
      (∀ x : X, (∀ i j : Fin N, (e i x < e j x ↔ e i x₀ < e j x₀)) →
        ∀ i : Fin N, ∃ m, e i x = e (σ m) x) := by
  classical
  -- the rank of `i`: how many functions lie strictly below `e i` at the sample point
  set r : Fin N → ℕ := fun i => (Finset.univ.filter (fun j => e j x₀ < e i x₀)).card with hr
  have hmono : ∀ i j : Fin N, e i x₀ < e j x₀ → r i < r j := by
    intro i j hij
    have hsub : (Finset.univ.filter (fun k => e k x₀ < e i x₀)) ⊂
        (Finset.univ.filter (fun k => e k x₀ < e j x₀)) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact lt_trans hk hij
      · intro heq
        have hmem : i ∈ Finset.univ.filter (fun k => e k x₀ < e j x₀) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hij
        rw [← heq] at hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact absurd hmem (lt_irrefl _)
    exact Finset.card_lt_card hsub
  have hlt_iff : ∀ i j : Fin N, (r i < r j ↔ e i x₀ < e j x₀) := by
    intro i j
    refine ⟨?_, hmono i j⟩
    intro h
    rcases lt_trichotomy (e i x₀) (e j x₀) with h' | h' | h'
    · exact h'
    · exfalso
      have heq : r i = r j := by simp only [hr, h']
      omega
    · exact absurd (hmono j i h') (by omega)
  -- enumerate the attained ranks increasingly
  set img : Finset ℕ := Finset.univ.image r with himg
  have hsurj : ∀ y ∈ img, ∃ m : Fin img.card, img.orderEmbOfFin rfl m = y := by
    intro y hy
    have h : y ∈ Set.range (img.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hy
    exact h
  have hex : ∀ m : Fin img.card, ∃ i : Fin N, r i = img.orderEmbOfFin rfl m := by
    intro m
    have hm : img.orderEmbOfFin rfl m ∈ img := Finset.orderEmbOfFin_mem img rfl m
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hm
    exact ⟨i, hi⟩
  choose σ hσ using hex
  refine ⟨img.card, σ, ?_, ?_⟩
  · -- strictly increasing wherever the comparison pattern is the one at `x₀`
    intro x hx m m' hmm
    show e (σ m) x < e (σ m') x
    refine (hx (σ m) (σ m')).mpr ?_
    rw [← hlt_iff]
    rw [hσ m, hσ m']
    exact (img.orderEmbOfFin rfl).strictMono hmm
  · -- the values are exactly the values of the `e i`
    intro x hx i
    have hri : r i ∈ img := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    obtain ⟨m, hm⟩ := hsurj (r i) hri
    refine ⟨m, ?_⟩
    have hσr : r (σ m) = r i := by rw [hσ]; exact hm
    have hval : e (σ m) x₀ = e i x₀ := by
      rcases lt_trichotomy (e (σ m) x₀) (e i x₀) with h | h | h
      · exact absurd hσr (ne_of_lt ((hlt_iff (σ m) i).mpr h))
      · exact h
      · exact absurd hσr.symm (ne_of_lt ((hlt_iff i (σ m)).mpr h))
    show e i x = e (σ m) x
    rcases lt_trichotomy (e i x) (e (σ m) x) with h | h | h
    · exact absurd ((hx i (σ m)).mp h) (by rw [hval]; exact lt_irrefl _)
    · exact h
    · exact absurd ((hx (σ m) i).mp h) (by rw [hval]; exact lt_irrefl _)

/-! ## 15. From unordered covering functions to a layer description

The extraction over a base cell produces: finitely many continuous definable functions `e i`
covering each fibre, the comparison pattern of the `e i` constant along the cell (a finite
refinement makes it so), and the membership in `A` of each graph `{(x, e i x)}` constant along the
cell.  This section converts exactly that data into a layer description, using the sorting lemma
`exists_strictMono_levels` and the last-mile lemma `hasLayerDescr_of_continuousLevels`.  With it
the residue of the induction step is only: *refine the base cell and find continuous definable
functions covering each fibre with a constant comparison pattern and constant membership*. -/

/-- **Covering functions with a constant comparison pattern are a layer description.** -/
theorem hasLayerDescr_of_levels {C : Set (Space 1)} {A : Set (Space (1 + 1))} {N : ℕ}
    {e : Fin N → Space 1 → ℝ} {x₀ : Space 1}
    (hcont : ∀ i, ContinuousOn (e i) C)
    (hdefG : ∀ i, S.Definable (1 + 1) (cylGraph C e i))
    (hcover : ∀ x ∈ C, ∀ y : Space 1, pair x y ∈ A → ∃ i, y 0 = e i x)
    (hpat : ∀ x ∈ C, ∀ i j : Fin N, (e i x < e j x ↔ e i x₀ < e j x₀))
    (hdec : ∀ i, (∀ x ∈ C, pair x (fun _ => e i x) ∈ A) ∨
      (∀ x ∈ C, pair x (fun _ => e i x) ∉ A)) :
    HasLayerDescr S C A := by
  classical
  obtain ⟨k, σ, ht_mono, ht_cov⟩ := exists_strictMono_levels e x₀
  have htcont : ∀ m, ContinuousOn (fun x => e (σ m) x) C := fun m => hcont (σ m)
  have htdefG : ∀ m, S.Definable (1 + 1) (cylGraph C (fun m' => e (σ m')) m) :=
    fun m => hdefG (σ m)
  refine hasLayerDescr_of_continuousLevels (S := S) htcont htdefG
    (fun x hx => ht_mono x (hpat x hx)) ?_ ?_
  · -- the levels cover every fibre
    intro x hx y hy
    obtain ⟨i, hi⟩ := hcover x hx y hy
    obtain ⟨m, hm⟩ := ht_cov x (hpat x hx) i
    exact ⟨m, by rw [hi, hm]⟩
  · -- and each level's graph is entirely inside or entirely outside `A`
    intro m
    rcases hdec (σ m) with h | h
    · exact Or.inl fun x hx => h x hx
    · exact Or.inr fun x hx => h x hx

/-! ## 16. The finite-fibre residue, stated in the form the extraction delivers

`FiniteFibreExtraction` is the finite-fibre half of the induction step at `n = 1`, in the exact
form that (i) definable choice (`Prop314`, and m8's `exists_enumeration`) and the one-variable
monotonicity theorem (`exists_breakpoints`) produce: a refinement of the base cell, and on each
piece finitely many continuous definable functions covering every fibre, with the comparison
pattern and the membership of each level constant along the piece.  Everything else is verified:
`hasLayerDescr_of_levels` turns such data into a layer description. -/
def FiniteFibreExtraction (S : OMinStructure) : Prop :=
  ∀ (C : Set (Space 1)) (d : ℕ), IsCell S 1 C d → ∀ (A : Set (Space (1 + 1))),
    S.Definable (1 + 1) A → (∀ p ∈ A, init p ∈ C) →
    ∀ (_hfin : ∀ x ∈ C, (fiber A x).Finite),
    ∃ Dc : Finset (Set (Space 1)),
      (∀ C' ∈ Dc, ∃ d', IsCell S 1 C' d') ∧
      (∀ C' ∈ Dc, ∀ C'' ∈ Dc, C' ≠ C'' → Disjoint C' C'') ∧
      (∀ C' ∈ Dc, C' ⊆ C) ∧
      (∀ x ∈ C, ∃ C' ∈ Dc, x ∈ C') ∧
      (∀ C' ∈ Dc, ∃ (N : ℕ) (x₀ : Space 1) (e : Fin N → Space 1 → ℝ),
        x₀ ∈ C' ∧
        (∀ i, ContinuousOn (e i) C') ∧
        (∀ i, S.Definable (1 + 1) (cylGraph C' e i)) ∧
        (∀ x ∈ C', ∀ y : Space 1, pair x y ∈ A → ∃ i, y 0 = e i x) ∧
        (∀ x ∈ C', ∀ i j : Fin N, (e i x < e j x ↔ e i x₀ < e j x₀)) ∧
        (∀ i, (∀ x ∈ C', pair x (fun _ => e i x) ∈ A) ∨
          (∀ x ∈ C', pair x (fun _ => e i x) ∉ A)))

/-- **The finite-fibre residue gives a layer description on every refined cell.** -/
theorem hasLayerDescr_of_finiteFibreExtraction (hext : FiniteFibreExtraction S)
    {C : Set (Space 1)} {d : ℕ} (hd : IsCell S 1 C d) (A : Set (Space (1 + 1)))
    (hA : S.Definable (1 + 1) A) (hsub : ∀ p ∈ A, init p ∈ C)
    (hfin : ∀ x ∈ C, (fiber A x).Finite) :
    ∃ Dc : Finset (Set (Space 1)),
      (∀ C' ∈ Dc, ∃ d', IsCell S 1 C' d') ∧
      (∀ C' ∈ Dc, ∀ C'' ∈ Dc, C' ≠ C'' → Disjoint C' C'') ∧
      (∀ C' ∈ Dc, C' ⊆ C) ∧
      (∀ x ∈ C, ∃ C' ∈ Dc, x ∈ C') ∧
      (∀ C' ∈ Dc, HasLayerDescr S C' A) := by
  obtain ⟨Dc, h1, h2, h3, h4, h5⟩ := hext C d hd A hA hsub hfin
  refine ⟨Dc, h1, h2, h3, h4, fun C' hC' => ?_⟩
  obtain ⟨N, x₀, e, -, hcont, hdefG, hcover, hpat, hdec⟩ := h5 C' hC'
  exact hasLayerDescr_of_levels hcont hdefG hcover hpat hdec

/-- **Theorem 3.6 at `n = 2` for finite fibres, from the finite-fibre residue.** -/
theorem theorem36_two_of_finiteFibreExtraction (hext : FiniteFibreExtraction S)
    {A : Set (Space 2)} (hA : S.Definable 2 A)
    (hfin : ∀ x : Space 1, (fiber (m := 1) (n := 1) A x).Finite) :
    ∃ D : Finset (Set (Space 2)), IsCellPartitionAdapted S 2 D A := by
  classical
  refine exists_isCellPartitionAdapted_succ_refine (S := S) (n := 1) (A := A) (hA := hA)
    (hbase := fun A' hA' => theorem36_one S hA') (hlayer := ?_)
  intro C d hd _ A' hA' hsub hA'sub
  refine hasLayerDescr_of_finiteFibreExtraction hext hd A' hA' hsub ?_
  intro x hx
  exact (hfin x).subset (fun p hp => hA'sub hp)

/-! ## 8. Axiom audit -/

#print axioms CountingOMinimal.definable_inter'
#print axioms CountingOMinimal.definable_cylinder
#print axioms CountingOMinimal.HasLayerDescr
#print axioms CountingOMinimal.definable_lvlL
#print axioms CountingOMinimal.definable_lvlR
#print axioms CountingOMinimal.mem_cylPieces_init
#print axioms CountingOMinimal.exists_isCellPartitionAdapted_succ
#print axioms CountingOMinimal.pair_init_space_one
#print axioms CountingOMinimal.lastCoord_space_one
#print axioms CountingOMinimal.pair_space_one_snoc
#print axioms CountingOMinimal.space_one_ext
#print axioms CountingOMinimal.eq_const_of_mem_pointCell
#print axioms CountingOMinimal.hasLayerDescr_of_pointCell
#print axioms CountingOMinimal.IntervalLayer
#print axioms CountingOMinimal.hasLayerDescr_of_isCell_one
#print axioms CountingOMinimal.theorem36_two_of_intervalLayer
#print axioms CountingOMinimal.theorem36Hypothesis_of_layer
#print axioms CountingOMinimal.component_bound_of_layerDescr
#print axioms CountingOMinimal.hasLayerDescr_of_disjoint
#print axioms CountingOMinimal.hasLayerDescr_of_continuousLevels
#print axioms CountingOMinimal.HasLayerDescr.of_inter_cyl
#print axioms CountingOMinimal.exists_isCellPartitionAdapted_succ_refine
#print axioms CountingOMinimal.IntervalExtraction
#print axioms CountingOMinimal.intervalExtraction_of_intervalLayer
#print axioms CountingOMinimal.theorem36_two_of_extraction
#print axioms CountingOMinimal.cell_one_point_of_subset_finite
#print axioms CountingOMinimal.theorem36_two_of_finite_projection
#print axioms CountingOMinimal.exists_strictMono_levels
#print axioms CountingOMinimal.hasLayerDescr_of_levels
#print axioms CountingOMinimal.FiniteFibreExtraction
#print axioms CountingOMinimal.hasLayerDescr_of_finiteFibreExtraction
#print axioms CountingOMinimal.theorem36_two_of_finiteFibreExtraction

end
end CountingOMinimal
