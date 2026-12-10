import CountingOMinimal.Section3.Monotonicity
/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# `IIₙ` (piecewise continuity) for Barroero--Widmer, Theorem 3.6, and the exact fibre gap

Barroero--Widmer, *Counting Lattice Points and O-Minimal Structures*, IMRN 2014, §3.  The cell
decomposition theorem (Theorem 3.6) is proved by a simultaneous induction on the three statements

* `(Iₙ)`  cell decomposition of `ℝⁿ` adapted to finitely many definable sets;
* `(IIₙ)` piecewise continuity: a definable `f : A ⊆ ℝⁿ → ℝ` admits a cell decomposition of `ℝⁿ`
  adapted to `A` on the cells of which `f` is continuous;
* `(Uₙ)`  uniform finiteness for definable families over `ℝⁿ`

(van den Dries, *Tame Topology and O-Minimal Structures*, §3.2; T. Lê Loi, *Lecture 1:
O-minimal structures*, Theorem 2.10).  This file isolates **`(II)`** and the exact step of
`(I)` that `(II)` feeds.

## Contents

* `realFun`, `graphOn_eq_graphF_realFun`, `continuousAt_of_continuousAt_realFun`: reading a
  function on `Space 1 = ℝ¹` as a function on `ℝ`, and transporting continuity back.
* `piecewise_continuous_one`: **`(II₁)`**, in the adapted form the induction needs: for a
  definable `A ⊆ ℝ` and a definable `f : ℝ → ℝ` there is an adapted cell partition `D` of `ℝ`
  (a cut collection) on every member of which `f` is continuous.  The cut is taken at
  `bd A ∪ disc f`; the only use of o-minimality is `finite_discontinuities` (the first half of
  van den Dries 3.1.2) and `bdSet_encard_le_of_definable`.
* `piecewise_continuous_one_family`: the same adapted to a finite family of definable sets at
  once — this is the form the refinement step needs.
* `FibreData`: the **fibre description** of a definable `A ⊆ Space (n+1)` over a base cell
  `C ⊆ Space n`: finitely many continuous definable functions `t 0 < ⋯ < t (k-1)` on `C` whose
  graphs, the regions between consecutive ones and the two unbounded regions partition
  `C × ℝ` into pieces each of which lies inside `A` or is disjoint from `A`.
* `theorem36_succ_of_fibreData`: **the induction step of `(I)`**, reduced to `FibreData` over
  each cell of an adapted decomposition of the base.  Nothing analytic is used: the cells are
  `cylinder_cellPartition` and the gluing is `glue_cellPartitions`.
* `fibreData_empty`, `fibreData_univ`, `fibreData_graph`: the gap is inhabited in the shapes the
  induction actually produces (empty, the whole cylinder, the graph of a continuous definable
  function) — so it is not vacuous.
* `fibreData_of_graphCover`: an *ordered* family of level functions whose graphs cover `A` gives a
  `FibreData`.  This is the interface any solution of the gap has to hit.
* `FibreDecompositionGap`, `theorem36_of_fibreGap`: **Theorem 3.6 follows from the single named
  gap** "every definable `A ⊆ ℝⁿ⁺¹` has a fibre description over every cell of some adapted cell
  partition of the base".  `theorem36` is therefore one statement away, and that statement is
  neither uniform finiteness nor the component bound of Corollary 3.13.
* `preconnected_sign_const`, `exists_ordered_levels`, `definable_lvlL_set`, `definable_lvlR_set`,
  `lvlL_eq_bot/coe`, `lvlR_eq_coe/top`: the topology and combinatorics used to *sort* a finite
  family of continuous definable functions into an ordered level family.
* `fibreData_of_enumeration`: a finite family of functions continuous on a nonempty preconnected
  cell, with definable graphs, **constant coincidence pattern**, and whose values are exactly the
  fibre, gives a `FibreData`.
* `FiniteEnumerationGap`, `fibreData_of_finiteEnumerationGap`,
  `cellPartition_of_finiteEnumerationGap`: the *finite-fibre* case (a point enumeration), and the
  remark that a point enumeration cannot describe interval fibres — so the general gap really is
  about level functions, not about enumerations.

A false statement deliberately *not* made here: "over every given cell `C` every definable `A` has
a `FibreData`".  It fails (see the docstring of `FibreDecompositionGap` for the counterexample); the
base decomposition has to be refined, and bundling it into the gap is what makes the reduction
sound.

No `sorry`, no `axiom`, no `native_decide`, and no theorem of
the statement layer is used.
-/
import CountingOMinimal.Section3.BaseCase36

open Set Function
open scoped Topology

namespace CountingOMinimal

noncomputable section

variable (S : OMinStructure)

/-! ## 1. Functions on `Space 1` read as functions on `ℝ` -/

/-- A function on `Space 1 = ℝ¹`, read as a function on `ℝ`. -/
def realFun (f : Space 1 → ℝ) : ℝ → ℝ := fun t => f (fun _ : Fin 1 => t)

theorem realFun_apply (f : Space 1 → ℝ) (t : ℝ) : realFun f t = f (fun _ : Fin 1 => t) := rfl

/-- The graph of a function on `Space 1` is the graph of the corresponding function on `ℝ`,
in the `graphF` encoding of `Continuity.lean`. -/
theorem init_two (p : Space 2) : init p = (fun _ : Fin 1 => p 0) := by
  funext i
  fin_cases i
  rfl

theorem lastCoord_two (p : Space 2) : lastCoord p = p 1 := rfl

theorem graphF_realFun_eq_graphOn {f : Space 1 → ℝ} : graphF (realFun f) = graphOn f := by
  ext p
  simp only [graphF, graphOn, mem_ofPred_eq, realFun, init_two p, lastCoord_two p]
  exact eq_comm

/-- Continuity of `f : Space 1 → ℝ` at `x` from continuity of `realFun f` at `x 0`. -/
theorem continuousAt_of_continuousAt_realFun {f : Space 1 → ℝ} {x : Space 1}
    (h : ContinuousAt (realFun f) (x 0)) : ContinuousAt f x := by
  have hcomp : ContinuousAt ((realFun f) ∘ (fun y : Space 1 => y 0)) x := by
    refine ContinuousAt.comp (g := realFun f) (f := fun y : Space 1 => y 0) ?_ ?_
    · exact h
    · exact (continuous_apply (0 : Fin 1)).continuousAt
  have heq : ((realFun f) ∘ (fun y : Space 1 => y 0)) = f := by
    funext y
    rw [Function.comp_apply, realFun_apply]
    exact congrArg f (space1_eq y).symm
  rwa [heq] at hcomp

/-- `{x : Space 1 | x 0 ∈ T}` has the same boundary points as `T`. -/
theorem bdSet_realView (T : Set ℝ) : bdSet (realView {x : Space 1 | x 0 ∈ T}) = bdSet T := by
  have h : realView {x : Space 1 | x 0 ∈ T} = T := rfl
  rw [h]

/-! ## 2. `(II₁)`: piecewise continuity in dimension one -/

/-- An open cut interval is open in `Space 1`. -/
theorem isOpen_cutIvl {k : ℕ} (a : Fin k → ℝ) (i : Fin (k + 1)) : IsOpen (cutIvl a i) := by
  have hset : cutIvl a i =
      (fun x : Space 1 => ((x 0 : ℝ) : EReal)) ⁻¹'
        Ioo (decompEndLeft a i) (decompEndRight a i) := rfl
  rw [hset]
  exact isOpen_Ioo.preimage (continuous_coe_real_ereal.comp (continuous_apply 0))

/-- A cut point is a singleton. -/
theorem cutPt_eq_singleton {k : ℕ} (a : Fin k → ℝ) (i : Fin k) :
    cutPt a i = {(fun _ : Fin 1 => a i)} := by
  ext x
  simp only [cutPt, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · intro hx
    funext j
    rw [space1_eq x]
    fin_cases j
    exact hx
  · intro hx
    rw [hx]

/-- **`(II₁)`, sharp form.**  For a definable `A ⊆ ℝ` and a definable `f : ℝ → ℝ`, the cut
collection at `bd A ∪ disc f` is an adapted cell partition of `ℝ` on whose members `f` is
continuous.  The cut points are all the boundary points of `A` *and* all the discontinuities
of `f`, which is exactly the refinement that piecewise continuity performs. -/
theorem exists_cut_continuousOn (S : OMinStructure) {f : Space 1 → ℝ} {A : Set (Space 1)}
    (hA : S.Definable 1 A) (hf : S.Definable 2 (graphOn f)) :
    ∃ (k : ℕ) (a : Fin k → ℝ), StrictMono a ∧ bdSet (realView A) ⊆ Set.range a ∧
      (∀ C ∈ cellsOfCut a, ContinuousOn f C) := by
  classical
  -- the discontinuity set of `f`, as a finite set of reals
  have hf' : S.Definable 2 (graphF (realFun f)) := by
    rw [graphF_realFun_eq_graphOn]; exact hf
  have hdisc : ({t : ℝ | ¬ ContinuousAt (realFun f) t}).Finite :=
    finite_discontinuities S hf'
  -- the boundary of `A`, as a finite set of reals
  have hA' : S.Definable 1 {x : Space 1 | x 0 ∈ realView A} := by
    have hset : {x : Space 1 | x 0 ∈ realView A} = A := by
      ext x
      exact mem_realView
    rw [hset]; exact hA
  obtain ⟨h, hb⟩ := bdSet_encard_le_of_definable S hA'
  have hbdfin : (bdSet (realView A)).Finite := Set.finite_of_encard_le_coe hb
  -- the cut points
  set E : Finset ℝ := hbdfin.toFinset ∪ hdisc.toFinset with hE
  set a : Fin E.card → ℝ := (E.orderEmbOfFin rfl : Fin E.card → ℝ) with ha_def
  have ha : StrictMono a := (E.orderEmbOfFin rfl).strictMono
  have hrange : Set.range a = (E : Set ℝ) := by
    rw [ha_def]
    exact Finset.range_orderEmbOfFin E rfl
  have hsub : bdSet (realView A) ⊆ Set.range a := by
    intro t ht
    rw [hrange]
    have ht' : t ∈ hbdfin.toFinset := hbdfin.mem_toFinset.mpr ht
    exact Finset.mem_coe.mpr (Finset.mem_union.mpr (Or.inl ht'))
  refine ⟨E.card, a, ha, hsub, ?_⟩
  intro C hC
  rcases mem_cellsOfCut.mp hC with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · -- an open cut interval: no cut point is a discontinuity of `f`
    intro x hx
    have hxr : x 0 ∉ Set.range a := ((mem_cutIvl_iff ha).mp hx).1
    have hxE : x 0 ∉ (E : Set ℝ) := by rw [← hrange]; exact hxr
    have hxh : x 0 ∉ hdisc.toFinset := fun hcon =>
      hxE (Finset.mem_coe.mpr (Finset.mem_union.mpr (Or.inr hcon)))
    have hcont : ContinuousAt (realFun f) (x 0) := by
      by_contra hcon
      exact hxh (hdisc.mem_toFinset.mpr hcon)
    exact (continuousAt_of_continuousAt_realFun hcont).continuousWithinAt
  · -- a cut point: a singleton
    rw [cutPt_eq_singleton]
    exact continuousOn_singleton f _

/-- **`(II₁)` in the form the induction consumes**: a cell partition of `ℝ` adapted to a
definable `A ⊆ ℝ` on whose members a definable `f` is continuous. -/
theorem piecewise_continuous_one (S : OMinStructure) {f : Space 1 → ℝ} {A : Set (Space 1)}
    (hA : S.Definable 1 A) (hf : S.Definable 2 (graphOn f)) :
    ∃ D : Finset (Set (Space 1)),
      IsCellPartitionAdapted S 1 D A ∧ ∀ C ∈ D, ContinuousOn f C := by
  obtain ⟨k, a, ha, hsub, hcont⟩ := exists_cut_continuousOn S hA hf
  refine ⟨cellsOfCut a, ⟨?_, cellsOfCut_disjoint ha, cellsOfCut_cover ha,
    partitions_cellsOfCut ha hsub⟩, hcont⟩
  intro C hC
  rcases mem_cellsOfCut.mp hC with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨1, isCell_cutIvl S ha i⟩
  · exact ⟨0, isCell_cutPt S i⟩

/-- **`(II₁)` adapted to a finite family of definable sets**: one cut collection works for all
of them at once.  (The union of finitely many finite boundary sets is finite.) -/
theorem piecewise_continuous_one_family (S : OMinStructure) {ι : Type*} [Fintype ι]
    {f : Space 1 → ℝ} (A : ι → Set (Space 1)) (hA : ∀ i, S.Definable 1 (A i))
    (hf : S.Definable 2 (graphOn f)) :
    ∃ D : Finset (Set (Space 1)),
      (∀ C ∈ D, ∃ d : ℕ, IsCell S 1 C d) ∧
        (∀ C ∈ D, ∀ C' ∈ D, C ≠ C' → Disjoint C C') ∧
          (∀ x : Space 1, ∃ C ∈ D, x ∈ C) ∧
            (∀ i, Partitions D (A i)) ∧ (∀ C ∈ D, ContinuousOn f C) := by
  classical
  have hf' : S.Definable 2 (graphF (realFun f)) := by
    rw [graphF_realFun_eq_graphOn]; exact hf
  have hdisc : ({t : ℝ | ¬ ContinuousAt (realFun f) t}).Finite :=
    finite_discontinuities S hf'
  have hbdfin : ∀ i, (bdSet (realView (A i))).Finite := by
    intro i
    have hA' : S.Definable 1 {x : Space 1 | x 0 ∈ realView (A i)} := by
      have hset : {x : Space 1 | x 0 ∈ realView (A i)} = A i := by
        ext x
        exact mem_realView
      rw [hset]; exact hA i
    obtain ⟨h, hb⟩ := bdSet_encard_le_of_definable S hA'
    exact Set.finite_of_encard_le_coe hb
  have hunion : (⋃ i, bdSet (realView (A i))).Finite := Set.finite_iUnion hbdfin
  set E : Finset ℝ := hunion.toFinset ∪ hdisc.toFinset with hE
  set a : Fin E.card → ℝ := (E.orderEmbOfFin rfl : Fin E.card → ℝ) with ha_def
  have ha : StrictMono a := (E.orderEmbOfFin rfl).strictMono
  have hrange : Set.range a = (E : Set ℝ) := by
    rw [ha_def]; exact Finset.range_orderEmbOfFin E rfl
  refine ⟨cellsOfCut a, ?_, cellsOfCut_disjoint ha, cellsOfCut_cover ha, ?_, ?_⟩
  · intro C hC
    rcases mem_cellsOfCut.mp hC with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨1, isCell_cutIvl S ha i⟩
    · exact ⟨0, isCell_cutPt S i⟩
  · intro i
    refine partitions_cellsOfCut ha ?_
    intro t ht
    rw [hrange]
    have ht' : t ∈ hunion.toFinset :=
      hunion.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨i, ht⟩)
    exact Finset.mem_coe.mpr (Finset.mem_union.mpr (Or.inl ht'))
  · intro C hC
    rcases mem_cellsOfCut.mp hC with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · intro x hx
      have hxr : x 0 ∉ Set.range a := ((mem_cutIvl_iff ha).mp hx).1
      have hxE : x 0 ∉ (E : Set ℝ) := by rw [← hrange]; exact hxr
      have hxh : x 0 ∉ hdisc.toFinset := fun hcon =>
        hxE (Finset.mem_coe.mpr (Finset.mem_union.mpr (Or.inr hcon)))
      have hcont : ContinuousAt (realFun f) (x 0) := by
        by_contra hcon
        exact hxh (hdisc.mem_toFinset.mpr hcon)
      exact (continuousAt_of_continuousAt_realFun hcont).continuousWithinAt
    · rw [cutPt_eq_singleton]
      exact continuousOn_singleton f _


/-! ## Part 2: the fibre description of `A` over a base cell -/

/-- Every member of `cylPieces X t` lies over `X`. -/
theorem cylPieces_base {n k : ℕ} {X : Set (Space n)} {t : Fin k → Space n → ℝ}
    {Q : Set (Space (n + 1))} (hQ : Q ∈ cylPieces X t) {p : Space (n + 1)} (hp : p ∈ Q) :
    init p ∈ X := by
  rcases mem_cylPieces.mp hQ with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact (show init p ∈ X ∧ lastCoord p = t i (init p) from hp).1
  · exact (show init p ∈ X ∧ lastCoord p ∈ gapSetBC (fun i => t i (init p)) j from hp).1

/-- **A fibre description of a definable set `A ⊆ ℝⁿ⁺¹` over a base cell `C ⊆ ℝⁿ`.**

Finitely many functions `t 0 < ⋯ < t (k-1)` on `C`, each continuous on `C` and with definable
graph, with the level sets `lvlL t j` and `lvlR t j` definable (they are `±∞`, `t 0`, …, `t (k-1)`),
such that every piece of the layered cylinder decomposition `cylPieces C t` — a graph cell, or a
region cell between two consecutive levels — lies inside `A` or is disjoint from `A`.

This is exactly the hypothesis that `cylinder_cellPartition` and `glue_cellPartitions` consume;
`theorem36_succ_of_fibreData` performs that consumption. -/
structure FibreData (S : OMinStructure) (n : ℕ) (C : Set (Space n))
    (A : Set (Space (n + 1))) where
  /-- the number of level functions -/
  k : ℕ
  /-- the level functions -/
  t : Fin k → Space n → ℝ
  /-- the level functions are continuous on the base cell -/
  cont : ∀ i, ContinuousOn (t i) C
  /-- the level functions are strictly ordered at every point of the base cell -/
  mono : ∀ x ∈ C, StrictMono (fun i => t i x)
  /-- the graph of each level function is definable -/
  defG : ∀ i, S.Definable (n + 1) (cylGraph C t i)
  /-- the lower level sets are definable -/
  defL : ∀ j, S.Definable (n + 1)
    {p : Space (n + 1) | init p ∈ C ∧ lvlL t j (init p) = (lastCoord p : EReal)}
  /-- the upper level sets are definable -/
  defR : ∀ j, S.Definable (n + 1)
    {p : Space (n + 1) | init p ∈ C ∧ lvlR t j (init p) = (lastCoord p : EReal)}
  /-- every layer of the cylinder description is inside `A` or disjoint from it -/
  adapted : ∀ Q ∈ cylPieces C t, Q ⊆ A ∨ Disjoint Q A

/-- **The induction step of Theorem 3.6.**  If `D` is a cell partition of the base `ℝⁿ` and `A`
has a fibre description over every cell of `D`, then `A` has an adapted cell partition of
`ℝⁿ⁺¹`.  Nothing analytic happens here: `cylinder_cellPartition` makes the pieces cells and
`glue_cellPartitions` glues them. -/
theorem theorem36_succ_of_fibreData (S : OMinStructure) {n : ℕ} {A : Set (Space (n + 1))}
    {D : Finset (Set (Space n))}
    (hcell : ∀ C ∈ D, ∃ d : ℕ, IsCell S n C d)
    (hdisj : ∀ C ∈ D, ∀ C' ∈ D, C ≠ C' → Disjoint C C')
    (hcov : ∀ p : Space n, ∃ C ∈ D, p ∈ C)
    (hdata : ∀ C ∈ D, FibreData S n C A) :
    ∃ D' : Finset (Set (Space (n + 1))), IsCellPartitionAdapted S (n + 1) D' A := by
  classical
  let P : Set (Space n) → Finset (Set (Space (n + 1))) :=
    fun C => if h : C ∈ D then cylPieces C (hdata C h).t else ∅
  have hP : ∀ (C : Set (Space n)) (hC : C ∈ D), P C = cylPieces C (hdata C hC).t := by
    intro C hC
    show (if h : C ∈ D then cylPieces C (hdata C h).t else ∅) = cylPieces C (hdata C hC).t
    rw [dite_eq_left hC]
  refine ⟨D.attach.biUnion fun C => P (C : Set (Space n)), ?_⟩
  refine glue_cellPartitions S (D := D) (P := P) (A := A) hcell hdisj hcov ?_ ?_ ?_ ?_ ?_
  · -- the pieces over a base cell are cells
    intro C hC Q hQ
    rw [hP C hC] at hQ
    obtain ⟨d, hd⟩ := hcell C hC
    obtain ⟨hcell', -, -⟩ := cylinder_cellPartition (S := S) (X := C) (t := (hdata C hC).t) hd
      (hdata C hC).cont (hdata C hC).defG (hdata C hC).defL (hdata C hC).defR (hdata C hC).mono
    exact hcell' Q hQ
  · -- the pieces over a base cell are pairwise disjoint
    intro C hC Q hQ Q' hQ' hne
    rw [hP C hC] at hQ hQ'
    exact cylPieces_disjoint (hdata C hC).mono Q hQ Q' hQ' hne
  · -- the pieces over a base cell cover the cylinder
    intro C hC p hp
    rw [hP C hC]
    exact cylPieces_cover (hdata C hC).mono hp
  · -- every piece lies over its base cell
    intro C hC Q hQ p hp
    rw [hP C hC] at hQ
    exact cylPieces_base hQ hp
  · -- each piece is inside `A` or disjoint from it
    intro C hC Q hQ
    rw [hP C hC] at hQ
    exact (hdata C hC).adapted Q hQ

/-! ## 3. `FibreData` is not vacuous: the shapes the induction produces -/

/-- With no level functions, `lvlL` is identically `⊥`. -/
theorem lvlL_zero {n : ℕ} (t : Fin 0 → Space n → ℝ) :
    lvlL t (0 : Fin (0 + 1)) = fun _ => (⊥ : EReal) := rfl

/-- With no level functions, `lvlR` is identically `⊤`. -/
theorem lvlR_zero {n : ℕ} (t : Fin 0 → Space n → ℝ) :
    lvlR t (0 : Fin (0 + 1)) = fun _ => (⊤ : EReal) := rfl

/-- The cylinder `C × ℝ` has the degenerate fibre description with no level functions. -/
def fibreData_univ (S : OMinStructure) {n : ℕ} {C : Set (Space n)} :
    FibreData S n C {p : Space (n + 1) | init p ∈ C} where
  k := 0
  t := Fin.elim0
  cont := fun i => i.elim0
  mono := fun x _ a b _ => a.elim0
  defG := fun i => i.elim0
  defL := by
    intro j
    have hj : j = 0 := Fin.ext (by omega)
    subst hj
    have hempty : {p : Space (n + 1) |
        init p ∈ C ∧ lvlL Fin.elim0 (0 : Fin (0 + 1)) (init p) = (lastCoord p : EReal)} = ∅ := by
      rw [lvlL_zero]
      ext p
      simp
    rw [hempty]
    exact S.definable_empty (n + 1)
  defR := by
    intro j
    have hj : j = 0 := Fin.ext (by omega)
    subst hj
    have hempty : {p : Space (n + 1) |
        init p ∈ C ∧ lvlR Fin.elim0 (0 : Fin (0 + 1)) (init p) = (lastCoord p : EReal)} = ∅ := by
      rw [lvlR_zero]
      ext p
      simp
    rw [hempty]
    exact S.definable_empty (n + 1)
  adapted := by
    intro Q hQ
    exact Or.inl fun p hp => cylPieces_base hQ hp

/-- The empty set has the degenerate fibre description with no level functions. -/
def fibreData_empty (S : OMinStructure) {n : ℕ} {C : Set (Space n)} :
    FibreData S n C (∅ : Set (Space (n + 1))) where
  k := 0
  t := Fin.elim0
  cont := fun i => i.elim0
  mono := fun x _ a b _ => a.elim0
  defG := fun i => i.elim0
  defL := by
    intro j
    have hj : j = 0 := Fin.ext (by omega)
    subst hj
    have hempty : {p : Space (n + 1) |
        init p ∈ C ∧ lvlL Fin.elim0 (0 : Fin (0 + 1)) (init p) = (lastCoord p : EReal)} = ∅ := by
      rw [lvlL_zero]
      ext p
      simp
    rw [hempty]
    exact S.definable_empty (n + 1)
  defR := by
    intro j
    have hj : j = 0 := Fin.ext (by omega)
    subst hj
    have hempty : {p : Space (n + 1) |
        init p ∈ C ∧ lvlR Fin.elim0 (0 : Fin (0 + 1)) (init p) = (lastCoord p : EReal)} = ∅ := by
      rw [lvlR_zero]
      ext p
      simp
    rw [hempty]
    exact S.definable_empty (n + 1)
  adapted := by
    intro Q hQ
    exact Or.inr (Set.disjoint_empty Q)

/-! ## 4. Theorem 3.6 from the single fibre-description gap -/

/-- The projection of `A ⊆ ℝⁿ⁺¹` onto the first `n` coordinates. -/
def fibreProj {n : ℕ} (A : Set (Space (n + 1))) : Set (Space n) :=
  {x | ∃ t : ℝ, snocPt x t ∈ A}

theorem definable_fibreProj (S : OMinStructure) {n : ℕ} {A : Set (Space (n + 1))}
    (hA : S.Definable (n + 1) A) : S.Definable n (fibreProj A) :=
  S.definable_proj n hA

/-- **The single remaining gap of Theorem 3.6** (the "projection-compatible cell decomposition"
statement).  Every definable `A ⊆ ℝⁿ⁺¹` admits a cell partition `D` of the base `ℝⁿ`, adapted to the
projection `π(A)`, over every cell of which `A` has a *fibre description* `FibreData S n C A`.

This is *not* uniform finiteness and *not* the component bound of Corollary 3.13: the number of
level functions is allowed to depend on `C` and on `A`, and no bound on any fibre is assumed.

The cell partition is bundled into the statement on purpose.  The superficially stronger form
"for every *given* cell `C`, `FibreData S n C A`" is **false**: take `n = 1`, a base cell
`C = (-1,1)` and

  `A = ({x ∈ C : 0 < x} × (0,1)) ∪ (C × (2,3))`.

The fibre `A_x` is `(0,1) ∪ (2,3)` for `x > 0` and `(2,3)` for `x ≤ 0`.  A fibre description over
`C` would consist of level functions `t 0 < ⋯ < t (k-1)` continuous on `C`, and at `x > 0` the
bands force `t 0 x = 0`, `t 1 x = 1` (the two endpoints of the band `(0,1)`), hence by continuity
`t 0 0 = 0`, `t 1 0 = 1`; but at `x = 0` the piece `(t 0, t 1)` over `{0}` would be `(0,1)`, which
is disjoint from `A_0 = (2,3)`, so `A_0` could not be a union of pieces.  The number of bands of
the fibre therefore has to be *locally constant* on each cell of a decomposition, and the
decomposition has to be refined by the discontinuities of the level functions — which is exactly
the content of `(II)` that `piecewise_continuous_one` supplies at `n = 1`.  (The argument for the
failure of the per-cell form above is a proof sketch, not machine checked; everything else in this
file is.) -/
def FibreDecompositionGap (S : OMinStructure) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (A : Set (Space (n + 1))), S.Definable (n + 1) A →
    ∃ D : Finset (Set (Space n)),
      IsCellPartitionAdapted S n D (fibreProj A) ∧ ∀ C ∈ D, Nonempty (FibreData S n C A)

/-- **Theorem 3.6 follows from `FibreDecompositionGap`.**  No induction beyond the base case
`theorem36_one` is needed: the gap statement already carries the base decomposition, and
`theorem36_succ_of_fibreData` is the whole of the induction step. -/
theorem theorem36_of_fibreGap (S : OMinStructure) (hgap : FibreDecompositionGap S) :
    Theorem36Hypothesis S := by
  classical
  intro n hn A hA
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    exact theorem36_one S hA
  · obtain ⟨D, hD, hdata⟩ := hgap m hm A hA
    obtain ⟨hcell, hdisj, hcov, -⟩ := hD
    exact theorem36_succ_of_fibreData S hcell hdisj hcov
      (fun C hC => (hdata C hC).some)

/-- With one level function, the lower level sets are `⊥` at index `0` and the level at index `1`. -/
theorem lvlL_one_zero {n : ℕ} (f : Space n → ℝ) :
    lvlL (fun _ : Fin 1 => f) (0 : Fin (1 + 1)) = fun _ => (⊥ : EReal) := rfl

theorem lvlL_one_one {n : ℕ} (f : Space n → ℝ) :
    lvlL (fun _ : Fin 1 => f) (1 : Fin (1 + 1)) = fun x => ((f x : ℝ) : EReal) := rfl

theorem lvlR_one_zero {n : ℕ} (f : Space n → ℝ) :
    lvlR (fun _ : Fin 1 => f) (0 : Fin (1 + 1)) = fun x => ((f x : ℝ) : EReal) := rfl

theorem lvlR_one_one {n : ℕ} (f : Space n → ℝ) :
    lvlR (fun _ : Fin 1 => f) (1 : Fin (1 + 1)) = fun _ => (⊤ : EReal) := rfl

/-- `StrictMono` on `Fin 1` is vacuous. -/
theorem strictMono_fin_one (c : ℝ) : StrictMono (fun _ : Fin 1 => c) := by
  intro a b hab
  exact absurd hab (by have := a.isLt; have := b.isLt; omega)

/-- **The graph of a continuous definable function over a cell is a `FibreData`**: one level
function, the graph itself, with the two unbounded regions off it.  This is the case the
induction uses for the graph cells of the decomposition of `A`. -/
def fibreData_graph (S : OMinStructure) {n : ℕ} {C : Set (Space n)} {f : Space n → ℝ}
    (hf : ContinuousOn f C)
    (hdef : S.Definable (n + 1)
      {p : Space (n + 1) | init p ∈ C ∧ lastCoord p = f (init p)}) :
    FibreData S n C {p : Space (n + 1) | init p ∈ C ∧ lastCoord p = f (init p)} where
  k := 1
  t := fun _ => f
  cont := fun _ => hf
  mono := fun x _ => strictMono_fin_one (f x)
  defG := by
    intro i
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst hi
    exact hdef
  defL := by
    intro j
    have key0 : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ C ∧
        lvlL (fun _ : Fin 1 => f) (0 : Fin (1 + 1)) (init p) = (lastCoord p : EReal)} := by
      have hempty : {p : Space (n + 1) | init p ∈ C ∧
          lvlL (fun _ : Fin 1 => f) (0 : Fin (1 + 1)) (init p) = (lastCoord p : EReal)} = ∅ := by
        rw [lvlL_one_zero]
        ext p
        simp
      rw [hempty]
      exact S.definable_empty (n + 1)
    have key1 : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ C ∧
        lvlL (fun _ : Fin 1 => f) (1 : Fin (1 + 1)) (init p) = (lastCoord p : EReal)} := by
      have hset : {p : Space (n + 1) | init p ∈ C ∧
          lvlL (fun _ : Fin 1 => f) (1 : Fin (1 + 1)) (init p) = (lastCoord p : EReal)}
          = {p : Space (n + 1) | init p ∈ C ∧ lastCoord p = f (init p)} := by
        rw [lvlL_one_one]
        ext p
        simp only [mem_ofPred_eq]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h1, (EReal.coe_injective h2).symm⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h1, by rw [h2]⟩
      rw [hset]
      exact hdef
    have hj : j = 0 ∨ j = 1 := by
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hj with h | h
    · subst h; exact key0
    · subst h; exact key1
  defR := by
    intro j
    have key0 : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ C ∧
        lvlR (fun _ : Fin 1 => f) (0 : Fin (1 + 1)) (init p) = (lastCoord p : EReal)} := by
      have hset : {p : Space (n + 1) | init p ∈ C ∧
          lvlR (fun _ : Fin 1 => f) (0 : Fin (1 + 1)) (init p) = (lastCoord p : EReal)}
          = {p : Space (n + 1) | init p ∈ C ∧ lastCoord p = f (init p)} := by
        rw [lvlR_one_zero]
        ext p
        simp only [mem_ofPred_eq]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h1, (EReal.coe_injective h2).symm⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h1, by rw [h2]⟩
      rw [hset]
      exact hdef
    have key1 : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ C ∧
        lvlR (fun _ : Fin 1 => f) (1 : Fin (1 + 1)) (init p) = (lastCoord p : EReal)} := by
      have hempty : {p : Space (n + 1) | init p ∈ C ∧
          lvlR (fun _ : Fin 1 => f) (1 : Fin (1 + 1)) (init p) = (lastCoord p : EReal)} = ∅ := by
        rw [lvlR_one_one]
        ext p
        simp
      rw [hempty]
      exact S.definable_empty (n + 1)
    have hj : j = 0 ∨ j = 1 := by
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hj with h | h
    · subst h; exact key0
    · subst h; exact key1
  adapted := by
    intro Q hQ
    rcases mem_cylPieces.mp hQ with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inl fun p hp => hp
    · refine Or.inr ?_
      rw [Set.disjoint_left]
      intro p hpQ hpA
      have hmono : StrictMono (fun _ : Fin 1 => f (init p)) := strictMono_fin_one (f (init p))
      exact ((mem_gapSet_iff hmono).mp hpQ.2).1 (hpA.2.symm ▸ Set.mem_range_self (0 : Fin 1))

/-! ## 5. From an ordered family of continuous definable level functions to `FibreData` -/

/-- **A `FibreData` from an ordered family of level functions whose graphs cover `A`.**

Over a base cell `C`, suppose `t 0 < ⋯ < t (k-1)` are functions continuous on `C`, with definable
graphs and definable level sets, and suppose that fibrewise `A` is *exactly* the union of the
graphs of the `t i`:

  `p ∈ A ↔ ∃ i, lastCoord p = t i (init p)`   (for `init p ∈ C`).

Then `A` has the fibre description given by `t`: the graph pieces lie inside `A`, and every region
piece is disjoint from `A` because the levels `t i (init p)` are never inside a gap between
consecutive levels (`gapSet_avoid_range`).

This is the interface between `(Uₙ)` + `(IIn)` and the induction step: uniform finiteness and
piecewise continuity produce the `t i`; this lemma converts them into cells. -/
def fibreData_of_graphCover (S : OMinStructure) {n : ℕ} {C : Set (Space n)} {k : ℕ}
    {t : Fin k → Space n → ℝ}
    (hcont : ∀ i, ContinuousOn (t i) C)
    (hdefG : ∀ i, S.Definable (n + 1) (cylGraph C t i))
    (hdefL : ∀ j, S.Definable (n + 1)
      {p : Space (n + 1) | init p ∈ C ∧ lvlL t j (init p) = (lastCoord p : EReal)})
    (hdefR : ∀ j, S.Definable (n + 1)
      {p : Space (n + 1) | init p ∈ C ∧ lvlR t j (init p) = (lastCoord p : EReal)})
    (hmono : ∀ x ∈ C, StrictMono (fun i => t i x))
    {A : Set (Space (n + 1))}
    (hA : ∀ p : Space (n + 1), init p ∈ C → (p ∈ A ↔ ∃ i, p ∈ cylGraph C t i)) :
    FibreData S n C A where
  k := k
  t := t
  cont := hcont
  mono := hmono
  defG := hdefG
  defL := hdefL
  defR := hdefR
  adapted := by
    intro Q hQ
    rcases mem_cylPieces.mp hQ with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · refine Or.inl fun p hp => ?_
      have hp' : init p ∈ C ∧ lastCoord p = t i (init p) := hp
      exact (hA p hp'.1).mpr ⟨i, hp⟩
    · refine Or.inr ?_
      rw [Set.disjoint_left]
      intro p hpQ hpA
      have hpQ' : init p ∈ C ∧ lastCoord p ∈ gapSetBC (fun i => t i (init p)) j := hpQ
      obtain ⟨i, hi⟩ := (hA p hpQ'.1).mp hpA
      have hi' : lastCoord p = t i (init p) := hi.2
      rw [hi'] at hpQ'
      exact gapSet_avoid_range (hmono (init p) hpQ'.1) j i hpQ'.2

/-! ## 6. From a finite definable enumeration of the fibres to `FibreData` -/

/-- **The sign of a continuous never-vanishing function on a preconnected set is constant.**
(Intermediate value theorem on a preconnected subset of `Space n`.) -/
theorem preconnected_sign_const {n : ℕ} {g : Space n → ℝ} {C : Set (Space n)}
    (hC : IsPreconnected C) (hg : ContinuousOn g C) (hne : ∀ x ∈ C, g x ≠ 0) :
    (∀ x ∈ C, 0 < g x) ∨ (∀ x ∈ C, g x < 0) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨x1, hx1C, h1⟩, ⟨x2, hx2C, h2⟩⟩ := hcon
  have h1' : g x1 < 0 := lt_of_le_of_ne h1 (hne x1 hx1C)
  have h2' : 0 < g x2 := lt_of_le_of_ne h2 (Ne.symm (hne x2 hx2C))
  have hz : (0 : ℝ) ∈ Icc (g x1) (g x2) := ⟨h1'.le, h2'.le⟩
  obtain ⟨z, hzC, hzg⟩ := hC.intermediate_value hx1C hx2C hg hz
  exact hne z hzC hzg

/-- The lower level function is constantly `⊥` at index `0`. -/
theorem lvlL_eq_bot {n k : ℕ} {t : Fin k → Space n → ℝ} {j : Fin (k + 1)}
    (hj : (j : ℕ) = 0) : lvlL t j = fun _ => (⊥ : EReal) := by
  funext x
  exact decompEndLeft_eq_bot hj

/-- The lower level function is the `m`-th level function at index `m + 1`. -/
theorem lvlL_eq_coe {n k : ℕ} {t : Fin k → Space n → ℝ} {j : Fin (k + 1)} {m : ℕ}
    (hj : (j : ℕ) = m + 1) :
    lvlL t j = fun x => ((t ⟨m, by omega⟩ x : ℝ) : EReal) := by
  funext x
  exact decompEndLeft_eq_coe hj

/-- The upper level function is the `j`-th level function at index `j < k`. -/
theorem lvlR_eq_coe {n k : ℕ} {t : Fin k → Space n → ℝ} {j : Fin (k + 1)}
    (hj : (j : ℕ) < k) :
    lvlR t j = fun x => ((t ⟨(j : ℕ), hj⟩ x : ℝ) : EReal) := by
  funext x
  exact decompEndRight_eq_coe hj

/-- The upper level function is constantly `⊤` at index `k`. -/
theorem lvlR_eq_top {n k : ℕ} {t : Fin k → Space n → ℝ} {j : Fin (k + 1)}
    (hj : (j : ℕ) = k) : lvlR t j = fun _ => (⊤ : EReal) := by
  funext x
  exact decompEndRight_eq_top hj

/-- **The lower level sets of a family with definable graphs are definable** (they are `∅` at
index `0` and the graph of a level function otherwise). -/
theorem definable_lvlL_set (S : OMinStructure) {n k : ℕ} {C : Set (Space n)}
    {t : Fin k → Space n → ℝ}
    (hdefG : ∀ i, S.Definable (n + 1)
      {p : Space (n + 1) | init p ∈ C ∧ lastCoord p = t i (init p)})
    (j : Fin (k + 1)) :
    S.Definable (n + 1)
      {p : Space (n + 1) | init p ∈ C ∧ lvlL t j (init p) = (lastCoord p : EReal)} := by
  rcases Nat.eq_zero_or_pos ((j : ℕ)) with h0 | hpos
  · have hempty : {p : Space (n + 1) | init p ∈ C ∧
        lvlL t j (init p) = (lastCoord p : EReal)} = ∅ := by
      rw [lvlL_eq_bot h0]
      ext p
      simp
    rw [hempty]
    exact S.definable_empty (n + 1)
  · obtain ⟨m, hm⟩ : ∃ m, (j : ℕ) = m + 1 := ⟨(j : ℕ) - 1, by omega⟩
    have hset : {p : Space (n + 1) | init p ∈ C ∧ lvlL t j (init p) = (lastCoord p : EReal)}
        = {p : Space (n + 1) | init p ∈ C ∧ lastCoord p = t ⟨m, by omega⟩ (init p)} := by
      rw [lvlL_eq_coe hm]
      ext p
      simp only [mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, (EReal.coe_injective h2).symm⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]⟩
    rw [hset]
    exact hdefG ⟨m, by omega⟩

/-- **The upper level sets of a family with definable graphs are definable** (they are the graph of
a level function at index `j < k` and `∅` at index `k`). -/
theorem definable_lvlR_set (S : OMinStructure) {n k : ℕ} {C : Set (Space n)}
    {t : Fin k → Space n → ℝ}
    (hdefG : ∀ i, S.Definable (n + 1)
      {p : Space (n + 1) | init p ∈ C ∧ lastCoord p = t i (init p)})
    (j : Fin (k + 1)) :
    S.Definable (n + 1)
      {p : Space (n + 1) | init p ∈ C ∧ lvlR t j (init p) = (lastCoord p : EReal)} := by
  rcases lt_or_eq_of_le (by have := j.isLt; omega : (j : ℕ) ≤ k) with hlt | heq
  · have hset : {p : Space (n + 1) | init p ∈ C ∧ lvlR t j (init p) = (lastCoord p : EReal)}
        = {p : Space (n + 1) | init p ∈ C ∧ lastCoord p = t ⟨(j : ℕ), hlt⟩ (init p)} := by
      rw [lvlR_eq_coe hlt]
      ext p
      simp only [mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, (EReal.coe_injective h2).symm⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]⟩
    rw [hset]
    exact hdefG ⟨(j : ℕ), hlt⟩
  · have hempty : {p : Space (n + 1) | init p ∈ C ∧
        lvlR t j (init p) = (lastCoord p : EReal)} = ∅ := by
      rw [lvlR_eq_top heq]
      ext p
      simp
    rw [hempty]
    exact S.definable_empty (n + 1)

/-- **Sorting a finite family of functions with a constant order pattern.**

If the order relation between any two members of a finite family `f : Fin N → Space n → ℝ` is
constant on `C`, then the family can be replaced by a *strictly ordered* one, evaluated pointwise,
with the same pointwise range.  The ordered family is `p ↦ f (σ p)` where `σ` enumerates the
distinct values at a chosen base point of `C` in increasing order.

This is pure combinatorics and choice: no o-minimality, no topology. -/
theorem exists_ordered_levels {n : ℕ} {C : Set (Space n)} (hCne : C.Nonempty)
    {N : ℕ} {f : Fin N → Space n → ℝ}
    (hord : ∀ i i' : Fin N, (∀ x ∈ C, f i x < f i' x) ∨ (∀ x ∈ C, f i x = f i' x) ∨
      (∀ x ∈ C, f i' x < f i x)) :
    ∃ (m : ℕ) (t : Fin m → Space n → ℝ),
      (∀ j, ∃ i, t j = f i) ∧
      (∀ x ∈ C, StrictMono (fun j => t j x)) ∧
      (∀ x ∈ C, ∀ i : Fin N, ∃ j : Fin m, f i x = t j x) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hCne
  set V : Finset ℝ := Finset.univ.image (fun i : Fin N => f i x₀) with hV
  have hrange : Set.range (V.orderEmbOfFin rfl) = (V : Set ℝ) := Finset.range_orderEmbOfFin V rfl
  have hex : ∀ p : Fin V.card, ∃ i : Fin N, f i x₀ = V.orderEmbOfFin rfl p := by
    intro p
    have hp : V.orderEmbOfFin rfl p ∈ (V : Set ℝ) := by
      rw [← hrange]; exact Set.mem_range_self p
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    exact ⟨i, hi⟩
  choose σ hσ using hex
  refine ⟨V.card, fun p => f (σ p), ?_, ?_, ?_⟩
  · intro j; exact ⟨σ j, rfl⟩
  · intro x hx p q hpq
    rcases hord (σ p) (σ q) with h | h | h
    · exact h x hx
    · exfalso
      have hpq' : p = q :=
        (V.orderEmbOfFin rfl).injective (by rw [← hσ p, ← hσ q]; exact h x₀ hx₀)
      exact absurd hpq' (ne_of_lt hpq)
    · exfalso
      have h1 : V.orderEmbOfFin rfl q < V.orderEmbOfFin rfl p := by
        rw [← hσ p, ← hσ q]; exact h x₀ hx₀
      have h2 : q < p := (V.orderEmbOfFin rfl).lt_iff_lt.mp h1
      exact absurd h2 (not_lt.mpr (le_of_lt hpq))
  · intro x hx i
    have hiV : f i x₀ ∈ (V : Set ℝ) :=
      Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    have hrangei : f i x₀ ∈ Set.range (V.orderEmbOfFin rfl) := by rw [hrange]; exact hiV
    obtain ⟨j, hj⟩ := hrangei
    refine ⟨j, ?_⟩
    rcases hord (σ j) i with h | h | h
    · exfalso
      have h1 : V.orderEmbOfFin rfl j < f i x₀ := by rw [← hσ j]; exact h x₀ hx₀
      rw [hj] at h1; exact lt_irrefl _ h1
    · exact (h x hx).symm
    · exfalso
      have h1 : f i x₀ < V.orderEmbOfFin rfl j := by rw [← hσ j]; exact h x₀ hx₀
      rw [hj] at h1; exact lt_irrefl _ h1

/-- **The capstone: a finite definable enumeration of the fibres over a cell gives a fibre
description.**

Let `C ⊆ Space n` be nonempty and preconnected, `f : Fin N → Space n → ℝ` a finite family of
functions continuous on `C` with definable graphs, whose *coincidence pattern is constant* on `C`
(`f i = f i'` on all of `C`, or `f i ≠ f i'` everywhere on `C`), and such that fibrewise `A` is
exactly the set of values of the `f i`:

  `p ∈ A ↔ ∃ i, lastCoord p = f i (init p)`   (for `init p ∈ C`).

Then `A` has a fibre description over `C`.

This is the assembly step of the induction: `(U)` produces the enumeration `f` (uniformly finitely
many definable functions, `Section3/CellFibre.lean`-style), `(II)` refines the base so that the `f i`
are continuous and their coincidence pattern is constant, and this lemma converts the result into
`FibreData` — hence, by `theorem36_succ_of_fibreData`, into cells.  Nothing here is o-minimality
beyond the `IsCell` structure of `C`: the content is the intermediate value theorem
(`preconnected_sign_const`) and the sorting (`exists_ordered_levels`). -/
theorem fibreData_of_enumeration (S : OMinStructure) {n : ℕ} {C : Set (Space n)}
    (hCne : C.Nonempty) (hCpre : IsPreconnected C)
    {N : ℕ} {f : Fin N → Space n → ℝ} {A : Set (Space (n + 1))}
    (hcont : ∀ i, ContinuousOn (f i) C)
    (hdefG : ∀ i, S.Definable (n + 1)
      {p : Space (n + 1) | init p ∈ C ∧ lastCoord p = f i (init p)})
    (hsep : ∀ i i' : Fin N, (∀ x ∈ C, f i x = f i' x) ∨ (∀ x ∈ C, f i x ≠ f i' x))
    (hcover : ∀ p : Space (n + 1), init p ∈ C → (p ∈ A ↔ ∃ i, lastCoord p = f i (init p))) :
    Nonempty (FibreData S n C A) := by
  classical
  -- the order pattern is constant
  have hord : ∀ i i' : Fin N, (∀ x ∈ C, f i x < f i' x) ∨ (∀ x ∈ C, f i x = f i' x) ∨
      (∀ x ∈ C, f i' x < f i x) := by
    intro i i'
    rcases hsep i i' with h | h
    · exact Or.inr (Or.inl h)
    · have hsub : ContinuousOn (fun x => f i x - f i' x) C := (hcont i).sub (hcont i')
      have hne : ∀ x ∈ C, f i x - f i' x ≠ 0 := by
        intro x hx h0
        exact h x hx (sub_eq_zero.mp h0)
      rcases preconnected_sign_const hCpre hsub hne with hs | hs
      · exact Or.inr (Or.inr (fun x hx => by have := hs x hx; linarith))
      · exact Or.inl (fun x hx => by have := hs x hx; linarith)
  obtain ⟨m, t, hti, hmono, hspan⟩ := exists_ordered_levels hCne hord
  have hcont_t : ∀ j, ContinuousOn (t j) C := by
    intro j
    obtain ⟨i, hi⟩ := hti j
    rw [hi]
    exact hcont i
  have hdefG_t : ∀ j, S.Definable (n + 1)
      {p : Space (n + 1) | init p ∈ C ∧ lastCoord p = t j (init p)} := by
    intro j
    obtain ⟨i, hi⟩ := hti j
    rw [hi]
    exact hdefG i
  refine ⟨fibreData_of_graphCover (S := S) (C := C) (t := t) (A := A) hcont_t hdefG_t
    (fun j => definable_lvlL_set S hdefG_t j) (fun j => definable_lvlR_set S hdefG_t j)
    hmono ?_⟩
  intro p hp
  rw [hcover p hp]
  have hgp : ∀ (j : Fin m), p ∈ cylGraph C t j ↔ (init p ∈ C ∧ lastCoord p = t j (init p)) :=
    fun j => Iff.rfl
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨j, hj⟩ := hspan (init p) hp i
    exact ⟨j, (hgp j).mpr ⟨hp, hi.trans hj⟩⟩
  · rintro ⟨j, hj⟩
    have hj' : lastCoord p = t j (init p) := ((hgp j).mp hj).2
    obtain ⟨i, hi⟩ := hti j
    rw [hi] at hj'
    exact ⟨i, hj'⟩

/-! ## 7. Why a *point* enumeration is not enough, and the finite-fibre case -/

/-- **The finite-enumeration gap.**  The finite-fibre case of the fibre-description hypothesis:
every definable `A ⊆ ℝⁿ⁺¹` *with finite fibres* admits a cell partition of the base, adapted to
`π(A)`, over each cell of which the fibre is exactly the set of values of finitely many definable
functions which are continuous on the cell and have constant coincidence pattern.

The finiteness hypothesis is essential.  Without it the analogous statement is **false**: for
`A = {(x,t) : 0 < t < 1} ⊆ ℝ²` every fibre is the infinite interval `(0,1)`, which is not the
value set of any finite family of functions.  So a point enumeration can only describe the
*isolated points* of the fibres (`Section3/Derived.lean`, `IsoSet`), not the bands; the bands are
described by the level functions of `FibreData` together with the regions between them.  This is
why the gap of Theorem 3.6 is `FibreDecompositionGap` and not an enumeration statement. -/
def FiniteEnumerationGap (S : OMinStructure) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (A : Set (Space (n + 1))), S.Definable (n + 1) A →
    (∀ x : Space n, (fiber A x).Finite) →
      ∃ D : Finset (Set (Space n)),
        IsCellPartitionAdapted S n D (fibreProj A) ∧
          ∀ C ∈ D, ∃ (N : ℕ) (f : Fin N → Space n → ℝ),
            (∀ i, ContinuousOn (f i) C) ∧
            (∀ i, S.Definable (n + 1)
              {p : Space (n + 1) | init p ∈ C ∧ lastCoord p = f i (init p)}) ∧
            (∀ i i' : Fin N, (∀ x ∈ C, f i x = f i' x) ∨ (∀ x ∈ C, f i x ≠ f i' x)) ∧
            (∀ p : Space (n + 1), init p ∈ C → (p ∈ A ↔ ∃ i, lastCoord p = f i (init p)))

/-- **The finite-enumeration gap gives a fibre description** over every cell of the base — hence,
by `theorem36_succ_of_fibreData`, cell decomposition of `A` in `ℝⁿ⁺¹` for a finite-fibre `A`. -/
theorem fibreData_of_finiteEnumerationGap (S : OMinStructure) (h : FiniteEnumerationGap S)
    {n : ℕ} (hn : 0 < n) {A : Set (Space (n + 1))} (hA : S.Definable (n + 1) A)
    (hfin : ∀ x : Space n, (fiber A x).Finite) :
    ∃ D : Finset (Set (Space n)),
      IsCellPartitionAdapted S n D (fibreProj A) ∧ ∀ C ∈ D, Nonempty (FibreData S n C A) := by
  obtain ⟨D, hD, hE⟩ := h n hn A hA hfin
  refine ⟨D, hD, fun C hC => ?_⟩
  obtain ⟨N, f, hcont, hdefG, hsep, hcover⟩ := hE C hC
  obtain ⟨d, hd⟩ := hD.1 C hC
  exact fibreData_of_enumeration S (IsCell.nonempty hd) (IsCell.isPreconnected hd)
    hcont hdefG hsep hcover

/-- **Cell decomposition for a finite-fibre definable set, from the finite-enumeration gap**
(`theorem36_succ_of_fibreData` applied cell by cell). -/
theorem cellPartition_of_finiteEnumerationGap (S : OMinStructure)
    (h : FiniteEnumerationGap S) {n : ℕ} (hn : 0 < n) {A : Set (Space (n + 1))}
    (hA : S.Definable (n + 1) A) (hfin : ∀ x : Space n, (fiber A x).Finite) :
    ∃ D' : Finset (Set (Space (n + 1))), IsCellPartitionAdapted S (n + 1) D' A := by
  obtain ⟨D, hD, hdata⟩ := fibreData_of_finiteEnumerationGap S h hn hA hfin
  obtain ⟨hcell, hdisj, hcov, -⟩ := hD
  exact theorem36_succ_of_fibreData S hcell hdisj hcov (fun C hC => (hdata C hC).some)

end

end CountingOMinimal

#print axioms CountingOMinimal.realFun
#print axioms CountingOMinimal.graphF_realFun_eq_graphOn
#print axioms CountingOMinimal.continuousAt_of_continuousAt_realFun
#print axioms CountingOMinimal.isOpen_cutIvl
#print axioms CountingOMinimal.cutPt_eq_singleton
#print axioms CountingOMinimal.exists_cut_continuousOn
#print axioms CountingOMinimal.piecewise_continuous_one
#print axioms CountingOMinimal.piecewise_continuous_one_family
#print axioms CountingOMinimal.cylPieces_base
#print axioms CountingOMinimal.theorem36_succ_of_fibreData
#print axioms CountingOMinimal.lvlL_zero
#print axioms CountingOMinimal.lvlR_zero
#print axioms CountingOMinimal.fibreData_univ
#print axioms CountingOMinimal.fibreData_empty
#print axioms CountingOMinimal.lvlL_one_zero
#print axioms CountingOMinimal.lvlL_one_one
#print axioms CountingOMinimal.lvlR_one_zero
#print axioms CountingOMinimal.lvlR_one_one
#print axioms CountingOMinimal.strictMono_fin_one
#print axioms CountingOMinimal.fibreData_graph
#print axioms CountingOMinimal.fibreData_of_graphCover
#print axioms CountingOMinimal.preconnected_sign_const
#print axioms CountingOMinimal.lvlL_eq_bot
#print axioms CountingOMinimal.lvlL_eq_coe
#print axioms CountingOMinimal.lvlR_eq_coe
#print axioms CountingOMinimal.lvlR_eq_top
#print axioms CountingOMinimal.definable_lvlL_set
#print axioms CountingOMinimal.definable_lvlR_set
#print axioms CountingOMinimal.exists_ordered_levels
#print axioms CountingOMinimal.fibreData_of_enumeration
#print axioms CountingOMinimal.FiniteEnumerationGap
#print axioms CountingOMinimal.fibreData_of_finiteEnumerationGap
#print axioms CountingOMinimal.cellPartition_of_finiteEnumerationGap
#print axioms CountingOMinimal.fibreProj
#print axioms CountingOMinimal.definable_fibreProj
#print axioms CountingOMinimal.FibreDecompositionGap
#print axioms CountingOMinimal.theorem36_of_fibreGap
