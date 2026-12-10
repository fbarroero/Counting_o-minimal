/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §3: the C¹ refinement interface, and its base cases

Paper context: §5, Proposition 5.6, through the reduction in `Section5/Reduction.lean`.  The
tree's continuous cell decomposition (`Section3/CR/`) supplies `PiecewiseContinuity`; a *regular*
(C¹) decomposition is the missing input that turns that into rectifiability.  This file starts
that ladder and settles its one-variable and low-index cases:

* `finite_nondifferentiable` — a definable `f : ℝ → ℝ` has only finitely many
  non-differentiability points (`Section3/DerivDefinable.lean`);
* `PiecewiseContDiff S 1` (`piecewiseContDiff_one`) and `C1RefinedBase S 1`
  (`c1RefinedBase_one`): every definable real function is C¹ on each member of a finite cell
  partition of `Space 1`, with cuts at the non-differentiability points and at the
  discontinuities of the (definable) derivative;
* `c1RefinedBase_of_cdFam_pc` — the C¹ analogue of `refinedBase_of_cdFam_pc`: separate regular
  partitions for finitely many functions combine by family cell decomposition;
* `subdecomp_graph_contDiff`, `exists_subdecomp_one_contDiff`, `subdecomp_ivl_point_contDiff`,
  `subdecomp_ivl_of_index_zero_contDiff`, `subdecomp_of_index_le_one_contDiff`, hence
  `cellRefineContDiff_two`: C¹ refinement of every cell of index ≤ 1 in `Space 2`;
* `OpenSubsetContDiffOC S n` — the C¹ locus of a definable scalar function is definable and meets
  every nonempty definable open set (equivalently, it is dense) — together with
  `piecewiseContDiff_of_cellRefine` (`CellDecomposition S n → OpenSubsetContDiffOC S n →
  CellRefineContDiff S n → PiecewiseContDiff S n`) and
  `piecewiseContDiff_two_of_openSubset` (`OpenSubsetContDiffOC S 2 → PiecewiseContDiff S 2`).

Not proved here: `OpenSubsetContDiffOC S n` for any `n`, full-dimensional `C1RefinedBase S n` for
`n ≥ 2`, `PiecewiseContDiff S n` for `n ≥ 2`; no rectifiability and no measure finiteness.  The
single cell-side input left at dimension two is `OpenSubsetContDiffOC S 2`.

Provenance: swarm `smxei0lx1`, member m6.  Every declaration prints only
`[propext, Classical.choice, Quot.sound]`.
-/

import CountingOMinimal.Section3.PCStep
import CountingOMinimal.Section3.DerivDefinable
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open Set Function
open scoped Topology ContDiff

namespace CountingOMinimal
noncomputable section

variable {S : OMinStructure}

/-- Piecewise-C¹ on a finite cell partition of `Space m`. -/
def PiecewiseContDiff (S : OMinStructure) (m : ℕ) : Prop :=
  ∀ (f : Space m → ℝ), S.Definable (m + 1) (graphOn f) →
    ∃ D : Finset (Set (Space m)),
      (∀ C ∈ D, ∃ d : ℕ, IsCell S m C d) ∧
        (∀ C ∈ D, ∀ C' ∈ D, C ≠ C' → Disjoint C C') ∧
          (∀ p : Space m, ∃ C ∈ D, p ∈ C) ∧ ∀ C ∈ D, ContDiffOn ℝ 1 f C

/-- The refined-base input for a C¹ cell-decomposition induction. -/
def C1RefinedBase (S : OMinStructure) (m : ℕ) : Prop :=
  ∀ (As : Finset (Set (Space m))) (fs : Finset (Space m → ℝ)) (T : Set (Space m)),
    (∀ A ∈ As, S.Definable m A) →
      (∀ f ∈ fs, S.Definable (m + 1) (graphOn f)) → S.Definable m T →
        ∃ D : Finset (Set (Space m)),
          IsCellPartitionAdapted S m D T ∧ (∀ A ∈ As, Partitions D A) ∧
            ∀ C ∈ D, ∀ f ∈ fs, ContDiffOn ℝ 1 f C

/-- Family cell decomposition combines separate C¹ partitions into one common
refined partition. This is the cell-connectedness argument already used for
`RefinedBase`; regularity is only restricted to subsets. -/
theorem c1RefinedBase_of_cdFam_pc (hfam : CellDecompositionFam S m)
    (hpc : PiecewiseContDiff S m) : C1RefinedBase S m := by
  classical
  intro As fs T hAs hfs hT
  choose Df hDfcell hDfdisj hDfcov hDfcont using
    fun f : {f // f ∈ fs} => hpc f.1 (hfs f.1 f.2)
  set carries : Finset (Set (Space m)) :=
    fs.attach.biUnion (fun f => (Df f).image id) with hcarries
  set targets : Finset (Set (Space m)) := insert T (As ∪ carries) with htargets
  have htargetsdef : ∀ A ∈ targets, S.Definable m A := by
    intro A hA
    rw [htargets] at hA
    rcases Finset.mem_insert.mp hA with rfl | hA
    · exact hT
    rcases Finset.mem_union.mp hA with hA | hA
    · exact hAs A hA
    · rw [hcarries] at hA
      obtain ⟨f, -, hfA⟩ := Finset.mem_biUnion.mp hA
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hfA
      obtain ⟨d, hd⟩ := hDfcell f C hC
      exact IsCell.definable S hd
  obtain ⟨D, hcell, hdisj, hcov, hpart⟩ := hfam targets htargetsdef
  refine ⟨D, ⟨hcell, hdisj, hcov, hpart T (by
    rw [htargets]
    exact Finset.mem_insert_self T _)⟩,
    fun A hA => hpart A (by
      rw [htargets]
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hA)), ?_⟩
  intro C hC f hf
  obtain ⟨d, hd⟩ := hcell C hC
  obtain ⟨x, hx⟩ := IsCell.nonempty (S := S) hd
  obtain ⟨e, he, hxe⟩ := hDfcov ⟨f, hf⟩ x
  have hemem : (e : Set (Space m)) ∈ targets := by
    rw [htargets]
    refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
    rw [hcarries]
    exact Finset.mem_biUnion.mpr
      ⟨⟨f, hf⟩, Finset.mem_attach _ _, Finset.mem_image.mpr ⟨e, he, rfl⟩⟩
  rcases hpart e hemem C hC with hsub | hdis
  · exact (hDfcont ⟨f, hf⟩ e he).mono hsub
  · exact absurd hxe (Set.disjoint_left.mp hdis hx)

/-- The local finiteness theorem for non-differentiability is in fact global:
a definable bad subset of `ℝ` containing no interval is finite. -/
theorem finite_nondifferentiable {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f)) :
    {x : ℝ | ¬ DifferentiableAt ℝ f x}.Finite := by
  have hbad : S.Definable 1 {x : Space 1 | x 0 ∈ {x : ℝ | ¬ DifferentiableAt ℝ f x}} := by
    have h := S.definable_compl 1 (DefinableDeriv.definable_differentiableAt_locus S hf)
    convert h using 2
  refine definable_finite_of_no_interval S hbad ?_
  intro a b hab hsub
  have hfin := DefinableDeriv.finite_nondifferentiableOn_Ioo S hf hab
  have hsub' : Ioo a b ⊆ {x : ℝ | x ∈ Ioo a b ∧ ¬ DifferentiableAt ℝ f x} :=
    fun x hx => ⟨hx, hsub hx⟩
  exact (Set.Ioo_infinite hab) (hfin.subset hsub')

/-- Full one-variable piecewise-C¹ decomposition. On an open cut interval the
function is everywhere differentiable and its derivative is continuous. -/
theorem piecewiseContDiff_one : PiecewiseContDiff S 1 := by
  classical
  intro f hf
  let g : ℝ → ℝ := realFun f
  have hg : S.Definable 2 (graphF g) := by
    rw [graphF_realFun_eq_graphOn]
    exact hf
  have hbad : {t : ℝ | ¬ DifferentiableAt ℝ g t}.Finite :=
    finite_nondifferentiable (S := S) hg
  have hderiv : S.Definable 2 (graphF (deriv g)) :=
    DefinableDeriv.definable_deriv_graph S hg
  have hdisc : {t : ℝ | ¬ ContinuousAt (deriv g) t}.Finite :=
    finite_discontinuities S hderiv
  set E : Finset ℝ := hbad.toFinset ∪ hdisc.toFinset with hE
  set a : Fin E.card → ℝ := (E.orderEmbOfFin rfl : Fin E.card → ℝ) with ha_def
  have ha : StrictMono a := (E.orderEmbOfFin rfl).strictMono
  have hrange : Set.range a = (E : Set ℝ) := by
    rw [ha_def]
    exact Finset.range_orderEmbOfFin E rfl
  refine ⟨cellsOfCut a, ?_, cellsOfCut_disjoint ha, cellsOfCut_cover ha, ?_⟩
  · intro C hC
    rcases mem_cellsOfCut.mp hC with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨1, isCell_cutIvl S ha i⟩
    · exact ⟨0, isCell_cutPt S i⟩
  · intro C hC
    rcases mem_cellsOfCut.mp hC with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hopen : IsOpen (realView (cutIvl a i)) := by
        change IsOpen ((fun t : ℝ => (fun _ : Fin 1 => t)) ⁻¹' (cutIvl a i))
        exact (isOpen_cutIvl a i).preimage (continuous_pi fun _ => continuous_id)
      have hc1 : ContDiffOn ℝ 1 g (realView (cutIvl a i)) := by
        rw [show (1 : ℕ∞ω) = 0 + 1 from rfl,
          contDiffOn_succ_iff_deriv_of_isOpen hopen]
        refine ⟨?_, by simp, ?_⟩
        · intro t ht
          have htC : (fun _ : Fin 1 => t) ∈ cutIvl a i := ht
          have htr : t ∉ Set.range a := ((mem_cutIvl_iff ha).mp htC).1
          have htE : t ∉ (E : Set ℝ) := by rw [← hrange]; exact htr
          have htbad : t ∉ hbad.toFinset := fun hmem =>
            htE (Finset.mem_coe.mpr (Finset.mem_union.mpr (Or.inl hmem)))
          have hdt : DifferentiableAt ℝ g t := by
            by_contra hnot
            exact htbad (hbad.mem_toFinset.mpr hnot)
          exact hdt.differentiableWithinAt
        · apply contDiffOn_zero.mpr
          intro t ht
          have htC : (fun _ : Fin 1 => t) ∈ cutIvl a i := ht
          have htr : t ∉ Set.range a := ((mem_cutIvl_iff ha).mp htC).1
          have htE : t ∉ (E : Set ℝ) := by rw [← hrange]; exact htr
          have htdisc : t ∉ hdisc.toFinset := fun hmem =>
            htE (Finset.mem_coe.mpr (Finset.mem_union.mpr (Or.inr hmem)))
          have hct : ContinuousAt (deriv g) t := by
            by_contra hnot
            exact htdisc (hdisc.mem_toFinset.mpr hnot)
          exact hct.continuousWithinAt
      have hcomp := hc1.comp
        (contDiffOn_apply ℝ (fun _ : Fin 1 => ℝ) 0 (cutIvl a i))
        (fun x hx => (mem_realView (A := cutIvl a i) (x := x)).mpr hx)
      have heq : g ∘ (fun x : Space 1 => x 0) = f := by
        funext x
        exact congrArg f (space1_eq x).symm
      rw [heq] at hcomp
      exact hcomp
    · rw [cutPt_eq_singleton]
      intro x hx
      rw [mem_singleton_iff] at hx
      subst x
      exact contDiffWithinAt_singleton

/-- The C¹ refined-base property is unconditional in base dimension one. -/
theorem c1RefinedBase_one : C1RefinedBase S 1 :=
  c1RefinedBase_of_cdFam_pc cellDecompositionFam_one piecewiseContDiff_one

/-- Adapted one-dimensional C¹ sub-decomposition. -/
theorem exists_subdecomp_one_contDiff {A : Set (Space 1)} (hA : S.Definable 1 A)
    (g : Space 1 → ℝ) (hg : S.Definable 2 (graphOn g)) :
    ∃ D : Finset (Set (Space 1)),
      (∀ C' ∈ D, ∃ e : ℕ, IsCell S 1 C' e ∧ C' ⊆ A) ∧
        (∀ C' ∈ D, ∀ C'' ∈ D, C' ≠ C'' → Disjoint C' C'') ∧
          (∀ p ∈ A, ∃ C' ∈ D, p ∈ C') ∧ ∀ C' ∈ D, ContDiffOn ℝ 1 g C' := by
  classical
  obtain ⟨D, hD, -, hc1⟩ := c1RefinedBase_one (S := S) ∅ {g} A
    (by simp) (fun f hf => by
      rw [Finset.mem_singleton] at hf
      subst f
      exact hg) hA
  have hcell : ∀ C ∈ D, ∃ e : ℕ, IsCell S 1 C e := fun C hC => hD.1 C hC
  have hdisj : ∀ C ∈ D, ∀ C' ∈ D, C ≠ C' → Disjoint C C' :=
    fun C hC C' hC' hne => hD.2.1 C hC C' hC' hne
  have hcov : ∀ p : Space 1, ∃ C ∈ D, p ∈ C := fun p => hD.2.2.1 p
  have hpart : Partitions D A := hD.2.2.2
  refine ⟨D.filter (fun C => decide (C ⊆ A)), ?_, ?_, ?_, ?_⟩
  · intro C hC
    rw [Finset.mem_filter] at hC
    obtain ⟨e, he⟩ := hcell C hC.1
    exact ⟨e, he, of_decide_eq_true hC.2⟩
  · intro C hC C' hC' hne
    rw [Finset.mem_filter] at hC hC'
    exact hdisj C hC.1 C' hC'.1 hne
  · intro p hp
    obtain ⟨C, hC, hpC⟩ := hcov p
    have hCA : C ⊆ A := by
      rcases hpart C hC with h | h
      · exact h
      · exact absurd hp (Set.disjoint_left.mp h hpC)
    exact ⟨C, Finset.mem_filter.mpr ⟨hC, decide_eq_true hCA⟩, hpC⟩
  · intro C hC
    rw [Finset.mem_filter] at hC
    exact hc1 C hC.1 g (Finset.mem_singleton_self g)

/-- Points at which a function is locally C¹. -/
def contDiffLocus {n : ℕ} (f : Space n → ℝ) : Set (Space n) :=
  {x | ContDiffAt ℝ 1 f x}

/-- The open-subset input needed for C¹ cell decomposition: the C¹ locus is
definable and meets every nonempty definable open set. -/
def OpenSubsetContDiffOC (S : OMinStructure) (n : ℕ) : Prop :=
  ∀ (f : Space n → ℝ), S.Definable (n + 1) (graphOn f) →
    S.Definable n (contDiffLocus f) ∧
      ∀ U : Set (Space n), S.Definable n U → IsOpen U → U.Nonempty →
        ∃ x ∈ U, ContDiffAt ℝ 1 f x

/-- The cell-refinement property with C¹, rather than continuous, conclusions. -/
def CellRefineContDiff (S : OMinStructure) (n : ℕ) : Prop :=
  ∀ (C : Set (Space n)) (d : ℕ), IsCell S n C d → d < n →
    ∀ (g : Space n → ℝ), S.Definable (n + 1) (graphOn g) →
      ∃ D : Finset (Set (Space n)),
        (∀ C' ∈ D, ∃ e : ℕ, IsCell S n C' e ∧ C' ⊆ C) ∧
          (∀ C' ∈ D, ∀ C'' ∈ D, C' ≠ C'' → Disjoint C' C'') ∧
            (∀ p ∈ C, ∃ C' ∈ D, p ∈ C') ∧ ∀ C' ∈ D, ContDiffOn ℝ 1 g C'

/-- The graph constructor for C¹ cell refinement.  A C¹ refinement of the base
lifts to the graph by composition with the globally smooth `init` projection. -/
theorem subdecomp_graph_contDiff {n : ℕ} {X : Set (Space n)} {f : Space n → ℝ}
    (hXdef : S.Definable n X) (hf : ContinuousOn f X)
    (hgr : S.Definable (n + 1) {p : Space (n + 1) |
      init p ∈ X ∧ lastCoord p = f (init p)})
    (hbase : ∀ (h : Space n → ℝ), S.Definable (n + 1) (graphOn h) →
      ∃ D : Finset (Set (Space n)),
        (∀ C' ∈ D, ∃ e : ℕ, IsCell S n C' e ∧ C' ⊆ X) ∧
          (∀ C' ∈ D, ∀ C'' ∈ D, C' ≠ C'' → Disjoint C' C'') ∧
            (∀ p ∈ X, ∃ C' ∈ D, p ∈ C') ∧ ∀ C' ∈ D, ContDiffOn ℝ 1 h C')
    (g : Space (n + 1) → ℝ) (hg : S.Definable (n + 2) (graphOn g)) :
    ∃ D : Finset (Set (Space (n + 1))),
      (∀ C' ∈ D, ∃ e : ℕ, IsCell S (n + 1) C' e ∧
        C' ⊆ {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)}) ∧
        (∀ C' ∈ D, ∀ C'' ∈ D, C' ≠ C'' → Disjoint C' C'') ∧
          (∀ p ∈ {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)},
            ∃ C' ∈ D, p ∈ C') ∧ ∀ C' ∈ D, ContDiffOn ℝ 1 g C' := by
  classical
  have hD : DRealOn S n X f := by
    have hset : {p : Space (n + 1) | init p ∈ X ∧ f (init p) = lastCoord p}
        = {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)} := by
      ext p
      simp only [mem_ofPred_eq]
      tauto
    rw [DRealOn, hset]
    exact hgr
  set f' := extendReal X f with hf'def
  have hf' : S.Definable (n + 1) (graphOn f') := definable_graphOn_extendReal hXdef hD
  have hgr' : S.Definable (n + 1)
      {p : Space (n + 1) | init p ∈ (univ : Set (Space n)) ∧ lastCoord p = f' (init p)} := by
    have hset : {p : Space (n + 1) | init p ∈ (univ : Set (Space n)) ∧
        lastCoord p = f' (init p)} = graphOn f' := by
      ext p
      simp only [graphOn, mem_ofPred_eq, mem_univ, true_and]
      exact eq_comm
    rw [hset]
    exact hf'
  have hφ : DMapOn S univ (fun x : Space n => snocPt x (f' x)) :=
    dmapOn_snocPt_graph (S := S) (definable_univ S n) hgr'
  set ĝ : Space n → ℝ := fun x => g (snocPt x (f' x)) with hĝdef
  have hĝ : S.Definable (n + 1) (graphOn ĝ) := definable_graphOn_comp' hφ hg
  obtain ⟨D, hcellD, hdisjD, hcovD, hcontD⟩ := hbase ĝ hĝ
  set lift : Set (Space n) → Set (Space (n + 1)) :=
    fun E => {p : Space (n + 1) | init p ∈ E ∧ lastCoord p = f (init p)} with hlift
  have hinit_c1 : ContDiff ℝ 1 (init : Space (n + 1) → Space n) :=
    contDiff_pi.mpr (fun i => contDiff_apply ℝ (fun _ : Fin (n + 1) => ℝ) (Fin.castSucc i))
  refine ⟨D.image lift, ?_, ?_, ?_, ?_⟩
  · intro C' hC'
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hC'
    obtain ⟨e, hEcell, hEX⟩ := hcellD E hE
    have hEdef : S.Definable n E := IsCell.definable S hEcell
    have hcyl : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ E} :=
      S.definable_cons n hEdef
    have hEgr : S.Definable (n + 1)
        {p : Space (n + 1) | init p ∈ E ∧ lastCoord p = f (init p)} := by
      have hset : {p : Space (n + 1) | init p ∈ E ∧ lastCoord p = f (init p)}
          = {p : Space (n + 1) | init p ∈ E} ∩
            {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)} := by
        ext p
        simp only [mem_inter_iff, mem_ofPred_eq]
        tauto
      rw [hset]
      exact lemma_3_1_i_proof S hcyl hgr
    refine ⟨e, IsCell.graph hEcell (hf.mono hEX) hEgr, ?_⟩
    intro p hp
    exact ⟨hEX hp.1, hp.2⟩
  · intro C' hC' C'' hC'' hne
    obtain ⟨E1, hE1, rfl⟩ := Finset.mem_image.mp hC'
    obtain ⟨E2, hE2, rfl⟩ := Finset.mem_image.mp hC''
    by_cases hEE : E1 = E2
    · subst hEE
      exact absurd rfl hne
    · rw [Set.disjoint_left]
      intro p hp1 hp2
      exact (Set.disjoint_left.mp (hdisjD E1 hE1 E2 hE2 hEE)) hp1.1 hp2.1
  · intro p hp
    obtain ⟨E, hE, hpE⟩ := hcovD (init p) hp.1
    exact ⟨lift E, Finset.mem_image.mpr ⟨E, hE, rfl⟩, hpE, hp.2⟩
  · intro C' hC'
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hC'
    obtain ⟨e, hEcell, hEX⟩ := hcellD E hE
    have hmaps : MapsTo (init : Space (n + 1) → Space n) (lift E) E := fun p hp => hp.1
    have hcomp : ContDiffOn ℝ 1 (fun p : Space (n + 1) => ĝ (init p)) (lift E) := by
      have h := (hcontD E hE).comp hinit_c1.contDiffOn hmaps
      exact h.congr (fun p hp => rfl)
    refine hcomp.congr (fun p hp => ?_)
    have hpX : init p ∈ X := hEX hp.1
    have hfin : f' (init p) = f (init p) := extendReal_of_mem hpX
    have hp' : p = snocPt (init p) (f (init p)) := by
      rw [← hp.2]
      exact (snocPt_init_lastCoord p).symm
    show g p = ĝ (init p)
    show g p = g (snocPt (init p) (f' (init p)))
    conv_lhs => rw [hp']
    rw [hfin]

/-- The interval constructor over a singleton base, with C¹ conclusion. -/
theorem subdecomp_ivl_point_contDiff {n : ℕ} {c : Space n}
    (hX : IsCell S n ({c} : Set (Space n)) 0) {a b : EReal} (hab : a < b)
    (g : Space (n + 1) → ℝ) (hg : S.Definable (n + 2) (graphOn g)) :
    ∃ D : Finset (Set (Space (n + 1))),
      (∀ C' ∈ D, ∃ e : ℕ, IsCell S (n + 1) C' e ∧
        C' ⊆ {p : Space (n + 1) | init p ∈ ({c} : Set (Space n)) ∧
          a < (lastCoord p : EReal) ∧ (lastCoord p : EReal) < b}) ∧
        (∀ C' ∈ D, ∀ C'' ∈ D, C' ≠ C'' → Disjoint C' C'') ∧
          (∀ p ∈ {p : Space (n + 1) | init p ∈ ({c} : Set (Space n)) ∧
            a < (lastCoord p : EReal) ∧ (lastCoord p : EReal) < b}, ∃ C' ∈ D, p ∈ C') ∧
            ∀ C' ∈ D, ContDiffOn ℝ 1 g C' := by
  classical
  have hJ : IsCell S 1 {t : Space 1 | a < (t 0 : EReal) ∧ (t 0 : EReal) < b} 1 :=
    IsCell.interval a b hab
  have hJdef : S.Definable 1 {t : Space 1 | a < (t 0 : EReal) ∧ (t 0 : EReal) < b} :=
    IsCell.definable S hJ
  have hφ : DMapOn S univ (fun t : Space 1 => snocPt c (t 0)) := dmapOn_vertical n c
  set G : Space 1 → ℝ := fun t => g (snocPt c (t 0)) with hGdef
  have hG : S.Definable 2 (graphOn G) := definable_graphOn_comp' hφ hg
  obtain ⟨D, hcells, hdisj, hcov, hcont⟩ := exists_subdecomp_one_contDiff hJdef G hG
  set liftV : Set (Space 1) → Set (Space (n + 1)) :=
    fun E => {p : Space (n + 1) | init p = c ∧ (fun _ : Fin 1 => lastCoord p) ∈ E} with hlift
  refine ⟨D.image liftV, ?_, ?_, ?_, ?_⟩
  · intro C' hC'
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hC'
    obtain ⟨e, hEcell, hEJ⟩ := hcells E hE
    have hsubJ : ∀ p : Space (n + 1), init p = c →
        (fun _ : Fin 1 => lastCoord p) ∈ E →
        a < (lastCoord p : EReal) ∧ (lastCoord p : EReal) < b := by
      intro p _ hpE
      exact hEJ hpE
    refine ⟨e, isCell_liftV hX hEcell, ?_⟩
    intro p hp
    exact ⟨mem_singleton_iff.mpr hp.1, hsubJ p hp.1 hp.2⟩
  · intro C' hC' C'' hC'' hne
    obtain ⟨E1, hE1, rfl⟩ := Finset.mem_image.mp hC'
    obtain ⟨E2, hE2, rfl⟩ := Finset.mem_image.mp hC''
    by_cases hEE : E1 = E2
    · subst hEE
      exact absurd rfl hne
    · rw [Set.disjoint_left]
      intro p hp1 hp2
      exact (Set.disjoint_left.mp (hdisj E1 hE1 E2 hE2 hEE)) hp1.2 hp2.2
  · intro p hp
    obtain ⟨hp1, hp2, hp3⟩ := hp
    have hJmem : (fun _ : Fin 1 => lastCoord p) ∈
        {t : Space 1 | a < (t 0 : EReal) ∧ (t 0 : EReal) < b} := ⟨hp2, hp3⟩
    obtain ⟨E, hE, hpE⟩ := hcov _ hJmem
    exact ⟨liftV E, Finset.mem_image.mpr ⟨E, hE, rfl⟩, hp1, hpE⟩
  · intro C' hC'
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hC'
    have hmap : ContDiff ℝ 1 (fun p : Space (n + 1) =>
        (fun _ : Fin 1 => lastCoord p)) :=
      contDiff_pi.mpr (fun _ => contDiff_apply ℝ (fun _ : Fin (n + 1) => ℝ) (Fin.last n))
    have hmaps : MapsTo (fun p : Space (n + 1) => (fun _ : Fin 1 => lastCoord p))
        (liftV E) E := fun p hp => hp.2
    have hcomp : ContDiffOn ℝ 1
        (fun p : Space (n + 1) => G (fun _ : Fin 1 => lastCoord p)) (liftV E) := by
      have h := (hcont E hE).comp hmap.contDiffOn hmaps
      exact h.congr (fun p hp => rfl)
    refine hcomp.congr (fun p hp => ?_)
    show g p = G (fun _ : Fin 1 => lastCoord p)
    show g p = g (snocPt c (lastCoord p))
    rw [show snocPt c (lastCoord p) = p from ?_]
    rw [← hp.1]
    exact snocPt_init_lastCoord p

/-- The interval constructor whenever its base has index zero. -/
theorem subdecomp_ivl_of_index_zero_contDiff {n d : ℕ} {X : Set (Space n)}
    {f g : Space n → EReal} (hX : IsCell S n X d) (hle : d + 1 ≤ 1)
    (hfg : ∀ x ∈ X, f x < g x) (g₀ : Space (n + 1) → ℝ)
    (hg₀ : S.Definable (n + 2) (graphOn g₀)) :
    ∃ D : Finset (Set (Space (n + 1))),
      (∀ C' ∈ D, ∃ e : ℕ, IsCell S (n + 1) C' e ∧
        C' ⊆ {p : Space (n + 1) | init p ∈ X ∧ f (init p) < (lastCoord p : EReal) ∧
          (lastCoord p : EReal) < g (init p)}) ∧
        (∀ C' ∈ D, ∀ C'' ∈ D, C' ≠ C'' → Disjoint C' C'') ∧
          (∀ p ∈ {p : Space (n + 1) | init p ∈ X ∧ f (init p) < (lastCoord p : EReal) ∧
            (lastCoord p : EReal) < g (init p)}, ∃ C' ∈ D, p ∈ C') ∧
            ∀ C' ∈ D, ContDiffOn ℝ 1 g₀ C' := by
  have hd0 : d = 0 := by omega
  have hX0 : IsCell S n X 0 := hd0 ▸ hX
  obtain ⟨c, hc⟩ := IsCell.nonempty hX
  have hXe : X = {c} := by
    ext y
    refine ⟨fun hy => mem_singleton_iff.mpr
      (isCell_subsingleton_of_index_zero hX0 rfl hy hc), ?_⟩
    intro hy
    rw [mem_singleton_iff] at hy
    subst hy
    exact hc
  have hXc : IsCell S n ({c} : Set (Space n)) 0 := hXe ▸ hX0
  have hab : f c < g c := hfg c hc
  have hset : {p : Space (n + 1) | init p ∈ X ∧ f (init p) < (lastCoord p : EReal) ∧
      (lastCoord p : EReal) < g (init p)} =
      {p : Space (n + 1) | init p ∈ ({c} : Set (Space n)) ∧
        f c < (lastCoord p : EReal) ∧ (lastCoord p : EReal) < g c} := by
    rw [hXe]
    ext p
    constructor
    · rintro ⟨h1, h2, h3⟩
      rw [mem_singleton_iff] at h1
      exact ⟨h1, by rw [h1] at h2; exact h2, by rw [h1] at h3; exact h3⟩
    · rintro ⟨h1, h2, h3⟩
      rw [mem_singleton_iff] at h1
      exact ⟨h1, by rw [h1]; exact h2, by rw [h1]; exact h3⟩
  rw [hset]
  exact subdecomp_ivl_point_contDiff hXc hab g₀ hg₀

/-- C¹ sub-decomposition of every cell of index at most one. -/
theorem subdecomp_of_index_le_one_contDiff :
    ∀ (n : ℕ) (C : Set (Space n)) (d : ℕ), IsCell S n C d → d ≤ 1 →
      ∀ (g : Space n → ℝ), S.Definable (n + 1) (graphOn g) →
        ∃ D : Finset (Set (Space n)),
          (∀ C' ∈ D, ∃ e : ℕ, IsCell S n C' e ∧ C' ⊆ C) ∧
            (∀ C' ∈ D, ∀ C'' ∈ D, C' ≠ C'' → Disjoint C' C'') ∧
              (∀ p ∈ C, ∃ C' ∈ D, p ∈ C') ∧ ∀ C' ∈ D, ContDiffOn ℝ 1 g C' := by
  intro n C d hC
  induction hC with
  | point r =>
      intro _ g hg
      have hsub : ∀ x ∈ ({x : Space 1 | x 0 = r} : Set (Space 1)),
          ∀ y ∈ ({x : Space 1 | x 0 = r} : Set (Space 1)), x = y := by
        intro x hx y hy
        funext i
        rw [Subsingleton.elim i 0]
        exact hx.trans hy.symm
      obtain ⟨D, hD, hcov, -⟩ := cellRefine_of_subsingleton hsub g
      refine ⟨D, ?_, ?_, hcov, ?_⟩
      · intro C' hC'
        obtain rfl := hD C' hC'
        exact ⟨0, IsCell.point r, subset_rfl⟩
      · intro C' hC' C'' hC'' hne
        rw [hD C' hC', hD C'' hC''] at hne
        exact absurd rfl hne
      · intro C' hC'
        obtain rfl := hD C' hC'
        have hP : {x : Space 1 | x 0 = r} = {(fun _ : Fin 1 => r)} := by
          ext x
          simp only [mem_ofPred_eq, mem_singleton_iff]
          constructor
          · intro hx
            funext i
            rw [Subsingleton.elim i 0]
            exact hx
          · intro hx
            rw [hx]
        rw [hP]
        intro x hx
        rw [mem_singleton_iff] at hx
        subst x
        exact contDiffWithinAt_singleton
  | interval a b hab =>
      intro _ g hg
      exact exists_subdecomp_one_contDiff
        (IsCell.definable S (IsCell.interval a b hab)) g hg
  | graph hX hf hgr ih =>
      intro hd g hg
      exact subdecomp_graph_contDiff (IsCell.definable S hX) hf hgr (ih hd) g hg
  | ivl hX hf hg' hfd hgd hfg ih =>
      intro hd g hg
      exact subdecomp_ivl_of_index_zero_contDiff hX hd hfg g hg

/-- All lower-dimensional cells in `Space 2` have C¹ refinement. -/
theorem cellRefineContDiff_two : CellRefineContDiff S 2 := by
  intro C d hC hd
  exact subdecomp_of_index_le_one_contDiff 2 C d hC (by omega)

/-- C¹ piecewise decomposition from a definable, open-dense C¹ locus and C¹
refinement of lower-index cells.  This is the C¹ form of the existing
`piecewiseContinuity_of_cellRefine` argument. -/
theorem piecewiseContDiff_of_cellRefine {n : ℕ} (hcd : CellDecomposition S n)
    (hoc : OpenSubsetContDiffOC S n) (href : CellRefineContDiff S n) :
    PiecewiseContDiff S n := by
  classical
  intro f hf
  obtain ⟨hW, hoc'⟩ := hoc f hf
  obtain ⟨D, hD⟩ := hcd (contDiffLocus f) hW
  have hcell : ∀ C ∈ D, ∃ d : ℕ, IsCell S n C d := fun C hC => hD.1 C hC
  have hdisj : ∀ C ∈ D, ∀ C' ∈ D, C ≠ C' → Disjoint C C' :=
    fun C hC C' hC' hne => hD.2.1 C hC C' hC' hne
  have hcover : ∀ p : Space n, ∃ C ∈ D, p ∈ C := fun p => hD.2.2.1 p
  have hpart : Partitions D (contDiffLocus f) := hD.2.2.2
  have hloc : ∀ C ∈ D, ∃ E : Finset (Set (Space n)),
      (∀ C' ∈ E, ∃ e : ℕ, IsCell S n C' e ∧ C' ⊆ C) ∧
        (∀ C' ∈ E, ∀ C'' ∈ E, C' ≠ C'' → Disjoint C' C'') ∧
          (∀ p ∈ C, ∃ C' ∈ E, p ∈ C') ∧ ∀ C' ∈ E, ContDiffOn ℝ 1 f C' := by
    intro C hC
    obtain ⟨d, hCd⟩ := hcell C hC
    rcases hpart C hC with hsub | hdis
    · refine ⟨{C}, ?_, ?_, ?_, ?_⟩
      · intro C' hC'
        rw [Finset.mem_singleton] at hC'
        subst C'
        exact ⟨d, hCd, subset_rfl⟩
      · intro C' hC' C'' hC'' hne
        rw [Finset.mem_singleton] at hC' hC''
        subst C'
        subst C''
        exact absurd rfl hne
      · intro p hp
        exact ⟨C, Finset.mem_singleton_self C, hp⟩
      · intro C' hC'
        rw [Finset.mem_singleton] at hC'
        subst C'
        intro x hx
        have hxW := hsub hx
        change ContDiffAt ℝ 1 f x at hxW
        exact hxW.contDiffWithinAt
    · have hdef : S.Definable n C := IsCell.definable S hCd
      have hdlt : d < n := by
        rcases isCell_dimension_dichotomy S hCd with ⟨hdn, hopen⟩ | ⟨hdlt, -⟩
        · exfalso
          obtain ⟨x, hx⟩ := IsCell.nonempty hCd
          obtain ⟨v, hvC, hvW⟩ := hoc' C hdef hopen ⟨x, hx⟩
          exact disjoint_left.mp hdis hvC hvW
        · exact hdlt
      exact href C d hCd hdlt f hf
  choose E hE using hloc
  set E' : Set (Space n) → Finset (Set (Space n)) :=
    fun C => if h : C ∈ D then E C h else ∅ with hE'def
  have hE' : ∀ C (hC : C ∈ D), E' C = E C hC := by
    intro C hC
    simp only [hE'def]
    rw [dif_pos hC]
  refine ⟨D.biUnion E', ?_, ?_, ?_, ?_⟩
  · intro C' hC'
    obtain ⟨C, hC, hCE⟩ := Finset.mem_biUnion.mp hC'
    rw [hE' C hC] at hCE
    obtain ⟨e, hce, -⟩ := (hE C hC).1 C' hCE
    exact ⟨e, hce⟩
  · intro C' hC' C'' hC'' hne
    obtain ⟨C1, hC1, h1⟩ := Finset.mem_biUnion.mp hC'
    obtain ⟨C2, hC2, h2⟩ := Finset.mem_biUnion.mp hC''
    rw [hE' C1 hC1] at h1
    rw [hE' C2 hC2] at h2
    by_cases hCC : C1 = C2
    · subst hCC
      exact (hE C1 hC1).2.1 C' h1 C'' h2 hne
    · have hd : Disjoint C1 C2 := hdisj C1 hC1 C2 hC2 hCC
      obtain ⟨-, -, hs1⟩ := (hE C1 hC1).1 C' h1
      obtain ⟨-, -, hs2⟩ := (hE C2 hC2).1 C'' h2
      exact hd.mono hs1 hs2
  · intro p
    obtain ⟨C, hC, hp⟩ := hcover p
    obtain ⟨C', hC', hp'⟩ := (hE C hC).2.2.1 p hp
    exact ⟨C', Finset.mem_biUnion.mpr ⟨C, hC, by rw [hE' C hC]; exact hC'⟩, hp'⟩
  · intro C' hC'
    obtain ⟨C, hC, hCE⟩ := Finset.mem_biUnion.mp hC'
    rw [hE' C hC] at hCE
    exact (hE C hC).2.2.2 C' hCE

/-- In dimension two, the entire remaining input to piecewise-C¹ decomposition
is the open-subset C¹-locus property. -/
theorem piecewiseContDiff_two_of_openSubset (hoc : OpenSubsetContDiffOC S 2) :
    PiecewiseContDiff S 2 :=
  piecewiseContDiff_of_cellRefine (cellDecomposition_two (S := S)) hoc
    (cellRefineContDiff_two (S := S))

end
end CountingOMinimal

#print axioms CountingOMinimal.piecewiseContDiff_two_of_openSubset
#print axioms CountingOMinimal.piecewiseContDiff_of_cellRefine
#print axioms CountingOMinimal.cellRefineContDiff_two
#print axioms CountingOMinimal.subdecomp_of_index_le_one_contDiff
#print axioms CountingOMinimal.subdecomp_ivl_of_index_zero_contDiff
#print axioms CountingOMinimal.subdecomp_ivl_point_contDiff
#print axioms CountingOMinimal.exists_subdecomp_one_contDiff
#print axioms CountingOMinimal.subdecomp_graph_contDiff
#print axioms CountingOMinimal.c1RefinedBase_of_cdFam_pc
#print axioms CountingOMinimal.finite_nondifferentiable
#print axioms CountingOMinimal.piecewiseContDiff_one
#print axioms CountingOMinimal.c1RefinedBase_one
