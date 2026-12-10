/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: H²-finiteness of a definable graph over a planar 2-cell — surfaces in ℝ³

Paper context: §5, Proposition 5.6, and the `d = 2` finiteness plan (`docs/plan.md` §5w).  This file
proves the planar case of `H²`-finiteness **unconditionally**:

* `PlanarBoundedGraphCellTwoExactMeasureFinite S` — for a cell `B ⊆ Space 2` of index 2, a
  continuous `f` with definable graph over `B`, and bounded graph, `H 3 2 (graph) ≠ ⊤`;
* `H_graph_cell_two_ne_top` — the same in capstone-facing form (the `n = 2` case of the shape that
  `Section5/TwoDimAssembly.lean` needs).

The proof is the corrected three-region argument, and it does not need the original `C¹` or even
continuity of `f` on the whole base: a `C¹` refinement of the base is taken *adapted to the sign loci
of the two partials* (`definable_zero_lt_of_graphOn`, `definable_lt_zero_of_graphOn`), and then

* on the small region both partials are bounded, so the landed `AreaFiniteness` applies;
* on the `y`-dominant region, cells are vertically order-connected
  (`ordConnectedVertical_of_isCell_two`) and the sign of `f_y` is constant on each cell, so `f` is
  monotone or antitone along vertical slices and the side-first projection is injective with a
  bounded-derivative inverse (`H_surface_dominantY_ne_top_of_oneSign`,
  `H_surface_dominantY_ne_top_of_definable_isBounded`);
* on the `x`-dominant region the argument is transported through the coordinate swap
  (`H_permIso_image`, `surfaceParam_perm_swap`, `dominantYRegion_swap_image`,
  `H_surface_dominantX_ne_top_of_definable_isBounded`) — this is what allows the cell's convex
  direction to be aligned with the dominant partial without changing the set;
* cells of index `≤ 1` contribute nothing (`graphOver_measure_eq_zero_of_index_le_one`).

Not covered here: a graph over a 2-cell in `Space n` with `n ≥ 3` — the general `d = 2` case needs a
vector-valued reduction, which is not proved and not claimed.

Provenance: swarm `smxena9sl`, member m3; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.TwoDimAssembly
import CountingOMinimal.Section5.FinitenessTwo
import CountingOMinimal.Section3.C1Band

namespace CountingOMinimal
namespace PlanarGraphAssembly

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory Topology ContDiff

noncomputable section

/-- The scalar graph over a prescribed base. -/
def graphOver {n : ℕ} (B : Set (Space n)) (f : Space n → ℝ) : Set (Space (n + 1)) :=
  {q | init q ∈ B ∧ lastCoord q = f (init q)}

lemma graphOver_eq_graphOn_inter {B : Set FinitenessTwo.Plane} {f : FinitenessTwo.Plane → ℝ} :
    graphOver B f = graphOn f ∩ {p | init p ∈ B} := by
  ext p
  simp only [graphOver, graphOn, mem_inter_iff, mem_ofPred_eq]
  constructor <;> rintro ⟨h1, h2⟩
  · exact ⟨h2.symm, h1⟩
  · exact ⟨h2, h1.symm⟩

/-- The full-index analytic input for the planar assembly.  Its graph is bounded and
 definable, but no openness, convexity, derivative bound or projection injectivity is
 assumed separately: full index two already gives openness in the plane. -/
def C1FullCellGraphMeasureFinite (S : OMinStructure) : Prop :=
  ∀ {B : Set (Space 2)} {f : Space 2 → ℝ}, IsCell S 2 B 2 →
    ContDiffOn ℝ 1 f B → S.Definable 3 (graphOver B f) →
    Bornology.IsBounded (graphOver B f) → H 3 2 (graphOver B f) ≠ ⊤

/-- Planar-base form of `BoundedGraphCellTwoExactMeasureFinite`. -/
def PlanarBoundedGraphCellTwoExactMeasureFinite (S : OMinStructure) : Prop :=
  ∀ {B : Set (Space 2)} {f : Space 2 → ℝ}, IsCell S 2 B 2 →
    ContinuousOn f B → S.Definable 3 (graphOver B f) →
    Bornology.IsBounded (graphOver B f) → H 3 2 (graphOver B f) ≠ ⊤

/-- A bounded graph has bounded base. -/
lemma isBounded_base_of_isBounded_graphOver {n : ℕ} {B : Set (Space n)} {f : Space n → ℝ}
    (hbdd : Bornology.IsBounded (graphOver B f)) : Bornology.IsBounded B := by
  have himage : (fun q : Space (n + 1) => init q) '' graphOver B f = B := by
    exact init_image_graph
  rw [← himage]
  exact Ruled.lipschitzWith_init_eval.isBounded_image hbdd

/-- Restricted graph definability, with the same orientation as `IsCell.graph`. -/
lemma definable_graphOver_of_subset {S : OMinStructure} {n : ℕ}
    {B C : Set (Space n)} {f : Space n → ℝ}
    (hC : S.Definable n C) (hCB : C ⊆ B) (hgr : S.Definable (n + 1) (graphOver B f)) :
    S.Definable (n + 1) (graphOver C f) := by
  have hcyl : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ C} :=
    S.definable_cons n hC
  have heq : graphOver C f = {p : Space (n + 1) | init p ∈ C} ∩ graphOver B f := by
    ext p
    simp only [graphOver, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hpC, hpval⟩
      exact ⟨hpC, hCB hpC, hpval⟩
    · rintro ⟨hpC, -, hpval⟩
      exact ⟨hpC, hpval⟩
  rw [heq]
  exact lemma_3_1_i_proof S hcyl hgr

/-- Lower-index graphs are H²-null, with no C¹ or projection hypothesis. -/
lemma graphOver_measure_eq_zero_of_index_le_one {S : OMinStructure} {n e : ℕ}
    {B : Set (Space n)} {f : Space n → ℝ} (hB : IsCell S n B e) (he : e ≤ 1)
    (hf : ContinuousOn f B) (hgr : S.Definable (n + 1) (graphOver B f))
    (hbdd : Bornology.IsBounded (graphOver B f)) : H (n + 1) 2 (graphOver B f) = 0 := by
  have hgraph : IsCell S (n + 1) (graphOver B f) e := IsCell.graph hB hf hgr
  by_cases he1 : e = 1
  · subst e
    exact (OneDim.isHJRctifiable_cell_of_index_one S hgraph hbdd).higher_measure_eq_zero
      (by omega)
  · have he0 : e = 0 := by omega
    subst e
    exact OneDim.IsCell.measure_eq_zero_of_index_zero hgraph (by omega)


/-- C¹ refinement reduces the original planar graph problem to full-index C¹ cells.
 All lower-index cells, graph restrictions, boundedness and the finite union are handled here. -/
theorem planarBoundedGraphCellTwoExactMeasureFinite_of_c1FullCells
    (S : OMinStructure) (hfull : C1FullCellGraphMeasureFinite S) :
    PlanarBoundedGraphCellTwoExactMeasureFinite S := by
  classical
  intro B f hB hf hgr hbdd
  have hBdef : S.Definable 2 B := IsCell.definable S hB
  have hreal : DRealOn S 2 B f := by
    have hset : {p : Space 3 | init p ∈ B ∧ f (init p) = lastCoord p} = graphOver B f := by
      ext p
      simp only [graphOver, mem_ofPred_eq]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, h2.symm⟩
    rw [DRealOn, hset]
    exact hgr
  let f₀ : Space 2 → ℝ := extendReal B f
  have hf₀def : S.Definable 3 (graphOn f₀) := definable_graphOn_extendReal hBdef hreal
  obtain ⟨D, hDcell, -, hDcover, hDc1⟩ :=
    exists_subdecomp_contDiff_of_c1RefinedBase
      (BandStep.c1RefinedBase_pos_all_proved S 2 (by norm_num)) hBdef f₀ hf₀def
  have hcover : graphOver B f ⊆ ⋃ C ∈ (D : Set (Set (Space 2))), graphOver C f := by
    intro q hq
    obtain ⟨C, hCD, hqC⟩ := hDcover (init q) hq.1
    simp only [mem_iUnion]
    exact ⟨C, hCD, hqC, hq.2⟩
  have hfin : H 3 2 (⋃ C ∈ (D : Set (Set (Space 2))), graphOver C f) ≠ ⊤ := by
    apply measure_biUnion_ne_top D.finite_toSet
    intro C hCD
    obtain ⟨e, hC, hCB⟩ := hDcell C hCD
    have hCdef : S.Definable 2 C := IsCell.definable S hC
    have hCgr : S.Definable 3 (graphOver C f) :=
      definable_graphOver_of_subset hCdef hCB hgr
    have hCbdd : Bornology.IsBounded (graphOver C f) := hbdd.subset (by
      intro q hq
      exact ⟨hCB hq.1, hq.2⟩)
    by_cases he2 : e = 2
    · subst e
      have hfC : ContDiffOn ℝ 1 f C := (hDc1 C hCD).congr (fun x hx =>
        (extendReal_of_mem (hCB hx)).symm)
      exact hfull hC hfC hCgr hCbdd
    · have he : e ≤ 1 := by
        have hle := hC.index_le
        omega
      rw [graphOver_measure_eq_zero_of_index_le_one hC he (hf.mono hCB) hCgr hCbdd]
      simp
  exact ne_top_of_le_ne_top hfin (measure_mono hcover)


/-- Boundedness of the height values on a bounded graph. -/
lemma isBounded_image_of_isBounded_graphOver {n : ℕ} {B : Set (Space n)} {f : Space n → ℝ}
    (hbdd : Bornology.IsBounded (graphOver B f)) : Bornology.IsBounded (f '' B) := by
  have himage : (fun q : Space (n + 1) => lastCoord q) '' graphOver B f = f '' B := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨init q, hq.1, hq.2.symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨snocPt x (f x), ⟨by simpa using hx, by simp⟩, by simp⟩
  rw [← himage]
  exact Ruled.lipschitzWith_lastCoord_eval.isBounded_image hbdd

/-- One non-strict sign on a set. -/
def OneSignOn {n : ℕ} (g : Space n → ℝ) (C : Set (Space n)) : Prop :=
  (∀ p ∈ C, 0 ≤ g p) ∨ (∀ p ∈ C, g p ≤ 0)

lemma oneSignOn_of_partitions {n : ℕ} {g : Space n → ℝ}
    {D : Finset (Set (Space n))} {C : Set (Space n)} (hCD : C ∈ D)
    (hpos : Partitions D {p | 0 < g p}) (hneg : Partitions D {p | g p < 0}) :
    OneSignOn g C := by
  rcases hpos C hCD with hp | hp
  · exact Or.inl fun p hpC => (hp hpC).le
  · rcases hneg C hCD with hn | hn
    · exact Or.inr fun p hpC => (hn hpC).le
    · refine Or.inl fun p hpC => le_of_not_gt ?_
      intro hpn
      exact Set.disjoint_left.mp hn hpC hpn

lemma fderivCoord_plane_zero (f : FinitenessTwo.Plane → ℝ) (p : FinitenessTwo.Plane) :
    DefinableFDeriv.fderivCoord f p 0 = (fderiv ℝ f p) ![1, 0] := by
  simp only [DefinableFDeriv.fderivCoord, DefinableFDeriv.clmCoords]
  congr 1
  funext i
  fin_cases i <;> simp [Pi.single_apply]

lemma fderivCoord_plane_one (f : FinitenessTwo.Plane → ℝ) (p : FinitenessTwo.Plane) :
    DefinableFDeriv.fderivCoord f p 1 = (fderiv ℝ f p) ![0, 1] := by
  simp only [DefinableFDeriv.fderivCoord, DefinableFDeriv.clmCoords]
  congr 1
  funext i
  fin_cases i <;> simp [Pi.single_apply]

/-- The strict positive locus of a definable scalar function. -/
lemma definable_zero_lt_of_graphOn {S : OMinStructure} {n : ℕ} {g : Space n → ℝ}
    (hg : S.Definable (n + 1) (graphOn g)) : S.Definable n {p | 0 < g p} := by
  have hlast : S.Definable (n + 1) {p : Space (n + 1) | 0 < lastCoord p} := by
    have h := definable_lt_coord_const (S := S) (N := n + 1) 0 (Fin.last n)
    exact h
  have hinter : S.Definable (n + 1) (graphOn g ∩ {p | 0 < lastCoord p}) :=
    lemma_3_1_i_proof S hg hlast
  have hp := definable_projLast (S := S) (m := n) 1 hinter
  have hset : {x : Space n | ∃ z : Space 1, pair x z ∈
      (graphOn g ∩ {p | 0 < lastCoord p})} = {p | 0 < g p} := by
    ext x
    constructor
    · rintro ⟨z, hz, hpos⟩
      change g (init (pair x z)) = lastCoord (pair x z) at hz
      rw [init_pair_one, lastCoord_pair_one] at hz
      change 0 < lastCoord (pair x z) at hpos
      rw [lastCoord_pair_one] at hpos
      change 0 < g x
      rwa [hz]
    · intro hx
      refine ⟨fun _ => g x, ?_, ?_⟩
      · change g (init (pair x (fun _ => g x))) = lastCoord (pair x (fun _ => g x))
        rw [init_pair_one, lastCoord_pair_one]
      · change 0 < lastCoord (pair x (fun _ => g x))
        rw [lastCoord_pair_one]
        exact hx
  rwa [hset] at hp

/-- The strict negative locus of a definable scalar function. -/
lemma definable_lt_zero_of_graphOn {S : OMinStructure} {n : ℕ} {g : Space n → ℝ}
    (hg : S.Definable (n + 1) (graphOn g)) : S.Definable n {p | g p < 0} := by
  have hlast : S.Definable (n + 1) {p : Space (n + 1) | lastCoord p < 0} := by
    have h := definable_lt_const_coord (S := S) (N := n + 1) 0 (Fin.last n)
    exact h
  have hinter : S.Definable (n + 1) (graphOn g ∩ {p | lastCoord p < 0}) :=
    lemma_3_1_i_proof S hg hlast
  have hp := definable_projLast (S := S) (m := n) 1 hinter
  have hset : {x : Space n | ∃ z : Space 1, pair x z ∈
      (graphOn g ∩ {p | lastCoord p < 0})} = {p | g p < 0} := by
    ext x
    constructor
    · rintro ⟨z, hz, hneg⟩
      change g (init (pair x z)) = lastCoord (pair x z) at hz
      rw [init_pair_one, lastCoord_pair_one] at hz
      change lastCoord (pair x z) < 0 at hneg
      rw [lastCoord_pair_one] at hneg
      change g x < 0
      rwa [hz]
    · intro hx
      refine ⟨fun _ => g x, ?_, ?_⟩
      · change g (init (pair x (fun _ => g x))) = lastCoord (pair x (fun _ => g x))
        rw [init_pair_one, lastCoord_pair_one]
      · change lastCoord (pair x (fun _ => g x)) < 0
        rw [lastCoord_pair_one]
        exact hx
  rwa [hset] at hp


/-- Full-index planar cells have order-connected vertical sections. -/
lemma ordConnectedVertical_of_isCell_two {S : OMinStructure} {B : Set (Space 2)}
    (hC : IsCell S 2 B 2) : FinitenessTwo.OrdConnectedVertical B := by
  intro x
  cases hC with
  | graph hX hf hdef =>
      have hle := hX.index_le
      omega
  | ivl hX hf hg hfd hgd hfg =>
      have hinit (y : ℝ) : init (![x, y] : FinitenessTwo.Plane) = (fun _ : Fin 1 => x) := by
        funext i
        fin_cases i
        rfl
      have hlast (y : ℝ) : lastCoord (![x, y] : FinitenessTwo.Plane) = y := by
        rfl
      constructor
      intro a ha b hb z hz
      simp only [mem_ofPred_eq, hinit, hlast] at ha hb ⊢
      refine ⟨ha.1, ?_, ?_⟩
      · apply lt_of_lt_of_le ha.2.1
        exact_mod_cast hz.1
      · apply lt_of_le_of_lt _ hb.2.2
        exact_mod_cast hz.2

/-- Decreasing vertical sections. -/
def VerticalAntiOn (f : FinitenessTwo.Plane → ℝ) (B : Set FinitenessTwo.Plane) : Prop :=
  ∀ x, AntitoneOn (fun y => f ![x, y]) {y | ![x, y] ∈ B}

lemma verticalMonoOn_of_deriv_nonneg {f : FinitenessTwo.Plane → ℝ} {B : Set FinitenessTwo.Plane}
    (hB : IsOpen B) (hf : ContDiffOn ℝ 1 f B)
    (hconn : FinitenessTwo.OrdConnectedVertical B)
    (hsign : ∀ p ∈ B, 0 ≤ (fderiv ℝ f p) ![0, 1]) :
    FinitenessTwo.VerticalMonoOn f B := by
  intro x
  let S : Set ℝ := {y | ![x, y] ∈ B}
  have hc : Continuous (fun y : ℝ => (![x, y] : FinitenessTwo.Plane)) := by fun_prop
  have hSo : IsOpen S := hB.preimage hc
  have hderiv (y : ℝ) (hy : y ∈ S) :
      HasDerivAt (fun y => f ![x, y]) ((fderiv ℝ f ![x, y]) ![0, 1]) y :=
    FinitenessTwo.hasDerivAt_verticalSlice
      ((hf.contDiffAt (hB.mem_nhds hy)).differentiableAt one_ne_zero)
  apply monotoneOn_of_deriv_nonneg (hconn x).convex
  · intro y hy
    exact (hderiv y hy).continuousAt.continuousWithinAt
  · rw [hSo.interior_eq]
    intro y hy
    exact (hderiv y hy).differentiableAt.differentiableWithinAt
  · rw [hSo.interior_eq]
    intro y hy
    rw [(hderiv y hy).deriv]
    exact hsign _ hy

lemma verticalAntiOn_of_deriv_nonpos {f : FinitenessTwo.Plane → ℝ} {B : Set FinitenessTwo.Plane}
    (hB : IsOpen B) (hf : ContDiffOn ℝ 1 f B)
    (hconn : FinitenessTwo.OrdConnectedVertical B)
    (hsign : ∀ p ∈ B, (fderiv ℝ f p) ![0, 1] ≤ 0) : VerticalAntiOn f B := by
  intro x
  let S : Set ℝ := {y | ![x, y] ∈ B}
  have hc : Continuous (fun y : ℝ => (![x, y] : FinitenessTwo.Plane)) := by fun_prop
  have hSo : IsOpen S := hB.preimage hc
  have hderiv (y : ℝ) (hy : y ∈ S) :
      HasDerivAt (fun y => f ![x, y]) ((fderiv ℝ f ![x, y]) ![0, 1]) y :=
    FinitenessTwo.hasDerivAt_verticalSlice
      ((hf.contDiffAt (hB.mem_nhds hy)).differentiableAt one_ne_zero)
  apply antitoneOn_of_deriv_nonpos (hconn x).convex
  · intro y hy
    exact (hderiv y hy).continuousAt.continuousWithinAt
  · rw [hSo.interior_eq]
    intro y hy
    exact (hderiv y hy).differentiableAt.differentiableWithinAt
  · rw [hSo.interior_eq]
    intro y hy
    rw [(hderiv y hy).deriv]
    exact hsign _ hy

lemma injOn_sideFirst_neg {f : FinitenessTwo.Plane → ℝ} {U : Set FinitenessTwo.Plane}
    (h : InjOn (FinitenessTwo.sideFirst (-f)) U) :
    InjOn (FinitenessTwo.sideFirst f) U := by
  intro p hp q hq heq
  apply h hp hq
  have h0 := congrArg (fun r : FinitenessTwo.Plane => r 0) heq
  have h1 := congrArg (fun r : FinitenessTwo.Plane => r 1) heq
  funext i
  fin_cases i
  · exact h0
  · change -f p = -f q
    change f p = f q at h1
    rw [h1]

lemma injOn_sideFirst_large_of_verticalAnti {f : FinitenessTwo.Plane → ℝ}
    {B : Set FinitenessTwo.Plane} (hB : IsOpen B) (hf : ContDiffOn ℝ 1 f B)
    (hanti : VerticalAntiOn f B) (hconn : FinitenessTwo.OrdConnectedVertical B) :
    InjOn (FinitenessTwo.sideFirst f)
      (B ∩ {p | 1 < ‖(fderiv ℝ f p) ![0, 1]‖}) := by
  apply injOn_sideFirst_neg
  have hmono : FinitenessTwo.VerticalMonoOn (-f) B := by
    intro x
    exact (hanti x).neg
  simpa only [fderiv_neg, ContinuousLinearMap.neg_apply, norm_neg] using
    FinitenessTwo.injOn_sideFirst_large_of_verticalMono (f := -f) hB hf.neg hmono hconn

/-- Finite area on the open large-second-partial region, from one sign on the
 whole patch and order-connected vertical sections. -/
lemma H_surface_dominantY_ne_top_of_oneSign
    {f : FinitenessTwo.Plane → ℝ} {B : Set FinitenessTwo.Plane}
    (hB : IsOpen B) (hBbdd : Bornology.IsBounded B) (hf : ContDiffOn ℝ 1 f B)
    (hfbbdd : Bornology.IsBounded (f '' B))
    (hconn : FinitenessTwo.OrdConnectedVertical B)
    (hsign : OneSignOn (fun p => (fderiv ℝ f p) ![0, 1]) B) :
    H 3 2 (FinitenessTwo.surfaceParam f '' FinitenessTwo.dominantYRegion f B) ≠ ⊤ := by
  have hDx : ContinuousOn (fun p => ((fderiv ℝ f p) ![1, 0])) B :=
    (hf.continuousOn_fderiv_of_isOpen hB le_rfl).clm_apply continuousOn_const
  have hDy : ContinuousOn (fun p => ((fderiv ℝ f p) ![0, 1])) B :=
    (hf.continuousOn_fderiv_of_isOpen hB le_rfl).clm_apply continuousOn_const
  have hlargeYOpen : IsOpen (FinitenessTwo.dominantYRegion f B) :=
    FinitenessTwo.isOpen_inter_lt_of_continuousOn₂
      (FinitenessTwo.isOpen_inter_lt_of_continuousOn hB hDy.norm 1)
      (hDx.norm.mono inter_subset_left)
      ((continuousOn_const.mul hDy.norm).mono inter_subset_left)
  have hlargeYB : FinitenessTwo.dominantYRegion f B ⊆ B := fun p hp => hp.1.1
  have hinjLarge : InjOn (FinitenessTwo.sideFirst f)
      (B ∩ {p | 1 < ‖(fderiv ℝ f p) ![0, 1]‖}) := by
    rcases hsign with hy | hy
    · exact FinitenessTwo.injOn_sideFirst_large_of_verticalMono hB hf
        (verticalMonoOn_of_deriv_nonneg hB hf hconn hy) hconn
    · exact injOn_sideFirst_large_of_verticalAnti hB hf
        (verticalAntiOn_of_deriv_nonpos hB hf hconn hy) hconn
  have hinj : InjOn (FinitenessTwo.sideFirst f) (FinitenessTwo.dominantYRegion f B) := by
    apply hinjLarge.mono
    rintro p ⟨⟨hpB, hy⟩, hyx⟩
    exact ⟨hpB, hy⟩
  apply FinitenessTwo.H_inverseSurfaceY_ne_top hlargeYOpen (hBbdd.subset hlargeYB)
    (hf.mono hlargeYB) hinj (hfbbdd.subset (image_mono hlargeYB))
  · rintro p ⟨⟨hpB, hy⟩, hyx⟩
    change 1 < ‖(fderiv ℝ f p) ![0, 1]‖ at hy
    simpa only [Real.norm_eq_abs] using hy.le
  · rintro p ⟨⟨hpB, hy⟩, hyx⟩
    change ‖(fderiv ℝ f p) ![1, 0]‖ < 2 * ‖(fderiv ℝ f p) ![0, 1]‖ at hyx
    simpa only [Real.norm_eq_abs] using hyx.le


/-- After sign-adapted C¹ refinement, every bounded definable graph has finite
 area on its dominant-second-partial region.  No original differentiability or
 openness assumption is needed. -/
lemma H_surface_dominantY_ne_top_of_definable_isBounded
    (S : OMinStructure) {B : Set (Space 2)} {f : Space 2 → ℝ}
    (hBdef : S.Definable 2 B) (hgr : S.Definable 3 (graphOver B f))
    (hbdd : Bornology.IsBounded (graphOver B f)) :
    H 3 2 (FinitenessTwo.surfaceParam f '' FinitenessTwo.dominantYRegion f B) ≠ ⊤ := by
  classical
  have hreal : DRealOn S 2 B f := by
    have hset : {p : Space 3 | init p ∈ B ∧ f (init p) = lastCoord p} = graphOver B f := by
      ext p
      simp only [graphOver, mem_ofPred_eq]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, h2.symm⟩
    rw [DRealOn, hset]
    exact hgr
  let f₀ : Space 2 → ℝ := extendReal B f
  have hf₀def : S.Definable 3 (graphOn f₀) := definable_graphOn_extendReal hBdef hreal
  let dy₀ : Space 2 → ℝ := fun p => DefinableFDeriv.fderivCoord f₀ p 1
  have hdy₀def : S.Definable 3 (graphOn dy₀) :=
    DefinableFDeriv.definable_fderivCoord_apply_graph S hf₀def 1
  have hposdef : S.Definable 2 {p | 0 < dy₀ p} := definable_zero_lt_of_graphOn hdy₀def
  have hnegdef : S.Definable 2 {p | dy₀ p < 0} := definable_lt_zero_of_graphOn hdy₀def
  obtain ⟨D, ⟨hDcell, -, hDcover, hBpart⟩, hsignParts, hDc1⟩ :=
    (BandStep.c1RefinedBase_pos_all_proved S 2 (by norm_num))
      ({ {p | 0 < dy₀ p}, {p | dy₀ p < 0} } : Finset (Set (Space 2))) {f₀} B
      (by
        intro A hA
        simp only [Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl
        · exact hposdef
        · exact hnegdef)
      (by simpa using hf₀def) hBdef
  let E : Finset (Set (Space 2)) := D.filter (fun C => decide (C ⊆ B))
  have hBbdd : Bornology.IsBounded B := isBounded_base_of_isBounded_graphOver hbdd
  have hfbbdd : Bornology.IsBounded (f '' B) := isBounded_image_of_isBounded_graphOver hbdd
  have hcover : FinitenessTwo.surfaceParam f '' FinitenessTwo.dominantYRegion f B ⊆
      ⋃ C ∈ (E : Set (Set (Space 2))),
        FinitenessTwo.surfaceParam f '' FinitenessTwo.dominantYRegion f C := by
    rintro q ⟨p, hp, rfl⟩
    obtain ⟨C, hCD, hpC⟩ := hDcover p
    have hCB : C ⊆ B := by
      rcases hBpart C hCD with hCB | hdisj
      · exact hCB
      · exact absurd (Set.disjoint_left.mp hdisj hpC hp.1.1) not_false
    have hCE : C ∈ E := Finset.mem_filter.mpr ⟨hCD, decide_eq_true hCB⟩
    simp only [mem_iUnion]
    exact ⟨C, hCE, p, ⟨⟨hpC, hp.1.2⟩, hp.2⟩, rfl⟩
  have hfin : H 3 2 (⋃ C ∈ (E : Set (Set (Space 2))),
      FinitenessTwo.surfaceParam f '' FinitenessTwo.dominantYRegion f C) ≠ ⊤ := by
    apply measure_biUnion_ne_top E.finite_toSet
    intro C hCE
    have hdata := Finset.mem_filter.mp hCE
    have hCD : C ∈ D := hdata.1
    have hCB : C ⊆ B := of_decide_eq_true hdata.2
    obtain ⟨e, hC⟩ := hDcell C hCD
    have hfC : ContDiffOn ℝ 1 f C :=
      (hDc1 C hCD f₀ (Finset.mem_singleton_self f₀)).congr (fun x hx =>
        (extendReal_of_mem (hCB hx)).symm)
    have hCgr : S.Definable 3 (graphOver C f) :=
      definable_graphOver_of_subset (IsCell.definable S hC) hCB hgr
    have hCGraphBdd : Bornology.IsBounded (graphOver C f) := hbdd.subset (by
      intro q hq
      exact ⟨hCB hq.1, hq.2⟩)
    by_cases he2 : e = 2
    · subst e
      have hCopen : IsOpen C := IsCell.isOpen_of_index_eq hC rfl
      have heq (p : Space 2) (hp : p ∈ C) : f =ᶠ[𝓝 p] f₀ := by
        filter_upwards [hCopen.mem_nhds hp] with q hq
        exact (extendReal_of_mem (hCB hq)).symm
      have hsign₀ : OneSignOn dy₀ C :=
        oneSignOn_of_partitions hCD
          (hsignParts {p | 0 < dy₀ p} (by simp))
          (hsignParts {p | dy₀ p < 0} (by simp))
      have hsign : OneSignOn (fun p => (fderiv ℝ f p) ![0, 1]) C := by
        rcases hsign₀ with hpos | hneg
        · left
          intro p hp
          change 0 ≤ (fderiv ℝ f p) ![0, 1]
          rw [(heq p hp).fderiv_eq, ← fderivCoord_plane_one]
          exact hpos p hp
        · right
          intro p hp
          change (fderiv ℝ f p) ![0, 1] ≤ 0
          rw [(heq p hp).fderiv_eq, ← fderivCoord_plane_one]
          exact hneg p hp
      exact H_surface_dominantY_ne_top_of_oneSign hCopen (hBbdd.subset hCB) hfC
        (hfbbdd.subset (image_mono hCB)) (ordConnectedVertical_of_isCell_two hC) hsign
    · have he : e ≤ 1 := by
        have hle := hC.index_le
        omega
      have hzero := graphOver_measure_eq_zero_of_index_le_one hC he hfC.continuousOn hCgr hCGraphBdd
      have hnull : H 3 2
          (FinitenessTwo.surfaceParam f '' FinitenessTwo.dominantYRegion f C) = 0 := by
        apply measure_mono_null _ hzero
        rintro q ⟨p, hp, rfl⟩
        rw [FinitenessTwo.surfaceParam_eq_snocPt]
        exact ⟨by simpa using hp.1.1, by simp⟩
      rw [hnull]
      simp
  exact ne_top_of_le_ne_top hfin (measure_mono hcover)


/-- Coordinate permutation as a continuous linear equivalence on `Space n`. -/
def permCLE {n : ℕ} (σ : Equiv.Perm (Fin n)) : Space n ≃L[ℝ] Space n :=
  ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin n => ℝ) σ

/-- The same coordinate permutation as a metric isometry for the supremum norm. -/
def permIso {n : ℕ} (σ : Equiv.Perm (Fin n)) : Space n ≃ᵢ Space n :=
  IsometryEquiv.piCongrLeft (Y := fun _ : Fin n => ℝ) σ

lemma permIso_apply_eq_permSpace_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Space n) :
    permIso σ x = permSpace σ.symm x := by
  funext i
  simp [permIso, permSpace, IsometryEquiv.piCongrLeft,
    Equiv.piCongrLeft_apply, Equiv.piCongrLeft']

lemma permCLE_apply_eq_permSpace_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Space n) :
    permCLE σ x = permSpace σ.symm x := by
  funext i
  simp [permCLE, permSpace, ContinuousLinearEquiv.piCongrLeft,
    Equiv.piCongrLeft_apply, Equiv.piCongrLeft']

lemma permIso_apply_eq_permCLE {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Space n) :
    permIso σ x = permCLE σ x := rfl

/-- Hausdorff measure is invariant under coordinate permutations. -/
lemma H_permIso_image {n j : ℕ} (σ : Equiv.Perm (Fin n)) (A : Set (Space n)) :
    H n j (permIso σ '' A) = H n j A := by
  rw [H_apply, H_apply]
  let e : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).toIsometryEquiv
  have hmap (x : Space n) : WithLp.toLp 2 (permIso σ x) = e (WithLp.toLp 2 x) := by
    ext i
    simp [e, permIso, IsometryEquiv.piCongrLeft,
      LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft_apply, Equiv.piCongrLeft']
  have hset : WithLp.toLp 2 '' (permIso σ '' A) =
      e '' (WithLp.toLp 2 '' A : Set (EuclideanSpace ℝ (Fin n))) := by
    ext y
    constructor
    · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨WithLp.toLp 2 z, ⟨z, hz, rfl⟩, (hmap z).symm⟩
    · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨permIso σ w, ⟨w, hw, rfl⟩, hmap w⟩
  rw [hset, e.isometry.euclideanHausdorffMeasure_image]

lemma definable_permIso_image {S : OMinStructure} {n : ℕ} {A : Set (Space n)}
    (hA : S.Definable n A) (σ : Equiv.Perm (Fin n)) :
    S.Definable n (permIso σ '' A) := by
  simpa only [permIso_apply_eq_permSpace_symm] using lemma_3_1_iv_proof S hA σ.symm

/-- Swapping the first two coordinates in the plane and in `Space 3`. -/
def swap2 : Equiv.Perm (Fin 2) := Equiv.swap 0 1

def swap3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1

lemma permCLE_swap2_invol (p : Space 2) : permCLE swap2 (permCLE swap2 p) = p := by
  funext i
  fin_cases i <;>
    simp [permCLE, swap2, ContinuousLinearEquiv.piCongrLeft,
      Equiv.piCongrLeft_apply, Equiv.piCongrLeft', Equiv.swap_apply_def]

lemma permIso_swap2_invol (p : Space 2) : permIso swap2 (permIso swap2 p) = p := by
  rw [permIso_apply_eq_permCLE, permIso_apply_eq_permCLE, permCLE_swap2_invol]

lemma permCLE_permIso_swap2 (p : Space 2) : permCLE swap2 (permIso swap2 p) = p := by
  rw [permIso_apply_eq_permCLE, permCLE_swap2_invol]

lemma permCLE_swap2_vec01 : permCLE swap2 (![0, 1] : Space 2) = ![1, 0] := by
  funext i
  fin_cases i <;>
    simp [permCLE, swap2, ContinuousLinearEquiv.piCongrLeft,
      Equiv.piCongrLeft_apply, Equiv.piCongrLeft', Equiv.swap_apply_def]

lemma permCLE_swap2_vec10 : permCLE swap2 (![1, 0] : Space 2) = ![0, 1] := by
  funext i
  fin_cases i <;>
    simp [permCLE, swap2, ContinuousLinearEquiv.piCongrLeft,
      Equiv.piCongrLeft_apply, Equiv.piCongrLeft', Equiv.swap_apply_def]

lemma surfaceParam_perm_swap (f : Space 2 → ℝ) (p : Space 2) :
    permIso swap3 (FinitenessTwo.surfaceParam f p) =
      FinitenessTwo.surfaceParam (f ∘ permCLE swap2) (permCLE swap2 p) := by
  funext i
  fin_cases i
  · simp [permIso, permCLE, swap2, swap3, FinitenessTwo.surfaceParam,
      IsometryEquiv.piCongrLeft, ContinuousLinearEquiv.piCongrLeft,
      Equiv.piCongrLeft_apply, Equiv.swap_apply_def]
  · simp [permIso, permCLE, swap2, swap3, FinitenessTwo.surfaceParam,
      IsometryEquiv.piCongrLeft, ContinuousLinearEquiv.piCongrLeft,
      Equiv.piCongrLeft_apply, Equiv.swap_apply_def]
  · change f p = f (permCLE swap2 (permCLE swap2 p))
    rw [permCLE_swap2_invol]

lemma dominantYRegion_swap_image (f : Space 2 → ℝ) (B : Set (Space 2)) :
    FinitenessTwo.dominantYRegion (f ∘ permCLE swap2) (permIso swap2 '' B) =
      permIso swap2 '' FinitenessTwo.dominantXRegion f B := by
  have hderiv (q : Space 2) :
      fderiv ℝ (f ∘ permCLE swap2) q =
        (fderiv ℝ f (permCLE swap2 q)).comp (permCLE swap2 : Space 2 →L[ℝ] Space 2) :=
    (permCLE swap2).comp_right_fderiv
  have hdy (q : Space 2) :
      (fderiv ℝ (f ∘ permCLE swap2) q) ![0, 1] =
        (fderiv ℝ f (permCLE swap2 q)) ![1, 0] := by
    rw [hderiv]
    change (fderiv ℝ f (permCLE swap2 q)) (permCLE swap2 ![0, 1]) = _
    rw [permCLE_swap2_vec01]
  have hdx (q : Space 2) :
      (fderiv ℝ (f ∘ permCLE swap2) q) ![1, 0] =
        (fderiv ℝ f (permCLE swap2 q)) ![0, 1] := by
    rw [hderiv]
    change (fderiv ℝ f (permCLE swap2 q)) (permCLE swap2 ![1, 0]) = _
    rw [permCLE_swap2_vec10]
  ext q
  constructor
  · intro hq
    let p : Space 2 := permIso swap2 q
    have hpq : permIso swap2 p = q := permIso_swap2_invol q
    have hq' := hq
    rw [← hpq] at hq'
    have hpB : p ∈ B := by
      rcases hq'.1.1 with ⟨b, hb, hbeq⟩
      have hbp : b = p := (permIso swap2).injective hbeq
      simpa only [hbp] using hb
    refine ⟨p, ?_, hpq⟩
    refine ⟨⟨hpB, ?_⟩, ?_⟩
    · change 1 < ‖(fderiv ℝ f p) ![1, 0]‖
      have hh := hq'.1.2
      change 1 < ‖(fderiv ℝ (f ∘ permCLE swap2) (permIso swap2 p)) ![0, 1]‖ at hh
      rwa [hdy, permCLE_permIso_swap2] at hh
    · change ‖(fderiv ℝ f p) ![0, 1]‖ < 2 * ‖(fderiv ℝ f p) ![1, 0]‖
      have hh := hq'.2
      change ‖(fderiv ℝ (f ∘ permCLE swap2) (permIso swap2 p)) ![1, 0]‖ <
        2 * ‖(fderiv ℝ (f ∘ permCLE swap2) (permIso swap2 p)) ![0, 1]‖ at hh
      rwa [hdx, hdy, permCLE_permIso_swap2] at hh
  · rintro ⟨p, hp, rfl⟩
    refine ⟨⟨⟨p, hp.1.1, rfl⟩, ?_⟩, ?_⟩
    · change 1 < ‖(fderiv ℝ (f ∘ permCLE swap2) (permIso swap2 p)) ![0, 1]‖
      rw [hdy, permCLE_permIso_swap2]
      exact hp.1.2
    · change ‖(fderiv ℝ (f ∘ permCLE swap2) (permIso swap2 p)) ![1, 0]‖ <
        2 * ‖(fderiv ℝ (f ∘ permCLE swap2) (permIso swap2 p)) ![0, 1]‖
      rw [hdx, hdy, permCLE_permIso_swap2]
      exact hp.2



lemma surfaceParam_image_eq_graphOver (f : Space 2 → ℝ) (B : Set (Space 2)) :
    FinitenessTwo.surfaceParam f '' B = graphOver B f := by
  rw [FinitenessTwo.surfaceParam_image_eq_graphOn, ← graphOver_eq_graphOn_inter]

lemma surfaceParam_image_swap (f : Space 2 → ℝ) (A : Set (Space 2)) :
    FinitenessTwo.surfaceParam (f ∘ permCLE swap2) '' (permIso swap2 '' A) =
      permIso swap3 '' (FinitenessTwo.surfaceParam f '' A) := by
  ext y
  constructor
  · rintro ⟨q, ⟨p, hp, rfl⟩, rfl⟩
    refine ⟨FinitenessTwo.surfaceParam f p, ⟨p, hp, rfl⟩, ?_⟩
    simpa only [permIso_apply_eq_permCLE] using surfaceParam_perm_swap f p
  · rintro ⟨r, ⟨p, hp, rfl⟩, rfl⟩
    refine ⟨permIso swap2 p, ⟨p, hp, rfl⟩, ?_⟩
    simpa only [permIso_apply_eq_permCLE] using (surfaceParam_perm_swap f p).symm

lemma graphOver_swap_image (f : Space 2 → ℝ) (B : Set (Space 2)) :
    graphOver (permIso swap2 '' B) (f ∘ permCLE swap2) =
      permIso swap3 '' graphOver B f := by
  rw [← surfaceParam_image_eq_graphOver, ← surfaceParam_image_eq_graphOver,
    surfaceParam_image_swap]

/-- The dominant-first-partial case, obtained from dominantY by swapping the two
 base coordinates. -/
lemma H_surface_dominantX_ne_top_of_definable_isBounded
    (S : OMinStructure) {B : Set (Space 2)} {f : Space 2 → ℝ}
    (hBdef : S.Definable 2 B) (hgr : S.Definable 3 (graphOver B f))
    (hbdd : Bornology.IsBounded (graphOver B f)) :
    H 3 2 (FinitenessTwo.surfaceParam f '' FinitenessTwo.dominantXRegion f B) ≠ ⊤ := by
  have hBsdef : S.Definable 2 (permIso swap2 '' B) := definable_permIso_image hBdef swap2
  have hgrs : S.Definable 3 (graphOver (permIso swap2 '' B) (f ∘ permCLE swap2)) := by
    rw [graphOver_swap_image]
    exact definable_permIso_image hgr swap3
  have hbdds : Bornology.IsBounded
      (graphOver (permIso swap2 '' B) (f ∘ permCLE swap2)) := by
    rw [graphOver_swap_image]
    exact (permIso swap3).isometry.lipschitzWith.isBounded_image hbdd
  have hy := H_surface_dominantY_ne_top_of_definable_isBounded S hBsdef hgrs hbdds
  rw [dominantYRegion_swap_image, surfaceParam_image_swap, H_permIso_image] at hy
  exact hy


/-- Finiteness on the small-both-partials region. -/
lemma H_surface_smallBoth_ne_top {f : Space 2 → ℝ} {B : Set (Space 2)}
    (hB : IsOpen B) (hBbdd : Bornology.IsBounded B) (hf : ContDiffOn ℝ 1 f B) :
    H 3 2 (FinitenessTwo.surfaceParam f '' FinitenessTwo.smallBothRegion f B) ≠ ⊤ := by
  have hDx : ContinuousOn (fun p => ((fderiv ℝ f p) ![1, 0])) B :=
    (hf.continuousOn_fderiv_of_isOpen hB le_rfl).clm_apply continuousOn_const
  have hDy : ContinuousOn (fun p => ((fderiv ℝ f p) ![0, 1])) B :=
    (hf.continuousOn_fderiv_of_isOpen hB le_rfl).clm_apply continuousOn_const
  have hsmallOpen : IsOpen (FinitenessTwo.smallBothRegion f B) :=
    FinitenessTwo.isOpen_inter_gt_of_continuousOn
      (FinitenessTwo.isOpen_inter_gt_of_continuousOn hB hDx.norm 2)
      (hDy.norm.mono inter_subset_left) 2
  have hsmallB : FinitenessTwo.smallBothRegion f B ⊆ B := fun p hp => hp.1.1
  apply FinitenessTwo.H_surface_ne_top_of_bounded_partials hsmallOpen
    (hBbdd.subset hsmallB) (hf.mono hsmallB) (by norm_num : (1 : NNReal) ≤ 4)
  rintro p ⟨⟨hpB, hx⟩, hy⟩
  change ‖(fderiv ℝ f p) ![1, 0]‖ < 2 at hx
  change ‖(fderiv ℝ f p) ![0, 1]‖ < 2 at hy
  change ‖(fderiv ℝ f p) ![1, 0]‖ + ‖(fderiv ℝ f p) ![0, 1]‖ ≤ (4 : ℝ)
  linarith

/-- The full-index C¹ input is proved: split into the two large-partial regions
 and the small-both region. -/
theorem c1FullCellGraphMeasureFinite (S : OMinStructure) :
    C1FullCellGraphMeasureFinite S := by
  intro B f hB hf hgr hbdd
  have hBopen : IsOpen B := IsCell.isOpen_of_index_eq hB rfl
  have hBdef : S.Definable 2 B := IsCell.definable S hB
  have hBbdd : Bornology.IsBounded B := isBounded_base_of_isBounded_graphOver hbdd
  have hsmall := H_surface_smallBoth_ne_top hBopen hBbdd hf
  have hlargeX := H_surface_dominantX_ne_top_of_definable_isBounded S hBdef hgr hbdd
  have hlargeY := H_surface_dominantY_ne_top_of_definable_isBounded S hBdef hgr hbdd
  rw [← surfaceParam_image_eq_graphOver]
  have hcover : B = FinitenessTwo.smallBothRegion f B ∪
      FinitenessTwo.dominantXRegion f B ∪ FinitenessTwo.dominantYRegion f B := by
    ext p
    simp only [FinitenessTwo.smallBothRegion, FinitenessTwo.dominantXRegion,
      FinitenessTwo.dominantYRegion, mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro hpB
      by_cases hx0 : ‖(fderiv ℝ f p) ![1, 0]‖ < 2
      · by_cases hy0 : ‖(fderiv ℝ f p) ![0, 1]‖ < 2
        · exact Or.inl (Or.inl ⟨⟨hpB, hx0⟩, hy0⟩)
        · refine Or.inr ⟨⟨hpB, ?_⟩, ?_⟩
          · push_neg at hy0
            linarith
          · push_neg at hy0
            nlinarith [norm_nonneg ((fderiv ℝ f p) ![0, 1])]
      · by_cases hxy : ‖(fderiv ℝ f p) ![0, 1]‖ <
            2 * ‖(fderiv ℝ f p) ![1, 0]‖
        · exact Or.inl (Or.inr ⟨⟨hpB, by push_neg at hx0; linarith⟩, hxy⟩)
        · refine Or.inr ⟨⟨hpB, ?_⟩, ?_⟩
          · push_neg at hx0 hxy
            nlinarith [norm_nonneg ((fderiv ℝ f p) ![1, 0])]
          · push_neg at hx0 hxy
            nlinarith [norm_nonneg ((fderiv ℝ f p) ![0, 1])]
    · rintro (h | h)
      · rcases h with h | h
        · exact h.1.1
        · exact h.1.1
      · exact h.1.1
  rw [hcover, image_union, image_union]
  exact measure_union_ne_top (measure_union_ne_top hsmall hlargeX) hlargeY

/-- **Planar M2, unconditionally.** -/
theorem planarBoundedGraphCellTwoExactMeasureFinite (S : OMinStructure) :
    PlanarBoundedGraphCellTwoExactMeasureFinite S :=
  planarBoundedGraphCellTwoExactMeasureFinite_of_c1FullCells S
    (c1FullCellGraphMeasureFinite S)


/-- Exact capstone-facing form of planar M2: this is the `n = 2` case of
 `BoundedGraphCellTwoExactMeasureFinite`. -/
theorem H_graph_cell_two_ne_top (S : OMinStructure)
    {X : Set (Space 2)} {F : Space 2 → ℝ} (hX : IsCell S 2 X 2)
    (hFc : ContinuousOn F X)
    (hFd : S.Definable 3 {q | init q ∈ X ∧ lastCoord q = F (init q)})
    (hbdd : Bornology.IsBounded {q | init q ∈ X ∧ lastCoord q = F (init q)}) :
    H 3 2 {q | init q ∈ X ∧ lastCoord q = F (init q)} ≠ ⊤ := by
  exact planarBoundedGraphCellTwoExactMeasureFinite S hX hFc hFd hbdd

end
end PlanarGraphAssembly
end CountingOMinimal

#print axioms CountingOMinimal.PlanarGraphAssembly.isBounded_base_of_isBounded_graphOver
#print axioms CountingOMinimal.PlanarGraphAssembly.definable_graphOver_of_subset
#print axioms CountingOMinimal.PlanarGraphAssembly.graphOver_measure_eq_zero_of_index_le_one
#print axioms CountingOMinimal.PlanarGraphAssembly.planarBoundedGraphCellTwoExactMeasureFinite_of_c1FullCells
#print axioms CountingOMinimal.PlanarGraphAssembly.definable_zero_lt_of_graphOn
#print axioms CountingOMinimal.PlanarGraphAssembly.definable_lt_zero_of_graphOn
#print axioms CountingOMinimal.PlanarGraphAssembly.H_surface_dominantY_ne_top_of_oneSign
#print axioms CountingOMinimal.PlanarGraphAssembly.H_surface_dominantY_ne_top_of_definable_isBounded
#print axioms CountingOMinimal.PlanarGraphAssembly.H_permIso_image
#print axioms CountingOMinimal.PlanarGraphAssembly.surfaceParam_perm_swap
#print axioms CountingOMinimal.PlanarGraphAssembly.dominantYRegion_swap_image
#print axioms CountingOMinimal.PlanarGraphAssembly.H_surface_dominantX_ne_top_of_definable_isBounded
#print axioms CountingOMinimal.PlanarGraphAssembly.c1FullCellGraphMeasureFinite
#print axioms CountingOMinimal.PlanarGraphAssembly.planarBoundedGraphCellTwoExactMeasureFinite
#print axioms CountingOMinimal.PlanarGraphAssembly.H_graph_cell_two_ne_top
