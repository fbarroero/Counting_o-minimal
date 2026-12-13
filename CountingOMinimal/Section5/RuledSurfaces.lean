/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: ruled surfaces, the √x graph, and `d = 2` reduced to the graph constructor

Paper context: §5, Proposition 5.6, through `Section5/FiniteCharts.lean`.

`Ruled.FiniteJRectification A j` is a *finite* exact cover of `A` by `IsJRectifiable` pieces — the
interface of `Section5/FiniteCharts.lean`, which it converts into `IsHJRctifiable`.

Positive results, all unconditional:

* `finiteJRectification_realGraph_of_definable` — a bounded definable real graph over an interval is
  finitely 1-rectifiable (the finite form of `Section5/DimensionOne.lean`);
* `finiteJRectification_ruledGraph_of_definable`, `isHJRctifiable_ruledGraph_of_definable` — a
  *ruled* surface `{x ↦ (x, f x, y) : x ∈ I, y ∈ J}` with `f` definable and `J` bounded is finitely
  2-rectifiable (product of the source curve's charts with `J`);
* `finiteJRectification_sqrtGraph`, `isHJRctifiable_sqrtGraph` — in particular the graph of
  `(x,t) ↦ √x` over the unit square **is** `(H²,2)`-rectifiable.  This closes the loop with
  `Section5/Obstruction.lean`: the square root is not Lipschitz, but its graph is rectifiable, which
  is exactly why the Lipschitz hypothesis of the monotone-slab engine had to be replaced by a
  regularity input rather than by nothing;
* `isJRectifiable_verticalCylinder`, `finiteJRectification_verticalCylinder_cell_of_index_one`,
  `isHJRctifiable_verticalCylinder_cell_of_index_one` — cylinders over rectifiable curves;
* `finiteJRectification_linearBand_cell_of_index_one` and the EReal band theorem
  `finiteJRectification_ereBand_of_base_index_one` — independent re-derivations of results also
  landed in `Extras/Supplements/Section5/TwoDim.lean` (different namespace and interface; kept as cross-check).

The reduction:

* `BoundedCellTwoFiniteRectification S` — every bounded index-two cell is finitely 2-rectifiable;
* `BoundedGraphCellTwoFiniteRectification S` — the same only for cells whose outer constructor is
  `graph` over a two-dimensional base;
* `boundedCellTwoFiniteRectification_of_graph` — the second implies the first, the `ivl` case being
  unconditional.  So for `d = 2` exactly one shape remains: the `graph` constructor over a 2-cell.

Provenance: swarm `smxei0lx1`, member m8; every declaration prints only
`[propext, Classical.choice, Quot.sound]`.
-/
/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Finite rectification for ruled surfaces and bands over one-cells

This file proves finite exact Lipschitz rectifications for ruled graphs and for
bounded `IsCell.ivl` bands over an index-one base.  The interpolation is made
from a finite signed-speed rectification of the augmented curve.  It also proves
that bounded index-two cells reduce to their outer `IsCell.graph` constructor.

The main general graph-constructor case remains open.  See `PROOF.md` for exact
scope and the independent m7 `TwoDim.lean` overlap.
-/
import CountingOMinimal.Section5.DimensionOne
import CountingOMinimal.Section5.Measure
import CountingOMinimal.Section5.Obstruction

namespace CountingOMinimal
namespace Ruled

open Set Function Metric Bornology
open scoped NNReal ENNReal

noncomputable section

/-- A finite exact cover by bounded-domain Lipschitz images of dimension `j`. -/
def FiniteJRectification {n : ℕ} (A : Set (Space n)) (j : ℕ) : Prop :=
  ∃ T : Set (Set (Space n)), T.Finite ∧ (∀ B ∈ T, IsJRectifiable B j) ∧ A = ⋃₀ T

lemma FiniteJRectification.isHJRctifiable {n j : ℕ} {A : Set (Space n)}
    (hA : FiniteJRectification A j) : IsHJRctifiable A j := by
  obtain ⟨T, hTf, hT, rfl⟩ := hA
  exact isHJRctifiable_of_finite_exact_cover hTf hT rfl

lemma finiteJRectification_of_isJRectifiable {n j : ℕ} {A : Set (Space n)}
    (hA : IsJRectifiable A j) : FiniteJRectification A j := by
  refine ⟨{A}, Set.finite_singleton A, ?_, by simp⟩
  simpa using hA

lemma FiniteJRectification.union {n j : ℕ} {A B : Set (Space n)}
    (hA : FiniteJRectification A j) (hB : FiniteJRectification B j) :
    FiniteJRectification (A ∪ B) j := by
  obtain ⟨T, hTf, hT, hAT⟩ := hA
  obtain ⟨U, hUf, hU, hBU⟩ := hB
  refine ⟨T ∪ U, hTf.union hUf, ?_, ?_⟩
  · intro C hC
    rcases hC with hC | hC
    · exact hT C hC
    · exact hU C hC
  · rw [hAT, hBU, sUnion_union]


/-- Finite breakpoint assembly for real graphs.  The finite family records each
rectifiable piece, so there is no infinite-measure countable-union gap. -/
lemma finiteJRectification_realGraph_of_breakpoint_pieces
    (F : Finset ℝ) {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hF : ∀ z ∈ F, a < z ∧ z < b)
    (hpieces : ∀ x y : ℝ, a ≤ x → x < y → y ≤ b →
      (∀ z ∈ F, ¬ (x < z ∧ z < y)) →
      IsJRectifiable (OneDim.realGraph f (Ioo x y)) 1) :
    FiniteJRectification (OneDim.realGraph f (Ioo a b)) 1 := by
  classical
  induction F using Finset.strongInduction generalizing a b with
  | H F ih =>
      by_cases h0 : F.Nonempty
      · obtain ⟨z, hzF⟩ := h0
        have hzab := hF z hzF
        let FL := F.filter (fun w => w < z)
        let FR := F.filter (fun w => z < w)
        have hFLss : FL ⊂ F := by
          apply (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
          exact ⟨z, hzF, by simp⟩
        have hFRss : FR ⊂ F := by
          apply (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
          exact ⟨z, hzF, by simp⟩
        have hFL : ∀ w ∈ FL, a < w ∧ w < z := by
          intro w hw
          obtain ⟨hwF, hwz⟩ := Finset.mem_filter.mp hw
          exact ⟨(hF w hwF).1, hwz⟩
        have hFR : ∀ w ∈ FR, z < w ∧ w < b := by
          intro w hw
          obtain ⟨hwF, hzw⟩ := Finset.mem_filter.mp hw
          exact ⟨hzw, (hF w hwF).2⟩
        have hpL : ∀ x y : ℝ, a ≤ x → x < y → y ≤ z →
            (∀ w ∈ FL, ¬ (x < w ∧ w < y)) →
            IsJRectifiable (OneDim.realGraph f (Ioo x y)) 1 := by
          intro x y hax hxy hyz havoid
          apply hpieces x y hax hxy (hyz.trans hzab.2.le)
          intro w hwF hwy
          exact havoid w (Finset.mem_filter.mpr ⟨hwF, hwy.2.trans_le hyz⟩) hwy
        have hpR : ∀ x y : ℝ, z ≤ x → x < y → y ≤ b →
            (∀ w ∈ FR, ¬ (x < w ∧ w < y)) →
            IsJRectifiable (OneDim.realGraph f (Ioo x y)) 1 := by
          intro x y hzx hxy hyb havoid
          apply hpieces x y (hzab.1.le.trans hzx) hxy hyb
          intro w hwF hwy
          exact havoid w (Finset.mem_filter.mpr ⟨hwF, hzx.trans_lt hwy.1⟩) hwy
        have hL := ih FL hFLss hzab.1 hFL hpL
        have hR := ih FR hFRss hzab.2 hFR hpR
        have hpoint : FiniteJRectification (OneDim.realGraph f ({z} : Set ℝ)) 1 := by
          rw [OneDim.realGraph, Set.image_singleton]
          exact finiteJRectification_of_isJRectifiable
            (OneDim.isJRectifiable_singleton_one ![z, f z])
        have hset : OneDim.realGraph f (Ioo a b) =
            (OneDim.realGraph f (Ioo a z) ∪ OneDim.realGraph f ({z} : Set ℝ)) ∪
              OneDim.realGraph f (Ioo z b) := by
          ext q
          constructor
          · rintro ⟨t, ht, rfl⟩
            rcases lt_trichotomy t z with htz | hteq | hzt
            · exact Or.inl (Or.inl ⟨t, ⟨ht.1, htz⟩, rfl⟩)
            · subst t
              exact Or.inl (Or.inr ⟨z, Set.mem_singleton z, rfl⟩)
            · exact Or.inr ⟨t, ⟨hzt, ht.2⟩, rfl⟩
          · rintro ((⟨t, ⟨hat, htz⟩, rfl⟩ | ⟨t, ht, rfl⟩) |
              ⟨t, ⟨hzt, htb⟩, rfl⟩)
            · exact ⟨t, ⟨hat, htz.trans hzab.2⟩, rfl⟩
            · rw [Set.mem_singleton_iff.mp ht]
              exact ⟨z, hzab, rfl⟩
            · exact ⟨t, ⟨hzab.1.trans hzt, htb⟩, rfl⟩
        rw [hset]
        exact (hL.union hpoint).union hR
      · rw [Finset.not_nonempty_iff_eq_empty.mp h0] at hpieces
        exact finiteJRectification_of_isJRectifiable
          (hpieces a b le_rfl hab le_rfl (by simp))

/-- A bounded definable real graph on a bounded open interval has a finite exact
rectification, not just a countable almost-everywhere one. -/
theorem finiteJRectification_realGraph_of_definable
    (S : OMinStructure) {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f))
    {a b C : ℝ} (hab : a < b) (hfC : ∀ t ∈ Ioo a b, |f t| ≤ C) :
    FiniteJRectification (OneDim.realGraph f (Ioo a b)) 1 := by
  classical
  obtain ⟨F, hF, hregular⟩ := exists_breakpoints S hf hab
  apply finiteJRectification_realGraph_of_breakpoint_pieces F hab hF
  intro x y hax hxy hyb havoid
  have hbound : ∀ t ∈ Ioo x y, |f t| ≤ C := by
    intro t ht
    exact hfC t ⟨hax.trans_lt ht.1, ht.2.trans_le hyb⟩
  have hreg := (hregular x y hax hxy hyb havoid).2
  rcases hreg with hconst | hmono | hanti
  · apply OneDim.isJRectifiable_realGraph_mono (C := C) _ hbound
    intro u hu v hv huv
    exact le_of_eq (hconst u hu v hv)
  · exact OneDim.isJRectifiable_realGraph_mono hmono.monotoneOn hbound
  · exact OneDim.isJRectifiable_realGraph_anti hanti.antitoneOn hbound


/-! ## Product with a bounded real interval -/

/-- Domain for the product of a curve parametrization with a real interval. -/
def ruledParamDomain (B : Set (Space 1)) (J : Set ℝ) : Set (Space 2) :=
  {p | init p ∈ B ∧ lastCoord p ∈ J}

/-- Insert the new real parameter between the two coordinates of a planar curve. -/
def ruledParam (f : Space 1 → Space 2) (p : Space 2) : Space 3 :=
  ![f (init p) 0, lastCoord p, f (init p) 1]

/-- The product of `A ⊆ Space 2` with `J`, written with the new coordinate in
the middle. -/
def ruledImage (A : Set (Space 2)) (J : Set ℝ) : Set (Space 3) :=
  {q | ∃ p ∈ A, q 0 = p 0 ∧ q 2 = p 1 ∧ q 1 ∈ J}

lemma ruledParamDomain_eq (B : Set (Space 1)) (J : Set ℝ) :
    ruledParamDomain B J = MonotoneGraph.prodRealIsometry 1 '' (B ×ˢ J) := by
  ext p
  constructor
  · intro hp
    refine ⟨(init p, lastCoord p), hp, ?_⟩
    rw [MonotoneGraph.prodRealIsometry_apply, snocPt_init_last]
  · rintro ⟨⟨x, t⟩, ⟨hxB, htJ⟩, rfl⟩
    rw [MonotoneGraph.prodRealIsometry_apply]
    exact ⟨by simpa using hxB, by simpa using htJ⟩

lemma isBounded_ruledParamDomain {B : Set (Space 1)} {J : Set ℝ}
    (hB : Bornology.IsBounded B) (hJ : Bornology.IsBounded J) :
    Bornology.IsBounded (ruledParamDomain B J) := by
  rw [ruledParamDomain_eq]
  exact (MonotoneGraph.prodRealIsometry 1).isometry.lipschitzWith.isBounded_image
    (hB.prod hJ)

lemma lipschitzOnWith_ruledParam {B : Set (Space 1)} {J : Set ℝ}
    {f : Space 1 → Space 2} {L : NNReal} (hf : LipschitzOnWith L f B) :
    LipschitzOnWith (L + 1) (ruledParam f) (ruledParamDomain B J) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp q hq
  apply (dist_pi_le_iff (mul_nonneg (by positivity) dist_nonneg)).2
  have hfi : ∀ j : Fin 2,
      dist (f (init p) j) (f (init q) j) ≤ ((L + 1 : NNReal) : ℝ) * dist p q := by
    intro j
    calc
      dist (f (init p) j) (f (init q) j) ≤ dist (f (init p)) (f (init q)) :=
        dist_le_pi_dist _ _ _
      _ ≤ (L : ℝ) * dist (init p) (init q) := hf.dist_le_mul _ hp.1 _ hq.1
      _ ≤ (L : ℝ) * dist p q :=
        mul_le_mul_of_nonneg_left (dist_init_le p q) L.coe_nonneg
      _ ≤ ((L + 1 : NNReal) : ℝ) * dist p q := by
        simp only [NNReal.coe_add, NNReal.coe_one]
        nlinarith [dist_nonneg (x := p) (y := q)]
  have hlast : dist (lastCoord p) (lastCoord q) ≤ ((L + 1 : NNReal) : ℝ) * dist p q := by
    calc
      dist (lastCoord p) (lastCoord q) ≤ dist p q := by
        simpa [lastCoord] using dist_le_pi_dist p q (Fin.last 1)
      _ ≤ ((L + 1 : NNReal) : ℝ) * dist p q := by
        simp only [NNReal.coe_add, NNReal.coe_one]
        nlinarith [dist_nonneg (x := p) (y := q), L.coe_nonneg]
  intro i
  fin_cases i
  · simpa [ruledParam] using hfi 0
  · simpa [ruledParam] using hlast
  · simpa [ruledParam] using hfi 1

lemma ruledParam_image (B : Set (Space 1)) (J : Set ℝ) (f : Space 1 → Space 2) :
    ruledParam f '' ruledParamDomain B J = ruledImage (f '' B) J := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨f (init p), ⟨init p, hp.1, rfl⟩, ?_, ?_, hp.2⟩ <;>
      simp [ruledParam]
  · rintro ⟨r, ⟨x, hxB, hxr⟩, hq0, hq2, hq1⟩
    let p : Space 2 := snocPt x (q 1)
    refine ⟨p, ?_, ?_⟩
    · exact ⟨by simpa [p] using hxB, by simpa [p] using hq1⟩
    · funext i
      fin_cases i
      · simp [ruledParam, p, hxr, hq0]
      · simp [ruledParam, p]
      · simp [ruledParam, p, hxr, hq2]

/-- Product with a bounded interval turns a one-dimensional Lipschitz image into
one two-dimensional Lipschitz image. -/
theorem isJRectifiable_ruledImage {A : Set (Space 2)} {J : Set ℝ}
    (hA : IsJRectifiable A 1) (hJ : Bornology.IsBounded J) :
    IsJRectifiable (ruledImage A J) 2 := by
  obtain ⟨B, L, f, hB, hf, himage⟩ := hA
  exact ⟨ruledParamDomain B J, L + 1, ruledParam f,
    isBounded_ruledParamDomain hB hJ, lipschitzOnWith_ruledParam hf,
    by rw [ruledParam_image, himage]⟩

lemma ruledImage_sUnion (T : Set (Set (Space 2))) (J : Set ℝ) :
    ruledImage (⋃₀ T) J = ⋃₀ ((fun A => ruledImage A J) '' T) := by
  ext q
  constructor
  · rintro ⟨p, ⟨A, hAT, hpA⟩, hq0, hq2, hq1⟩
    exact ⟨ruledImage A J, ⟨A, hAT, rfl⟩, ⟨p, hpA, hq0, hq2, hq1⟩⟩
  · rintro ⟨B, ⟨A, hAT, rfl⟩, ⟨p, hpA, hq0, hq2, hq1⟩⟩
    exact ⟨p, ⟨A, hAT, hpA⟩, hq0, hq2, hq1⟩

theorem FiniteJRectification.ruledImage {A : Set (Space 2)} {J : Set ℝ}
    (hA : FiniteJRectification A 1) (hJ : Bornology.IsBounded J) :
    FiniteJRectification (ruledImage A J) 2 := by
  obtain ⟨T, hTf, hT, hAT⟩ := hA
  refine ⟨(fun B => CountingOMinimal.Ruled.ruledImage B J) '' T, hTf.image _, ?_, ?_⟩
  · rintro B ⟨A, hAT, rfl⟩
    exact isJRectifiable_ruledImage (hT A hAT) hJ
  · rw [hAT, ruledImage_sUnion]

/-- A ruled graph over two bounded real intervals. -/
def ruledGraph (f : ℝ → ℝ) (I J : Set ℝ) : Set (Space 3) :=
  {q | q 0 ∈ I ∧ q 1 ∈ J ∧ q 2 = f (q 0)}

lemma ruledImage_realGraph (f : ℝ → ℝ) (I J : Set ℝ) :
    ruledImage (OneDim.realGraph f I) J = ruledGraph f I J := by
  ext q
  constructor
  · rintro ⟨p, ⟨t, ht, rfl⟩, hq0, hq2, hq1⟩
    have hq0' : q 0 = t := by simpa using hq0
    have hq2' : q 2 = f t := by simpa using hq2
    exact ⟨by simpa [hq0'] using ht, hq1, hq2'.trans (congrArg f hq0'.symm)⟩
  · intro hq
    refine ⟨![q 0, f (q 0)], ⟨q 0, hq.1, rfl⟩, ?_, ?_, hq.2.1⟩
    · simp
    · simpa using hq.2.2

/-- A ruled graph of a bounded definable real function has a finite exact
rectification by two-dimensional Lipschitz images. -/
theorem finiteJRectification_ruledGraph_of_definable
    (S : OMinStructure) {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f))
    {a b C : ℝ} {J : Set ℝ} (hab : a < b)
    (hfC : ∀ t ∈ Ioo a b, |f t| ≤ C) (hJ : Bornology.IsBounded J) :
    FiniteJRectification (ruledGraph f (Ioo a b) J) 2 := by
  rw [← ruledImage_realGraph]
  exact (finiteJRectification_realGraph_of_definable S hf hab hfC).ruledImage hJ

/-- In particular, such a bounded definable ruled surface is `(H²,2)`-rectifiable,
including finite two-dimensional Hausdorff measure. -/
theorem isHJRctifiable_ruledGraph_of_definable
    (S : OMinStructure) {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f))
    {a b C : ℝ} {J : Set ℝ} (hab : a < b)
    (hfC : ∀ t ∈ Ioo a b, |f t| ≤ C) (hJ : Bornology.IsBounded J) :
    IsHJRctifiable (ruledGraph f (Ioo a b) J) 2 :=
  (finiteJRectification_ruledGraph_of_definable S hf hab hfC hJ).isHJRctifiable


/-- Boundedness of the source graph is enough; no explicit bound needs to be supplied. -/
theorem finiteJRectification_ruledGraph_bounded
    (S : OMinStructure) {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f))
    {a b : ℝ} {J : Set ℝ} (hab : a < b) (hJ : Bornology.IsBounded J)
    (hbdd : Bornology.IsBounded (OneDim.realGraph f (Ioo a b))) :
    FiniteJRectification (ruledGraph f (Ioo a b) J) 2 := by
  obtain ⟨C, hfC⟩ := OneDim.exists_abs_bound_of_realGraph_isBounded hbdd
  exact finiteJRectification_ruledGraph_of_definable S hf hab hfC hJ

/-! ## The square-root example -/

private lemma semialgebraic_inter' {n : ℕ} {A B : Set (Space n)}
    (hA : IsSemialgebraic n A) (hB : IsSemialgebraic n B) :
    IsSemialgebraic n (A ∩ B) := by
  rw [show A ∩ B = (Aᶜ ∪ Bᶜ)ᶜ by ext; simp]
  exact IsSemialgebraic.compl (IsSemialgebraic.union hA.compl hB.compl)

lemma isSemialgebraic_graphF_sqrt : IsSemialgebraic 2 (graphF Real.sqrt) := by
  have hset : graphF Real.sqrt =
      {p : Space 2 | p 0 < 0 ∧ p 1 = 0} ∪
        {p : Space 2 | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 1 ^ 2 = p 0} := by
    ext p
    simp only [graphF, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro hp
      by_cases h0 : 0 ≤ p 0
      · right
        refine ⟨h0, ?_, ?_⟩
        · rw [hp]; exact Real.sqrt_nonneg _
        · rw [hp, Real.sq_sqrt h0]
      · left
        exact ⟨lt_of_not_ge h0, by rw [hp, Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h0)]⟩
    · rintro (⟨hneg, hzero⟩ | ⟨h0, h1, hsq⟩)
      · rw [hzero, Real.sqrt_eq_zero_of_nonpos hneg.le]
      · apply (sq_eq_sq₀ h1 (Real.sqrt_nonneg _)).mp
        rw [Real.sq_sqrt h0]
        exact hsq
  rw [hset]
  have hneg : IsSemialgebraic 2 {p : Space 2 | p 0 < 0} := by
    simpa using (IsSemialgebraic.lt (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ))
  have hzero : IsSemialgebraic 2 {p : Space 2 | p 1 = 0} := by
    convert (IsSemialgebraic.zero (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ)) using 1
    ext p
    simp
  have h0 : IsSemialgebraic 2 {p : Space 2 | 0 ≤ p 0} := by
    convert (IsSemialgebraic.compl
      (IsSemialgebraic.lt (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ))) using 1
    ext p
    simp
  have h1 : IsSemialgebraic 2 {p : Space 2 | 0 ≤ p 1} := by
    convert (IsSemialgebraic.compl
      (IsSemialgebraic.lt (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ))) using 1
    ext p
    simp
  have hsq : IsSemialgebraic 2 {p : Space 2 | p 1 ^ 2 = p 0} := by
    convert (IsSemialgebraic.zero
      (MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.X (0 : Fin 2) :
        MvPolynomial (Fin 2) ℝ)) using 1
    ext p
    simp [sub_eq_zero]
  exact IsSemialgebraic.union (semialgebraic_inter' hneg hzero)
    (semialgebraic_inter' h0 (semialgebraic_inter' h1 hsq))

theorem definable_graphF_sqrt (S : OMinStructure) : S.Definable 2 (graphF Real.sqrt) :=
  S.semialgebraic 2 isSemialgebraic_graphF_sqrt

lemma sqrtGraph_eq_ruledGraph :
    MonotoneGraph.sqrtGraph = ruledGraph Real.sqrt (Ioo 0 1) (Ioo 0 1) := by
  ext q
  constructor
  · rintro ⟨h0, h1, h2, h3, -, h5⟩
    exact ⟨⟨h0, h1⟩, ⟨h2, h3⟩, h5⟩
  · rintro ⟨⟨h0, h1⟩, ⟨h2, h3⟩, h5⟩
    exact ⟨h0, h1, h2, h3, by rw [h5]; exact Real.sqrt_nonneg _, h5⟩

/-- The square-root surface used as the obstruction to a vertical-monotonicity-only
proof nevertheless has a finite exact two-dimensional Lipschitz rectification. -/
theorem finiteJRectification_sqrtGraph (S : OMinStructure) :
    FiniteJRectification MonotoneGraph.sqrtGraph 2 := by
  rw [sqrtGraph_eq_ruledGraph]
  refine finiteJRectification_ruledGraph_of_definable S (definable_graphF_sqrt S)
    (a := 0) (b := 1) (C := 1) (J := Ioo 0 1) (by norm_num) ?_ (Metric.isBounded_Ioo 0 1)
  intro t ht
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_one.mpr ht.2.le

theorem isHJRctifiable_sqrtGraph (S : OMinStructure) :
    IsHJRctifiable MonotoneGraph.sqrtGraph 2 :=
  (finiteJRectification_sqrtGraph S).isHJRctifiable


/-! ## Cylinders over curves in arbitrary ambient dimension -/

/-- Product of `A ⊆ Space n` with a real interval in the last coordinate. -/
def verticalCylinder {n : ℕ} (A : Set (Space n)) (J : Set ℝ) : Set (Space (n + 1)) :=
  {q | init q ∈ A ∧ lastCoord q ∈ J}

/-- Product parametrization, keeping the new coordinate last. -/
def verticalParam {n : ℕ} (f : Space 1 → Space n) (p : Space 2) : Space (n + 1) :=
  snocPt (f (init p)) (lastCoord p)

lemma lipschitzOnWith_verticalParam {n : ℕ} {B : Set (Space 1)} {J : Set ℝ}
    {f : Space 1 → Space n} {L : NNReal} (hf : LipschitzOnWith L f B) :
    LipschitzOnWith (L + 1) (verticalParam f) (ruledParamDomain B J) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp q hq
  apply (dist_pi_le_iff (mul_nonneg (by positivity) dist_nonneg)).2
  have hfi : ∀ j : Fin n,
      dist (f (init p) j) (f (init q) j) ≤ ((L + 1 : NNReal) : ℝ) * dist p q := by
    intro j
    calc
      dist (f (init p) j) (f (init q) j) ≤ dist (f (init p)) (f (init q)) :=
        dist_le_pi_dist _ _ _
      _ ≤ (L : ℝ) * dist (init p) (init q) := hf.dist_le_mul _ hp.1 _ hq.1
      _ ≤ (L : ℝ) * dist p q :=
        mul_le_mul_of_nonneg_left (dist_init_le p q) L.coe_nonneg
      _ ≤ ((L + 1 : NNReal) : ℝ) * dist p q := by
        simp only [NNReal.coe_add, NNReal.coe_one]
        nlinarith [dist_nonneg (x := p) (y := q)]
  have hlast : dist (lastCoord p) (lastCoord q) ≤ ((L + 1 : NNReal) : ℝ) * dist p q := by
    calc
      dist (lastCoord p) (lastCoord q) ≤ dist p q := by
        simpa [lastCoord] using dist_le_pi_dist p q (Fin.last 1)
      _ ≤ ((L + 1 : NNReal) : ℝ) * dist p q := by
        simp only [NNReal.coe_add, NNReal.coe_one]
        nlinarith [dist_nonneg (x := p) (y := q), L.coe_nonneg]
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [verticalParam, snocPt, Fin.val_last, Nat.lt_irrefl, dite_false] using hlast
  · simpa only [verticalParam, snocPt, Fin.val_castSucc, dite_eq_left j.isLt] using hfi j

lemma verticalParam_image {n : ℕ} (B : Set (Space 1)) (J : Set ℝ) (f : Space 1 → Space n) :
    verticalParam f '' ruledParamDomain B J = verticalCylinder (f '' B) J := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨⟨init p, hp.1, by simp [verticalParam]⟩, ?_⟩
    simpa [verticalParam] using hp.2
  · rintro ⟨⟨x, hxB, hxr⟩, hq1⟩
    refine ⟨snocPt x (lastCoord q), ?_, ?_⟩
    · exact ⟨by simpa using hxB, by simpa using hq1⟩
    · calc
        verticalParam f (snocPt x (lastCoord q)) = snocPt (f x) (lastCoord q) := by
          simp [verticalParam]
        _ = q := by rw [hxr]; exact snocPt_init_last q

/-- Product with a bounded interval sends a one-dimensional Lipschitz image in
any ambient dimension to a single two-dimensional Lipschitz image. -/
theorem isJRectifiable_verticalCylinder {n : ℕ} {A : Set (Space n)} {J : Set ℝ}
    (hA : IsJRectifiable A 1) (hJ : Bornology.IsBounded J) :
    IsJRectifiable (verticalCylinder A J) 2 := by
  obtain ⟨B, L, f, hB, hf, himage⟩ := hA
  exact ⟨ruledParamDomain B J, L + 1, verticalParam f,
    isBounded_ruledParamDomain hB hJ, lipschitzOnWith_verticalParam hf,
    by rw [verticalParam_image, himage]⟩

lemma verticalCylinder_sUnion {n : ℕ} (T : Set (Set (Space n))) (J : Set ℝ) :
    verticalCylinder (⋃₀ T) J = ⋃₀ ((fun A => verticalCylinder A J) '' T) := by
  ext q
  constructor
  · rintro ⟨⟨A, hAT, hqA⟩, hq1⟩
    exact ⟨verticalCylinder A J, ⟨A, hAT, rfl⟩, ⟨hqA, hq1⟩⟩
  · rintro ⟨B, ⟨A, hAT, rfl⟩, hqA, hq1⟩
    exact ⟨⟨A, hAT, hqA⟩, hq1⟩

theorem FiniteJRectification.verticalCylinder {n : ℕ} {A : Set (Space n)} {J : Set ℝ}
    (hA : FiniteJRectification A 1) (hJ : Bornology.IsBounded J) :
    FiniteJRectification (Ruled.verticalCylinder A J) 2 := by
  obtain ⟨T, hTf, hT, hAT⟩ := hA
  refine ⟨(fun B => Ruled.verticalCylinder B J) '' T, hTf.image _, ?_, ?_⟩
  · rintro B ⟨A, hAT, rfl⟩
    exact isJRectifiable_verticalCylinder (hT A hAT) hJ
  · rw [hAT, verticalCylinder_sUnion]


/-! ## Finite rectification of vector curves and their cylinders -/

lemma finiteJRectification_curve_of_breakpoint_pieces
    {n : ℕ} (F : Finset ℝ) {γ : ℝ → Space n} {a b : ℝ} (hab : a < b)
    (hF : ∀ z ∈ F, a < z ∧ z < b)
    (hpieces : ∀ x y : ℝ, a ≤ x → x < y → y ≤ b →
      (∀ z ∈ F, ¬ (x < z ∧ z < y)) → IsJRectifiable (γ '' Ioo x y) 1) :
    FiniteJRectification (γ '' Ioo a b) 1 := by
  classical
  induction F using Finset.strongInduction generalizing a b with
  | H F ih =>
      by_cases h0 : F.Nonempty
      · obtain ⟨z, hzF⟩ := h0
        have hzab := hF z hzF
        let FL := F.filter (fun w => w < z)
        let FR := F.filter (fun w => z < w)
        have hFLss : FL ⊂ F := by
          apply (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
          exact ⟨z, hzF, by simp⟩
        have hFRss : FR ⊂ F := by
          apply (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
          exact ⟨z, hzF, by simp⟩
        have hFL : ∀ w ∈ FL, a < w ∧ w < z := by
          intro w hw
          obtain ⟨hwF, hwz⟩ := Finset.mem_filter.mp hw
          exact ⟨(hF w hwF).1, hwz⟩
        have hFR : ∀ w ∈ FR, z < w ∧ w < b := by
          intro w hw
          obtain ⟨hwF, hzw⟩ := Finset.mem_filter.mp hw
          exact ⟨hzw, (hF w hwF).2⟩
        have hpL : ∀ x y : ℝ, a ≤ x → x < y → y ≤ z →
            (∀ w ∈ FL, ¬ (x < w ∧ w < y)) → IsJRectifiable (γ '' Ioo x y) 1 := by
          intro x y hax hxy hyz havoid
          apply hpieces x y hax hxy (hyz.trans hzab.2.le)
          intro w hwF hwy
          exact havoid w (Finset.mem_filter.mpr ⟨hwF, hwy.2.trans_le hyz⟩) hwy
        have hpR : ∀ x y : ℝ, z ≤ x → x < y → y ≤ b →
            (∀ w ∈ FR, ¬ (x < w ∧ w < y)) → IsJRectifiable (γ '' Ioo x y) 1 := by
          intro x y hzx hxy hyb havoid
          apply hpieces x y (hzab.1.le.trans hzx) hxy hyb
          intro w hwF hwy
          exact havoid w (Finset.mem_filter.mpr ⟨hwF, hzx.trans_lt hwy.1⟩) hwy
        have hL := ih FL hFLss hzab.1 hFL hpL
        have hR := ih FR hFRss hzab.2 hFR hpR
        have hpoint : FiniteJRectification (γ '' ({z} : Set ℝ)) 1 := by
          rw [Set.image_singleton]
          exact finiteJRectification_of_isJRectifiable (OneDim.isJRectifiable_singleton_one (γ z))
        have hset : γ '' Ioo a b =
            (γ '' Ioo a z ∪ γ '' ({z} : Set ℝ)) ∪ γ '' Ioo z b := by
          ext q
          constructor
          · rintro ⟨t, ht, rfl⟩
            rcases lt_trichotomy t z with htz | hteq | hzt
            · exact Or.inl (Or.inl ⟨t, ⟨ht.1, htz⟩, rfl⟩)
            · subst t
              exact Or.inl (Or.inr ⟨z, Set.mem_singleton z, rfl⟩)
            · exact Or.inr ⟨t, ⟨hzt, ht.2⟩, rfl⟩
          · rintro ((⟨t, ⟨hat, htz⟩, rfl⟩ | ⟨t, ht, rfl⟩) |
              ⟨t, ⟨hzt, htb⟩, rfl⟩)
            · exact ⟨t, ⟨hat, htz.trans hzab.2⟩, rfl⟩
            · rw [Set.mem_singleton_iff.mp ht]
              exact ⟨z, hzab, rfl⟩
            · exact ⟨t, ⟨hzab.1.trans hzt, htb⟩, rfl⟩
        rw [hset]
        exact (hL.union hpoint).union hR
      · rw [Finset.not_nonempty_iff_eq_empty.mp h0] at hpieces
        exact finiteJRectification_of_isJRectifiable
          (hpieces a b le_rfl hab le_rfl (by simp))

/-- A bounded curve with definable coordinates has a finite exact one-dimensional
rectification over every bounded open interval. -/
theorem finiteJRectification_curve_of_definable_coordinates
    (S : OMinStructure) {n : ℕ} {γ : ℝ → Space n}
    (hγdef : ∀ i, S.Definable 2 (graphF (fun t => γ t i)))
    {a b C : ℝ} (hab : a < b) (hC : 0 ≤ C)
    (hγC : ∀ t ∈ Ioo a b, ∀ i, |γ t i| ≤ C) :
    FiniteJRectification (γ '' Ioo a b) 1 := by
  classical
  choose F hF hregular using fun i => exists_breakpoints S (hγdef i) hab
  let G : Finset ℝ := Finset.univ.biUnion F
  have hG : ∀ z ∈ G, a < z ∧ z < b := by
    intro z hz
    obtain ⟨i, hi, hzi⟩ := Finset.mem_biUnion.mp hz
    exact hF i z hzi
  apply finiteJRectification_curve_of_breakpoint_pieces G hab hG
  intro x y hax hxy hyb havoid
  have hbound : ∀ t ∈ Ioo x y, ∀ i, |γ t i| ≤ C := by
    intro t ht i
    exact hγC t ⟨hax.trans_lt ht.1, ht.2.trans_le hyb⟩ i
  have hreg (i : Fin n) := (hregular i x y hax hxy hyb (fun z hz => by
    exact havoid z (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hz⟩))).2
  have hex (i : Fin n) : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      MonotoneOn (fun t => σ * γ t i) (Ioo x y) := by
    rcases hreg i with hconst | hmono | hanti
    · refine ⟨1, Or.inl rfl, ?_⟩
      intro u hu v hv huv
      simp only [one_mul]
      exact le_of_eq (hconst u hu v hv)
    · exact ⟨1, Or.inl rfl, by simpa using hmono.monotoneOn⟩
    · refine ⟨-1, Or.inr rfl, ?_⟩
      intro u hu v hv huv
      simp only [neg_mul, one_mul]
      exact neg_le_neg (hanti.antitoneOn hu hv huv)
  choose σ hσ hmono using hex
  exact OneDim.isJRectifiable_curve_of_signed_monotone hC hσ hmono hbound

theorem finiteJRectification_curve_bounded
    (S : OMinStructure) {n : ℕ} {γ : ℝ → Space n}
    (hγdef : ∀ i, S.Definable 2 (graphF (fun t => γ t i)))
    {a b : ℝ} (hab : a < b) (hbdd : Bornology.IsBounded (γ '' Ioo a b)) :
    FiniteJRectification (γ '' Ioo a b) 1 := by
  obtain ⟨C, hC, hγC⟩ := OneDim.exists_abs_bound_of_curve_isBounded hbdd
  exact finiteJRectification_curve_of_definable_coordinates S hγdef hab hC hγC

/-- Finite exact rectification strengthens the landed `IsHJRctifiable` theorem
for a bounded cell of index one. -/
theorem finiteJRectification_cell_of_index_one
    (S : OMinStructure) {n : ℕ} {C : Set (Space n)}
    (hC : IsCell S n C 1) (hbdd : Bornology.IsBounded C) :
    FiniteJRectification C 1 := by
  classical
  obtain ⟨φ, hφ, hmaps, hsurj⟩ := IsCell.exists_dmapOn_chart (S := S) hC
  let D : Set (Space 1) := {v : Space 1 | -1 < v 0 ∧ v 0 < 1}
  let κ : Space 1 → Space 1 := fun v _ => ccKinv (v 0)
  let Φ : Space 1 → Space n := fun v => φ (κ v)
  have hκ : DMapOn S D κ := dmapOn_ccKinv
  have hΦ : DMapOn S D Φ := definableMap_comp S hκ hφ (fun v hv => Set.mem_univ _)
  have hD : S.Definable 1 D := definable_of_DMapOn S hκ
  let f : Fin n → Space 1 → ℝ := fun i v => Φ v i
  let γ : ℝ → Space n := fun t i => OneDim.scalarExtension D (f i) t
  have hf (i : Fin n) : DMapOn S D (fun v : Space 1 => (fun _ : Fin 1 => f i v)) := by
    exact definableMap_comp S hΦ (dmapOn_coord S i) (fun v hv => Set.mem_univ _)
  have hγdef : ∀ i, S.Definable 2 (graphF (fun t => γ t i)) := by
    intro i
    change S.Definable 2 (graphF (OneDim.scalarExtension D (f i)))
    rw [OneDim.graphF_scalarExtension]
    exact definable_graphOn_extendReal hD (OneDim.dRealOn_of_dmapOn_spaceOne (hf i))
  have hγ_apply {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : γ t = Φ (OneDim.oneReal t) := by
    funext i
    exact extendReal_of_mem (show OneDim.oneReal t ∈ D from ht)
  have himage : γ '' Ioo (-1 : ℝ) 1 = C := by
    ext p
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [hγ_apply ht]
      exact hmaps (κ (OneDim.oneReal t))
    · intro hp
      obtain ⟨u, rfl⟩ := hsurj p hp
      let t : ℝ := ccK (u 0)
      have ht : t ∈ Ioo (-1 : ℝ) 1 := by simpa [t] using ccK_mem (u 0)
      refine ⟨t, ht, ?_⟩
      rw [hγ_apply ht]
      change φ (fun _ : Fin 1 => ccKinv (ccK (u 0))) = φ u
      rw [ccKinv_ccK]
      congr 1
      funext i
      rw [Subsingleton.elim i 0]
  have hbddγ : Bornology.IsBounded (γ '' Ioo (-1 : ℝ) 1) := by
    rwa [himage]
  have hrect := finiteJRectification_curve_bounded S hγdef
    (by norm_num : (-1 : ℝ) < 1) hbddγ
  rwa [himage] at hrect

/-- A cylinder over any bounded index-one cell has a finite exact
two-dimensional rectification, in every ambient dimension. -/
theorem finiteJRectification_verticalCylinder_cell_of_index_one
    (S : OMinStructure) {n : ℕ} {C : Set (Space n)}
    (hC : IsCell S n C 1) (hbdd : Bornology.IsBounded C)
    {J : Set ℝ} (hJ : Bornology.IsBounded J) :
    FiniteJRectification (verticalCylinder C J) 2 :=
  (finiteJRectification_cell_of_index_one S hC hbdd).verticalCylinder hJ

theorem isHJRctifiable_verticalCylinder_cell_of_index_one
    (S : OMinStructure) {n : ℕ} {C : Set (Space n)}
    (hC : IsCell S n C 1) (hbdd : Bornology.IsBounded C)
    {J : Set ℝ} (hJ : Bornology.IsBounded J) :
    IsHJRctifiable (verticalCylinder C J) 2 :=
  (finiteJRectification_verticalCylinder_cell_of_index_one S hC hbdd hJ).isHJRctifiable


/-! ## Bands between two endpoint curves -/

lemma IsJRectifiable.isBounded {n : ℕ} {A : Set (Space n)}
    (hA : IsJRectifiable A 1) : Bornology.IsBounded A := by
  obtain ⟨B, L, f, hB, hf, rfl⟩ := hA
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.1 hB
  apply Metric.isBounded_iff.2
  refine ⟨(L : ℝ) * C, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact (hf.dist_le_mul x hx y hy).trans
    (mul_le_mul_of_nonneg_left (hC hx hy) L.coe_nonneg)

lemma exists_coord_bound_of_bounded {n : ℕ} {A : Set (Space n)}
    (hA : Bornology.IsBounded A) : ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ A, ∀ i, |a i| ≤ C := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, by simp⟩
  obtain ⟨a₀, ha₀⟩ := hne
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space n)).1 hA
  have hC0 : 0 ≤ C := by
    have hmem : a₀ ∈ Metric.closedBall 0 C := hC ha₀
    exact dist_nonneg.trans hmem
  refine ⟨C, hC0, fun a ha i => ?_⟩
  have hd : dist a 0 ≤ C := hC ha
  have hi := (dist_le_pi_dist a 0 i).trans hd
  simpa [Real.dist_eq] using hi

/-- The open oriented band between the last two coordinates of an augmented
curve `a = (x,l,u)`. -/
def linearBand {n : ℕ} (A : Set (Space (n + 2))) : Set (Space (n + 1)) :=
  {q | ∃ a ∈ A, init q = init (init a) ∧
    lastCoord q ∈ Ioo (lastCoord (init a)) (lastCoord a)}

/-- Linear interpolation between the endpoint coordinates, with the interpolation
parameter in `lastCoord p`. -/
def bandParam {n : ℕ} (f : Space 1 → Space (n + 2)) (p : Space 2) : Space (n + 1) :=
  snocPt (init (init (f (init p))))
    (lastCoord (init (f (init p))) +
      lastCoord p * (lastCoord (f (init p)) - lastCoord (init (f (init p)))))

/-- The nonempty-band parameter domain. -/
def bandParamDomain {n : ℕ} (B : Set (Space 1)) (f : Space 1 → Space (n + 2)) :
    Set (Space 2) :=
  {p | init p ∈ B ∧ lastCoord p ∈ Ioo (0 : ℝ) 1 ∧
    lastCoord (init (f (init p))) < lastCoord (f (init p))}

lemma bandParamDomain_subset {n : ℕ} {B : Set (Space 1)} {f : Space 1 → Space (n + 2)} :
    bandParamDomain B f ⊆ ruledParamDomain B (Ioo 0 1) := by
  intro p hp
  exact ⟨hp.1, hp.2.1⟩

lemma isBounded_bandParamDomain {n : ℕ} {B : Set (Space 1)}
    {f : Space 1 → Space (n + 2)} (hB : Bornology.IsBounded B) :
    Bornology.IsBounded (bandParamDomain B f) :=
  (isBounded_ruledParamDomain hB (Metric.isBounded_Ioo 0 1)).subset bandParamDomain_subset

lemma bandParam_image {n : ℕ} (B : Set (Space 1)) (f : Space 1 → Space (n + 2)) :
    bandParam f '' bandParamDomain B f = linearBand (f '' B) := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hlu := hp.2.2
    have hs := hp.2.1
    refine ⟨f (init p), ⟨init p, hp.1, rfl⟩, by simp [bandParam], ?_⟩
    have hden : 0 < lastCoord (f (init p)) - lastCoord (init (f (init p))) :=
      sub_pos.mpr hlu
    have hpos : 0 < lastCoord p * (lastCoord (f (init p)) - lastCoord (init (f (init p)))) :=
      mul_pos hs.1 hden
    have hlow : lastCoord (init (f (init p))) < lastCoord (bandParam f p) := by
      simp only [bandParam, lastCoord_snocPt]
      linarith
    have hlt : lastCoord p * (lastCoord (f (init p)) - lastCoord (init (f (init p)))) <
        lastCoord (f (init p)) - lastCoord (init (f (init p))) := by
      simpa using mul_lt_mul_of_pos_right hs.2 hden
    have hupp : lastCoord (bandParam f p) < lastCoord (f (init p)) := by
      simp only [bandParam, lastCoord_snocPt]
      linarith
    exact ⟨hlow, hupp⟩
  · rintro ⟨a, ⟨x, hxB, hxa⟩, hqbase, hqt⟩
    let l : ℝ := lastCoord (init (f x))
    let u : ℝ := lastCoord (f x)
    have hlu : l < u := by simpa [l, u, hxa] using hqt.1.trans hqt.2
    have hden : 0 < u - l := sub_pos.mpr hlu
    let s : ℝ := (lastCoord q - l) / (u - l)
    have hs0 : 0 < s := div_pos (sub_pos.mpr (by simpa [l, hxa] using hqt.1)) hden
    have hs1 : s < 1 := by
      apply (div_lt_one hden).2
      have ht := hqt.2
      dsimp [s]
      change lastCoord q - l < u - l
      have ht' : lastCoord q < u := by simpa [u, hxa] using ht
      linarith
    let p : Space 2 := snocPt x s
    refine ⟨p, ?_, ?_⟩
    · exact ⟨by simpa [p] using hxB, by simpa [p] using ⟨hs0, hs1⟩,
        by simpa [p, l, u] using hlu⟩
    · have hval : lastCoord (init (f (init p))) +
          lastCoord p * (lastCoord (f (init p)) - lastCoord (init (f (init p)))) =
          lastCoord q := by
        simp only [p, lastCoord_snocPt, init_snocPt]
        change l + ((lastCoord q - l) / (u - l)) * (u - l) = lastCoord q
        rw [div_mul_cancel₀ _ (ne_of_gt hden)]
        ring
      have hbase : init (init (f (init p))) = init q := by
        simp only [p, init_snocPt, hxa]
        exact hqbase.symm
      calc
        bandParam f p = snocPt (init q) (lastCoord q) := by rw [bandParam, hval, hbase]
        _ = q := snocPt_init_last q

lemma linearBand_sUnion {n : ℕ} (T : Set (Set (Space (n + 2)))) :
    linearBand (⋃₀ T) = ⋃₀ (linearBand '' T) := by
  ext q
  constructor
  · rintro ⟨a, ⟨A, hAT, haA⟩, hqbase, hqt⟩
    exact ⟨linearBand A, ⟨A, hAT, rfl⟩, ⟨a, haA, hqbase, hqt⟩⟩
  · rintro ⟨B, ⟨A, hAT, rfl⟩, ⟨a, haA, hqbase, hqt⟩⟩
    exact ⟨a, ⟨A, hAT, haA⟩, hqbase, hqt⟩


lemma lipschitzOnWith_bandParam {n : ℕ} {B : Set (Space 1)}
    {f : Space 1 → Space (n + 2)} {L C : NNReal}
    (hf : LipschitzOnWith L f B)
    (hlower : ∀ x ∈ B, |lastCoord (init (f x))| ≤ (C : ℝ))
    (hupper : ∀ x ∈ B, |lastCoord (f x)| ≤ (C : ℝ)) :
    LipschitzOnWith (2 * L + 2 * C) (bandParam f) (bandParamDomain B f) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp q hq
  apply (dist_pi_le_iff (mul_nonneg (by positivity) dist_nonneg)).2
  have hff : dist (f (init p)) (f (init q)) ≤ (L : ℝ) * dist p q :=
    (hf.dist_le_mul _ hp.1 _ hq.1).trans
      (mul_le_mul_of_nonneg_left (dist_init_le p q) L.coe_nonneg)
  have hbase : dist (init (init (f (init p)))) (init (init (f (init q)))) ≤
      (L : ℝ) * dist p q := by
    exact ((dist_init_le _ _).trans (dist_init_le _ _)).trans hff
  have hbaseK : dist (init (init (f (init p)))) (init (init (f (init q)))) ≤
      ((2 * L + 2 * C : NNReal) : ℝ) * dist p q := by
    apply hbase.trans
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
    nlinarith [mul_nonneg L.coe_nonneg (dist_nonneg (x := p) (y := q)),
      mul_nonneg C.coe_nonneg (dist_nonneg (x := p) (y := q))]
  have hlowdist : dist (lastCoord (init (f (init p)))) (lastCoord (init (f (init q)))) ≤
      (L : ℝ) * dist p q := by
    calc
      _ ≤ dist (init (f (init p))) (init (f (init q))) := by
        simpa [lastCoord] using dist_le_pi_dist (init (f (init p))) (init (f (init q))) (Fin.last n)
      _ ≤ dist (f (init p)) (f (init q)) := dist_init_le _ _
      _ ≤ (L : ℝ) * dist p q := hff
  have huppdist : dist (lastCoord (f (init p))) (lastCoord (f (init q))) ≤
      (L : ℝ) * dist p q := by
    calc
      _ ≤ dist (f (init p)) (f (init q)) := by
        simpa [lastCoord] using dist_le_pi_dist (f (init p)) (f (init q)) (Fin.last (n + 1))
      _ ≤ (L : ℝ) * dist p q := hff
  have hlast : dist (lastCoord p) (lastCoord q) ≤ dist p q := by
    simpa [lastCoord] using dist_le_pi_dist p q (Fin.last 1)
  let lx := lastCoord (init (f (init p)))
  let ly := lastCoord (init (f (init q)))
  let ux := lastCoord (f (init p))
  let uy := lastCoord (f (init q))
  let r := lastCoord p
  let t := lastCoord q
  have hr0 : 0 < r := hp.2.1.1
  have hr1 : r < 1 := hp.2.1.2
  have habsr : |r| ≤ 1 := by rw [abs_of_pos hr0]; linarith
  have habs1r : |1 - r| ≤ 1 := by rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - r)]; linarith
  have habsrt : |r - t| ≤ dist p q := by
    simpa [r, t, Real.dist_eq] using hlast
  have hxly : |ux - uy| ≤ (L : ℝ) * dist p q := by
    simpa [ux, uy, Real.dist_eq] using huppdist
  have hlxy : |lx - ly| ≤ (L : ℝ) * dist p q := by
    simpa [lx, ly, Real.dist_eq] using hlowdist
  have huyl : |uy - ly| ≤ 2 * (C : ℝ) := by
    calc
      |uy - ly| ≤ |uy| + |ly| := abs_sub _ _
      _ ≤ (C : ℝ) + (C : ℝ) := add_le_add (hupper _ hq.1) (hlower _ hq.1)
      _ = 2 * (C : ℝ) := by ring
  have hsplit : lx + r * (ux - lx) - (ly + t * (uy - ly)) =
      (1 - r) * (lx - ly) + r * (ux - uy) + (r - t) * (uy - ly) := by ring
  have hvalue : dist (lx + r * (ux - lx)) (ly + t * (uy - ly)) ≤
      ((2 * L + 2 * C : NNReal) : ℝ) * dist p q := by
    rw [Real.dist_eq, hsplit]
    calc
      |(1 - r) * (lx - ly) + r * (ux - uy) + (r - t) * (uy - ly)| ≤
          |(1 - r) * (lx - ly) + r * (ux - uy)| + |(r - t) * (uy - ly)| :=
        abs_add_le _ _
      _ ≤ (|(1 - r) * (lx - ly)| + |r * (ux - uy)|) + |(r - t) * (uy - ly)| :=
        add_le_add (abs_add_le ((1 - r) * (lx - ly)) (r * (ux - uy)))
          (le_refl |(r - t) * (uy - ly)|)
      _ = |1 - r| * |lx - ly| + |r| * |ux - uy| + |r - t| * |uy - ly| := by
        rw [abs_mul, abs_mul, abs_mul]
      _ ≤ 1 * ((L : ℝ) * dist p q) + 1 * ((L : ℝ) * dist p q) +
          dist p q * (2 * (C : ℝ)) := by gcongr
      _ = ((2 * L + 2 * C : NNReal) : ℝ) * dist p q := by
        simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
        ring
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [bandParam, snocPt, Fin.val_last, Nat.lt_irrefl, dite_false,
      lx, ly, ux, uy, r, t] using hvalue
  · have hcoord := (dist_le_pi_dist (init (init (f (init p))))
      (init (init (f (init q)))) j).trans hbaseK
    simpa only [bandParam, snocPt, Fin.val_castSucc, dite_eq_left j.isLt] using hcoord

/-- Linearly interpolating a one-dimensional Lipschitz image of an augmented
curve gives a single two-dimensional Lipschitz image of its band. -/
theorem isJRectifiable_linearBand {n : ℕ} {A : Set (Space (n + 2))}
    (hA : IsJRectifiable A 1) : IsJRectifiable (linearBand A) 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_coord_bound_of_bounded
    (CountingOMinimal.Ruled.IsJRectifiable.isBounded hA)
  obtain ⟨B, L, f, hB, hf, himage⟩ := hA
  let c : NNReal := ⟨C, hC0⟩
  have hfxA : ∀ x ∈ B, f x ∈ A := by
    intro x hx
    rw [← himage]
    exact ⟨x, hx, rfl⟩
  have hlower : ∀ x ∈ B, |lastCoord (init (f x))| ≤ (c : ℝ) := by
    intro x hx
    change |lastCoord (init (f x))| ≤ C
    simpa [lastCoord] using hC (f x) (hfxA x hx) (Fin.castAdd 1 (Fin.last n))
  have hupper : ∀ x ∈ B, |lastCoord (f x)| ≤ (c : ℝ) := by
    intro x hx
    change |lastCoord (f x)| ≤ C
    simpa [lastCoord] using hC (f x) (hfxA x hx) (Fin.last (n + 1))
  exact ⟨bandParamDomain B f, 2 * L + 2 * c, bandParam f,
    isBounded_bandParamDomain hB, lipschitzOnWith_bandParam hf hlower hupper,
    by rw [bandParam_image, himage]⟩

theorem FiniteJRectification.linearBand {n : ℕ} {A : Set (Space (n + 2))}
    (hA : FiniteJRectification A 1) : FiniteJRectification (Ruled.linearBand A) 2 := by
  obtain ⟨T, hTf, hT, hAT⟩ := hA
  refine ⟨Ruled.linearBand '' T, hTf.image _, ?_, ?_⟩
  · rintro B ⟨A, hAT, rfl⟩
    exact isJRectifiable_linearBand (hT A hAT)
  · rw [hAT, linearBand_sUnion]


/-- A bounded index-one augmented cell yields a finitely rectifiable band. -/
theorem finiteJRectification_linearBand_cell_of_index_one
    (S : OMinStructure) {n : ℕ} {A : Set (Space (n + 2))}
    (hA : IsCell S (n + 2) A 1) (hbdd : Bornology.IsBounded A) :
    FiniteJRectification (linearBand A) 2 :=
  (finiteJRectification_cell_of_index_one S hA hbdd).linearBand

theorem isHJRctifiable_linearBand_cell_of_index_one
    (S : OMinStructure) {n : ℕ} {A : Set (Space (n + 2))}
    (hA : IsCell S (n + 2) A 1) (hbdd : Bornology.IsBounded A) :
    IsHJRctifiable (linearBand A) 2 :=
  (finiteJRectification_linearBand_cell_of_index_one S hA hbdd).isHJRctifiable


/-! ## Actual interval cells with real endpoints -/

/-- The open real band over `X`, with real-valued defining functions. -/
def realBand {n : ℕ} (X : Set (Space n)) (F G : Space n → ℝ) : Set (Space (n + 1)) :=
  {q | init q ∈ X ∧ F (init q) < lastCoord q ∧ lastCoord q < G (init q)}

/-- The curve `(x,F(x),G(x))` in `Space (n+2)`. -/
def augmentedCurve {n : ℕ} (X : Set (Space n)) (F G : Space n → ℝ) :
    Set (Space (n + 2)) :=
  {q | init (init q) ∈ X ∧ lastCoord (init q) = F (init (init q)) ∧
    lastCoord q = G (init (init q))}

lemma lipschitzWith_lastCoord_eval {n : ℕ} :
    LipschitzWith 1 (fun q : Space (n + 1) => lastCoord q) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  simp only [NNReal.coe_one, one_mul]
  simpa [lastCoord] using dist_le_pi_dist p q (Fin.last n)

lemma lipschitzWith_init_eval {n : ℕ} :
    LipschitzWith 1 (fun q : Space (n + 1) => init q) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  simp only [NNReal.coe_one, one_mul]
  exact dist_init_le p q

lemma linearBand_augmentedCurve {n : ℕ} (X : Set (Space n)) (F G : Space n → ℝ) :
    linearBand (augmentedCurve X F G) = realBand X F G := by
  ext q
  constructor
  · rintro ⟨a, ⟨hx, hF, hG⟩, hqbase, hqt⟩
    have hF' : lastCoord (init a) = F (init q) := by rw [hF, hqbase]
    have hG' : lastCoord a = G (init q) := by rw [hG, hqbase]
    exact ⟨hqbase.symm ▸ hx, by rw [← hF']; exact hqt.1, by rw [← hG']; exact hqt.2⟩
  · intro hq
    let a : Space (n + 2) := snocPt (snocPt (init q) (F (init q))) (G (init q))
    refine ⟨a, ⟨by simp [a, hq.1], by simp [a], by simp [a]⟩, by simp [a], ?_⟩
    simpa [a] using hq.2

lemma isBounded_base_of_realBand {n : ℕ} {X : Set (Space n)} {F G : Space n → ℝ}
    (hFG : ∀ x ∈ X, F x < G x)
    (hbdd : Bornology.IsBounded (realBand X F G)) : Bornology.IsBounded X := by
  have himage : (fun q : Space (n + 1) => init q) '' realBand X F G = X := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq.1
    · intro hx
      let t : ℝ := (F x + G x) / 2
      have ht : F x < t ∧ t < G x := by
        dsimp [t]
        constructor <;> linarith [hFG x hx]
      exact ⟨snocPt x t, ⟨by simpa using hx, by simpa [t] using ht.1, by simpa [t] using ht.2⟩,
        by simp⟩
  rw [← himage]
  exact lipschitzWith_init_eval.isBounded_image hbdd

lemma bounded_endpoints_of_realBand {n : ℕ} {X : Set (Space n)} {F G : Space n → ℝ}
    (hFG : ∀ x ∈ X, F x < G x)
    (hbdd : Bornology.IsBounded (realBand X F G)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ X, |F x| ≤ M ∧ |G x| ≤ M := by
  have hJ : Bornology.IsBounded ((fun q : Space (n + 1) => lastCoord q) '' realBand X F G) :=
    lipschitzWith_lastCoord_eval.isBounded_image hbdd
  obtain ⟨L, hL⟩ := hJ.bddBelow
  obtain ⟨U, hU⟩ := hJ.bddAbove
  refine ⟨|L| + |U| + 1, by positivity, fun x hx => ?_⟩
  let δ : ℝ := min 1 ((G x - F x) / 2)
  have hgap : 0 < G x - F x := sub_pos.mpr (hFG x hx)
  have hδ0 : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδhalf : δ ≤ (G x - F x) / 2 := min_le_right _ _
  have hLF : L ≤ F x + δ := hL ⟨snocPt x (F x + δ),
    ⟨by simpa using hx, by simp; linarith, by simp; dsimp [δ]; linarith⟩, by simp⟩
  have hUF : F x + δ ≤ U := hU ⟨snocPt x (F x + δ),
    ⟨by simpa using hx, by simp; linarith, by simp; dsimp [δ]; linarith⟩, by simp⟩
  have hLG : L ≤ G x - δ := hL ⟨snocPt x (G x - δ),
    ⟨by simpa using hx, by simp; dsimp [δ]; linarith, by simp; linarith⟩, by simp⟩
  have hUG : G x - δ ≤ U := hU ⟨snocPt x (G x - δ),
    ⟨by simpa using hx, by simp; dsimp [δ]; linarith, by simp; linarith⟩, by simp⟩
  have hFup : F x ≤ U := by linarith
  have hFlow : L - 1 ≤ F x := by linarith
  have hGup : G x ≤ U + 1 := by linarith
  have hGlow : L ≤ G x := by linarith
  have hLabs : -(|L| + |U| + 1) ≤ L := by
    have h1 := neg_abs_le L
    have h2 : 0 ≤ |U| := abs_nonneg U
    linarith
  have hUabs : U ≤ |L| + |U| + 1 := by
    have h1 := le_abs_self U
    have h2 : 0 ≤ |L| := abs_nonneg L
    linarith
  have hLabs1 : -(|L| + |U| + 1) ≤ L - 1 := by
    have h1 := neg_abs_le L
    have h2 : -|U| ≤ 0 := neg_nonpos.mpr (abs_nonneg U)
    linarith
  have hUabs1 : U + 1 ≤ |L| + |U| + 1 := by
    have h1 := le_abs_self U
    have h2 : 0 ≤ |L| := abs_nonneg L
    linarith
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩⟩

lemma isBounded_augmentedCurve_of_realBand {n : ℕ} {X : Set (Space n)} {F G : Space n → ℝ}
    (hFG : ∀ x ∈ X, F x < G x) (hbdd : Bornology.IsBounded (realBand X F G)) :
    Bornology.IsBounded (augmentedCurve X F G) := by
  have hXbdd := isBounded_base_of_realBand hFG hbdd
  obtain ⟨CX, hCX0, hCX⟩ := exists_coord_bound_of_bounded hXbdd
  obtain ⟨M, hM0, hM⟩ := bounded_endpoints_of_realBand hFG hbdd
  apply (Metric.isBounded_iff_subset_closedBall (0 : Space (n + 2))).2
  refine ⟨CX + M, fun q hq => ?_⟩
  rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity)]
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have h := (hM (init (init q)) hq.1).2
    rw [← hq.2.2] at h
    simpa [lastCoord, Real.dist_eq] using h.trans (by linarith [hCX0, hM0] : M ≤ CX + M)
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · have h := (hM (init (init q)) hq.1).1
      rw [← hq.2.1] at h
      have hi : ((Fin.last n).castSucc : Fin (n + 2)) = Fin.castAdd 1 (Fin.natAdd n 0) :=
        Fin.ext rfl
      rw [hi]
      have hl : Fin.last n = Fin.natAdd n 0 := Fin.ext rfl
      simpa [lastCoord, Real.dist_eq, hl] using h.trans (by linarith [hCX0, hM0] : M ≤ CX + M)
    · have h := hCX (init (init q)) hq.1 k
      have hle : |init (init q) k| ≤ CX + M := h.trans (by linarith [hCX0, hM0])
      simpa [init, Real.dist_eq] using hle

lemma augmentedCurve_definable_aux {n : ℕ} (S : OMinStructure) {X : Set (Space n)}
    {F G : Space n → ℝ}
    (hFd : S.Definable (n + 1) {q | init q ∈ X ∧ lastCoord q = F (init q)})
    (hGd : S.Definable (n + 1) {q | init q ∈ X ∧ lastCoord q = G (init q)}) :
    S.Definable (n + 2) (augmentedCurve X F G) := by
  let e1 : Fin (n + 1) → Fin (n + 2) := Fin.castSucc
  let eb : Fin n → Fin (n + 2) := fun i => Fin.castAdd 2 i
  let el : Fin 1 → Fin (n + 2) := fun _ => Fin.last (n + 1)
  let e2 : Fin (n + 1) → Fin (n + 2) := Fin.append eb el
  have h1 := definable_coordMap_preimage S e1 hFd
  have h2 := definable_coordMap_preimage S e2 hGd
  have hset : {q : Space (n + 2) | coordMap e1 q ∈
        {p | init p ∈ X ∧ lastCoord p = F (init p)}} ∩
      {q : Space (n + 2) | coordMap e2 q ∈
        {p | init p ∈ X ∧ lastCoord p = G (init p)}} = augmentedCurve X F G := by
    ext q
    constructor
    · rintro ⟨hqF, hqG⟩
      refine ⟨hqF.1, hqF.2, ?_⟩
      change init (coordMap (Fin.append eb el) q) ∈ X ∧
        lastCoord (coordMap (Fin.append eb el) q) = G (init (coordMap (Fin.append eb el) q)) at hqG
      rw [coordMap_append, init_pair_one, lastCoord_pair_one] at hqG
      have heb : coordMap eb q = init (init q) := by
        funext i
        rfl
      have hel : coordMap el q 0 = lastCoord q := by
        rfl
      simpa only [heb, hel] using hqG.2
    · intro hq
      refine ⟨⟨hq.1, hq.2.1⟩, ?_⟩
      change init (coordMap (Fin.append eb el) q) ∈ X ∧
        lastCoord (coordMap (Fin.append eb el) q) = G (init (coordMap (Fin.append eb el) q))
      rw [coordMap_append, init_pair_one, lastCoord_pair_one]
      have heb : coordMap eb q = init (init q) := by
        funext i
        rfl
      have hel : coordMap el q 0 = lastCoord q := by
        rfl
      exact ⟨by simpa only [heb] using hq.1, by simpa only [heb, hel] using hq.2.2⟩
  rw [← hset]
  rw [show {q : Space (n + 2) | coordMap e1 q ∈
        {p | init p ∈ X ∧ lastCoord p = F (init p)}} ∩
      {q : Space (n + 2) | coordMap e2 q ∈
        {p | init p ∈ X ∧ lastCoord p = G (init p)}} =
      (({q : Space (n + 2) | coordMap e1 q ∈
        {p | init p ∈ X ∧ lastCoord p = F (init p)}})ᶜ ∪
       ({q : Space (n + 2) | coordMap e2 q ∈
        {p | init p ∈ X ∧ lastCoord p = G (init p)}})ᶜ)ᶜ by ext; simp]
  exact S.definable_compl _ (S.definable_union _ (S.definable_compl _ h1)
    (S.definable_compl _ h2))

lemma isCell_augmentedCurve {n : ℕ} {S : OMinStructure} {X : Set (Space n)}
    {F G : Space n → ℝ} (hX : IsCell S n X 1)
    (hFc : ContinuousOn F X) (hGc : ContinuousOn G X)
    (hFd : S.Definable (n + 1) {q | init q ∈ X ∧ lastCoord q = F (init q)})
    (hGd : S.Definable (n + 1) {q | init q ∈ X ∧ lastCoord q = G (init q)}) :
    IsCell S (n + 2) (augmentedCurve X F G) 1 := by
  let E : Set (Space (n + 1)) :=
    {p | init p ∈ X ∧ lastCoord p = F (init p)}
  let G' : Space (n + 1) → ℝ := fun p => G (init p)
  have hGc' : ContinuousOn G' E := by
    apply hGc.comp' (continuous_pi fun i => continuous_apply (Fin.castSucc i)).continuousOn
    intro p hp
    exact hp.1
  have hset : {q | init q ∈ E ∧ lastCoord q = G' (init q)} = augmentedCurve X F G := by
    ext q
    simp only [E, G', augmentedCurve, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hx, hF⟩, hG⟩
      exact ⟨hx, hF, hG⟩
    · rintro ⟨hx, hF, hG⟩
      exact ⟨⟨hx, hF⟩, hG⟩
  have hGd' : S.Definable (n + 2)
      {q | init q ∈ E ∧ lastCoord q = G' (init q)} := by
    rw [hset]
    exact augmentedCurve_definable_aux S hFd hGd
  have hcell := IsCell.graph (IsCell.graph hX hFc hFd) hGc' hGd'
  rw [hset] at hcell
  exact hcell

/-- The real-endpoint `ivl` case over an index-one base is finitely
2-rectifiable whenever the band is bounded. -/
theorem finiteJRectification_realBand_of_base_index_one
    (S : OMinStructure) {n : ℕ} {X : Set (Space n)} {F G : Space n → ℝ}
    (hX : IsCell S n X 1) (hFc : ContinuousOn F X) (hGc : ContinuousOn G X)
    (hFd : S.Definable (n + 1) {q | init q ∈ X ∧ lastCoord q = F (init q)})
    (hGd : S.Definable (n + 1) {q | init q ∈ X ∧ lastCoord q = G (init q)})
    (hFG : ∀ x ∈ X, F x < G x) (hbdd : Bornology.IsBounded (realBand X F G)) :
    FiniteJRectification (realBand X F G) 2 := by
  have hA := finiteJRectification_linearBand_cell_of_index_one S
    (isCell_augmentedCurve hX hFc hGc hFd hGd)
    (isBounded_augmentedCurve_of_realBand hFG hbdd)
  rwa [linearBand_augmentedCurve] at hA

theorem isHJRctifiable_realBand_of_base_index_one
    (S : OMinStructure) {n : ℕ} {X : Set (Space n)} {F G : Space n → ℝ}
    (hX : IsCell S n X 1) (hFc : ContinuousOn F X) (hGc : ContinuousOn G X)
    (hFd : S.Definable (n + 1) {q | init q ∈ X ∧ lastCoord q = F (init q)})
    (hGd : S.Definable (n + 1) {q | init q ∈ X ∧ lastCoord q = G (init q)})
    (hFG : ∀ x ∈ X, F x < G x) (hbdd : Bornology.IsBounded (realBand X F G)) :
    IsHJRctifiable (realBand X F G) 2 :=
  (finiteJRectification_realBand_of_base_index_one S hX hFc hGc hFd hGd hFG hbdd).isHJRctifiable


/-! ## Conversion from the constructor's `EReal` endpoints -/

/-- The open band as it appears in `IsCell.ivl`. -/
def ereBand {n : ℕ} (X : Set (Space n)) (f g : Space n → EReal) : Set (Space (n + 1)) :=
  {q | init q ∈ X ∧ f (init q) < (lastCoord q : EReal) ∧
    (lastCoord q : EReal) < g (init q)}

lemma finite_endpoints_of_bounded_ereBand {n : ℕ} {X : Set (Space n)}
    {f g : Space n → EReal} (hFG : ∀ x ∈ X, f x < g x)
    (hbdd : Bornology.IsBounded (ereBand X f g)) (x : Space n) (hx : x ∈ X) :
    f x ≠ ⊤ ∧ f x ≠ ⊥ ∧ g x ≠ ⊤ ∧ g x ≠ ⊥ := by
  have hJ : Bornology.IsBounded ((fun q : Space (n + 1) => lastCoord q) '' ereBand X f g) :=
    lipschitzWith_lastCoord_eval.isBounded_image hbdd
  obtain ⟨L, hL⟩ := hJ.bddBelow
  obtain ⟨U, hU⟩ := hJ.bddAbove
  obtain ⟨t₀, ht₀f, ht₀g⟩ := EReal.exists_between_coe_real (hFG x hx)
  have hft : f x ≠ ⊤ := by
    intro h
    rw [h] at ht₀f
    exact (not_lt_of_ge le_top) ht₀f
  have hgb : g x ≠ ⊥ := by
    intro h
    rw [h] at ht₀g
    exact (not_lt_of_ge bot_le) ht₀g
  have hfb : f x ≠ ⊥ := by
    intro h
    let t : ℝ := min (t₀ - 1) (L - 1)
    have htt₀ : t < t₀ := by dsimp [t]; linarith [min_le_left (t₀ - 1) (L - 1)]
    have htL : t < L := by dsimp [t]; linarith [min_le_right (t₀ - 1) (L - 1)]
    have hq : snocPt x t ∈ ereBand X f g := by
      refine ⟨by simpa using hx, ?_, ?_⟩
      · simp [h]
      · simpa only [init_snocPt, lastCoord_snocPt] using
          (EReal.coe_lt_coe_iff.mpr htt₀).trans ht₀g
    have := hL ⟨snocPt x t, hq, rfl⟩
    simp only [lastCoord_snocPt] at this
    linarith
  have hgt : g x ≠ ⊤ := by
    intro h
    let t : ℝ := max (t₀ + 1) (U + 1)
    have ht₀t : t₀ < t := by dsimp [t]; linarith [le_max_left (t₀ + 1) (U + 1)]
    have hUt : U < t := by dsimp [t]; linarith [le_max_right (t₀ + 1) (U + 1)]
    have hq : snocPt x t ∈ ereBand X f g := by
      refine ⟨by simpa using hx, ?_, ?_⟩
      · simpa only [init_snocPt, lastCoord_snocPt] using
          ht₀f.trans (EReal.coe_lt_coe_iff.mpr ht₀t)
      · simp [h]
    have := hU ⟨snocPt x t, hq, rfl⟩
    simp only [lastCoord_snocPt] at this
    linarith
  exact ⟨hft, hfb, hgt, hgb⟩

lemma realBand_toReal_eq_ereBand {n : ℕ} {X : Set (Space n)}
    {f g : Space n → EReal} (hfin : ∀ x ∈ X,
      f x ≠ ⊤ ∧ f x ≠ ⊥ ∧ g x ≠ ⊤ ∧ g x ≠ ⊥) :
    realBand X (fun x => (f x).toReal) (fun x => (g x).toReal) = ereBand X f g := by
  ext q
  by_cases hx : init q ∈ X
  · have hfc : (((f (init q)).toReal : ℝ) : EReal) = f (init q) :=
      EReal.coe_toReal (hfin _ hx).1 (hfin _ hx).2.1
    have hgc : (((g (init q)).toReal : ℝ) : EReal) = g (init q) :=
      EReal.coe_toReal (hfin _ hx).2.2.1 (hfin _ hx).2.2.2
    simp only [realBand, ereBand, Set.mem_ofPred_eq, hx, true_and]
    constructor
    · rintro ⟨hf, hg⟩
      exact ⟨by rw [← hfc, EReal.coe_lt_coe_iff]; exact hf,
        by rw [← hgc, EReal.coe_lt_coe_iff]; exact hg⟩
    · rintro ⟨hf, hg⟩
      exact ⟨by rw [← hfc, EReal.coe_lt_coe_iff] at hf; exact hf,
        by rw [← hgc, EReal.coe_lt_coe_iff] at hg; exact hg⟩
  · simp [realBand, ereBand, hx]

lemma continuousOn_toReal_endpoint {n : ℕ} {X : Set (Space n)} {f : Space n → EReal}
    (hf : ContinuousOn f X) (hfin : ∀ x ∈ X, f x ≠ ⊤ ∧ f x ≠ ⊥) :
    ContinuousOn (fun x => (f x).toReal) X := by
  apply EReal.continuousOn_toReal.comp' hf
  intro x hx
  simp [hfin x hx]

lemma definable_toReal_endpoint {n : ℕ} (S : OMinStructure) {X : Set (Space n)}
    {f : Space n → EReal}
    (hfd : S.Definable (n + 1) {q | init q ∈ X ∧ f (init q) = (lastCoord q : EReal)})
    (hfin : ∀ x ∈ X, f x ≠ ⊤ ∧ f x ≠ ⊥) :
    S.Definable (n + 1) {q | init q ∈ X ∧ lastCoord q = (f (init q)).toReal} := by
  have hset : {q : Space (n + 1) | init q ∈ X ∧ lastCoord q = (f (init q)).toReal} =
      {q : Space (n + 1) | init q ∈ X ∧ f (init q) = (lastCoord q : EReal)} := by
    ext q
    by_cases hx : init q ∈ X
    · have hfc : (((f (init q)).toReal : ℝ) : EReal) = f (init q) :=
        EReal.coe_toReal (hfin _ hx).1 (hfin _ hx).2
      simp only [Set.mem_ofPred_eq, hx, true_and]
      constructor
      · intro hq
        rw [← hfc, hq]
      · intro hq
        apply EReal.coe_injective
        rw [hfc]
        exact hq.symm
    · simp [hx]
  rw [hset]
  exact hfd

/-- **Unconditional `ivl` case.** A bounded band in the exact form of the
`IsCell.ivl` constructor, over a cell of index one, is finitely 2-rectifiable. -/
theorem finiteJRectification_ereBand_of_base_index_one
    (S : OMinStructure) {n : ℕ} {X : Set (Space n)} {f g : Space n → EReal}
    (hX : IsCell S n X 1) (hf : ContinuousOn f X) (hg : ContinuousOn g X)
    (hfd : S.Definable (n + 1) {q | init q ∈ X ∧ f (init q) = (lastCoord q : EReal)})
    (hgd : S.Definable (n + 1) {q | init q ∈ X ∧ g (init q) = (lastCoord q : EReal)})
    (hFG : ∀ x ∈ X, f x < g x) (hbdd : Bornology.IsBounded (ereBand X f g)) :
    FiniteJRectification (ereBand X f g) 2 := by
  have hfin : ∀ x ∈ X, f x ≠ ⊤ ∧ f x ≠ ⊥ ∧ g x ≠ ⊤ ∧ g x ≠ ⊥ := by
    intro x hx
    exact finite_endpoints_of_bounded_ereBand hFG hbdd x hx
  let F : Space n → ℝ := fun x => (f x).toReal
  let G : Space n → ℝ := fun x => (g x).toReal
  have hFG' : ∀ x ∈ X, F x < G x := by
    intro x hx
    rw [← EReal.coe_lt_coe_iff]
    dsimp [F, G]
    rw [EReal.coe_toReal (hfin x hx).1 (hfin x hx).2.1,
      EReal.coe_toReal (hfin x hx).2.2.1 (hfin x hx).2.2.2]
    exact hFG x hx
  have hFc : ContinuousOn F X := by
    apply continuousOn_toReal_endpoint hf
    intro x hx
    exact ⟨(hfin x hx).1, (hfin x hx).2.1⟩
  have hGc : ContinuousOn G X := by
    apply continuousOn_toReal_endpoint hg
    intro x hx
    exact ⟨(hfin x hx).2.2.1, (hfin x hx).2.2.2⟩
  have hFd : S.Definable (n + 1) {q | init q ∈ X ∧ lastCoord q = F (init q)} := by
    apply definable_toReal_endpoint S hfd
    intro x hx
    exact ⟨(hfin x hx).1, (hfin x hx).2.1⟩
  have hGd : S.Definable (n + 1) {q | init q ∈ X ∧ lastCoord q = G (init q)} := by
    apply definable_toReal_endpoint S hgd
    intro x hx
    exact ⟨(hfin x hx).2.2.1, (hfin x hx).2.2.2⟩
  have hband : realBand X F G = ereBand X f g := by
    dsimp [F, G]
    exact realBand_toReal_eq_ereBand hfin
  have hbdd' : Bornology.IsBounded (realBand X F G) := by rw [hband]; exact hbdd
  have hrect := finiteJRectification_realBand_of_base_index_one S hX hFc hGc hFd hGd hFG' hbdd'
  rwa [hband] at hrect

/-- Full `(H²,2)`-rectifiability for the bounded `ivl` constructor over an
index-one base, including finite `H²`. -/
theorem isHJRctifiable_ereBand_of_base_index_one
    (S : OMinStructure) {n : ℕ} {X : Set (Space n)} {f g : Space n → EReal}
    (hX : IsCell S n X 1) (hf : ContinuousOn f X) (hg : ContinuousOn g X)
    (hfd : S.Definable (n + 1) {q | init q ∈ X ∧ f (init q) = (lastCoord q : EReal)})
    (hgd : S.Definable (n + 1) {q | init q ∈ X ∧ g (init q) = (lastCoord q : EReal)})
    (hFG : ∀ x ∈ X, f x < g x) (hbdd : Bornology.IsBounded (ereBand X f g)) :
    IsHJRctifiable (ereBand X f g) 2 :=
  (finiteJRectification_ereBand_of_base_index_one S hX hf hg hfd hgd hFG hbdd).isHJRctifiable


/-! ## The sole remaining index-two constructor -/

/-- The remaining graph-constructor input for bounded cells of index two. -/
def BoundedGraphCellTwoFiniteRectification (S : OMinStructure) : Prop :=
  ∀ {n : ℕ} {X : Set (Space n)} {F : Space n → ℝ}, IsCell S n X 2 →
    ContinuousOn F X →
    S.Definable (n + 1) {q | init q ∈ X ∧ lastCoord q = F (init q)} →
    Bornology.IsBounded {q | init q ∈ X ∧ lastCoord q = F (init q)} →
    FiniteJRectification {q | init q ∈ X ∧ lastCoord q = F (init q)} 2

/-- Finite exact rectification of every bounded index-two cell, in every
ambient dimension. -/
def BoundedCellTwoFiniteRectification (S : OMinStructure) : Prop :=
  ∀ {n : ℕ} {C : Set (Space n)}, IsCell S n C 2 → Bornology.IsBounded C →
    FiniteJRectification C 2

/-- After the unconditional `ivl` theorem, finite rectification of bounded
index-two cells reduces to the graph constructor alone. -/
theorem boundedCellTwoFiniteRectification_of_graph
    (S : OMinStructure) (regular : BoundedGraphCellTwoFiniteRectification S) :
    BoundedCellTwoFiniteRectification S := by
  intro n C hC hbdd
  cases n with
  | zero =>
      have hle := hC.index_le
      omega
  | succ n =>
      cases hC with
      | graph hX hFc hFd => exact regular hX hFc hFd hbdd
      | ivl hX hf hg hfd hgd hfg =>
          exact finiteJRectification_ereBand_of_base_index_one S hX hf hg hfd hgd hfg hbdd

end
end Ruled
end CountingOMinimal

#print axioms CountingOMinimal.Ruled.finiteJRectification_realGraph_of_definable
#print axioms CountingOMinimal.Ruled.isJRectifiable_ruledImage
#print axioms CountingOMinimal.Ruled.FiniteJRectification.ruledImage
#print axioms CountingOMinimal.Ruled.finiteJRectification_ruledGraph_of_definable
#print axioms CountingOMinimal.Ruled.isHJRctifiable_ruledGraph_of_definable
#print axioms CountingOMinimal.Ruled.finiteJRectification_sqrtGraph
#print axioms CountingOMinimal.Ruled.isHJRctifiable_sqrtGraph
#print axioms CountingOMinimal.Ruled.finiteJRectification_curve_bounded
#print axioms CountingOMinimal.Ruled.finiteJRectification_cell_of_index_one
#print axioms CountingOMinimal.Ruled.isJRectifiable_verticalCylinder
#print axioms CountingOMinimal.Ruled.finiteJRectification_verticalCylinder_cell_of_index_one
#print axioms CountingOMinimal.Ruled.isHJRctifiable_verticalCylinder_cell_of_index_one
#print axioms CountingOMinimal.Ruled.isJRectifiable_linearBand
#print axioms CountingOMinimal.Ruled.FiniteJRectification.linearBand
#print axioms CountingOMinimal.Ruled.finiteJRectification_linearBand_cell_of_index_one
#print axioms CountingOMinimal.Ruled.isHJRctifiable_linearBand_cell_of_index_one
#print axioms CountingOMinimal.Ruled.finiteJRectification_realBand_of_base_index_one
#print axioms CountingOMinimal.Ruled.finiteJRectification_ereBand_of_base_index_one
#print axioms CountingOMinimal.Ruled.isHJRctifiable_ereBand_of_base_index_one
#print axioms CountingOMinimal.Ruled.boundedCellTwoFiniteRectification_of_graph
