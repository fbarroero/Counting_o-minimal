/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: additive surfaces z = f(x) + g(y) are finitely 2-rectifiable, with no regularity on f, g

Paper context: §5, Proposition 5.6, through `Ruled.boundedCellTwoFiniteRectification_of_graph`: the
one shape left in `d = 2` is the `graph` constructor over a two-dimensional base.  This file settles
a structured family of that shape **without any regularity hypothesis on the defining function**,
which shows the remaining case is not hopeless: it can be attacked by structure as well as by
regularity.

* `Separable.isJRectifiable_separableImage` — if `A ⊆ ℝ²` and `B ⊆ ℝ²` are 1-rectifiable curves then
  `{(x, y, u + v) : (x,u) ∈ A, (y,v) ∈ B}` is 2-rectifiable as a *single* bounded-domain Lipschitz
  image, with constant `L + K` from the two 1-charts (a sum of two Lipschitz functions is Lipschitz
  on the product);
* `finiteJRectification_separableGraph_surfaceBounded` — for definable `f, g : ℝ → ℝ` and intervals,
  the surface `z = f x + g y` over the open rectangle is a **finite** exact union of bounded
  Lipschitz images, from definability of `graphF f`, `graphF g` and boundedness of the surface
  alone (the source boundedness is derived, `isBounded_realGraph_left/right_of_separableGraph`);
* `isCell_separableGraph` — with `ContinuousOn f I` and `ContinuousOn g J`, the surface is literally
  an index-two `IsCell.graph`, and `isCell_and_finiteJRectification_separableGraph_surfaceBounded`
  packages cellhood and finite rectification together;
* `finiteJRectification_sqrtAddGraph` — the non-ruled example `z = √x + √y` on `(0,1)²`.

Not covered, as the member reports: arbitrary index-two bases and arbitrary defining functions; no
`DenseContDiffOC` and no `M`-cell input is claimed.

Provenance: swarm `smxek4d9l`, member m2; every declaration prints only
`[propext, Classical.choice, Quot.sound]`.
-/
import CountingOMinimal.Section5.RuledSurfaces

namespace CountingOMinimal
namespace Separable

open Set Function Metric Bornology
open scoped NNReal ENNReal

noncomputable section

/-- The additive product of two planar sets: if `(x,u) ∈ A` and `(y,v) ∈ B`,
then `(x,y,u+v)` belongs to `separableImage A B`. -/
def separableImage (A B : Set (Space 2)) : Set (Space 3) :=
  {q | ∃ p ∈ A, ∃ r ∈ B, q 0 = p 0 ∧ q 1 = r 0 ∧ q 2 = p 1 + r 1}

/-- The graph of `(x,y) ↦ f x + g y` over `I ×ˢ J`. -/
def separableGraph (f g : ℝ → ℝ) (I J : Set ℝ) : Set (Space 3) :=
  {q | q 0 ∈ I ∧ q 1 ∈ J ∧ q 2 = f (q 0) + g (q 1)}

lemma mem_realGraph_iff {f : ℝ → ℝ} {I : Set ℝ} {p : Space 2} :
    p ∈ OneDim.realGraph f I ↔ p 0 ∈ I ∧ p 1 = f (p 0) := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨by simpa using ht, by simp⟩
  · rintro ⟨hp0, hp1⟩
    refine ⟨p 0, hp0, ?_⟩
    funext i
    fin_cases i <;> simp [hp1]

lemma separableImage_realGraph (f g : ℝ → ℝ) (I J : Set ℝ) :
    separableImage (OneDim.realGraph f I) (OneDim.realGraph g J) =
      separableGraph f g I J := by
  ext q
  constructor
  · rintro ⟨p, hp, r, hr, hq0, hq1, hq2⟩
    rw [mem_realGraph_iff] at hp hr
    refine ⟨?_, ?_, ?_⟩
    · rw [hq0]
      exact hp.1
    · rw [hq1]
      exact hr.1
    · rw [hq2, hp.2, hr.2, hq0, hq1]
  · intro hq
    refine ⟨![q 0, f (q 0)], ?_, ![q 1, g (q 1)], ?_, by simp, by simp, ?_⟩
    · exact (mem_realGraph_iff).2 ⟨hq.1, by simp⟩
    · exact (mem_realGraph_iff).2 ⟨hq.2.1, by simp⟩
    · simpa using hq.2.2

/-! ### The additive surface as an actual `IsCell.graph` cell -/

/-- A bounded open interval in `Space 1`. -/
def realInterval (a b : ℝ) : Set (Space 1) := {p | p 0 ∈ Ioo a b}

/-- An open rectangle with sides parallel to the coordinate axes. -/
def rectangle (a b c d : ℝ) : Set (Space 2) :=
  {p | p 0 ∈ Ioo a b ∧ p 1 ∈ Ioo c d}

/-- The graph-constructor carrier for an additive function on a rectangle. -/
def additiveCellGraph (f g : ℝ → ℝ) (a b c d : ℝ) : Set (Space 3) :=
  {q | init q ∈ rectangle a b c d ∧
    lastCoord q = f ((init q) 0) + g ((init q) 1)}

lemma realInterval_eq_cell (a b : ℝ) :
    realInterval a b = {x : Space 1 | (a : EReal) < (x 0 : EReal) ∧ (x 0 : EReal) < b} := by
  ext p
  simp [realInterval]

lemma isCell_realInterval (S : OMinStructure) {a b : ℝ} (hab : a < b) :
    IsCell S 1 (realInterval a b) 1 := by
  rw [realInterval_eq_cell]
  apply IsCell.interval
  exact_mod_cast hab

lemma isCell_rectangle (S : OMinStructure) {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    IsCell S 2 (rectangle a b c d) 2 := by
  have hX := isCell_realInterval S hab
  have hXd := IsCell.definable S hX
  have hcd' : (c : EReal) < (d : EReal) := by exact_mod_cast hcd
  have h := IsCell.ivl (f := fun _ : Space 1 => (c : EReal))
    (g := fun _ : Space 1 => (d : EReal)) hX continuous_const.continuousOn
    continuous_const.continuousOn (definable_const_eq S hXd c)
    (definable_const_eq S hXd d) (fun _ _ => hcd')
  rw [realInterval_eq_cell] at h
  convert h using 1
  ext p
  simp only [rectangle, mem_ofPred_eq, mem_Ioo, lastCoord_two, EReal.coe_lt_coe_iff]
  rfl

lemma additiveCellGraph_eq_separableGraph (f g : ℝ → ℝ) (a b c d : ℝ) :
    additiveCellGraph f g a b c d = separableGraph f g (Ioo a b) (Ioo c d) := by
  ext q
  simp only [additiveCellGraph, separableGraph, rectangle, mem_ofPred_eq, lastCoord_three,
    and_assoc]
  change q 0 ∈ Ioo a b ∧ q 1 ∈ Ioo c d ∧ q 2 = f (q 0) + g (q 1) ↔ _
  rfl

lemma init_mem_rectangle_iff {q : Space 3} {a b c d : ℝ} :
    init q ∈ rectangle a b c d ↔ q 0 ∈ Ioo a b ∧ q 1 ∈ Ioo c d := by
  rfl

lemma definable_additive_graphOn (S : OMinStructure) {f g : ℝ → ℝ}
    (hf : S.Definable 2 (graphF f)) (hg : S.Definable 2 (graphF g)) :
    S.Definable 3 (graphOn (fun p : Space 2 => f (p 0) + g (p 1))) := by
  have hf1 : S.Definable 2 (graphOn (fun x : Space 1 => f (x 0))) := by
    rw [← graphF_realFun_eq_graphOn]
    convert hf using 1
    ext p
    rfl
  have hg1 : S.Definable 2 (graphOn (fun x : Space 1 => g (x 0))) := by
    rw [← graphF_realFun_eq_graphOn]
    convert hg using 1
    ext p
    rfl
  have hf2 := definable_graphOn_comp S (dmapOn_coord S (0 : Fin 2)) hf1
  have hg2 := definable_graphOn_comp S (dmapOn_coord S (1 : Fin 2)) hg1
  exact definable_graphOn_add hf2 hg2

lemma definable_additiveCellGraph (S : OMinStructure) {f g : ℝ → ℝ} {a b c d : ℝ}
    (hf : S.Definable 2 (graphF f)) (hg : S.Definable 2 (graphF g))
    (hab : a < b) (hcd : c < d) : S.Definable 3 (additiveCellGraph f g a b c d) := by
  have hrect : S.Definable 3 {q : Space 3 | init q ∈ rectangle a b c d} :=
    S.definable_cons 2 (IsCell.definable S (isCell_rectangle S hab hcd))
  have hsum := definable_additive_graphOn S hf hg
  have hi := lemma_3_1_i_proof S hrect hsum
  convert hi using 1
  ext q
  simp only [additiveCellGraph, mem_inter_iff, mem_ofPred_eq, graphOn]
  exact and_congr_right (fun _ => eq_comm)

/-- With continuous summands, the additive surface is literally an index-two
`IsCell.graph` over a rectangular index-two base. -/
theorem isCell_separableGraph (S : OMinStructure) {f g : ℝ → ℝ} {a b c d : ℝ}
    (hf : S.Definable 2 (graphF f)) (hg : S.Definable 2 (graphF g))
    (hfc : ContinuousOn f (Ioo a b)) (hgc : ContinuousOn g (Ioo c d))
    (hab : a < b) (hcd : c < d) :
    IsCell S 3 (separableGraph f g (Ioo a b) (Ioo c d)) 2 := by
  rw [← additiveCellGraph_eq_separableGraph]
  apply IsCell.graph (f := fun p : Space 2 => f (p 0) + g (p 1))
    (isCell_rectangle S hab hcd)
  · exact (hfc.comp (continuous_apply 0).continuousOn
      (fun (p : Space 2) (hp : p ∈ rectangle a b c d) => hp.1)).add
      (hgc.comp (continuous_apply 1).continuousOn
        (fun (p : Space 2) (hp : p ∈ rectangle a b c d) => hp.2))
  · exact definable_additiveCellGraph S hf hg hab hcd

/-- Product of two one-dimensional parameter domains, in `Space 2`. -/
def pairedDomain (B D : Set (Space 1)) : Set (Space 2) :=
  (Fin.appendIsometry 1 1) '' (B ×ˢ D)

/-- The additive-product surface chart, using the product domain's two coordinates. -/
def separableParam (φ ψ : Space 1 → Space 2) (p : Space 2) : Space 3 :=
  let u := (Fin.appendIsometry 1 1).symm p
  ![φ u.1 0, ψ u.2 0, φ u.1 1 + ψ u.2 1]

lemma isBounded_pairedDomain {B D : Set (Space 1)}
    (hB : Bornology.IsBounded B) (hD : Bornology.IsBounded D) :
    Bornology.IsBounded (pairedDomain B D) := by
  exact (Fin.appendIsometry 1 1).isometry.lipschitzWith.isBounded_image (hB.prod hD)

lemma lipschitzOnWith_separableParam {B D : Set (Space 1)}
    {φ ψ : Space 1 → Space 2} {L K : NNReal}
    (hφ : LipschitzOnWith L φ B) (hψ : LipschitzOnWith K ψ D) :
    LipschitzOnWith (L + K) (separableParam φ ψ) (pairedDomain B D) := by
  apply LipschitzOnWith.of_dist_le_mul
  rintro p ⟨u, hu, rfl⟩ q ⟨v, hv, rfl⟩
  let e := Fin.appendIsometry 1 1 (α := ℝ)
  have huv : dist u v = dist (e u) (e v) := (e.dist_eq u v).symm
  have hu1 : dist u.1 v.1 ≤ dist (e u) (e v) := by
    rw [← huv, Prod.dist_eq]
    exact le_max_left _ _
  have hu2 : dist u.2 v.2 ≤ dist (e u) (e v) := by
    rw [← huv, Prod.dist_eq]
    exact le_max_right _ _
  have hφ' : dist (φ u.1) (φ v.1) ≤ (L : ℝ) * dist (e u) (e v) := by
    calc
      dist (φ u.1) (φ v.1) ≤ (L : ℝ) * dist u.1 v.1 :=
        hφ.dist_le_mul _ hu.1 _ hv.1
      _ ≤ (L : ℝ) * dist (e u) (e v) :=
        mul_le_mul_of_nonneg_left hu1 L.coe_nonneg
  have hψ' : dist (ψ u.2) (ψ v.2) ≤ (K : ℝ) * dist (e u) (e v) := by
    calc
      dist (ψ u.2) (ψ v.2) ≤ (K : ℝ) * dist u.2 v.2 :=
        hψ.dist_le_mul _ hu.2 _ hv.2
      _ ≤ (K : ℝ) * dist (e u) (e v) :=
        mul_le_mul_of_nonneg_left hu2 K.coe_nonneg
  have hdist : dist (e u) (e v) = dist u v := e.dist_eq u v
  apply (dist_pi_le_iff (mul_nonneg (by positivity) dist_nonneg)).2
  intro i
  have hφcoord (j : Fin 2) :
      dist (φ u.1 j) (φ v.1 j) ≤ ((L + K : NNReal) : ℝ) * dist (e u) (e v) := by
    calc
      dist (φ u.1 j) (φ v.1 j) ≤ dist (φ u.1) (φ v.1) := dist_le_pi_dist _ _ _
      _ ≤ (L : ℝ) * dist (e u) (e v) := hφ'
      _ ≤ ((L + K : NNReal) : ℝ) * dist (e u) (e v) := by
        simp only [NNReal.coe_add]
        nlinarith [dist_nonneg (x := e u) (y := e v), K.coe_nonneg]
  have hψcoord (j : Fin 2) :
      dist (ψ u.2 j) (ψ v.2 j) ≤ ((L + K : NNReal) : ℝ) * dist (e u) (e v) := by
    calc
      dist (ψ u.2 j) (ψ v.2 j) ≤ dist (ψ u.2) (ψ v.2) := dist_le_pi_dist _ _ _
      _ ≤ (K : ℝ) * dist (e u) (e v) := hψ'
      _ ≤ ((L + K : NNReal) : ℝ) * dist (e u) (e v) := by
        simp only [NNReal.coe_add]
        nlinarith [dist_nonneg (x := e u) (y := e v), L.coe_nonneg]
  fin_cases i
  · simpa [separableParam] using hφcoord 0
  · simpa [separableParam] using hψcoord 0
  · simp only [separableParam, IsometryEquiv.symm_apply_apply]
    calc
      dist (φ u.1 1 + ψ u.2 1) (φ v.1 1 + ψ v.2 1) ≤
          dist (φ u.1 1) (φ v.1 1) + dist (ψ u.2 1) (ψ v.2 1) :=
        dist_add_add_le _ _ _ _
      _ ≤ (L : ℝ) * dist (e u) (e v) + (K : ℝ) * dist (e u) (e v) := by
        apply add_le_add
        · exact (dist_le_pi_dist _ _ _).trans hφ'
        · exact (dist_le_pi_dist _ _ _).trans hψ'
      _ = ((L + K : NNReal) : ℝ) * dist (e u) (e v) := by
        simp only [NNReal.coe_add]
        ring

lemma separableParam_image (B D : Set (Space 1)) (φ ψ : Space 1 → Space 2) :
    separableParam φ ψ '' pairedDomain B D = separableImage (φ '' B) (ψ '' D) := by
  ext q
  constructor
  · rintro ⟨p, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨φ u.1, ⟨u.1, hu.1, rfl⟩, ψ u.2, ⟨u.2, hu.2, rfl⟩, ?_, ?_, ?_⟩ <;>
      simp [separableParam]
  · rintro ⟨p, ⟨u, huB, rfl⟩, r, ⟨v, hvD, rfl⟩, hq0, hq1, hq2⟩
    let e := Fin.appendIsometry 1 1 (α := ℝ)
    refine ⟨e (u, v), ⟨(u, v), ⟨huB, hvD⟩, rfl⟩, ?_⟩
    funext i
    fin_cases i
    · simpa [separableParam, e] using hq0.symm
    · simpa [separableParam, e] using hq1.symm
    · simpa [separableParam, e] using hq2.symm

/-- Two exact Lipschitz curve charts give one exact Lipschitz chart of their additive product. -/
theorem isJRectifiable_separableImage {A B : Set (Space 2)}
    (hA : IsJRectifiable A 1) (hB : IsJRectifiable B 1) :
    IsJRectifiable (separableImage A B) 2 := by
  obtain ⟨D, L, φ, hD, hφ, hφim⟩ := hA
  obtain ⟨E, K, ψ, hE, hψ, hψim⟩ := hB
  exact ⟨pairedDomain D E, L + K, separableParam φ ψ,
    isBounded_pairedDomain hD hE, lipschitzOnWith_separableParam hφ hψ,
    by rw [separableParam_image, hφim, hψim]⟩

/-- Finite exact rectifications of two planar sets induce a finite exact
rectification of their additive product, by all pairwise additive products. -/
theorem finiteJRectification_separableImage {A B : Set (Space 2)}
    (hA : Ruled.FiniteJRectification A 1) (hB : Ruled.FiniteJRectification B 1) :
    Ruled.FiniteJRectification (separableImage A B) 2 := by
  obtain ⟨T, hTf, hT, hAT⟩ := hA
  obtain ⟨U, hUf, hU, hBU⟩ := hB
  rw [hAT, hBU]
  refine ⟨Set.image2 separableImage T U, Set.Finite.image2 separableImage hTf hUf, ?_, ?_⟩
  · rintro C ⟨A, hAT, B, hBU, rfl⟩
    exact isJRectifiable_separableImage (hT A hAT) (hU B hBU)
  · ext q
    constructor
    · rintro ⟨p, ⟨A, hAT, hpA⟩, r, ⟨B, hBU, hrB⟩, hq0, hq1, hq2⟩
      exact ⟨separableImage A B, ⟨A, hAT, B, hBU, rfl⟩,
        ⟨p, hpA, r, hrB, hq0, hq1, hq2⟩⟩
    · rintro ⟨C, ⟨A, hAT, B, hBU, rfl⟩, p, hpA, r, hrB, hq0, hq1, hq2⟩
      exact ⟨p, ⟨A, hAT, hpA⟩, r, ⟨B, hBU, hrB⟩, hq0, hq1, hq2⟩

/-- A bounded additive surface bounds the first source graph after the second
 variable is fixed. -/
lemma isBounded_realGraph_left_of_separableGraph {f g : ℝ → ℝ} {I J : Set ℝ}
    {y : ℝ} (hy : y ∈ J) (hbdd : Bornology.IsBounded (separableGraph f g I J)) :
    Bornology.IsBounded (OneDim.realGraph f I) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space 3)).1 hbdd
  apply (Metric.isBounded_iff_subset_closedBall (0 : Space 2)).2
  refine ⟨2 * |R| + |g y|, ?_⟩
  rintro p ⟨x, hx, rfl⟩
  let q : Space 3 := ![x, y, f x + g y]
  have hq : q ∈ separableGraph f g I J := by
    exact ⟨by simpa [q] using hx, by simpa [q] using hy, by simp [q]⟩
  have hqR : dist q (0 : Space 3) ≤ R := hR hq
  have hq0 : |x| ≤ R := by
    have hi := (dist_le_pi_dist q (0 : Space 3) (0 : Fin 3)).trans hqR
    simpa [q, Real.dist_eq] using hi
  have hq2 : |f x + g y| ≤ R := by
    have hi := (dist_le_pi_dist q (0 : Space 3) (2 : Fin 3)).trans hqR
    simpa [q, Real.dist_eq] using hi
  rw [Metric.mem_closedBall]
  apply (dist_pi_le_iff (by positivity)).2
  intro i
  fin_cases i
  · change dist x 0 ≤ 2 * |R| + |g y|
    rw [Real.dist_eq, sub_zero]
    nlinarith [hq0, le_abs_self R, abs_nonneg R, abs_nonneg (g y)]
  · change dist (f x) 0 ≤ 2 * |R| + |g y|
    rw [Real.dist_eq, sub_zero]
    have htri : |f x| ≤ |f x + g y| + |g y| := by
      calc
        |f x| = |(f x + g y) - g y| := by congr 1; ring
        _ ≤ |f x + g y| + |g y| := abs_sub _ _
    nlinarith [htri, hq2, le_abs_self R, abs_nonneg R, abs_nonneg (g y)]

/-- A bounded additive surface bounds the second source graph after the first
 variable is fixed. -/
lemma isBounded_realGraph_right_of_separableGraph {f g : ℝ → ℝ} {I J : Set ℝ}
    {x : ℝ} (hx : x ∈ I) (hbdd : Bornology.IsBounded (separableGraph f g I J)) :
    Bornology.IsBounded (OneDim.realGraph g J) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space 3)).1 hbdd
  apply (Metric.isBounded_iff_subset_closedBall (0 : Space 2)).2
  refine ⟨2 * |R| + |f x|, ?_⟩
  rintro p ⟨y, hy, rfl⟩
  let q : Space 3 := ![x, y, f x + g y]
  have hq : q ∈ separableGraph f g I J := by
    exact ⟨by simpa [q] using hx, by simpa [q] using hy, by simp [q]⟩
  have hqR : dist q (0 : Space 3) ≤ R := hR hq
  have hq1 : |y| ≤ R := by
    have hi := (dist_le_pi_dist q (0 : Space 3) (1 : Fin 3)).trans hqR
    simpa [q, Real.dist_eq] using hi
  have hq2 : |f x + g y| ≤ R := by
    have hi := (dist_le_pi_dist q (0 : Space 3) (2 : Fin 3)).trans hqR
    simpa [q, Real.dist_eq] using hi
  rw [Metric.mem_closedBall]
  apply (dist_pi_le_iff (by positivity)).2
  intro i
  fin_cases i
  · change dist y 0 ≤ 2 * |R| + |f x|
    rw [Real.dist_eq, sub_zero]
    nlinarith [hq1, le_abs_self R, abs_nonneg R, abs_nonneg (f x)]
  · change dist (g y) 0 ≤ 2 * |R| + |f x|
    rw [Real.dist_eq, sub_zero]
    have htri : |g y| ≤ |f x + g y| + |f x| := by
      calc
        |g y| = |(f x + g y) - f x| := by congr 1; ring
        _ ≤ |f x + g y| + |f x| := abs_sub _ _
    nlinarith [htri, hq2, le_abs_self R, abs_nonneg R, abs_nonneg (f x)]

/-- A bounded definable real function of one variable has a finitely
2-rectifiable additive graph when paired with another such function. -/
theorem finiteJRectification_separableGraph_of_definable
    (S : OMinStructure) {f g : ℝ → ℝ}
    (hf : S.Definable 2 (graphF f)) (hg : S.Definable 2 (graphF g))
    {a b c d Cf Cg : ℝ} (hab : a < b) (hcd : c < d)
    (hfC : ∀ t ∈ Ioo a b, |f t| ≤ Cf) (hgC : ∀ t ∈ Ioo c d, |g t| ≤ Cg) :
    Ruled.FiniteJRectification (separableGraph f g (Ioo a b) (Ioo c d)) 2 := by
  rw [← separableImage_realGraph]
  exact finiteJRectification_separableImage
    (Ruled.finiteJRectification_realGraph_of_definable S hf hab hfC)
    (Ruled.finiteJRectification_realGraph_of_definable S hg hcd hgC)

/-- The two source graphs' boundedness may be supplied instead of explicit
absolute-value bounds. -/
theorem finiteJRectification_separableGraph_bounded
    (S : OMinStructure) {f g : ℝ → ℝ}
    (hf : S.Definable 2 (graphF f)) (hg : S.Definable 2 (graphF g))
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hfB : Bornology.IsBounded (OneDim.realGraph f (Ioo a b)))
    (hgB : Bornology.IsBounded (OneDim.realGraph g (Ioo c d))) :
    Ruled.FiniteJRectification (separableGraph f g (Ioo a b) (Ioo c d)) 2 := by
  obtain ⟨Cf, hfC⟩ := OneDim.exists_abs_bound_of_realGraph_isBounded hfB
  obtain ⟨Cg, hgC⟩ := OneDim.exists_abs_bound_of_realGraph_isBounded hgB
  exact finiteJRectification_separableGraph_of_definable S hf hg hab hcd hfC hgC

/-- Only boundedness of the whole additive surface is needed: boundedness of
both source graphs follows by fixing a point in the other nonempty interval. -/
theorem finiteJRectification_separableGraph_surfaceBounded
    (S : OMinStructure) {f g : ℝ → ℝ}
    (hf : S.Definable 2 (graphF f)) (hg : S.Definable 2 (graphF g))
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hbdd : Bornology.IsBounded (separableGraph f g (Ioo a b) (Ioo c d))) :
    Ruled.FiniteJRectification (separableGraph f g (Ioo a b) (Ioo c d)) 2 := by
  obtain ⟨y, hy⟩ := Set.nonempty_Ioo.2 hcd
  obtain ⟨x, hx⟩ := Set.nonempty_Ioo.2 hab
  exact finiteJRectification_separableGraph_bounded S hf hg hab hcd
    (isBounded_realGraph_left_of_separableGraph hy hbdd)
    (isBounded_realGraph_right_of_separableGraph hx hbdd)

/-- In particular, bounded definable additive graphs over intervals are
`(H²,2)`-rectifiable with finite two-dimensional Hausdorff measure. -/
theorem isHJRctifiable_separableGraph_of_definable
    (S : OMinStructure) {f g : ℝ → ℝ}
    (hf : S.Definable 2 (graphF f)) (hg : S.Definable 2 (graphF g))
    {a b c d Cf Cg : ℝ} (hab : a < b) (hcd : c < d)
    (hfC : ∀ t ∈ Ioo a b, |f t| ≤ Cf) (hgC : ∀ t ∈ Ioo c d, |g t| ≤ Cg) :
    IsHJRctifiable (separableGraph f g (Ioo a b) (Ioo c d)) 2 :=
  (finiteJRectification_separableGraph_of_definable S hf hg hab hcd hfC hgC).isHJRctifiable

/-- Combined form: every bounded additive surface with definable continuous
summands is both an actual index-two graph cell and finitely 2-rectifiable.
This is a proper subclass of `Ruled.BoundedGraphCellTwoFiniteRectification`,
not the general graph-constructor theorem. -/
theorem isCell_and_finiteJRectification_separableGraph_surfaceBounded
    (S : OMinStructure) {f g : ℝ → ℝ} {a b c d : ℝ}
    (hf : S.Definable 2 (graphF f)) (hg : S.Definable 2 (graphF g))
    (hfc : ContinuousOn f (Ioo a b)) (hgc : ContinuousOn g (Ioo c d))
    (hab : a < b) (hcd : c < d)
    (hbdd : Bornology.IsBounded (separableGraph f g (Ioo a b) (Ioo c d))) :
    IsCell S 3 (separableGraph f g (Ioo a b) (Ioo c d)) 2 ∧
      Ruled.FiniteJRectification (separableGraph f g (Ioo a b) (Ioo c d)) 2 :=
  ⟨isCell_separableGraph S hf hg hfc hgc hab hcd,
    finiteJRectification_separableGraph_surfaceBounded S hf hg hab hcd hbdd⟩

/-- The non-ruled surface `z = √x + √y` over `(0,1)²` has a finite
exact 2-rectification in every abstract o-minimal structure here. -/
theorem finiteJRectification_sqrtAddGraph (S : OMinStructure) :
    Ruled.FiniteJRectification
      (separableGraph Real.sqrt Real.sqrt (Ioo 0 1) (Ioo 0 1)) 2 := by
  apply finiteJRectification_separableGraph_of_definable S
    (Ruled.definable_graphF_sqrt S) (Ruled.definable_graphF_sqrt S)
    (by norm_num) (by norm_num) (Cf := 1) (Cg := 1)
  · intro t ht
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr ht.2.le
  · intro t ht
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr ht.2.le

end
end Separable
end CountingOMinimal

#print axioms CountingOMinimal.Separable.isCell_separableGraph
#print axioms CountingOMinimal.Separable.isJRectifiable_separableImage
#print axioms CountingOMinimal.Separable.finiteJRectification_separableImage
#print axioms CountingOMinimal.Separable.isBounded_realGraph_left_of_separableGraph
#print axioms CountingOMinimal.Separable.isBounded_realGraph_right_of_separableGraph
#print axioms CountingOMinimal.Separable.finiteJRectification_separableGraph_of_definable
#print axioms CountingOMinimal.Separable.finiteJRectification_separableGraph_bounded
#print axioms CountingOMinimal.Separable.finiteJRectification_separableGraph_surfaceBounded
#print axioms CountingOMinimal.Separable.isHJRctifiable_separableGraph_of_definable
#print axioms CountingOMinimal.Separable.isCell_and_finiteJRectification_separableGraph_surfaceBounded
#print axioms CountingOMinimal.Separable.finiteJRectification_sqrtAddGraph
