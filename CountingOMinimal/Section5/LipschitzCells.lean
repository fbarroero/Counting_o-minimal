/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: a bounded Lipschitz cell is a single Lipschitz image at its own dimension

Paper context: §5, Proposition 5.6, through the reductions in `Section5/FiniteCharts.lean` and
`Section5/GraphCharts.lean`.

This file supplies the *downstream* half of the Lipschitz (`M`-)cell route.  `IsBoundedLipschitzCell`
is a real cell: a point, a bounded interval, a graph of a Lipschitz function over a cell, or a band
between two bounded Lipschitz functions over a cell.  Every such cell is exactly **one** bounded
domain Lipschitz image in its own index — not merely a countable union — so in particular its
`H^d` measure is finite and no separate area-finiteness theorem is needed.

* `IsJRectifiable.graph_lipschitzOn` — a Lipschitz graph over a rectifiable set of dimension `d` is
  rectifiable of dimension `d` (the chart is the base chart composed with `(id, f)`);
* `IsJRectifiable.band_lipschitzOn` — a band between two bounded Lipschitz functions over such a
  base is rectifiable of dimension `d + 1`, with the exact chart `(x, s) ↦ f x + s (g x - f x)` on
  `B × (0,1)` and an explicit Lipschitz constant (`lipschitzOnWith_affineBandChart`);
* `IsBoundedLipschitzCell.isJRectifiable`, `.isBounded`, `.isHJRctifiable`,
  `.finiteBoundedLipschitzParametrization`.

What is **not** proved here: the Whitney-arc/Corollary 4.5 step that makes an `M`-cell Lipschitz,
and the decomposition of an arbitrary definable cell into finitely many such cells.  Those are
exactly the two remaining inputs of the `M`-cell route; once they are available,
`BoundedPositiveProperCellExactRectifiable` follows through the landed reductions.

Provenance: swarm `smxei0lx1`, member m3; every declaration prints only
`[propext, Classical.choice, Quot.sound]`.
-/
import CountingOMinimal.Section5.FiniteCharts

namespace CountingOMinimal

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory

noncomputable section

/-- The projection dropping the last coordinate is `1`-Lipschitz for the supremum metric. -/
theorem lipschitzWith_init {n : ℕ} : LipschitzWith 1 (@init n) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).2
  intro i
  exact dist_le_pi_dist x y (Fin.castSucc i)

/-- The last coordinate is `1`-Lipschitz. -/
theorem lipschitzWith_lastCoord {n : ℕ} : LipschitzWith 1 (@lastCoord n) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul]
  exact dist_le_pi_dist x y (Fin.last n)

/-- A product of two bounded Lipschitz-on-a-set real functions is Lipschitz, with the
usual product-rule constant. -/
theorem lipschitzOnWith_mul_of_bounded {α : Type*} [PseudoMetricSpace α]
    {s : Set α} {f g : α → ℝ} {Kf Kg Rf Rg : NNReal}
    (hf : LipschitzOnWith Kf f s) (hg : LipschitzOnWith Kg g s)
    (hfb : ∀ x ∈ s, |f x| ≤ (Rf : ℝ)) (hgb : ∀ x ∈ s, |g x| ≤ (Rg : ℝ)) :
    LipschitzOnWith (Rf * Kg + Rg * Kf) (fun x => f x * g x) s := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hfx := hf.dist_le_mul x hx y hy
  have hgy := hg.dist_le_mul x hx y hy
  rw [Real.dist_eq] at hfx hgy ⊢
  have hdecomp : f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y := by ring
  rw [hdecomp]
  calc
    |f x * (g x - g y) + (f x - f y) * g y| ≤
        |f x * (g x - g y)| + |(f x - f y) * g y| := abs_add_le _ _
    _ = |f x| * |g x - g y| + |f x - f y| * |g y| := by rw [abs_mul, abs_mul]
    _ ≤ (Rf : ℝ) * ((Kg : ℝ) * dist x y) +
        ((Kf : ℝ) * dist x y) * (Rg : ℝ) := by
      apply add_le_add
      · exact mul_le_mul (hfb x hx) hgy (abs_nonneg _) (by positivity)
      · exact mul_le_mul hfx (hgb y hy) (abs_nonneg _) (by positivity)
    _ = ((Rf * Kg + Rg * Kf : NNReal) : ℝ) * dist x y := by
      simp only [NNReal.coe_add, NNReal.coe_mul]
      ring

/-- A bounded open interval in `Space 1` is bounded. -/
theorem isBounded_spaceOne_realIoo (a b : ℝ) :
    Bornology.IsBounded {x : Space 1 | a < x 0 ∧ x 0 < b} := by
  apply (Metric.isBounded_closedBall
    (x := (0 : Space 1)) (r := |a| + |b|)).subset
  intro x hx
  rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity : (0 : ℝ) ≤ |a| + |b|)]
  intro i
  rw [Subsingleton.elim i 0, Real.dist_eq]
  change |x 0 - 0| ≤ |a| + |b|
  rw [sub_zero, abs_le]
  constructor <;>
    linarith [hx.1, hx.2, neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]

/-- A recursively bounded Lipschitz cell.  The real-valued endpoints and uniform endpoint
bounds in `band` make boundedness part of the cell data. -/
inductive IsBoundedLipschitzCell : (n : ℕ) → Set (Space n) → ℕ → Prop
  | point (r : ℝ) : IsBoundedLipschitzCell 1 {x | x 0 = r} 0
  | interval (a b : ℝ) (hab : a < b) :
      IsBoundedLipschitzCell 1 {x | a < x 0 ∧ x 0 < b} 1
  | graph {n d : ℕ} {X : Set (Space n)} {f : Space n → ℝ} {K : NNReal}
      (hX : IsBoundedLipschitzCell n X d) (hf : LipschitzOnWith K f X) :
      IsBoundedLipschitzCell (n + 1)
        {p | init p ∈ X ∧ lastCoord p = f (init p)} d
  | band {n d : ℕ} {X : Set (Space n)} {f g : Space n → ℝ} {Kf Kg R : NNReal}
      (hX : IsBoundedLipschitzCell n X d)
      (hf : LipschitzOnWith Kf f X) (hg : LipschitzOnWith Kg g X)
      (hfb : ∀ x ∈ X, |f x| ≤ (R : ℝ)) (hgb : ∀ x ∈ X, |g x| ≤ (R : ℝ))
      (hfg : ∀ x ∈ X, f x < g x) :
      IsBoundedLipschitzCell (n + 1)
        {p | init p ∈ X ∧ f (init p) < lastCoord p ∧ lastCoord p < g (init p)} (d + 1)

/-- Graphs of Lipschitz functions over a `d`-rectifiable base are `d`-rectifiable.
The base parameter domain is reused unchanged. -/
theorem IsJRectifiable.graph_lipschitzOn {n d : ℕ} {X : Set (Space n)}
    {f : Space n → ℝ} {K : NNReal} (hX : IsJRectifiable X d)
    (hf : LipschitzOnWith K f X) :
    IsJRectifiable {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)} d := by
  obtain ⟨B, L, φ, hB, hφ, himage⟩ := hX
  have hmaps : MapsTo φ B X := by
    intro u hu
    rw [← himage]
    exact ⟨u, hu, rfl⟩
  let F : Space d → ℝ := fun u => f (φ u)
  have hF : LipschitzOnWith (K * L) F B := by
    simpa only [F, Function.comp_def] using hf.comp hφ hmaps
  let ψ : Space d → Space (n + 1) := fun u =>
    MonotoneGraph.prodRealIsometry n (φ u, F u)
  refine ⟨B, max L (K * L), ψ, hB, ?_, ?_⟩
  · simpa only [ψ, one_mul, Function.comp_def, MonotoneGraph.prodRealIsometry_apply] using
      (MonotoneGraph.prodRealIsometry n).isometry.lipschitzWith.comp_lipschitzOnWith
        (hφ.prodMk hF)
  · ext p
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [show ψ u = snocPt (φ u) (F u) by
        simp only [ψ, MonotoneGraph.prodRealIsometry_apply]]
      simp only [mem_setOf_eq, init_snocPt, lastCoord_snocPt]
      exact ⟨hmaps hu, rfl⟩
    · intro hp
      have hinit : init p ∈ φ '' B := by
        rw [himage]
        exact hp.1
      obtain ⟨u, hu, hφu⟩ := hinit
      refine ⟨u, hu, ?_⟩
      rw [show ψ u = snocPt (φ u) (F u) by
        simp only [ψ, MonotoneGraph.prodRealIsometry_apply]]
      simp only [F]
      rw [hφu, ← hp.2]
      exact snocPt_init_lastCoord p

/-- The bounded parameter domain for a band: the old parameters together with `0 < t < 1`. -/
def verticalUnitDomain {d : ℕ} (B : Set (Space d)) : Set (Space (d + 1)) :=
  {u | init u ∈ B ∧ 0 < lastCoord u ∧ lastCoord u < 1}

/-- The affine parametrization of a band between the graphs of `F` and `G`. -/
def affineBandChart {d n : ℕ} (φ : Space d → Space n) (F G : Space d → ℝ)
    (u : Space (d + 1)) : Space (n + 1) :=
  snocPt (φ (init u)) (F (init u) + lastCoord u * (G (init u) - F (init u)))

/-- Boundedness is preserved when the unit vertical interval is added to the parameter domain. -/
theorem isBounded_verticalUnitDomain {d : ℕ} {B : Set (Space d)}
    (hB : Bornology.IsBounded B) : Bornology.IsBounded (verticalUnitDomain B) := by
  let e := MonotoneGraph.prodRealIsometry d
  have heq : verticalUnitDomain B = e '' (B ×ˢ Set.Ioo (0 : ℝ) 1) := by
    ext u
    constructor
    · intro hu
      refine ⟨(init u, lastCoord u), ⟨hu.1, hu.2.1, hu.2.2⟩, ?_⟩
      rw [show ((init u, lastCoord u) : Space d × ℝ) = (init u, lastCoord u) from rfl,
        MonotoneGraph.prodRealIsometry_apply]
      exact snocPt_init_lastCoord u
    · rintro ⟨v, hv, rfl⟩
      rcases v with ⟨x, t⟩
      rw [MonotoneGraph.prodRealIsometry_apply]
      simpa only [verticalUnitDomain, mem_setOf_eq, init_snocPt, lastCoord_snocPt,
        mem_prod, mem_Ioo] using hv
  rw [heq]
  exact e.isometry.lipschitzWith.isBounded_image (hB.prod (Metric.isBounded_Ioo 0 1))

/-- The affine band chart is Lipschitz with an explicit constant depending only on the
base chart, the two endpoint Lipschitz constants, and the common endpoint bound. -/
theorem lipschitzOnWith_affineBandChart {d n : ℕ} {B : Set (Space d)}
    {φ : Space d → Space n} {F G : Space d → ℝ} {L Kf Kg R : NNReal}
    (hφ : LipschitzOnWith L φ B) (hF : LipschitzOnWith Kf F B)
    (hG : LipschitzOnWith Kg G B) (hFb : ∀ x ∈ B, |F x| ≤ (R : ℝ))
    (hGb : ∀ x ∈ B, |G x| ≤ (R : ℝ)) :
    LipschitzOnWith (max L (Kf + (1 * (Kg + Kf) + (2 * R) * 1)))
      (affineBandChart φ F G) (verticalUnitDomain B) := by
  have hmaps : MapsTo (@init d) (verticalUnitDomain B) B := fun _ hu => hu.1
  have hφi : LipschitzOnWith L (fun u : Space (d + 1) => φ (init u)) (verticalUnitDomain B) := by
    simpa only [Function.comp_def, mul_one] using
      hφ.comp lipschitzWith_init.lipschitzOnWith hmaps
  have hFi : LipschitzOnWith Kf (fun u : Space (d + 1) => F (init u)) (verticalUnitDomain B) := by
    simpa only [Function.comp_def, mul_one] using
      hF.comp lipschitzWith_init.lipschitzOnWith hmaps
  have hGi : LipschitzOnWith Kg (fun u : Space (d + 1) => G (init u)) (verticalUnitDomain B) := by
    simpa only [Function.comp_def, mul_one] using
      hG.comp lipschitzWith_init.lipschitzOnWith hmaps
  have hFbi : ∀ u ∈ verticalUnitDomain B, |F (init u)| ≤ (R : ℝ) :=
    fun u hu => hFb (init u) hu.1
  have hGbi : ∀ u ∈ verticalUnitDomain B, |G (init u)| ≤ (R : ℝ) :=
    fun u hu => hGb (init u) hu.1
  have hD : LipschitzOnWith (Kg + Kf)
      (fun u : Space (d + 1) => G (init u) - F (init u)) (verticalUnitDomain B) := hGi.sub hFi
  have hDb : ∀ u ∈ verticalUnitDomain B, |G (init u) - F (init u)| ≤ ((2 * R : NNReal) : ℝ) := by
    intro u hu
    rw [show ((2 * R : NNReal) : ℝ) = 2 * (R : ℝ) by simp]
    have hGu := hGbi u hu
    have hFu := hFbi u hu
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (G (init u)), le_abs_self (G (init u)),
      neg_abs_le (F (init u)), le_abs_self (F (init u))]
  have hT : LipschitzOnWith 1 (@lastCoord d) (verticalUnitDomain B) :=
    lipschitzWith_lastCoord.lipschitzOnWith
  have hTb : ∀ u ∈ verticalUnitDomain B, |lastCoord u| ≤ ((1 : NNReal) : ℝ) := by
    intro u hu
    rw [abs_of_pos hu.2.1]
    exact hu.2.2.le
  have hprod := lipschitzOnWith_mul_of_bounded hT hD hTb hDb
  have hH := hFi.add hprod
  have hpair := hφi.prodMk hH
  change LipschitzOnWith (max L (Kf + (1 * (Kg + Kf) + (2 * R) * 1)))
    (fun u : Space (d + 1) =>
      snocPt (φ (init u)) (F (init u) + lastCoord u * (G (init u) - F (init u))))
    (verticalUnitDomain B)
  simpa only [Function.comp_def, one_mul, MonotoneGraph.prodRealIsometry_apply] using
    (MonotoneGraph.prodRealIsometry n).isometry.lipschitzWith.comp_lipschitzOnWith hpair

/-- A band between two bounded Lipschitz graphs over a `d`-rectifiable base is
`(d+1)`-rectifiable.  The parametrization is exact, including every point of the band. -/
theorem IsJRectifiable.band_lipschitzOn {n d : ℕ} {X : Set (Space n)}
    {f g : Space n → ℝ} {Kf Kg R : NNReal} (hX : IsJRectifiable X d)
    (hf : LipschitzOnWith Kf f X) (hg : LipschitzOnWith Kg g X)
    (hfb : ∀ x ∈ X, |f x| ≤ (R : ℝ)) (hgb : ∀ x ∈ X, |g x| ≤ (R : ℝ))
    (hfg : ∀ x ∈ X, f x < g x) :
    IsJRectifiable
      {p : Space (n + 1) | init p ∈ X ∧ f (init p) < lastCoord p ∧ lastCoord p < g (init p)}
      (d + 1) := by
  obtain ⟨B, L, φ, hB, hφ, himage⟩ := hX
  have hmaps : MapsTo φ B X := by
    intro u hu
    rw [← himage]
    exact ⟨u, hu, rfl⟩
  let F : Space d → ℝ := fun u => f (φ u)
  let G : Space d → ℝ := fun u => g (φ u)
  have hF : LipschitzOnWith (Kf * L) F B := by
    simpa only [F, Function.comp_def] using hf.comp hφ hmaps
  have hG : LipschitzOnWith (Kg * L) G B := by
    simpa only [G, Function.comp_def] using hg.comp hφ hmaps
  have hFb : ∀ u ∈ B, |F u| ≤ (R : ℝ) := fun u hu => hfb (φ u) (hmaps hu)
  have hGb : ∀ u ∈ B, |G u| ≤ (R : ℝ) := fun u hu => hgb (φ u) (hmaps hu)
  refine ⟨verticalUnitDomain B, _, affineBandChart φ F G, isBounded_verticalUnitDomain hB,
    lipschitzOnWith_affineBandChart hφ hF hG hFb hGb, ?_⟩
  ext p
  constructor
  · rintro ⟨u, hu, rfl⟩
    simp only [affineBandChart, mem_setOf_eq, init_snocPt, lastCoord_snocPt]
    refine ⟨hmaps hu.1, ?_, ?_⟩ <;>
      dsimp only [F, G] <;> have hlt := hfg (φ (init u)) (hmaps hu.1) <;>
      nlinarith [hu.2.1, hu.2.2]
  · intro hp
    have hinit : init p ∈ φ '' B := by
      rw [himage]
      exact hp.1
    obtain ⟨v, hv, hφv⟩ := hinit
    let t : ℝ := (lastCoord p - f (init p)) / (g (init p) - f (init p))
    have hden : 0 < g (init p) - f (init p) := sub_pos.mpr (hfg (init p) hp.1)
    have ht0 : 0 < t := div_pos (sub_pos.mpr hp.2.1) hden
    have ht1 : t < 1 := by
      dsimp only [t]
      apply (div_lt_one hden).2
      linarith [hp.2.2]
    have hu : snocPt v t ∈ verticalUnitDomain B := by
      simp only [verticalUnitDomain, mem_setOf_eq, init_snocPt, lastCoord_snocPt]
      exact ⟨hv, ht0, ht1⟩
    refine ⟨snocPt v t, hu, ?_⟩
    simp only [affineBandChart, init_snocPt, lastCoord_snocPt, F, G, hφv]
    have htval : f (init p) + t * (g (init p) - f (init p)) = lastCoord p := by
      dsimp only [t]
      field_simp [ne_of_gt hden]
      ring
    rw [htval]
    exact snocPt_init_lastCoord p

/-- A set admitting a bounded-domain Lipschitz parametrization is bounded. -/
theorem IsJRectifiable.isBounded {n j : ℕ} {A : Set (Space n)}
    (hA : IsJRectifiable A j) : Bornology.IsBounded A := by
  obtain ⟨B, L, f, hB, hf, rfl⟩ := hA
  obtain ⟨R, hR⟩ := Metric.isBounded_iff.1 hB
  apply Metric.isBounded_iff.2 ⟨(L : ℝ) * R, ?_⟩
  intro x hx y hy
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := hy
  exact (hf.dist_le_mul x hx y hy).trans
    (mul_le_mul_of_nonneg_left (hR hx hy) L.coe_nonneg)

/-- Every recursively bounded Lipschitz cell is one bounded-domain Lipschitz image in
the cell's own dimension. -/
theorem IsBoundedLipschitzCell.isJRectifiable {n d : ℕ} {C : Set (Space n)}
    (hC : IsBoundedLipschitzCell n C d) : IsJRectifiable C d := by
  induction hC with
  | point r =>
      have hset : {x : Space 1 | x 0 = r} = {fun _ => r} := by
        ext x
        simp only [mem_setOf_eq, mem_singleton_iff]
        constructor
        · intro h
          funext i
          rw [Subsingleton.elim i 0]
          exact h
        · intro h
          exact congrFun h 0
      rw [hset]
      exact isJRectifiable_singleton_zero (fun _ : Fin 1 => r)
  | interval a b _hab =>
      exact ⟨_, 1, id, isBounded_spaceOne_realIoo a b,
        LipschitzWith.id.lipschitzOnWith, Set.image_id _⟩
  | graph _hfBase hf ih =>
      exact ih.graph_lipschitzOn hf
  | band _hfBase hf hg hfb hgb hfg ih =>
      exact ih.band_lipschitzOn hf hg hfb hgb hfg

/-- The recursive Lipschitz-cell data indeed force the cell to be bounded. -/
theorem IsBoundedLipschitzCell.isBounded {n d : ℕ} {C : Set (Space n)}
    (hC : IsBoundedLipschitzCell n C d) : Bornology.IsBounded C :=
  hC.isJRectifiable.isBounded

/-- Full Definition 5.5 rectifiability of a bounded Lipschitz cell, including the finite
exact-dimensional Hausdorff-measure clause. -/
theorem IsBoundedLipschitzCell.isHJRctifiable {n d : ℕ} {C : Set (Space n)}
    (hC : IsBoundedLipschitzCell n C d) : IsHJRctifiable C d :=
  hC.isJRectifiable.isHJRctifiable

/-- The same conclusion in the finite-chart interface used by the general reduction to
Proposition 5.6.  Here the finite family has just one member. -/
theorem IsBoundedLipschitzCell.finiteBoundedLipschitzParametrization
    {n d : ℕ} {C : Set (Space n)} (hC : IsBoundedLipschitzCell n C d) :
    FiniteBoundedLipschitzParametrization (d := d) C := by
  obtain ⟨B, L, f, hB, hf, himage⟩ := hC.isJRectifiable
  refine ⟨1, fun _ => B, fun _ => L, fun _ => f,
    fun _ => hB, fun _ => hf, ?_⟩
  change C = ⋃ _ : Fin 1, f '' B
  rw [Set.iUnion_const]
  exact himage.symm

end

end CountingOMinimal

#print axioms CountingOMinimal.lipschitzOnWith_mul_of_bounded
#print axioms CountingOMinimal.IsJRectifiable.graph_lipschitzOn
#print axioms CountingOMinimal.lipschitzOnWith_affineBandChart
#print axioms CountingOMinimal.IsJRectifiable.band_lipschitzOn
#print axioms CountingOMinimal.IsJRectifiable.isBounded
#print axioms CountingOMinimal.IsBoundedLipschitzCell.isJRectifiable
#print axioms CountingOMinimal.IsBoundedLipschitzCell.isBounded
#print axioms CountingOMinimal.IsBoundedLipschitzCell.isHJRctifiable
#print axioms CountingOMinimal.IsBoundedLipschitzCell.finiteBoundedLipschitzParametrization
