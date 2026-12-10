/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: controlled Lipschitz arcs inside cells, and the mean-value step of Corollary 4.5

Paper context: §5, Proposition 5.6, through `Section5/LipschitzCells.lean` and
`Section5/MCellDecomposition.lean`.  The `M`-cell route needs the Whitney-arc property (an arc of
controlled length inside the cell between any two of its points) and the mean-value consequence
("an `M`-function on an `M`-cell is Lipschitz").  This file machine-checks both halves:

* `IsBoundedLipschitzCell.exists_controlledLipschitzArcs` — every bounded Lipschitz cell has
  controlled arcs: for all `p, q` in the cell an internal Lipschitz path with
  `eVariationOn γ [0,1] ≤ K * edist p q`, by induction on the cell constructors
  (`controlledLipschitzArcs_realIoo`, `_spaceOne_point`, `_graph`, `_band`), with the graph
  constant `(1+Kf)K` and the band constant `K + (1+Kf+(4Kf+3Kg)K)` — no positive-width bound is
  needed;
* `IsBoundedLipschitzCell.exists_whitneyArc`, `.exists_whitneyArc_toReal` — the same in arc-length
  and real-valued forms, with `eVariationOn_le_of_controlledLipschitzArcs` and its `toReal` variant;
* `lipschitzOnWith_of_controlledDifferentiableArcs` — the mean-value step: a function differentiable
  on a set that carries controlled arcs, with bounded derivative, is Lipschitz on that set.

What is **not** proved here: the simultaneous induction that would give controlled arcs directly for
*M*-cells (C¹ defining functions with bounded derivatives), which is what closes the `M`-cell route
together with `Section5/LipschitzCells.lean`.  The two halves proved here are its ingredients.

Provenance: swarm `smxek4d9l`, member m5; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.LipschitzCells

namespace CountingOMinimal
namespace WhitneyArcs

open Set Function
open scoped ENNReal NNReal

noncomputable section

/-- A set has controlled Lipschitz arcs with constant `K` if every pair of its
points is joined by an arc in the set, parametrized by `[0,1]`, whose Lipschitz
constant is at most `K` times the distance between the endpoints. -/
def ControlledLipschitzArcs {n : ℕ} (K : NNReal) (C : Set (Space n)) : Prop :=
  ∀ p ∈ C, ∀ q ∈ C, ∃ γ : ℝ → Space n,
    γ 0 = p ∧ γ 1 = q ∧ MapsTo γ (Icc 0 1) C ∧
      LipschitzOnWith (K * nnDist p q) γ (Icc 0 1)

/-- Controlled Lipschitz arcs have the corresponding total-variation (arc length)
bound.  The length of the parameter interval is one. -/
theorem eVariationOn_le_of_controlledLipschitzArcs {n : ℕ} {K : NNReal}
    {C : Set (Space n)} (hC : ControlledLipschitzArcs K C)
    {p q : Space n} (hp : p ∈ C) (hq : q ∈ C) :
    ∃ γ : ℝ → Space n, γ 0 = p ∧ γ 1 = q ∧ MapsTo γ (Icc 0 1) C ∧
      LipschitzOnWith (K * nnDist p q) γ (Icc 0 1) ∧
      eVariationOn γ (Icc 0 1) ≤ (K : ENNReal) * edist p q := by
  obtain ⟨γ, h0, h1, hmaps, hlip⟩ := hC p hp q hq
  refine ⟨γ, h0, h1, hmaps, hlip, ?_⟩
  have hv := hlip.comp_eVariationOn_le (g := id) (s := Icc (0 : ℝ) 1) (mapsTo_id _)
  rw [show γ ∘ id = γ from rfl, eVariationOn_id_Icc] at hv
  simp only [sub_zero, ENNReal.ofReal_one, mul_one] at hv
  simpa only [eDist_nnDist, ENNReal.coe_mul] using hv

/-- The real-valued form of the variation bound. -/
theorem eVariationOn_toReal_le_of_controlledLipschitzArcs {n : ℕ} {K : NNReal}
    {C : Set (Space n)} (hC : ControlledLipschitzArcs K C)
    {p q : Space n} (hp : p ∈ C) (hq : q ∈ C) :
    ∃ γ : ℝ → Space n, γ 0 = p ∧ γ 1 = q ∧ MapsTo γ (Icc 0 1) C ∧
      LipschitzOnWith (K * nnDist p q) γ (Icc 0 1) ∧
      (eVariationOn γ (Icc 0 1)).toReal ≤ (K : ℝ) * dist p q := by
  obtain ⟨γ, h0, h1, hmaps, hlip, hv⟩ :=
    eVariationOn_le_of_controlledLipschitzArcs hC hp hq
  refine ⟨γ, h0, h1, hmaps, hlip, ?_⟩
  have htop : eVariationOn γ (Icc 0 1) ≠ ⊤ :=
    ne_top_of_le_ne_top (by finiteness) hv
  calc
    (eVariationOn γ (Icc 0 1)).toReal ≤ ((K : ENNReal) * edist p q).toReal :=
      ENNReal.toReal_mono (by finiteness) hv
    _ = (K : ℝ) * dist p q := by
      rw [eDist_nnDist, ENNReal.toReal_mul]
      rfl

/-- Distance between points built with `snocPt` is the maximum of base and
vertical distance. -/
theorem dist_snocPt {n : ℕ} (x y : Space n) (a b : ℝ) :
    dist (snocPt x a) (snocPt y b) = max (dist x y) (dist a b) := by
  simpa only [MonotoneGraph.prodRealIsometry_apply, Prod.dist_eq] using
    (MonotoneGraph.prodRealIsometry n).isometry.dist_eq (x, a) (y, b)

/-- The one-dimensional bounded interval constructor has unit-speed controlled arcs. -/
theorem controlledLipschitzArcs_realIoo (a b : ℝ) (hab : a < b) :
    ControlledLipschitzArcs 1 {x : Space 1 | a < x 0 ∧ x 0 < b} := by
  intro p hp q hq
  let z : ℝ → ℝ := AffineMap.lineMap (p 0) (q 0)
  let γ : ℝ → Space 1 := fun t => OneDim.oneReal (z t)
  have hmaps : MapsTo γ (Icc 0 1) {x : Space 1 | a < x 0 ∧ x 0 < b} := by
    intro t ht
    exact (convex_Ioo a b).mapsTo_lineMap hp hq ht
  have hpone : OneDim.oneReal (p 0) = p := by
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  have hqone : OneDim.oneReal (q 0) = q := by
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  have hdist : dist (p 0) (q 0) = dist p q := by
    calc
      dist (p 0) (q 0) = dist (OneDim.oneReal (p 0)) (OneDim.oneReal (q 0)) :=
        (dist_pi_const _ _).symm
      _ = dist p q := congrArg₂ dist hpone hqone
  refine ⟨γ, ?_, ?_, hmaps, ?_⟩
  · simpa only [γ, z, AffineMap.lineMap_apply_zero] using hpone
  · simpa only [γ, z, AffineMap.lineMap_apply_one] using hqone
  · apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    change dist (OneDim.oneReal (z s)) (OneDim.oneReal (z t)) ≤
      ((1 * nnDist p q : NNReal) : ℝ) * dist s t
    rw [show dist (OneDim.oneReal (z s)) (OneDim.oneReal (z t)) = dist (z s) (z t) from
      dist_pi_const _ _]
    simp only [NNReal.coe_mul, NNReal.coe_one, one_mul, coe_nnDist]
    rw [← hdist]
    simpa only [z, mul_comm] using (dist_lineMap_lineMap (p 0) (q 0) s t).le

/-- Controlled base arcs lift through a Lipschitz graph. -/
theorem controlledLipschitzArcs_graph {n : ℕ} {X : Set (Space n)}
    {f : Space n → ℝ} {K Kf : NNReal}
    (hX : ControlledLipschitzArcs K X) (hf : LipschitzOnWith Kf f X) :
    ControlledLipschitzArcs ((1 + Kf) * K)
      {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)} := by
  intro p hp q hq
  obtain ⟨α, h0, h1, hmaps, hα⟩ := hX (init p) hp.1 (init q) hq.1
  let γ : ℝ → Space (n + 1) := fun t => snocPt (α t) (f (α t))
  have hN : nnDist (init p) (init q) ≤ nnDist p q := by
    rw [← NNReal.coe_le_coe]
    simpa only [coe_nnDist, NNReal.coe_one, one_mul] using
      lipschitzWith_init.dist_le_mul p q
  have hmapsγ : MapsTo γ (Icc 0 1)
      {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)} := by
    intro t ht
    simpa only [γ, mem_setOf_eq, init_snocPt, lastCoord_snocPt, and_true] using hmaps ht
  refine ⟨γ, ?_, ?_, hmapsγ, ?_⟩
  · calc
      γ 0 = snocPt (init p) (f (init p)) := by simp only [γ, h0]
      _ = snocPt (init p) (lastCoord p) := by rw [hp.2]
      _ = p := snocPt_init_lastCoord p
  · calc
      γ 1 = snocPt (init q) (f (init q)) := by simp only [γ, h1]
      _ = snocPt (init q) (lastCoord q) := by rw [hq.2]
      _ = q := snocPt_init_lastCoord q
  · have hF : LipschitzOnWith (Kf * (K * nnDist (init p) (init q)))
        (fun t => f (α t)) (Icc 0 1) :=
      hf.comp hα hmaps
    have hpair := hα.prodMk hF
    have hγ : LipschitzOnWith
        (max (K * nnDist (init p) (init q)) (Kf * (K * nnDist (init p) (init q))))
        γ (Icc 0 1) := by
      simpa only [γ, one_mul, Function.comp_def, MonotoneGraph.prodRealIsometry_apply] using
        (MonotoneGraph.prodRealIsometry n).isometry.lipschitzWith.comp_lipschitzOnWith hpair
    apply hγ.weaken
    apply max_le
    · calc
        K * nnDist (init p) (init q) ≤ K * nnDist p q := mul_le_mul_of_nonneg_left hN (by positivity)
        _ = 1 * (K * nnDist p q) := by simp
        _ ≤ (1 + Kf) * (K * nnDist p q) := mul_le_mul_of_nonneg_right (by simp) (by positivity)
        _ = (1 + Kf) * K * nnDist p q := by simp only [mul_assoc]
    · calc
        Kf * (K * nnDist (init p) (init q)) ≤ Kf * (K * nnDist p q) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN (by positivity)) (by positivity)
        _ ≤ (1 + Kf) * (K * nnDist p q) := by
          simpa only [add_mul, one_mul] using
            (le_add_of_nonneg_left (show 0 ≤ K * nnDist p q by positivity) :
              Kf * (K * nnDist p q) ≤ K * nnDist p q + Kf * (K * nnDist p q))
        _ = (1 + Kf) * K * nnDist p q := by simp only [mul_assoc]

/-- A singleton cell has controlled arcs (with any constant). -/
theorem controlledLipschitzArcs_spaceOne_point (r : ℝ) :
    ControlledLipschitzArcs 0 {x : Space 1 | x 0 = r} := by
  intro p hp q hq
  have hpq : p = q := by
    funext i
    rw [Subsingleton.elim i 0, hp, hq]
  subst q
  refine ⟨fun _ => p, rfl, rfl, fun _ _ => hp, ?_⟩
  simpa using (LipschitzWith.const p).lipschitzOnWith

private lemma abs_add_three_le (a b c : ℝ) :
    |a + b + c| ≤ |a| + |b| + |c| := by
  calc
    |a + b + c| ≤ |a + b| + |c| := abs_add_le _ _
    _ ≤ (|a| + |b|) + |c| := add_le_add (abs_add_le _ _) le_rfl

private lemma abs_sub_sub_add_le (a b c d : ℝ) :
    |a - b - c + d| ≤ |a| + |b| + |c| + |d| := by
  have h1 : |a - b - c + d| ≤ |a - b - c| + |d| := abs_add_le _ _
  have h2 : |a - b - c| ≤ |a - b| + |-c| := abs_add_le _ _
  have h3 : |a - b| ≤ |a| + |-b| := by
    simpa only [sub_eq_add_neg] using abs_add_le a (-b)
  calc
    |a - b - c + d| ≤ |a - b - c| + |d| := h1
    _ ≤ (|a - b| + |-c|) + |d| := add_le_add h2 (le_refl _)
    _ ≤ ((|a| + |-b|) + |-c|) + |d| :=
      add_le_add (add_le_add h3 (le_refl _)) (le_refl _)
    _ = |a| + |b| + |c| + |d| := by simp only [abs_neg]

/-- Controlled arcs lift through a band between two Lipschitz functions.  The
normalized-height denominator does not appear in the final constant: the two
endpoint equations cancel it in the vertical difference estimate. -/
theorem controlledLipschitzArcs_band {n : ℕ} {X : Set (Space n)}
    {f g : Space n → ℝ} {K Kf Kg : NNReal}
    (hX : ControlledLipschitzArcs K X)
    (hf : LipschitzOnWith Kf f X) (hg : LipschitzOnWith Kg g X)
    (hfg : ∀ x ∈ X, f x < g x) :
    ControlledLipschitzArcs (K + (1 + Kf + (4 * Kf + 3 * Kg) * K))
      {p : Space (n + 1) | init p ∈ X ∧
        f (init p) < lastCoord p ∧ lastCoord p < g (init p)} := by
  intro p hp q hq
  obtain ⟨α, h0, h1, hmaps, hα⟩ := hX (init p) hp.1 (init q) hq.1
  let D : Space n → ℝ := fun x => g x - f x
  let u : ℝ := (lastCoord p - f (init p)) / D (init p)
  let v : ℝ := (lastCoord q - f (init q)) / D (init q)
  let l : ℝ → ℝ := fun t => u + t * (v - u)
  let z : ℝ → ℝ := fun t => f (α t) + l t * D (α t)
  let γ : ℝ → Space (n + 1) := fun t => snocPt (α t) (z t)
  let dpq : ℝ := dist p q
  let A : ℝ := (K : ℝ) * dpq
  let C : ℝ := (Kg : ℝ) + (Kf : ℝ)
  let B : ℝ := 1 + (Kf : ℝ) + (4 * (Kf : ℝ) + 3 * (Kg : ℝ)) * (K : ℝ)
  have hD : LipschitzOnWith (Kg + Kf) D X := hg.sub hf
  have hNdist : dist (init p) (init q) ≤ dpq := by
    simpa only [dpq, NNReal.coe_one, one_mul] using lipschitzWith_init.dist_le_mul p q
  have hαbound : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (α s) (α t) ≤ A * dist s t := by
    intro s hs t ht
    calc
      dist (α s) (α t) ≤ ((K * nnDist (init p) (init q) : NNReal) : ℝ) * dist s t :=
        hα.dist_le_mul s hs t ht
      _ = (K : ℝ) * dist (init p) (init q) * dist s t := by simp only [NNReal.coe_mul, coe_nnDist]
      _ ≤ (K : ℝ) * dpq * dist s t := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hNdist (by positivity)) dist_nonneg
      _ = A * dist s t := rfl
  have hdenp : 0 < D (init p) := sub_pos.mpr (hfg _ hp.1)
  have hdenq : 0 < D (init q) := sub_pos.mpr (hfg _ hq.1)
  have hu : u ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · exact div_pos (sub_pos.mpr hp.2.1) hdenp
    · exact (div_lt_one hdenp).2 (by dsimp only [D]; linarith [hp.2.2])
  have hv : v ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · exact div_pos (sub_pos.mpr hq.2.1) hdenq
    · exact (div_lt_one hdenq).2 (by dsimp only [D]; linarith [hq.2.2])
  have hpz : lastCoord p = f (init p) + u * D (init p) := by
    dsimp only [u]
    field_simp [ne_of_gt hdenp]
    ring
  have hqz : lastCoord q = f (init q) + v * D (init q) := by
    dsimp only [v]
    field_simp [ne_of_gt hdenq]
    ring
  have hl : ∀ t ∈ Icc (0 : ℝ) 1, l t ∈ Ioo (0 : ℝ) 1 := by
    intro t ht
    have hmem := (convex_Ioo (0 : ℝ) 1).mapsTo_lineMap hu hv ht
    simpa [l, AffineMap.lineMap_apply, add_comm] using hmem
  have hmapsγ : MapsTo γ (Icc 0 1)
      {p : Space (n + 1) | init p ∈ X ∧
        f (init p) < lastCoord p ∧ lastCoord p < g (init p)} := by
    intro t ht
    have hlt := hl t ht
    have hDt : 0 < D (α t) := sub_pos.mpr (hfg _ (hmaps ht))
    have hleft : 0 < l t * D (α t) := mul_pos hlt.1 hDt
    have hright : 0 < (1 - l t) * D (α t) := mul_pos (sub_pos.mpr hlt.2) hDt
    simp only [γ, z, mem_setOf_eq, init_snocPt, lastCoord_snocPt]
    refine ⟨hmaps ht, ?_, ?_⟩ <;> dsimp only [D] at hleft hright ⊢
    · nlinarith
    · nlinarith
  refine ⟨γ, ?_, ?_, hmapsγ, ?_⟩
  · calc
      γ 0 = snocPt (init p) (f (init p) + u * D (init p)) := by
        simp only [γ, z, l, h0, zero_mul, add_zero]
      _ = snocPt (init p) (lastCoord p) := by rw [← hpz]
      _ = p := snocPt_init_lastCoord p
  · calc
      γ 1 = snocPt (init q) (f (init q) + v * D (init q)) := by
        simp only [γ, z, l, h1, one_mul]
        rw [show u + (v - u) = v by ring]
      _ = snocPt (init q) (lastCoord q) := by rw [← hqz]
      _ = q := snocPt_init_lastCoord q
  · have hFst : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        |f (α s) - f (α t)| ≤ (Kf : ℝ) * A * dist s t := by
      intro s hs t ht
      rw [← Real.dist_eq]
      calc
        dist (f (α s)) (f (α t)) ≤ (Kf : ℝ) * dist (α s) (α t) :=
          hf.dist_le_mul _ (hmaps hs) _ (hmaps ht)
        _ ≤ (Kf : ℝ) * (A * dist s t) :=
          mul_le_mul_of_nonneg_left (hαbound s hs t ht) (by positivity)
        _ = (Kf : ℝ) * A * dist s t := by ring
    have hDst : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        |D (α s) - D (α t)| ≤ C * A * dist s t := by
      intro s hs t ht
      rw [← Real.dist_eq]
      calc
        dist (D (α s)) (D (α t)) ≤ ((Kg + Kf : NNReal) : ℝ) * dist (α s) (α t) :=
          hD.dist_le_mul _ (hmaps hs) _ (hmaps ht)
        _ ≤ ((Kg + Kf : NNReal) : ℝ) * (A * dist s t) :=
          mul_le_mul_of_nonneg_left (hαbound s hs t ht) (by positivity)
        _ = C * A * dist s t := by simp only [C, NNReal.coe_add]; ring
    have hdist1t : ∀ t ∈ Icc (0 : ℝ) 1, dist (1 : ℝ) t ≤ 1 := by
      intro t ht
      rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.2] : 0 ≤ 1 - t)]
      linarith [ht.1]
    have hdist0t : ∀ t ∈ Icc (0 : ℝ) 1, dist (0 : ℝ) t ≤ 1 := by
      intro t ht
      rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.1] : 0 - t ≤ 0)]
      linarith [ht.2]
    have hD1 : ∀ t ∈ Icc (0 : ℝ) 1,
        |D (init q) - D (α t)| ≤ C * A := by
      intro t ht
      have hbase : dist (α 1) (α t) ≤ A := by
        calc
          dist (α 1) (α t) ≤ A * dist 1 t :=
            hαbound 1 (by norm_num) t ht
          _ ≤ A * 1 := mul_le_mul_of_nonneg_left (hdist1t t ht) (by positivity)
          _ = A := mul_one A
      calc
        |D (init q) - D (α t)| = dist (D (α 1)) (D (α t)) := by
          rw [← Real.dist_eq, h1]
        _ ≤ ((Kg + Kf : NNReal) : ℝ) * dist (α 1) (α t) :=
          hD.dist_le_mul _ (hmaps (by norm_num)) _ (hmaps ht)
        _ ≤ ((Kg + Kf : NNReal) : ℝ) * A :=
          mul_le_mul_of_nonneg_left hbase (by positivity)
        _ = C * A := by simp only [C, NNReal.coe_add]
    have hD0 : ∀ t ∈ Icc (0 : ℝ) 1,
        |D (init p) - D (α t)| ≤ C * A := by
      intro t ht
      have hbase : dist (α 0) (α t) ≤ A := by
        calc
          dist (α 0) (α t) ≤ A * dist 0 t :=
            hαbound 0 (by norm_num) t ht
          _ ≤ A * 1 := mul_le_mul_of_nonneg_left (hdist0t t ht) (by positivity)
          _ = A := mul_one A
      calc
        |D (init p) - D (α t)| = dist (D (α 0)) (D (α t)) := by
          rw [← Real.dist_eq, h0]
        _ ≤ ((Kg + Kf : NNReal) : ℝ) * dist (α 0) (α t) :=
          hD.dist_le_mul _ (hmaps (by norm_num)) _ (hmaps ht)
        _ ≤ ((Kg + Kf : NNReal) : ℝ) * A :=
          mul_le_mul_of_nonneg_left hbase (by positivity)
        _ = C * A := by simp only [C, NNReal.coe_add]
    have hfends : |f (init q) - f (init p)| ≤ (Kf : ℝ) * dpq := by
      rw [← Real.dist_eq]
      calc
        dist (f (init q)) (f (init p)) ≤ (Kf : ℝ) * dist (init q) (init p) :=
          hf.dist_le_mul _ hq.1 _ hp.1
        _ = (Kf : ℝ) * dist (init p) (init q) := by rw [dist_comm (init q)]
        _ ≤ (Kf : ℝ) * dpq := mul_le_mul_of_nonneg_left hNdist (by positivity)
    have hlast : |lastCoord q - lastCoord p| ≤ dpq := by
      have hlast' : |lastCoord q - lastCoord p| ≤ dist q p := by
        simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
          lipschitzWith_lastCoord.dist_le_mul q p
      simpa only [dpq, dist_comm q p] using hlast' 
    have hkey : ∀ t ∈ Icc (0 : ℝ) 1,
        |(v - u) * D (α t)| ≤ dpq + (Kf : ℝ) * dpq + 2 * (C * A) := by
      intro t ht
      have heq : (v - u) * D (α t) =
          (lastCoord q - lastCoord p) - (f (init q) - f (init p)) -
            v * (D (init q) - D (α t)) + u * (D (init p) - D (α t)) := by
        rw [hpz, hqz]
        ring
      calc
        |(v - u) * D (α t)| =
            |(lastCoord q - lastCoord p) - (f (init q) - f (init p)) -
              v * (D (init q) - D (α t)) + u * (D (init p) - D (α t))| :=
          congrArg abs heq
        _ ≤ |lastCoord q - lastCoord p| + |f (init q) - f (init p)| +
              |v * (D (init q) - D (α t))| + |u * (D (init p) - D (α t))| :=
          abs_sub_sub_add_le _ _ _ _
        _ = |lastCoord q - lastCoord p| + |f (init q) - f (init p)| +
              v * |D (init q) - D (α t)| + u * |D (init p) - D (α t)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hu.1.le, abs_of_nonneg hv.1.le]
        _ ≤ dpq + (Kf : ℝ) * dpq + v * (C * A) + u * (C * A) := by
          exact add_le_add (add_le_add (add_le_add hlast hfends)
            (mul_le_mul_of_nonneg_left (hD1 t ht) hv.1.le))
            (mul_le_mul_of_nonneg_left (hD0 t ht) hu.1.le)
        _ ≤ dpq + (Kf : ℝ) * dpq + 1 * (C * A) + 1 * (C * A) := by
          have hvm : v * (C * A) ≤ 1 * (C * A) :=
            mul_le_mul_of_nonneg_right hv.2.le (by positivity)
          have hum : u * (C * A) ≤ 1 * (C * A) :=
            mul_le_mul_of_nonneg_right hu.2.le (by positivity)
          linarith
        _ = dpq + (Kf : ℝ) * dpq + 2 * (C * A) := by ring
    have hzbound : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        |z s - z t| ≤ B * dpq * dist s t := by
      intro s hs t ht
      have hls : |l s| ≤ 1 := by
        rw [abs_of_pos (hl s hs).1]
        exact (hl s hs).2.le
      have heq : z s - z t = (f (α s) - f (α t)) +
          l s * (D (α s) - D (α t)) + (s - t) * ((v - u) * D (α t)) := by
        dsimp only [z, l]
        ring
      have hsecond : |l s * (D (α s) - D (α t))| ≤ C * A * dist s t := by
        rw [abs_mul]
        calc
          |l s| * |D (α s) - D (α t)| ≤ 1 * (C * A * dist s t) :=
            mul_le_mul hls (hDst s hs t ht) (abs_nonneg _) (by positivity)
          _ = C * A * dist s t := one_mul _
      have hthird : |(s - t) * ((v - u) * D (α t))| ≤
          dist s t * (dpq + (Kf : ℝ) * dpq + 2 * (C * A)) := by
        rw [abs_mul, ← Real.dist_eq]
        exact mul_le_mul_of_nonneg_left (hkey t ht) dist_nonneg
      calc
        |z s - z t| = |(f (α s) - f (α t)) +
            l s * (D (α s) - D (α t)) + (s - t) * ((v - u) * D (α t))| :=
          congrArg abs heq
        _ ≤ |f (α s) - f (α t)| + |l s * (D (α s) - D (α t))| +
            |(s - t) * ((v - u) * D (α t))| := abs_add_three_le _ _ _
        _ ≤ (Kf : ℝ) * A * dist s t + C * A * dist s t +
            dist s t * (dpq + (Kf : ℝ) * dpq + 2 * (C * A)) :=
          add_le_add (add_le_add (hFst s hs t ht) hsecond) hthird
        _ = B * dpq * dist s t := by
          dsimp only [A, B, C]
          ring
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    rw [dist_snocPt]
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_one, NNReal.coe_ofNat, coe_nnDist]
    apply max_le
    · calc
        dist (α s) (α t) ≤ A * dist s t := hαbound s hs t ht
        _ = (K : ℝ) * dist p q * dist s t := rfl
        _ ≤ ((K : ℝ) + B) * dist p q * dist s t := by
          have hB0 : 0 ≤ B := by
            dsimp only [B]
            positivity
          have hKB : (K : ℝ) ≤ (K : ℝ) + B := by linarith
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hKB (by positivity)) dist_nonneg
    · calc
        dist (z s) (z t) = |z s - z t| := Real.dist_eq _ _
        _ ≤ B * dpq * dist s t := hzbound s hs t ht
        _ = B * dist p q * dist s t := rfl
        _ ≤ ((K : ℝ) + B) * dist p q * dist s t := by
          have hBK : B ≤ (K : ℝ) + B := by
            have hK0 : 0 ≤ (K : ℝ) := by positivity
            linarith
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hBK (by positivity)) dist_nonneg

/-- A strengthened arc hypothesis suitable for the corollary on Lipschitz
functions: the arcs are differentiable and have a pointwise within-derivative
bound.  Unlike `ControlledLipschitzArcs`, this explicitly records differentiability. -/
def ControlledDifferentiableArcs {n : ℕ} (K : NNReal) (C : Set (Space n)) : Prop :=
  ∀ p ∈ C, ∀ q ∈ C, ∃ γ : ℝ → Space n,
    γ 0 = p ∧ γ 1 = q ∧ MapsTo γ (Icc 0 1) C ∧
      DifferentiableOn ℝ γ (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        ‖fderivWithin ℝ γ (Icc 0 1) t‖₊ ≤ K * nnDist p q

/-- The mean-value consequence of controlled differentiable arcs.  This is the
analytic content of Corollary 4.5 once an `M`-cell has been supplied with such arcs. -/
theorem lipschitzOnWith_of_controlledDifferentiableArcs {n : ℕ}
    {C : Set (Space n)} {f : Space n → ℝ} {K N : NNReal}
    (hC : ControlledDifferentiableArcs K C)
    (hf : DifferentiableOn ℝ f C)
    (hN : ∀ x ∈ C, ‖fderivWithin ℝ f C x‖₊ ≤ N) :
    LipschitzOnWith (N * K) f C := by
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp q hq
  obtain ⟨γ, h0, h1, hmaps, hγ, hγN⟩ := hC p hp q hq
  have hcomp : DifferentiableOn ℝ (f ∘ γ) (Icc 0 1) := by
    intro t ht
    exact (hf (γ t) (hmaps ht)).comp t (hγ t ht) hmaps
  have hcompN : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderivWithin ℝ (f ∘ γ) (Icc 0 1) t‖₊ ≤ N * K * nnDist p q := by
    intro t ht
    rw [← NNReal.coe_le_coe]
    simp only [coe_nnnorm, NNReal.coe_mul, coe_nnDist]
    rw [fderivWithin_comp t (hf (γ t) (hmaps ht)) (hγ t ht) hmaps
      (uniqueDiffOn_Icc_zero_one t ht)]
    have hf' : ‖fderivWithin ℝ f C (γ t)‖ ≤ (N : ℝ) := by
      have h := hN (γ t) (hmaps ht)
      exact_mod_cast h
    have hγ' : ‖fderivWithin ℝ γ (Icc 0 1) t‖ ≤ (K : ℝ) * dist p q := by
      have h := hγN t ht
      exact_mod_cast h
    calc
      ‖(fderivWithin ℝ f C (γ t)).comp (fderivWithin ℝ γ (Icc 0 1) t)‖ ≤
          ‖fderivWithin ℝ f C (γ t)‖ * ‖fderivWithin ℝ γ (Icc 0 1) t‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (N : ℝ) * ((K : ℝ) * dist p q) :=
        mul_le_mul hf' hγ' (norm_nonneg _) (by positivity)
      _ = (N : ℝ) * (K : ℝ) * dist p q := by ring
  have hLip : LipschitzOnWith (N * K * nnDist p q) (f ∘ γ) (Icc 0 1) :=
    (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnnorm_fderivWithin_le hcomp hcompN
  have he := hLip.dist_le_mul 0 (by norm_num) 1 (by norm_num)
  norm_num [Function.comp_def, h0, h1] at he
  exact he

/-- Every recursively bounded Lipschitz cell has controlled Lipschitz arcs.  The
proof is induction on the cell constructors; boundedness of the vertical values is
not needed for this metric statement. -/
theorem IsBoundedLipschitzCell.exists_controlledLipschitzArcs {n d : ℕ}
    {C : Set (Space n)} (hC : IsBoundedLipschitzCell n C d) :
    ∃ K : NNReal, ControlledLipschitzArcs K C := by
  induction hC with
  | point r => exact ⟨0, controlledLipschitzArcs_spaceOne_point r⟩
  | interval a b hab => exact ⟨1, controlledLipschitzArcs_realIoo a b hab⟩
  | graph _hfBase hf ih =>
      obtain ⟨K, hK⟩ := ih
      exact ⟨(1 + _) * K, controlledLipschitzArcs_graph hK hf⟩
  | band _hfBase hf hg _hfb _hgb hfg ih =>
      obtain ⟨K, hK⟩ := ih
      exact ⟨K + (1 + _ + (4 * _ + 3 * _) * K),
        controlledLipschitzArcs_band hK hf hg hfg⟩

/-- The Whitney-arc conclusion for every bounded Lipschitz cell, including both a
Lipschitz parametrization and the exact total-variation bound. -/
theorem IsBoundedLipschitzCell.exists_whitneyArc {n d : ℕ}
    {C : Set (Space n)} (hC : IsBoundedLipschitzCell n C d)
    {p q : Space n} (hp : p ∈ C) (hq : q ∈ C) :
    ∃ (K : NNReal) (γ : ℝ → Space n),
      γ 0 = p ∧ γ 1 = q ∧ MapsTo γ (Icc 0 1) C ∧
      LipschitzOnWith (K * nnDist p q) γ (Icc 0 1) ∧
      eVariationOn γ (Icc 0 1) ≤ (K : ENNReal) * edist p q := by
  obtain ⟨K, hK⟩ := CountingOMinimal.WhitneyArcs.IsBoundedLipschitzCell.exists_controlledLipschitzArcs hC
  exact ⟨K, eVariationOn_le_of_controlledLipschitzArcs hK hp hq⟩

/-- Real-valued arc-length form of `exists_whitneyArc`. -/
theorem IsBoundedLipschitzCell.exists_whitneyArc_toReal {n d : ℕ}
    {C : Set (Space n)} (hC : IsBoundedLipschitzCell n C d)
    {p q : Space n} (hp : p ∈ C) (hq : q ∈ C) :
    ∃ (K : NNReal) (γ : ℝ → Space n),
      γ 0 = p ∧ γ 1 = q ∧ MapsTo γ (Icc 0 1) C ∧
      LipschitzOnWith (K * nnDist p q) γ (Icc 0 1) ∧
      (eVariationOn γ (Icc 0 1)).toReal ≤ (K : ℝ) * dist p q := by
  obtain ⟨K, hK⟩ := CountingOMinimal.WhitneyArcs.IsBoundedLipschitzCell.exists_controlledLipschitzArcs hC
  exact ⟨K, eVariationOn_toReal_le_of_controlledLipschitzArcs hK hp hq⟩

end
end WhitneyArcs
end CountingOMinimal

#print axioms CountingOMinimal.WhitneyArcs.IsBoundedLipschitzCell.exists_controlledLipschitzArcs
#print axioms CountingOMinimal.WhitneyArcs.IsBoundedLipschitzCell.exists_whitneyArc
#print axioms CountingOMinimal.WhitneyArcs.IsBoundedLipschitzCell.exists_whitneyArc_toReal
#print axioms CountingOMinimal.WhitneyArcs.controlledLipschitzArcs_graph
#print axioms CountingOMinimal.WhitneyArcs.controlledLipschitzArcs_band
#print axioms CountingOMinimal.WhitneyArcs.eVariationOn_le_of_controlledLipschitzArcs
#print axioms CountingOMinimal.WhitneyArcs.eVariationOn_toReal_le_of_controlledLipschitzArcs
#print axioms CountingOMinimal.WhitneyArcs.controlledLipschitzArcs_realIoo
#print axioms CountingOMinimal.WhitneyArcs.controlledLipschitzArcs_spaceOne_point

#print axioms CountingOMinimal.WhitneyArcs.lipschitzOnWith_of_controlledDifferentiableArcs
