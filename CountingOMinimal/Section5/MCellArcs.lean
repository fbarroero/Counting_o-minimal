/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: the analytic half of the M-cell route — an M-cell is a Lipschitz cell

Paper context: §5, Proposition 5.6, through `Section5/LipschitzCells.lean` and
`Section5/MCellDecomposition.lean`.  This file closes the *analytic* content of the
Fornasiero–Vasquez Rifo route (arXiv:1011.1629, Corollary 4.5) completely:

* `IsMFunction X f` — definable-free form of their Definition 3.6: `f` differentiable on `X` with a
  uniform bound on `‖fderivWithin f X‖`;
* `IsMCell` — their real-valued M-cell: point, interval, graph of an M-function over an M-cell, and
  band between two bounded M-functions with an M-cell base;
* `IsMCell.exists_controlledDifferentiableArcs` — **the simultaneous induction**: every M-cell
  carries controlled differentiable arcs (base hypotheses first make the defining functions
  Lipschitz, then the arcs lift through graph and band);
* `IsMFunction.exists_lipschitzOnWith`, `IsMCell.exists_lipschitzOnWith_of_isMFunction` —
  **Corollary 4.5**: an M-function on an M-cell is Lipschitz;
* `IsMCell.isBoundedLipschitzCell` and `.isHJRctifiable` — hence **every bounded M-cell is
  `(H^d,d)`-rectifiable, unconditionally**, through `Section5/LipschitzCells.lean` (one Lipschitz
  chart at the cell's own index, finite `H^d` included);
* `FinitePermutedMCellCover.toBoundedLipschitzCell`, `.isHJRctifiable`, and
  `proposition_5_6_of_finitePermutedMCellChartsFromTwo` — a finite exact cover of every bounded
  proper cell of index `≥ 2` by permuted M-cells yields `BoundedPositiveProperCellExactRectifiable`
  and hence **Proposition 5.6 verbatim**.

So the M-cell route is now reduced to a single input, and it is a published theorem:
`FinitePermutedMCellChartsFromTwo S` — the finite flatness/coordinate-choice decomposition of
Fornasiero–Vasquez Rifo Theorem 3.8.  No arc, Lipschitz, rectification or finiteness gap remains on
this route.

Provenance: swarm `smxelpo2m`, member m2; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.WhitneyArcs
import CountingOMinimal.Section5.MCellDecomposition

namespace CountingOMinimal
namespace MCellArcs

open Set Function Filter
open scoped ENNReal NNReal Topology

noncomputable section

/-- A differentiable controlled Lipschitz arc has both estimates on the same arc. -/
def ControlledDiffLipArcs {n : ℕ} (K : NNReal) (C : Set (Space n)) : Prop :=
  ∀ p ∈ C, ∀ q ∈ C, ∃ γ : ℝ → Space n,
    γ 0 = p ∧ γ 1 = q ∧ MapsTo γ (Icc 0 1) C ∧
      DifferentiableOn ℝ γ (Icc 0 1) ∧
      LipschitzOnWith (K * nnDist p q) γ (Icc 0 1)

/-- The derivative of a real-parametrized Lipschitz map is bounded by its
Lipschitz constant, including at one-sided points of the parameter set. -/
theorem norm_hasDerivWithinAt_le_of_lipschitzOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {s : Set ℝ} {x : ℝ} {C : NNReal}
    (hf : HasDerivWithinAt f f' s x) (hx : AccPt x (𝓟 s))
    (hlip : LipschitzOnWith C f s) (hxs : x ∈ s) : ‖f'‖ ≤ (C : ℝ) := by
  have ht : Tendsto (slope f x) (𝓝[s \ {x}] x) (𝓝 f') :=
    hasDerivWithinAt_iff_tendsto_slope.1 hf
  have hne : (𝓝[s \ {x}] x).NeBot := accPt_principal_iff_nhdsWithin.1 hx
  apply le_of_tendsto ht.norm
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [slope_def_module, norm_smul, norm_inv]
  have hzx : z - x ≠ 0 := sub_ne_zero.mpr hz.2
  have hnorm : 0 < ‖z - x‖ := norm_pos_iff.mpr hzx
  calc
    ‖z - x‖⁻¹ * ‖f z - f x‖ ≤ ‖z - x‖⁻¹ * ((C : ℝ) * ‖z - x‖) := by
      gcongr
      exact hlip.norm_sub_le hz.1 hxs
    _ = (C : ℝ) := by field_simp

/-- Fréchet-derivative form of `norm_hasDerivWithinAt_le_of_lipschitzOn`. -/
theorem nnnorm_fderivWithin_le_of_lipschitzOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {s : Set ℝ} {x : ℝ} {C : NNReal}
    (hf : DifferentiableWithinAt ℝ f s x) (hx : AccPt x (𝓟 s))
    (hlip : LipschitzOnWith C f s) (hxs : x ∈ s) :
    ‖fderivWithin ℝ f s x‖₊ ≤ C := by
  rw [← NNReal.coe_le_coe]
  simp only [coe_nnnorm]
  rw [← norm_derivWithin_eq_norm_fderivWithin]
  exact norm_hasDerivWithinAt_le_of_lipschitzOn hf.hasDerivWithinAt hx hlip hxs

/-- On a nontrivial interval, differentiability turns a controlled Lipschitz
arc bound into the pointwise derivative bound used by the mean-value theorem. -/
theorem ControlledDiffLipArcs.toControlledDifferentiableArcs {n : ℕ} {K : NNReal}
    {C : Set (Space n)} (hC : ControlledDiffLipArcs K C) :
    WhitneyArcs.ControlledDifferentiableArcs K C := by
  intro p hp q hq
  obtain ⟨γ, h0, h1, hmaps, hdiff, hlip⟩ := hC p hp q hq
  refine ⟨γ, h0, h1, hmaps, hdiff, fun t ht => ?_⟩
  exact nnnorm_fderivWithin_le_of_lipschitzOn (hdiff t ht)
    (uniqueDiffWithinAt_iff_accPt.1 (uniqueDiffOn_Icc_zero_one t ht)) hlip ht

/-- Conversely, the convex mean-value inequality recovers the Lipschitz bound
from the derivative bound. -/
theorem ControlledDiffLipArcs.ofControlledDifferentiableArcs {n : ℕ} {K : NNReal}
    {C : Set (Space n)} (hC : WhitneyArcs.ControlledDifferentiableArcs K C) :
    ControlledDiffLipArcs K C := by
  intro p hp q hq
  obtain ⟨γ, h0, h1, hmaps, hdiff, hbound⟩ := hC p hp q hq
  exact ⟨γ, h0, h1, hmaps, hdiff,
    (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnnorm_fderivWithin_le hdiff hbound⟩

/-- Differentiability of a coordinatewise `snocPt` map. -/
theorem differentiableOn_snocPt {n : ℕ} {α : ℝ → Space n} {z : ℝ → ℝ} {s : Set ℝ}
    (hα : DifferentiableOn ℝ α s) (hz : DifferentiableOn ℝ z s) :
    DifferentiableOn ℝ (fun t => snocPt (α t) (z t)) s := by
  apply differentiableOn_pi.2
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [snocPt_eq_snoc, Fin.snoc_last] using hz
  · simpa only [snocPt_eq_snoc, Fin.snoc_castSucc] using differentiableOn_pi.1 hα j

/-- A singleton has constant controlled differentiable arcs. -/
theorem controlledDiffLipArcs_spaceOne_point (r : ℝ) :
    ControlledDiffLipArcs 0 {x : Space 1 | x 0 = r} := by
  intro p hp q hq
  have hpq : p = q := by
    funext i
    rw [Subsingleton.elim i 0, hp, hq]
  subst q
  exact ⟨fun _ => p, rfl, rfl, fun _ _ => hp, differentiableOn_const _,
    by simpa using (LipschitzWith.const p).lipschitzOnWith⟩

/-- A bounded open interval has affine controlled differentiable arcs. -/
theorem controlledDiffLipArcs_realIoo (a b : ℝ) (hab : a < b) :
    ControlledDiffLipArcs 1 {x : Space 1 | a < x 0 ∧ x 0 < b} := by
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
  have hdiff : DifferentiableOn ℝ γ (Icc 0 1) := by
    apply differentiableOn_pi.2
    intro i
    rw [Subsingleton.elim i 0]
    change DifferentiableOn ℝ z (Icc 0 1)
    have hz : z = fun t : ℝ => t * (q 0 - p 0) + p 0 := by
      funext t
      exact AffineMap.lineMap_apply_ring' _ _ _
    rw [hz]
    fun_prop
  refine ⟨γ, ?_, ?_, hmaps, hdiff, ?_⟩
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

/-- Controlled differentiable arcs lift through a differentiable Lipschitz graph. -/
theorem controlledDiffLipArcs_graph {n : ℕ} {X : Set (Space n)}
    {f : Space n → ℝ} {K Kf : NNReal}
    (hX : ControlledDiffLipArcs K X) (hf : LipschitzOnWith Kf f X)
    (hfdiff : DifferentiableOn ℝ f X) :
    ControlledDiffLipArcs ((1 + Kf) * K)
      {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)} := by
  intro p hp q hq
  obtain ⟨α, h0, h1, hmaps, hαdiff, hα⟩ := hX (init p) hp.1 (init q) hq.1
  let γ : ℝ → Space (n + 1) := fun t => snocPt (α t) (f (α t))
  have hN : nnDist (init p) (init q) ≤ nnDist p q := by
    rw [← NNReal.coe_le_coe]
    simpa only [coe_nnDist, NNReal.coe_one, one_mul] using
      lipschitzWith_init.dist_le_mul p q
  have hmapsγ : MapsTo γ (Icc 0 1)
      {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)} := by
    intro t ht
    simpa only [γ, mem_setOf_eq, init_snocPt, lastCoord_snocPt, and_true] using hmaps ht
  have hfα : DifferentiableOn ℝ (fun t => f (α t)) (Icc 0 1) := by
    intro t ht
    exact (hfdiff (α t) (hmaps ht)).comp t (hαdiff t ht) hmaps
  have hγdiff : DifferentiableOn ℝ γ (Icc 0 1) :=
    differentiableOn_snocPt hαdiff hfα
  refine ⟨γ, ?_, ?_, hmapsγ, hγdiff, ?_⟩
  · calc
      γ 0 = snocPt (init p) (f (init p)) := by simp only [γ, h0]
      _ = snocPt (init p) (lastCoord p) := by rw [hp.2]
      _ = p := snocPt_init_lastCoord p
  · calc
      γ 1 = snocPt (init q) (f (init q)) := by simp only [γ, h1]
      _ = snocPt (init q) (lastCoord q) := by rw [hq.2]
      _ = q := snocPt_init_lastCoord q
  · have hF : LipschitzOnWith (Kf * (K * nnDist (init p) (init q)))
        (fun t => f (α t)) (Icc 0 1) := hf.comp hα hmaps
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

private lemma mCellAbsAddThreeLe (a b c : ℝ) :
    |a + b + c| ≤ |a| + |b| + |c| := by
  calc
    |a + b + c| ≤ |a + b| + |c| := abs_add_le _ _
    _ ≤ (|a| + |b|) + |c| := add_le_add (abs_add_le _ _) le_rfl

private lemma mCellAbsSubSubAddLe (a b c d : ℝ) :
    |a - b - c + d| ≤ |a| + |b| + |c| + |d| := by
  have h1 : |a - b - c + d| ≤ |a - b - c| + |d| := abs_add_le _ _
  have h2 : |a - b - c| ≤ |a - b| + |-c| := abs_add_le _ _
  have h3 : |a - b| ≤ |a| + |-b| := by
    simpa only [sub_eq_add_neg] using abs_add_le a (-b)
  calc
    |a - b - c + d| ≤ |a - b - c| + |d| := h1
    _ ≤ (|a - b| + |-c|) + |d| := add_le_add h2 le_rfl
    _ ≤ ((|a| + |-b|) + |-c|) + |d| := add_le_add (add_le_add h3 le_rfl) le_rfl
    _ = |a| + |b| + |c| + |d| := by simp only [abs_neg]

/-- Controlled differentiable arcs lift through a band between differentiable Lipschitz functions.  The
normalized-height denominator does not appear in the final constant: the two
endpoint equations cancel it in the vertical difference estimate. -/
theorem controlledDiffLipArcs_band {n : ℕ} {X : Set (Space n)}
    {f g : Space n → ℝ} {K Kf Kg : NNReal}
    (hX : ControlledDiffLipArcs K X)
    (hf : LipschitzOnWith Kf f X) (hg : LipschitzOnWith Kg g X)
    (hfdiff : DifferentiableOn ℝ f X) (hgdiff : DifferentiableOn ℝ g X)
    (hfg : ∀ x ∈ X, f x < g x) :
    ControlledDiffLipArcs (K + (1 + Kf + (4 * Kf + 3 * Kg) * K))
      {p : Space (n + 1) | init p ∈ X ∧
        f (init p) < lastCoord p ∧ lastCoord p < g (init p)} := by
  intro p hp q hq
  obtain ⟨α, h0, h1, hmaps, hαdiff, hα⟩ := hX (init p) hp.1 (init q) hq.1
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
  have hfα : DifferentiableOn ℝ (fun t => f (α t)) (Icc 0 1) := by
    intro t ht
    exact (hfdiff (α t) (hmaps ht)).comp t (hαdiff t ht) hmaps
  have hgα : DifferentiableOn ℝ (fun t => g (α t)) (Icc 0 1) := by
    intro t ht
    exact (hgdiff (α t) (hmaps ht)).comp t (hαdiff t ht) hmaps
  have hDα : DifferentiableOn ℝ (fun t => D (α t)) (Icc 0 1) := by
    dsimp only [D]
    exact hgα.sub hfα
  have hldiff : DifferentiableOn ℝ l (Icc 0 1) := by
    dsimp only [l]
    fun_prop
  have hzdiff : DifferentiableOn ℝ z (Icc 0 1) := by
    dsimp only [z]
    exact hfα.add (hldiff.mul hDα)
  have hγdiff : DifferentiableOn ℝ γ (Icc 0 1) :=
    differentiableOn_snocPt hαdiff hzdiff
  refine ⟨γ, ?_, ?_, hmapsγ, hγdiff, ?_⟩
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
          mCellAbsSubSubAddLe _ _ _ _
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
            |(s - t) * ((v - u) * D (α t))| := mCellAbsAddThreeLe _ _ _
        _ ≤ (Kf : ℝ) * A * dist s t + C * A * dist s t +
            dist s t * (dpq + (Kf : ℝ) * dpq + 2 * (C * A)) :=
          add_le_add (add_le_add (hFst s hs t ht) hsecond) hthird
        _ = B * dpq * dist s t := by
          dsimp only [A, B, C]
          ring
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    rw [WhitneyArcs.dist_snocPt]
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


/-- A defining function of an M-cell: differentiable with uniformly bounded
within-derivative.  No continuity of the derivative is needed for the mean-value
argument, so this is slightly more general than the usual C¹ formulation. -/
def IsMFunction {n : ℕ} (X : Set (Space n)) (f : Space n → ℝ) : Prop :=
  DifferentiableOn ℝ f X ∧
    ∃ N : NNReal, ∀ x ∈ X, ‖fderivWithin ℝ f X x‖₊ ≤ N

/-- An M-cell, with real-valued graph and band endpoints.  The band endpoint
bounds are part of boundedness, as in `IsBoundedLipschitzCell`. -/
inductive IsMCell : (n : ℕ) → Set (Space n) → ℕ → Prop
  | point (r : ℝ) : IsMCell 1 {x | x 0 = r} 0
  | interval (a b : ℝ) (hab : a < b) :
      IsMCell 1 {x | a < x 0 ∧ x 0 < b} 1
  | graph {n d : ℕ} {X : Set (Space n)} {f : Space n → ℝ}
      (hX : IsMCell n X d) (hf : IsMFunction X f) :
      IsMCell (n + 1)
        {p | init p ∈ X ∧ lastCoord p = f (init p)} d
  | band {n d : ℕ} {X : Set (Space n)} {f g : Space n → ℝ} {R : NNReal}
      (hX : IsMCell n X d) (hf : IsMFunction X f) (hg : IsMFunction X g)
      (hfb : ∀ x ∈ X, |f x| ≤ (R : ℝ)) (hgb : ∀ x ∈ X, |g x| ≤ (R : ℝ))
      (hfg : ∀ x ∈ X, f x < g x) :
      IsMCell (n + 1)
        {p | init p ∈ X ∧ f (init p) < lastCoord p ∧
          lastCoord p < g (init p)} (d + 1)

/-- An M-function on a set with controlled differentiable arcs is Lipschitz. -/
theorem IsMFunction.exists_lipschitzOnWith {n : ℕ} {X : Set (Space n)}
    {f : Space n → ℝ} {K : NNReal}
    (hX : WhitneyArcs.ControlledDifferentiableArcs K X) (hf : IsMFunction X f) :
    ∃ L : NNReal, LipschitzOnWith L f X := by
  obtain ⟨N, hN⟩ := hf.2
  exact ⟨N * K, WhitneyArcs.lipschitzOnWith_of_controlledDifferentiableArcs hX hf.1 hN⟩

/-- **The simultaneous controlled-arc induction.**  At each graph or band step,
the base induction hypothesis first makes the defining functions Lipschitz; the
same arc construction then lifts to the new cell. -/
theorem IsMCell.exists_controlledDifferentiableArcs {n d : ℕ} {C : Set (Space n)}
    (hC : IsMCell n C d) :
    ∃ K : NNReal, WhitneyArcs.ControlledDifferentiableArcs K C := by
  induction hC with
  | point r =>
      exact ⟨0, (controlledDiffLipArcs_spaceOne_point r).toControlledDifferentiableArcs⟩
  | interval a b hab =>
      exact ⟨1, (controlledDiffLipArcs_realIoo a b hab).toControlledDifferentiableArcs⟩
  | graph hX hf ih =>
      obtain ⟨K, hK⟩ := ih
      obtain ⟨Kf, hfLip⟩ := IsMFunction.exists_lipschitzOnWith hK hf
      exact ⟨(1 + Kf) * K,
        (controlledDiffLipArcs_graph
          (ControlledDiffLipArcs.ofControlledDifferentiableArcs hK) hfLip
          hf.1).toControlledDifferentiableArcs⟩
  | band hX hf hg hfb hgb hfg ih =>
      obtain ⟨K, hK⟩ := ih
      obtain ⟨Kf, hfLip⟩ := IsMFunction.exists_lipschitzOnWith hK hf
      obtain ⟨Kg, hgLip⟩ := IsMFunction.exists_lipschitzOnWith hK hg
      exact ⟨K + (1 + Kf + (4 * Kf + 3 * Kg) * K),
        (controlledDiffLipArcs_band
          (ControlledDiffLipArcs.ofControlledDifferentiableArcs hK) hfLip hgLip
          hf.1 hg.1 hfg).toControlledDifferentiableArcs⟩

/-- Corollary 4.5 in M-cell form: every M-function on an M-cell is Lipschitz. -/
theorem IsMCell.exists_lipschitzOnWith_of_isMFunction {n d : ℕ} {C : Set (Space n)}
    (hC : IsMCell n C d) {f : Space n → ℝ} (hf : IsMFunction C f) :
    ∃ K : NNReal, LipschitzOnWith K f C := by
  obtain ⟨K, hK⟩ := hC.exists_controlledDifferentiableArcs
  exact IsMFunction.exists_lipschitzOnWith hK hf

/-- Every M-cell is a recursively bounded Lipschitz cell. -/
theorem IsMCell.isBoundedLipschitzCell {n d : ℕ} {C : Set (Space n)}
    (hC : IsMCell n C d) : IsBoundedLipschitzCell n C d := by
  induction hC with
  | point r => exact IsBoundedLipschitzCell.point r
  | interval a b hab => exact IsBoundedLipschitzCell.interval a b hab
  | graph hX hf ih =>
      obtain ⟨K, hfLip⟩ := hX.exists_lipschitzOnWith_of_isMFunction hf
      exact IsBoundedLipschitzCell.graph ih hfLip
  | band hX hf hg hfb hgb hfg ih =>
      obtain ⟨Kf, hfLip⟩ := hX.exists_lipschitzOnWith_of_isMFunction hf
      obtain ⟨Kg, hgLip⟩ := hX.exists_lipschitzOnWith_of_isMFunction hg
      exact IsBoundedLipschitzCell.band ih hfLip hgLip hfb hgb hfg

/-- Consequently an M-cell is one exact bounded-domain Lipschitz image and has
finite Hausdorff measure at its own index. -/
theorem IsMCell.isHJRctifiable {n d : ℕ} {C : Set (Space n)} (hC : IsMCell n C d) :
    IsHJRctifiable C d := hC.isBoundedLipschitzCell.isHJRctifiable

end
end MCellArcs
end CountingOMinimal

namespace CountingOMinimal
namespace MCellArcs

/-- One permuted M-cell piece of intrinsic index at most `d`. -/
def IsPermutedMCellPiece {n : ℕ} (A : Set (Space n)) (d : ℕ) : Prop :=
  ∃ (e : ℕ) (C : Set (Space n)) (σ : Space n ≃ᵢ Space n),
    e ≤ d ∧ IsMCell n C e ∧ A = σ '' C

/-- A finite exact cover by permuted M-cells. -/
def FinitePermutedMCellCover {n : ℕ} (A : Set (Space n)) (d : ℕ) : Prop :=
  ∃ T : Set (Set (Space n)), T.Finite ∧ A = ⋃₀ T ∧
    ∀ B ∈ T, IsPermutedMCellPiece B d

/-- Controlled arcs turn every permuted M-cell piece into the bounded
Lipschitz-cell piece consumed by `MCellDecomposition.lean`. -/
theorem IsPermutedMCellPiece.toBoundedLipschitzCell {n d : ℕ} {A : Set (Space n)}
    (hA : IsPermutedMCellPiece A d) : IsPermutedBoundedLipschitzCellPiece A d := by
  obtain ⟨e, C, σ, hed, hC, hA⟩ := hA
  exact ⟨e, C, σ, hed, hC.isBoundedLipschitzCell, hA⟩

/-- The finite cover version of `IsPermutedMCellPiece.toBoundedLipschitzCell`. -/
theorem FinitePermutedMCellCover.toBoundedLipschitzCell {n d : ℕ} {A : Set (Space n)}
    (hA : FinitePermutedMCellCover A d) : FinitePermutedBoundedLipschitzCellCover A d := by
  obtain ⟨T, hTf, hAT, hT⟩ := hA
  exact ⟨T, hTf, hAT, fun B hB => (hT B hB).toBoundedLipschitzCell⟩

/-- A finite permuted M-cell cover gives exact finite rectifiability. -/
theorem FinitePermutedMCellCover.isHJRctifiable {n d : ℕ} {A : Set (Space n)}
    (hA : FinitePermutedMCellCover A d) : IsHJRctifiable A d :=
  isHJRctifiable_of_finite_permutedBoundedLipschitzCellCover hA.toBoundedLipschitzCell

/-- The remaining flatness/coordinate-choice input, now expressed using M-cells.
The controlled-arc induction discharges the other half of the M-cell route. -/
def FinitePermutedMCellChartsFromTwo (S : OMinStructure) : Prop :=
  ∀ {n : ℕ} {C : Set (Space n)} {d : ℕ}, IsCell S n C d →
    2 ≤ d → d < n → Bornology.IsBounded C → FinitePermutedMCellCover C d

/-- Proposition 5.6 follows once the flatness theorem supplies finite permuted
M-cell decompositions; no further arc or Lipschitz hypothesis remains. -/
theorem proposition_5_6_of_finitePermutedMCellChartsFromTwo
    (S : OMinStructure) (regular : FinitePermutedMCellChartsFromTwo S)
    {n : ℕ} {A : Set (Space n)}
    (hdef : S.IsDefinable n A) (hbdd : Bornology.IsBounded A) {d : ℕ}
    (hdim : dim S n A = (d : WithBot ℕ)) (hd : 0 < d) :
    ∀ j : ℕ, d ≤ j → j ≤ n → IsHJRctifiable A j := by
  apply proposition_5_6_of_finitePermutedLipschitzCellChartsFromTwo S
    (fun hC hd₂ hdn hCbdd => (regular hC hd₂ hdn hCbdd).toBoundedLipschitzCell)
    hdef hbdd hdim hd

end MCellArcs
end CountingOMinimal

#print axioms CountingOMinimal.MCellArcs.norm_hasDerivWithinAt_le_of_lipschitzOn
#print axioms CountingOMinimal.MCellArcs.nnnorm_fderivWithin_le_of_lipschitzOn
#print axioms CountingOMinimal.MCellArcs.controlledDiffLipArcs_graph
#print axioms CountingOMinimal.MCellArcs.controlledDiffLipArcs_band
#print axioms CountingOMinimal.MCellArcs.IsMCell.exists_controlledDifferentiableArcs
#print axioms CountingOMinimal.MCellArcs.IsMCell.exists_lipschitzOnWith_of_isMFunction
#print axioms CountingOMinimal.MCellArcs.IsMCell.isBoundedLipschitzCell
#print axioms CountingOMinimal.MCellArcs.IsMCell.isHJRctifiable
#print axioms CountingOMinimal.MCellArcs.FinitePermutedMCellCover.toBoundedLipschitzCell
#print axioms CountingOMinimal.MCellArcs.FinitePermutedMCellCover.isHJRctifiable
#print axioms CountingOMinimal.MCellArcs.proposition_5_6_of_finitePermutedMCellChartsFromTwo
