/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

Portions of this file are adapted from the Tau Ceti library
(https://github.com/TauCetiProject/TauCeti, commit fe8dc1699e1f6211a389ed63ec82ce109065427c,
2026-12-06), released under the Apache License, Version 2.0. The upstream files carry the notice

  Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: The Tau Ceti contributors

From `TauCeti/Analysis/Convex/Combination.lean`: `weighted_crosspolytope_subset`
(`Convex.weighted_crosspolytope_subset`), `convex_sum_mem_of_sum_abs_le_one`
(`Convex.sum_mem_of_sum_abs_le_one`) and `convex_sum_mem_of_sum_le_one`
(`Convex.sum_mem_of_zero_mem`).
These declarations were modified for this repository: they were placed in its namespaces, renamed
where an upstream name is given in parentheses, and edited, to a degree that varies from one
declaration to the next. See NOTICE.

# Minkowski's second theorem, lower bound

This file proves the **lower bound** of Minkowski's second theorem for a full lattice `Λ ⊆ ℝⁿ`
and a convex body `K` symmetric about `0`, in the shape used by TauCeti's
`MinkowskiSecond.lean`:

  `2ⁿ / n! · det Λ ≤ (λ₀ ⋯ λₙ₋₁) · vol K`

Unlike the upper bound it is not a folding argument but the classical weighted-cross-polytope
argument: if `b` is a real basis of `ℝⁿ` with `b i ∈ a i • K`, then

* `P = {x | ∑ i, a i * |b.repr x i| ≤ 1} ⊆ K` (`weighted_crosspolytope_subset`, by convexity of
  `K` and its symmetry, the coefficient vector `a i * b.repr x i` being split into its absolute
  value and a sign);
* `vol P = 2ⁿ / n! / (a 0 ⋯ a (n-1)) · vol (fundamentalDomain b)` (`volume_real_…_basis`, from an
  explicit change of variables and the volume `2ⁿ / n!` of the standard cross-polytope
  `volume_real_crosspolytope`, which is Mathlib's `volume_sum_rpow_le` at `p = 1`);
* `det Λ ≤ vol (fundamentalDomain b)` whenever `b i ∈ Λ`
  (`covol_le_volume_real_fundamentalDomain`, from Mathlib's
  `ZLattice.covolume_div_covolume_eq_relIndex`: the index of the sublattice spanned by `b` in `Λ`
  is a positive integer).

Multiplying out gives the bound. The corollaries state it for the Euclidean unit ball (which is
the paper's body) and for the gauge of `K`.

## Main results

* `volume_crosspolytope`, `volume_real_crosspolytope`: `vol {x : ℝⁿ | ∑ i, |x i| ≤ 1} = 2ⁿ/n!`
  (Mathlib's `volume_sum_rpow_le` at `p = 1`).
* `volume_real_weighted_crosspolytope`, `volume_real_weighted_crosspolytope_basis`: the volume of
  `{x | ∑ i, a i * |b.repr x i| ≤ 1}` is `2ⁿ/n! / ∏ a i` times `vol (fundamentalDomain b)`.
* `covol_le_volume_real_fundamentalDomain`: `det Λ ≤ vol (fundamentalDomain b)` for a real basis
  `b` of `Λ`-vectors — the `covol ≤ |det b|` step, from
  `ZLattice.covolume_div_covolume_eq_relIndex`.
* `weighted_crosspolytope_subset`: `{x | ∑ i, a i * |b.repr x i| ≤ 1} ⊆ K` when `b i ∈ a i • K`,
  `K` convex, `0 ∈ K` and `K` symmetric.
* `two_pow_div_factorial_mul_covol_le_prod_mul_volumeReal`: the lower bound
  `2ⁿ/n! · det Λ ≤ (∏ a i) · vol K` from a basis with `b i ∈ a i • K`.
* `two_pow_div_factorial_mul_covol_le_prod_mul_unitBallVolume`: the same for the Euclidean unit
  ball, from `eucNorm (b i) ≤ a i`.
* `two_pow_div_factorial_mul_covol_le_prod_mul_unitBallVolume_of_linearIndependent`: the same from
  any independent family of lattice vectors — no basis needed.
* `two_pow_div_factorial_mul_covol_le_prod_gauge_mul_volumeReal` (strict) and
  `…_gauge_le_mul_volumeReal` (non-strict), and `…_gauge_le_mul_volumeReal_of_linearIndependent`:
  the general-body form in terms of `gauge K`.
* `exists_basis_eucNorm_le_successiveMin_add`: for `δ > 0` a basis of lattice vectors with
  `|b i| ≤ λ_{i+1} + δ` (the flag argument).
* `two_pow_div_factorial_mul_covol_le_prod_successiveMin_mul_unitBallVolume`:
  `2ⁿ/n! · det Λ ≤ (λ₀ ⋯ λₙ₋₁) · Bₙ` in the paper's own `Lattice.successiveMin`.

The only hypothesis that is not a mathematical restriction is `volume K ≠ ⊤` (`hKfin`): it is
automatic for a bounded `K` (in particular a convex body) and cannot be dropped, because
`volume.real K = 0` for an unbounded `K`.
-/
import Mathlib
import CountingOMinimal.Section2.Foundation

noncomputable section

open MeasureTheory Set Module Filter Topology
open scoped ENNReal Pointwise

namespace CountingOMinimal.MinkowskiSecondLower

variable {n : ℕ}

/-! ## The volume of the cross-polytope and of its weighted images -/

/-- The standard cross-polytope `{x : ℝⁿ | ∑ i, |x i| ≤ 1}` has volume `2ⁿ / n!`. This is
Mathlib's `MeasureTheory.volume_sum_rpow_le` with `p = 1` and `r = 1`, using
`Real.Gamma_nat_eq_factorial`. -/
theorem volume_crosspolytope (n : ℕ) :
    volume ({x : Space n | ∑ i, |x i| ≤ 1}) =
      ENNReal.ofReal (2 ^ n / (n.factorial : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h : (Set.univ : Set (Space 0)) = {x : Space 0 | ∑ i, |x i| ≤ 1} := by
      ext x; simp
    have h1 : volume (univ : Set (Space 0)) = 1 := MeasureTheory.Measure.pi_empty_univ _
    rw [← h, h1]
    norm_num
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := MeasureTheory.volume_sum_rpow_le (ι := Fin n) (p := 1) (r := 1) le_rfl
  simp only [Real.rpow_one, div_one] at h
  rw [h]
  have hg : Real.Gamma (1 + 1) = 1 := by norm_num [Real.Gamma_two]
  rw [ENNReal.ofReal_one, one_pow, one_mul, hg, mul_one, Fintype.card_fin,
    Real.Gamma_nat_eq_factorial]

/-- Real-valued form of `volume_crosspolytope`. -/
theorem volume_real_crosspolytope (n : ℕ) :
    volume.real {x : Space n | ∑ i, |x i| ≤ 1} = 2 ^ n / (n.factorial : ℝ) := by
  rw [measureReal_def, volume_crosspolytope]
  exact ENNReal.toReal_ofReal (by positivity)

/-- The weighted cross-polytope `{x | ∑ i, a i * |x i| ≤ 1}` is the image of the standard one
under the diagonal linear map `y ↦ (a i)⁻¹ * y`. -/
theorem weighted_crosspolytope_eq_image {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    {x : Space n | ∑ i, a i * |x i| ≤ 1} =
      (Matrix.mulVecLin (Matrix.diagonal (fun i => (a i)⁻¹))) ''
        {y : Space n | ∑ i, |y i| ≤ 1} := by
  ext x
  simp only [mem_ofPred_eq, mem_image, Matrix.mulVecLin_apply]
  constructor
  · intro hx
    refine ⟨fun i => a i * x i, ?_, ?_⟩
    · simpa [abs_mul, abs_of_pos (ha _)] using hx
    · funext i
      rw [Matrix.mulVec_diagonal]
      exact inv_mul_cancel_left₀ (ha i).ne' (x i)
  · rintro ⟨y, hy, rfl⟩
    simp only [Matrix.mulVec_diagonal, abs_mul, abs_of_pos (inv_pos.mpr (ha _))]
    have h : ∀ i, a i * ((a i)⁻¹ * |y i|) = |y i| := fun i =>
      mul_inv_cancel_left₀ (ha i).ne' _
    rw [Finset.sum_congr rfl fun i _ => h i]
    exact hy

/-- `vol {x | ∑ i, a i * |x i| ≤ 1} = 2ⁿ / n! / (a 0 ⋯ a (n-1))` for positive weights. -/
theorem volume_weighted_crosspolytope {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    volume {x : Space n | ∑ i, a i * |x i| ≤ 1} =
      ENNReal.ofReal ((2 ^ n / (n.factorial : ℝ)) / ∏ i, a i) := by
  rw [weighted_crosspolytope_eq_image ha,
    Measure.addHaar_image_linearMap volume
      (Matrix.mulVecLin (Matrix.diagonal (fun i => (a i)⁻¹))) _, volume_crosspolytope]
  rw [show LinearMap.det (Matrix.mulVecLin (Matrix.diagonal (fun i => (a i)⁻¹)))
      = ∏ i, (a i)⁻¹ from by rw [Matrix.det_mulVecLin, Matrix.det_diagonal],
    Finset.prod_inv_distrib, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  rw [abs_of_pos (inv_pos.mpr (Finset.prod_pos fun i _ => ha i))]
  ring

/-- Real-valued form of `volume_weighted_crosspolytope`. -/
theorem volume_real_weighted_crosspolytope {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    volume.real {x : Space n | ∑ i, a i * |x i| ≤ 1} =
      (2 ^ n / (n.factorial : ℝ)) / ∏ i, a i := by
  rw [measureReal_def, volume_weighted_crosspolytope ha]
  exact ENNReal.toReal_ofReal
    (div_nonneg (by positivity) (Finset.prod_pos fun i _ => ha i).le)

/-- A linear change of variables in the volume: `vol (e '' s) = |det e| · vol s`. -/
theorem volume_real_image_linearEquiv (e : Space n ≃ₗ[ℝ] Space n) (s : Set (Space n)) :
    volume.real (e '' s) = |((LinearEquiv.det e) : ℝ)| * volume.real s := by
  have h1 : volume (e '' s) = ENNReal.ofReal |((LinearEquiv.det e) : ℝ)| * volume s := by
    rw [LinearEquiv.coe_det e]
    exact Measure.addHaar_image_linearMap volume (e : Space n →ₗ[ℝ] Space n) s
  rw [measureReal_def, measureReal_def, h1, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]

/-- The fundamental domain of a real basis is the image of the unit half-open cube under the
coordinate equivalence. -/
theorem fundamentalDomain_eq_equivFun_image (b : Basis (Fin n) ℝ (Space n)) :
    ZSpan.fundamentalDomain b =
      b.equivFun.symm '' Set.pi Set.univ (fun _ : Fin n => Set.Ico (0 : ℝ) 1) := by
  ext x
  simp only [ZSpan.mem_fundamentalDomain, mem_image, Set.mem_pi, mem_univ, forall_const,
    Set.mem_Ico]
  constructor
  · intro hx
    refine ⟨b.equivFun x, fun i => ?_, b.equivFun.symm_apply_apply x⟩
    rw [Basis.equivFun_apply]
    exact hx i
  · rintro ⟨y, hy, rfl⟩ i
    rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    exact hy i

/-- The unit half-open cube has volume `1`. -/
theorem volume_real_pi_Ico_one :
    volume.real (Set.pi Set.univ (fun _ : Fin n => Set.Ico (0:ℝ) 1)) = 1 := by
  have h : volume (Set.pi Set.univ (fun _ : Fin n => Set.Ico (0:ℝ) 1)) = 1 := by
    rw [volume_pi_pi]
    simp [Real.volume_Ico]
  rw [measureReal_def, h, ENNReal.toReal_one]

/-- `vol (fundamentalDomain b) = |det (b.equivFun.symm)|`, the Jacobian of the coordinate map. -/
theorem volume_real_fundamentalDomain_eq_abs_det (b : Basis (Fin n) ℝ (Space n)) :
    volume.real (ZSpan.fundamentalDomain b) = |((LinearEquiv.det b.equivFun.symm) : ℝ)| := by
  rw [fundamentalDomain_eq_equivFun_image, volume_real_image_linearEquiv,
    volume_real_pi_Ico_one, mul_one]

/-- **The weighted cross-polytope of a real basis.** For positive weights `a`,
`vol {x | ∑ i, a i * |b.repr x i| ≤ 1} = 2ⁿ/n! / (a 0 ⋯ a (n-1)) · vol (fundamentalDomain b)`. -/
theorem volume_real_weighted_crosspolytope_basis (b : Basis (Fin n) ℝ (Space n)) {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) :
    volume.real {x : Space n | ∑ i, a i * |b.repr x i| ≤ 1} =
      volume.real (ZSpan.fundamentalDomain b) * ((2 ^ n / (n.factorial : ℝ)) / ∏ i, a i) := by
  have himg : {x : Space n | ∑ i, a i * |b.repr x i| ≤ 1} =
      b.equivFun.symm '' {y : Space n | ∑ i, a i * |y i| ≤ 1} := by
    ext x
    simp only [mem_ofPred_eq, mem_image]
    constructor
    · intro hx
      exact ⟨b.equivFun x, by rwa [Basis.equivFun_apply], b.equivFun.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      rwa [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  rw [himg, volume_real_image_linearEquiv, ← volume_real_fundamentalDomain_eq_abs_det,
    volume_real_weighted_crosspolytope ha]

/-! ## The covolume is at most the volume of a lattice parallelepiped -/

/-- **`det Λ ≤ vol (fundamentalDomain b)`** for any real basis `b` of `Λ`-vectors. The sublattice
`L'` spanned by `b` is contained in `Λ`, so `covolume L' / Λ.covol = [Λ : L']` is a positive
integer (Mathlib's `ZLattice.covolume_div_covolume_eq_relIndex`), and `covolume L'` is the volume
of the fundamental parallelepiped of `b`. -/
theorem covol_le_volume_real_fundamentalDomain (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n))
    (hb : ∀ i, b i ∈ Λ.toSubmodule) :
    Λ.covol ≤ volume.real (ZSpan.fundamentalDomain b) := by
  set L' : Submodule ℤ (Space n) := Submodule.span ℤ (Set.range b) with hL'
  have : DiscreteTopology L' := by rw [hL']; infer_instance
  have : IsZLattice ℝ L' := ⟨by rw [hL']; exact ZSpan.span_top b⟩
  have hle : L' ≤ Λ.toSubmodule := Submodule.span_le.2 (Set.range_subset_iff.2 hb)
  have hidx := ZLattice.covolume_div_covolume_eq_relIndex L' Λ.toSubmodule hle
  have hpos : 0 < ZLattice.covolume Λ.toSubmodule volume := Λ.covol_pos
  have hpos' : 0 < ZLattice.covolume L' volume := ZLattice.covolume_pos _ _
  have hne : L'.toAddSubgroup.relIndex Λ.toSubmodule.toAddSubgroup ≠ 0 := by
    intro h0
    rw [h0] at hidx
    simp only [Nat.cast_zero] at hidx
    exact (div_pos hpos' hpos).ne' hidx
  have hge : (1 : ℝ) ≤ (L'.toAddSubgroup.relIndex Λ.toSubmodule.toAddSubgroup : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 hne
  have hcov : ZLattice.covolume Λ.toSubmodule volume ≤ ZLattice.covolume L' volume := by
    have h1 : (1 : ℝ) ≤ ZLattice.covolume L' volume / ZLattice.covolume Λ.toSubmodule volume := by
      rw [hidx]; exact hge
    rw [le_div_iff₀ hpos] at h1
    simpa using h1
  have hvol : ZLattice.covolume L' volume = volume.real (ZSpan.fundamentalDomain b) :=
    ZLattice.covolume_eq_measure_fundamentalDomain L' volume
      (ZSpan.isAddFundamentalDomain b volume)
  rw [Lattice.covol, ← hvol]
  exact hcov

/-! ## Convex combinations with total absolute weight at most one -/

theorem convex_sum_mem_of_sum_le_one {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E}
    (hs : Convex ℝ s) (h₀ : (0 : E) ∈ s)
    {ι : Type*} {t : Finset ι} {w : ι → ℝ} {z : ι → E}
    (hw₀ : ∀ i ∈ t, 0 ≤ w i) (hw₁ : ∑ i ∈ t, w i ≤ 1) (hz : ∀ i ∈ t, z i ∈ s) :
    ∑ i ∈ t, w i • z i ∈ s := by
  classical
  rcases lt_or_eq_of_le hw₁ with hlt | heq
  · rcases lt_or_eq_of_le (Finset.sum_nonneg hw₀) with hS0 | hS0
    · have hmem : ∑ i ∈ t, (w i / (∑ j ∈ t, w j)) • z i ∈ s := by
        refine hs.sum_mem (fun i hi => div_nonneg (hw₀ i hi) hS0.le) ?_ hz
        rw [← Finset.sum_div, div_self hS0.ne']
      have heq' : ∑ i ∈ t, w i • z i
          = (∑ j ∈ t, w j) • ∑ i ∈ t, (w i / (∑ j ∈ t, w j)) • z i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, mul_div_cancel₀ _ hS0.ne']
      rw [heq']
      exact hs.smul_mem_of_zero_mem h₀ hmem ⟨hS0.le, hlt.le⟩
    · have hz0 : ∀ i ∈ t, w i = 0 := by
        intro i hi
        have h1 : w i ≤ ∑ j ∈ t, w j := Finset.single_le_sum hw₀ hi
        have h2 : 0 ≤ w i := hw₀ i hi
        linarith
      have hzero : ∑ i ∈ t, w i • z i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [hz0 i hi, zero_smul]
      rw [hzero]
      exact h₀
  · exact hs.sum_mem hw₀ heq hz

theorem convex_sum_mem_of_sum_abs_le_one {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E}
    (hs : Convex ℝ s) (h₀ : (0 : E) ∈ s) (hneg : ∀ x ∈ s, -x ∈ s)
    {ι : Type*} {t : Finset ι} {c : ι → ℝ} {z : ι → E}
    (hc : ∑ i ∈ t, |c i| ≤ 1) (hz : ∀ i ∈ t, z i ∈ s) :
    ∑ i ∈ t, c i • z i ∈ s := by
  have h (i : ι) : c i • z i = |c i| • (if 0 ≤ c i then z i else -z i) := by
    split_ifs with hci
    · rw [abs_of_nonneg hci]
    · rw [abs_of_neg (not_le.1 hci), neg_smul, smul_neg, neg_neg]
  simp only [h]
  refine convex_sum_mem_of_sum_le_one hs h₀ (fun i _ => abs_nonneg _) hc fun i hi => ?_
  split_ifs
  exacts [hz i hi, hneg _ (hz i hi)]

/-- **The weighted cross-polytope of a symmetric convex set.** If `K` is convex, contains `0` and
is symmetric about it, and `b i ∈ a i • K` for positive weights `a`, then
`{x | ∑ i, a i * |b.repr x i| ≤ 1} ⊆ K`. -/
theorem weighted_crosspolytope_subset {K : Set (Space n)} (hK : Convex ℝ K)
    (h0 : (0 : Space n) ∈ K) (hKs : ∀ x ∈ K, -x ∈ K)
    (b : Basis (Fin n) ℝ (Space n)) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (hb : ∀ i, b i ∈ a i • K) :
    {x : Space n | ∑ i, a i * |b.repr x i| ≤ 1} ⊆ K := by
  intro x hx
  have hx' : x = ∑ i, (a i * b.repr x i) • ((a i)⁻¹ • b i) := by
    conv_lhs => rw [← b.sum_repr x]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [smul_smul, mul_right_comm _ _ (a i)⁻¹, (ha i).ne']
  rw [hx']
  refine convex_sum_mem_of_sum_abs_le_one hK h0 hKs ?_ fun i _ => ?_
  · simpa [abs_mul, abs_of_pos (ha _)] using hx
  · exact (Set.mem_smul_set_iff_inv_smul_mem₀ (ha i).ne' _ _).1 (hb i)

/-! ## The lower bound of Minkowski's second theorem -/

/-- **Minkowski's second theorem, lower bound, general form.** If `b` is a real basis of `ℝⁿ`
consisting of vectors of `Λ` and `b i ∈ a i • K` with `a i > 0`, then
`2ⁿ / n! · det Λ ≤ (a 0 ⋯ a (n-1)) · vol K`. The hypothesis `volume K ≠ ⊤` is automatic when `K`
is bounded (in particular for a convex body); it cannot be dropped, since `volume.real K = 0` for
an unbounded `K`. -/
theorem two_pow_div_factorial_mul_covol_le_prod_mul_volumeReal
    (Λ : Lattice n) {K : Set (Space n)} (hK : Convex ℝ K) (h0 : (0 : Space n) ∈ K)
    (hKs : ∀ x ∈ K, -x ∈ K) (hKfin : volume K ≠ ⊤)
    (b : Basis (Fin n) ℝ (Space n)) (hb : ∀ i, b i ∈ Λ.toSubmodule)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hbK : ∀ i, b i ∈ a i • K) :
    2 ^ n / (n.factorial : ℝ) * Λ.covol ≤ (∏ i, a i) * volume.real K := by
  have hA : 0 < ∏ i, a i := Finset.prod_pos fun i _ => ha i
  have hmono : volume.real (ZSpan.fundamentalDomain b) * ((2 ^ n / (n.factorial : ℝ)) / ∏ i, a i)
      ≤ volume.real K := by
    rw [← volume_real_weighted_crosspolytope_basis b ha]
    exact measureReal_mono (weighted_crosspolytope_subset hK h0 hKs b ha hbK) hKfin
  have hmul : volume.real (ZSpan.fundamentalDomain b) * (2 ^ n / (n.factorial : ℝ))
      ≤ (∏ i, a i) * volume.real K := by
    have h2 := mul_le_mul_of_nonneg_left hmono hA.le
    have h3 : (∏ i, a i)
        * (volume.real (ZSpan.fundamentalDomain b) * ((2 ^ n / (n.factorial : ℝ)) / ∏ i, a i))
        = volume.real (ZSpan.fundamentalDomain b) * (2 ^ n / (n.factorial : ℝ)) := by
      rw [← mul_assoc, mul_comm (∏ i, a i) (volume.real (ZSpan.fundamentalDomain b)),
        mul_assoc, mul_div_cancel₀ _ hA.ne']
    rwa [h3] at h2
  have hcov := covol_le_volume_real_fundamentalDomain Λ b hb
  have hstep : 2 ^ n / (n.factorial : ℝ) * Λ.covol
      ≤ 2 ^ n / (n.factorial : ℝ) * volume.real (ZSpan.fundamentalDomain b) :=
    mul_le_mul_of_nonneg_left hcov (by positivity)
  calc 2 ^ n / (n.factorial : ℝ) * Λ.covol
      ≤ 2 ^ n / (n.factorial : ℝ) * volume.real (ZSpan.fundamentalDomain b) := hstep
    _ = volume.real (ZSpan.fundamentalDomain b) * (2 ^ n / (n.factorial : ℝ)) := by ring
    _ ≤ (∏ i, a i) * volume.real K := hmul


/-! ## The Euclidean unit ball: the paper's body -/

section Euclidean

theorem eucNorm_smul_lower (c : ℝ) (x : Space n) : eucNorm (c • x) = |c| * eucNorm x := by
  have hx : (c • x : Space n) = fun i => c * x i := rfl
  rw [hx]
  unfold eucNorm
  rw [show (∑ i : Fin n, (c * x i) ^ 2) = c ^ 2 * ∑ i : Fin n, (x i) ^ 2 from by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]

theorem eucNorm_neg_lower (x : Space n) : eucNorm (-x) = eucNorm x := by
  rw [show (-x : Space n) = (-1 : ℝ) • x by simp, eucNorm_smul_lower, abs_neg, abs_one, one_mul]

theorem eucNorm_add_le_lower (x y : Space n) : eucNorm (x + y) ≤ eucNorm x + eucNorm y := by
  have hsq : (∑ i : Fin n, (x i + y i) ^ 2) ≤
      (eucNorm x + eucNorm y) ^ 2 := by
    have hsum : (∑ i : Fin n, (x i + y i) ^ 2)
        = ∑ i : Fin n, (x i) ^ 2 + 2 * ∑ i : Fin n, (x i * y i) + ∑ i : Fin n, (y i) ^ 2 := by
      rw [show 2 * ∑ i : Fin n, (x i * y i) = ∑ i : Fin n, 2 * (x i * y i) from by
        rw [Finset.mul_sum]]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]
    unfold eucNorm
    rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hcs : ∑ i : Fin n, x i * y i
        ≤ Real.sqrt (∑ i : Fin n, (x i) ^ 2) * Real.sqrt (∑ i : Fin n, (y i) ^ 2) := by
      simpa using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ x y
    linarith [hcs]
  calc eucNorm (x + y) = Real.sqrt (∑ i : Fin n, (x i + y i) ^ 2) := rfl
    _ ≤ Real.sqrt ((eucNorm x + eucNorm y) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = eucNorm x + eucNorm y := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- The closed Euclidean unit ball `{x | |x| ≤ 1}` is convex. -/
theorem convex_eucBall : Convex ℝ {x : Space n | eucNorm x ≤ 1} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq] at *
  have h : eucNorm (a • x + b • y) ≤ a * eucNorm x + b * eucNorm y := by
    calc eucNorm (a • x + b • y) ≤ eucNorm (a • x) + eucNorm (b • y) := eucNorm_add_le_lower _ _
      _ = a * eucNorm x + b * eucNorm y := by
        rw [eucNorm_smul_lower, eucNorm_smul_lower, abs_of_nonneg ha, abs_of_nonneg hb]
  have h2 : a * eucNorm x + b * eucNorm y ≤ a * 1 + b * 1 := by gcongr
  linarith

/-- The closed Euclidean unit ball has finite volume. -/
theorem volume_unitBall_ne_top : volume {x : Space n | eucNorm x ≤ 1} ≠ ⊤ := by
  have hsub : {x : Space n | eucNorm x ≤ 1} ⊆ Metric.closedBall (0 : Space n) 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_eucNorm x).trans hx
  exact ne_top_of_le_ne_top (isCompact_closedBall (0 : Space n) 1).measure_lt_top.ne
    (measure_mono hsub)

/-- **Minkowski's second theorem, lower bound, for the Euclidean unit ball.** If `b` is a real
basis of `ℝⁿ` of vectors of `Λ` with `|b i| ≤ a i`, then
`2ⁿ/n! · det Λ ≤ (a 0 ⋯ a (n-1)) · Bₙ`, where `Bₙ = unitBallVolume n` is the volume of the
`n`-dimensional Euclidean unit ball. -/
theorem two_pow_div_factorial_mul_covol_le_prod_mul_unitBallVolume
    (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n)) (hb : ∀ i, b i ∈ Λ.toSubmodule)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hba : ∀ i, eucNorm (b i) ≤ a i) :
    2 ^ n / (n.factorial : ℝ) * Λ.covol ≤ (∏ i, a i) * unitBallVolume n := by
  have h0 : (0 : Space n) ∈ {x : Space n | eucNorm x ≤ 1} := by
    simp [eucNorm]
  have hKs : ∀ x ∈ {x : Space n | eucNorm x ≤ 1}, -x ∈ {x : Space n | eucNorm x ≤ 1} := by
    intro x hx
    simpa [eucNorm_neg_lower] using hx
  have hbK : ∀ i, b i ∈ a i • {x : Space n | eucNorm x ≤ 1} := by
    intro i
    refine Set.mem_smul_set.2 ⟨(a i)⁻¹ • b i, ?_, ?_⟩
    · simp only [mem_ofPred_eq, eucNorm_smul_lower, abs_of_pos (inv_pos.mpr (ha i))]
      have h1 : (a i)⁻¹ * eucNorm (b i) ≤ (a i)⁻¹ * a i :=
        mul_le_mul_of_nonneg_left (hba i) (inv_nonneg.mpr (ha i).le)
      rw [inv_mul_cancel₀ (ha i).ne'] at h1
      exact h1
    · rw [smul_smul, mul_inv_cancel₀ (ha i).ne', one_smul]
  have h := two_pow_div_factorial_mul_covol_le_prod_mul_volumeReal Λ convex_eucBall h0 hKs
    volume_unitBall_ne_top b hb ha hbK
  simpa [unitBallVolume] using h

end Euclidean

/-! ## The gauge form -/

/-- **Minkowski's second theorem, lower bound, in terms of the gauge of `K`.** If `K` is convex,
contains `0`, is symmetric about it and absorbent, and `gauge K (b i) < a i` for a real basis `b`
of `Λ`-vectors, then `2ⁿ/n! · det Λ ≤ (a 0 ⋯ a (n-1)) · vol K`. The strict inequality is what
lets the gauge hypothesis be turned into `b i ∈ a i • K`; in applications one takes
`a i = λ i + ε` and lets `ε → 0`. -/
theorem two_pow_div_factorial_mul_covol_le_prod_gauge_mul_volumeReal
    (Λ : Lattice n) {K : Set (Space n)} (hK : Convex ℝ K) (h0 : (0 : Space n) ∈ K)
    (hKs : ∀ x ∈ K, -x ∈ K) (hKabs : Absorbent ℝ K) (hKfin : volume K ≠ ⊤)
    (b : Basis (Fin n) ℝ (Space n)) (hb : ∀ i, b i ∈ Λ.toSubmodule)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hgauge : ∀ i, gauge K (b i) < a i) :
    2 ^ n / (n.factorial : ℝ) * Λ.covol ≤ (∏ i, a i) * volume.real K := by
  have hbK : ∀ i, b i ∈ a i • K := by
    intro i
    have hmem : b i ∈ ⋃ r ∈ Set.Ioo (0:ℝ) (a i), r • K := by
      rw [← setOfPred_gauge_lt_eq hKabs (a i)]
      exact hgauge i
    simp only [Set.mem_iUnion, exists_prop, Set.mem_Ioo] at hmem
    obtain ⟨s, ⟨hs0, hsa⟩, k, hk, hsk⟩ := hmem
    have hai : 0 < a i := ha i
    refine Set.mem_smul_set.2 ⟨(s / a i) • k, ?_, ?_⟩
    · refine hK.smul_mem_of_zero_mem h0 hk ⟨div_nonneg hs0.le hai.le, ?_⟩
      rw [div_le_one hai]
      exact hsa.le
    · rw [smul_smul, mul_div_cancel₀ s hai.ne']
      exact hsk
  exact two_pow_div_factorial_mul_covol_le_prod_mul_volumeReal Λ hK h0 hKs hKfin b hb ha hbK

/-! ## The non-strict gauge form, and the form in the paper's successive minima -/

/-- **Minkowski's second theorem, lower bound, non-strict gauge form.** The hypothesis
`gauge K (b i) ≤ a i` is turned into `gauge K (b i) < a i + δ` and `δ → 0`. -/
theorem two_pow_div_factorial_mul_covol_le_prod_gauge_le_mul_volumeReal
    (Λ : Lattice n) {K : Set (Space n)} (hK : Convex ℝ K) (h0 : (0 : Space n) ∈ K)
    (hKs : ∀ x ∈ K, -x ∈ K) (hKabs : Absorbent ℝ K) (hKfin : volume K ≠ ⊤)
    (b : Basis (Fin n) ℝ (Space n)) (hb : ∀ i, b i ∈ Λ.toSubmodule)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hgauge : ∀ i, gauge K (b i) ≤ a i) :
    2 ^ n / (n.factorial : ℝ) * Λ.covol ≤ (∏ i, a i) * volume.real K := by
  have hlim : Tendsto (fun δ : ℝ => ∏ i, (a i + δ)) (𝓝 0) (𝓝 (∏ i, a i)) := by
    have h2 : ∀ i : Fin n, Tendsto (fun δ : ℝ => a i + δ) (𝓝 0) (𝓝 (a i)) := fun i => by
      simpa using tendsto_const_nhds.add (tendsto_id : Tendsto (fun δ : ℝ => δ) (𝓝 0) (𝓝 0))
    simpa using tendsto_finsetProd _ (fun i (_ : i ∈ Finset.univ) => h2 i)
  have hlim2 : Tendsto (fun δ : ℝ => (∏ i, (a i + δ)) * volume.real K) (𝓝 0)
      (𝓝 ((∏ i, a i) * volume.real K)) := hlim.mul_const _
  have hlim' : Tendsto (fun δ : ℝ => (∏ i, (a i + δ)) * volume.real K) (𝓝[>] (0:ℝ))
      (𝓝 ((∏ i, a i) * volume.real K)) := hlim2.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ' : 0 < δ := hδ
  exact two_pow_div_factorial_mul_covol_le_prod_gauge_mul_volumeReal Λ hK h0 hKs hKabs hKfin b hb
    (fun i => by linarith [ha i]) (fun i => lt_of_le_of_lt (hgauge i) (by linarith))

/-- For `δ > 0` there are `i+1` independent lattice vectors of norm at most `λ_{i+1} + δ`: the
defining `sInf` of `Lattice.successiveMin` is approached from above. -/
theorem exists_linearIndependent_eucNorm_le_successiveMin_add (Λ : Lattice n) (i : Fin n) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ v : Fin (i.val + 1) → Space n, (∀ k, v k ∈ Λ.toSubmodule) ∧ LinearIndependent ℝ v ∧
      ∀ k, eucNorm (v k) ≤ Lattice.successiveMin Λ i + δ := by
  have hne := successiveMinSet_nonempty Λ i
  have hex : ∃ lam, lam ∈ successiveMinSet Λ i ∧ lam < Lattice.successiveMin Λ i + δ := by
    by_contra h
    push Not at h
    have h1 : Lattice.successiveMin Λ i + δ ≤ sInf (successiveMinSet Λ i) := le_csInf hne h
    rw [successiveMin_eq_sInf] at h1
    linarith
  obtain ⟨lam, ⟨v, hv, hli, hb⟩, hlt⟩ := hex
  exact ⟨v, hv, hli, fun k => (hb k).trans hlt.le⟩

/-- **A basis of `Λ`-vectors whose norms approach the successive minima.** For `δ > 0` there is a
real basis `b` of `ℝⁿ` with `b i ∈ Λ` and `|b i| ≤ λ_{i+1} + δ`. The proof is the flag argument:
the set `S i = {x ∈ Λ : |x| ≤ λ_{i+1} + δ}` spans a subspace of dimension at least `i + 1`, so one
can choose `b i ∈ S i` outside the span of `b 0, …, b (i-1)`. -/
theorem exists_basis_eucNorm_le_successiveMin_add (Λ : Lattice n) (hn : 0 < n) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ b : Basis (Fin n) ℝ (Space n), (∀ i, b i ∈ Λ.toSubmodule) ∧
      ∀ i, eucNorm (b i) ≤ Lattice.successiveMin Λ i + δ := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set lam : Fin n → ℝ := fun i => Lattice.successiveMin Λ i + δ with hlam
  set S : Fin n → Set (Space n) :=
    fun i => {x : Space n | x ∈ Λ.toSubmodule ∧ eucNorm x ≤ lam i} with hS
  have hdim : ∀ i, i.val + 1 ≤ finrank ℝ (Submodule.span ℝ (S i)) := by
    intro i
    obtain ⟨v, hvΛ, hvind, hvle⟩ := exists_linearIndependent_eucNorm_le_successiveMin_add Λ i hδ
    have hsub : Set.range v ⊆ S i := by
      rintro x ⟨k, rfl⟩
      exact ⟨hvΛ k, hvle k⟩
    calc i.val + 1 = finrank ℝ (Submodule.span ℝ (Set.range v)) := by
          rw [finrank_span_eq_card hvind, Fintype.card_fin]
      _ ≤ finrank ℝ (Submodule.span ℝ (S i)) := Submodule.finrank_mono (Submodule.span_mono hsub)
  have key : ∀ m : ℕ, ∀ hm : m ≤ n, ∃ u : Fin m → Space n,
      LinearIndependent ℝ u ∧
      ∀ i : Fin m, u i ∈ S ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ := by
    intro m
    induction m with
    | zero => intro hm; exact ⟨fun i => i.elim0, linearIndependent_empty_type, fun i => i.elim0⟩
    | succ m ih =>
      intro hm
      obtain ⟨u, hind, hmem⟩ := ih (Nat.le_of_succ_le hm)
      have hlt : m < n := hm
      have hdim' := hdim ⟨m, hlt⟩
      simp only [Fin.val_mk] at hdim'
      have hnot : ¬ S ⟨m, hlt⟩ ⊆ Submodule.span ℝ (Set.range u) := by
        intro hsub
        have h1 : Submodule.span ℝ (S ⟨m, hlt⟩) ≤ Submodule.span ℝ (Set.range u) := by
          refine le_trans (Submodule.span_mono hsub) ?_
          rw [Submodule.span_span]
        have h2 := Submodule.finrank_mono h1
        rw [finrank_span_eq_card hind, Fintype.card_fin] at h2
        omega
      obtain ⟨x, hxS, hxspan⟩ := Set.not_subset.1 hnot
      refine ⟨Fin.snoc u x, LinearIndependent.finSnoc hind hxspan, ?_⟩
      intro i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · rw [Fin.snoc_castSucc]
        exact hmem j
      · rw [Fin.snoc_last]
        exact hxS
  obtain ⟨u, huind, humem⟩ := key n le_rfl
  refine ⟨basisOfLinearIndependentOfCardEqFinrank huind (by simp), ?_, ?_⟩
  · intro i
    rw [coe_basisOfLinearIndependentOfCardEqFinrank huind (by simp)]
    exact (humem i).1
  · intro i
    rw [coe_basisOfLinearIndependentOfCardEqFinrank huind (by simp)]
    exact (humem i).2

/-- **Minkowski's second theorem, lower bound, in the successive minima of the paper.**
`2ⁿ / n! · det Λ ≤ (λ₀ ⋯ λₙ₋₁) · Bₙ` for the Euclidean unit ball, `Lattice.successiveMin`.
Together with the upper bound this is Minkowski's second theorem for the ball in the shape in which
§2 uses it. -/
theorem two_pow_div_factorial_mul_covol_le_prod_successiveMin_mul_unitBallVolume (Λ : Lattice n) :
    2 ^ n / (n.factorial : ℝ) * Λ.covol ≤
      (∏ i, Lattice.successiveMin Λ i) * unitBallVolume n := by
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0
    have h := two_pow_div_factorial_mul_covol_le_prod_mul_unitBallVolume (n := 0) Λ
      (Basis.empty (Space 0)) (fun i => i.elim0) (a := fun i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0)
    simpa using h
  have key : ∀ δ : ℝ, 0 < δ → 2 ^ n / (n.factorial : ℝ) * Λ.covol ≤
      (∏ i, (Lattice.successiveMin Λ i + δ)) * unitBallVolume n := by
    intro δ hδ
    obtain ⟨b, hb, hbn⟩ := exists_basis_eucNorm_le_successiveMin_add Λ hn hδ
    exact two_pow_div_factorial_mul_covol_le_prod_mul_unitBallVolume Λ b hb
      (fun i => by linarith [successiveMin_nonneg Λ i]) hbn
  have hlim : Tendsto (fun δ : ℝ => ∏ i, (Lattice.successiveMin Λ i + δ)) (𝓝 0)
      (𝓝 (∏ i, Lattice.successiveMin Λ i)) := by
    have h2 : ∀ i : Fin n, Tendsto (fun δ : ℝ => Lattice.successiveMin Λ i + δ) (𝓝 0)
        (𝓝 (Lattice.successiveMin Λ i)) := fun i => by
      simpa using tendsto_const_nhds.add (tendsto_id : Tendsto (fun δ : ℝ => δ) (𝓝 0) (𝓝 0))
    simpa using tendsto_finsetProd _ (fun i (_ : i ∈ Finset.univ) => h2 i)
  have hlim2 : Tendsto (fun δ : ℝ => (∏ i, (Lattice.successiveMin Λ i + δ)) * unitBallVolume n)
      (𝓝 0) (𝓝 ((∏ i, Lattice.successiveMin Λ i) * unitBallVolume n)) := hlim.mul_const _
  have hlim' : Tendsto (fun δ : ℝ => (∏ i, (Lattice.successiveMin Λ i + δ)) * unitBallVolume n)
      (𝓝[>] (0:ℝ)) (𝓝 ((∏ i, Lattice.successiveMin Λ i) * unitBallVolume n)) :=
    hlim2.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact key δ hδ

/-- **Minkowski's second theorem, lower bound, from an independent family and the gauge.** This is
the form in which the theorem composes with an attainment result for the successive minima: if
`v 0, …, v (n-1)` are independent lattice vectors with `gauge K (v i) ≤ a i`, then
`2ⁿ/n! · det Λ ≤ (a 0 ⋯ a (n-1)) · vol K`. No basis has to be produced from `v` by hand. -/
theorem two_pow_div_factorial_mul_covol_le_prod_gauge_le_mul_volumeReal_of_linearIndependent
    (Λ : Lattice n) {K : Set (Space n)} (hK : Convex ℝ K) (h0 : (0 : Space n) ∈ K)
    (hKs : ∀ x ∈ K, -x ∈ K) (hKabs : Absorbent ℝ K) (hKfin : volume K ≠ ⊤)
    {v : Fin n → Space n} (hv : ∀ i, v i ∈ Λ.toSubmodule) (hind : LinearIndependent ℝ v)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hgauge : ∀ i, gauge K (v i) ≤ a i) :
    2 ^ n / (n.factorial : ℝ) * Λ.covol ≤ (∏ i, a i) * volume.real K := by
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0
    exact two_pow_div_factorial_mul_covol_le_prod_gauge_le_mul_volumeReal (n := 0) Λ hK h0 hKs hKabs
      hKfin (Basis.empty (Space 0)) (fun i => i.elim0) ha (fun i => i.elim0)
  · haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let b : Basis (Fin n) ℝ (Space n) :=
      basisOfLinearIndependentOfCardEqFinrank hind (by simp)
    have hbval : ⇑b = v := coe_basisOfLinearIndependentOfCardEqFinrank hind _
    exact two_pow_div_factorial_mul_covol_le_prod_gauge_le_mul_volumeReal Λ hK h0 hKs hKabs hKfin
      b (fun i => by rw [hbval]; exact hv i) ha (fun i => by rw [hbval]; exact hgauge i)

/-- **Minkowski's second theorem, lower bound for the Euclidean ball, from an independent family.**
If `v 0, …, v (n-1)` are independent lattice vectors with `|v i| ≤ a i`, then
`2ⁿ/n! · det Λ ≤ (a 0 ⋯ a (n-1)) · Bₙ`. -/
theorem two_pow_div_factorial_mul_covol_le_prod_mul_unitBallVolume_of_linearIndependent
    (Λ : Lattice n) {v : Fin n → Space n} (hv : ∀ i, v i ∈ Λ.toSubmodule)
    (hind : LinearIndependent ℝ v) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (hva : ∀ i, eucNorm (v i) ≤ a i) :
    2 ^ n / (n.factorial : ℝ) * Λ.covol ≤ (∏ i, a i) * unitBallVolume n := by
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0
    exact two_pow_div_factorial_mul_covol_le_prod_mul_unitBallVolume (n := 0) Λ
      (Basis.empty (Space 0)) (fun i => i.elim0) ha (fun i => i.elim0)
  · haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let b : Basis (Fin n) ℝ (Space n) :=
      basisOfLinearIndependentOfCardEqFinrank hind (by simp)
    have hbval : ⇑b = v := coe_basisOfLinearIndependentOfCardEqFinrank hind _
    exact two_pow_div_factorial_mul_covol_le_prod_mul_unitBallVolume Λ b
      (fun i => by rw [hbval]; exact hv i) ha (fun i => by rw [hbval]; exact hva i)

end CountingOMinimal.MinkowskiSecondLower

/-! ## Axiom audit -/

#print axioms CountingOMinimal.MinkowskiSecondLower.volume_crosspolytope
#print axioms CountingOMinimal.MinkowskiSecondLower.volume_real_crosspolytope
#print axioms CountingOMinimal.MinkowskiSecondLower.weighted_crosspolytope_eq_image
#print axioms CountingOMinimal.MinkowskiSecondLower.volume_weighted_crosspolytope
#print axioms CountingOMinimal.MinkowskiSecondLower.volume_real_weighted_crosspolytope
#print axioms CountingOMinimal.MinkowskiSecondLower.volume_real_image_linearEquiv
#print axioms CountingOMinimal.MinkowskiSecondLower.fundamentalDomain_eq_equivFun_image
#print axioms CountingOMinimal.MinkowskiSecondLower.volume_real_pi_Ico_one
#print axioms CountingOMinimal.MinkowskiSecondLower.volume_real_fundamentalDomain_eq_abs_det
#print axioms CountingOMinimal.MinkowskiSecondLower.volume_real_weighted_crosspolytope_basis
#print axioms CountingOMinimal.MinkowskiSecondLower.covol_le_volume_real_fundamentalDomain
#print axioms CountingOMinimal.MinkowskiSecondLower.convex_sum_mem_of_sum_le_one
#print axioms CountingOMinimal.MinkowskiSecondLower.convex_sum_mem_of_sum_abs_le_one
#print axioms CountingOMinimal.MinkowskiSecondLower.weighted_crosspolytope_subset
#print axioms CountingOMinimal.MinkowskiSecondLower.two_pow_div_factorial_mul_covol_le_prod_mul_volumeReal
#print axioms CountingOMinimal.MinkowskiSecondLower.eucNorm_smul_lower
#print axioms CountingOMinimal.MinkowskiSecondLower.eucNorm_neg_lower
#print axioms CountingOMinimal.MinkowskiSecondLower.eucNorm_add_le_lower
#print axioms CountingOMinimal.MinkowskiSecondLower.convex_eucBall
#print axioms CountingOMinimal.MinkowskiSecondLower.volume_unitBall_ne_top
#print axioms CountingOMinimal.MinkowskiSecondLower.two_pow_div_factorial_mul_covol_le_prod_mul_unitBallVolume
#print axioms CountingOMinimal.MinkowskiSecondLower.two_pow_div_factorial_mul_covol_le_prod_gauge_mul_volumeReal
#print axioms CountingOMinimal.MinkowskiSecondLower.two_pow_div_factorial_mul_covol_le_prod_gauge_le_mul_volumeReal
#print axioms CountingOMinimal.MinkowskiSecondLower.exists_linearIndependent_eucNorm_le_successiveMin_add
#print axioms CountingOMinimal.MinkowskiSecondLower.exists_basis_eucNorm_le_successiveMin_add
#print axioms CountingOMinimal.MinkowskiSecondLower.two_pow_div_factorial_mul_covol_le_prod_successiveMin_mul_unitBallVolume
#print axioms CountingOMinimal.MinkowskiSecondLower.two_pow_div_factorial_mul_covol_le_prod_gauge_le_mul_volumeReal_of_linearIndependent
#print axioms CountingOMinimal.MinkowskiSecondLower.two_pow_div_factorial_mul_covol_le_prod_mul_unitBallVolume_of_linearIndependent
