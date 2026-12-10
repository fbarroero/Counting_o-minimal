/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: finite Hausdorff measure from a covering (metric-entropy) exponent

Paper context: §5, Proposition 5.6 — a third route to the missing clause `H n d A ≠ ⊤`.

`HasCoveringExponent A c d` says: for every (small) radius `ε > 0`, the set `A` can be covered by at
most `c · ε^{-d}` sets of diameter `≤ ε`.  This is the metric-entropy form of `d`-dimensionality, and
this file proves that it implies finite `d`-dimensional Hausdorff measure, **with explicit constants
and no measurability hypothesis**:

* `hausdorffMeasure_le_of_hasCoveringExponent`, `hausdorffMeasure_ne_top_of_hasCoveringExponent` —
  `μH[d] A ≤ 2^d · c`, by taking minimal covers at radii `(k+1)⁻¹` and summing;
* `H_ne_top_of_hasCoveringExponent_toLp` and the `Space n` versions — the same for the paper's `H n d`;
* `coveringNumber_image_lipschitz_le`, `HasCoveringExponent.image_lipschitz`,
  `.image_lipschitzOn` — the exponent transports through Lipschitz maps with constant `K^d · c`, so a
  finite cover of an ambient set by Lipschitz images propagates entropy bounds;
* `hasCoveringExponent_unitInterval`, `hasCoveringExponent_Icc`,
  `exists_hasCoveringExponent_one_of_isBounded` — the base case: every bounded subset of `ℝ` has
  covering exponent `1`.

So an alternative sufficient condition for the missing finiteness clause is: an entropy bound
`N(A, ε) ≤ C ε^{-d}` holding at all small scales, for every bounded definable `A` of dimension `d`.

Provenance: swarm `smxg1v05h`, member m7; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.Measure
import Mathlib.Topology.MetricSpace.CoveringExponent

/-!
# Hausdorff finiteness from bounded metric covering exponent

This file develops a sufficient condition for clause (T) of Proposition 5.6: bounded
`d`-dimensional covering exponent implies finite `d`-dimensional Hausdorff measure.  It
contains no definability or cell-decomposition claim.

Main results:

* `MeasureTheory.hausdorffMeasure_le_of_finite_cover_cost`: finite covers with diameters
  tending to zero and eventually uniformly bounded diameter `d`-cost bound `μH[d]`.
* `MeasureTheory.hausdorffMeasure_le_of_hasCoveringExponent`: the explicit bound
  `μH[d] A ≤ 2^d * c` when `Metric.HasCoveringExponent A c d`, `0 < d`, `c ≠ ⊤`.
* `CountingOMinimal.H_ne_top_of_hasCoveringExponent_toLp`: the same finiteness result for
  the project's normalized and transported measure `H`.
* `Metric.HasCoveringExponent.image_lipschitz` and `.image_lipschitzOn`: transport of
  covering exponent through global and on-set Lipschitz maps, with constants `K^d * c`.
* `CountingOMinimal.H_ne_top_of_lipschitzOnWith_image_of_hasCoveringExponent`: the
  rectification-shaped adapter for `LipschitzOnWith` images in arbitrary source and target
  dimensions.  It enlarges the transported constant to `max KE 1`, so there is no
  artificial nonzero or positive-ambient-dimension hypothesis.
* `Metric.coveringNumber_unitInterval_le`, `Metric.hasCoveringExponent_unitInterval`,
  `Metric.hasCoveringExponent_Icc`, and
  `Metric.exists_hasCoveringExponent_one_of_isBounded`: unconditional one-dimensional
  Euclidean inputs.  Every bounded subset of `ℝ` has covering exponent one with a finite
  constant.

The remaining geometric input for (T), namely bounded covering exponent at the intrinsic
dimension for bounded definable sets (or for enough definable cells), is *not* proved here.
Nor is a higher-dimensional bounded-domain entropy theorem proved here.
-/

open Filter Function Set Metric
open scoped ENNReal NNReal Topology MeasureTheory

namespace MeasureTheory

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A sequence of finite covers with diameters tending to zero and eventually uniformly bounded
`d`-dimensional diameter cost bounds Hausdorff measure by the same constant. -/
theorem hausdorffMeasure_le_of_finite_cover_cost
    {d : ℝ} (A : Set X) {ι : ℕ → Type*} [∀ k, Fintype (ι k)]
    (r : ℕ → ℝ≥0∞) (hr : Tendsto r atTop (𝓝 0))
    (t : ∀ k, ι k → Set X)
    (ht : ∀ᶠ k in atTop, ∀ i, ediam (t k i) ≤ r k)
    (hA : ∀ᶠ k in atTop, A ⊆ ⋃ i, t k i)
    {C : ℝ≥0∞} (hC : ∀ᶠ k in atTop, ∑ i, ediam (t k i) ^ d ≤ C) :
    μH[d] A ≤ C := by
  refine (Measure.hausdorffMeasure_le_liminf_sum d A r hr t ht hA).trans ?_
  exact liminf_le_of_frequently_le' hC.frequently

/-- Finite `d`-dimensional Hausdorff measure from finite covers of eventually uniformly bounded
`d`-dimensional diameter cost. -/
theorem hausdorffMeasure_ne_top_of_finite_cover_cost
    {d : ℝ} (A : Set X) {ι : ℕ → Type*} [∀ k, Fintype (ι k)]
    (r : ℕ → ℝ≥0∞) (hr : Tendsto r atTop (𝓝 0))
    (t : ∀ k, ι k → Set X)
    (ht : ∀ᶠ k in atTop, ∀ i, ediam (t k i) ≤ r k)
    (hA : ∀ᶠ k in atTop, A ⊆ ⋃ i, t k i)
    {C : ℝ≥0∞} (hC : ∀ᶠ k in atTop, ∑ i, ediam (t k i) ^ d ≤ C) (hCtop : C ≠ ⊤) :
    μH[d] A ≠ ⊤ :=
  ne_top_of_le_ne_top hCtop (hausdorffMeasure_le_of_finite_cover_cost A r hr t ht hA hC)

end MeasureTheory

namespace Metric

variable {X : Type*} [PseudoEMetricSpace X] {A : Set X} {c : ℝ≥0∞} {d : ℝ}

/-- At scales covered by `HasCoveringExponent`, the covering number multiplied by
`ε^d` is bounded by the covering-exponent constant. -/
theorem coveringNumber_mul_rpow_le (h : HasCoveringExponent A c d)
    {ε : ℝ≥0} (hε : ε ≠ 0) (hεA : (ε : ℝ≥0∞) ≤ ediam A) :
    (coveringNumber ε A : ℝ≥0∞) * (ε : ℝ≥0∞) ^ d ≤ c := by
  calc
    (coveringNumber ε A : ℝ≥0∞) * (ε : ℝ≥0∞) ^ d
        ≤ (c * (ε : ℝ≥0∞)⁻¹ ^ d) * (ε : ℝ≥0∞) ^ d :=
      by gcongr; exact h.coveringNumber_le ε hεA
    _ = c * ((ε : ℝ≥0∞) ^ d)⁻¹ * (ε : ℝ≥0∞) ^ d := by
      rw [ENNReal.inv_rpow]
    _ = c := by
      have hε0 : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hε
      have hεtop : (ε : ℝ≥0∞) ≠ ⊤ := by simp
      rw [mul_assoc, ENNReal.inv_mul_cancel
        (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hε0) hεtop).ne'
        (ENNReal.rpow_ne_top_of_ne_zero hε0 hεtop), mul_one]

end Metric

namespace Metric

variable {X : Type*} [PseudoEMetricSpace X] {A : Set X} {c : ℝ≥0∞} {d : ℝ}

/-- The minimal closed-ball cover at scale `ε` has `d`-dimensional diameter cost at most
`2^d * c`. -/
theorem sum_ediam_closedEBall_minimalCover_rpow_le
    (h : HasCoveringExponent A c d) (hd : 0 ≤ d) (hc : c ≠ ⊤)
    {ε : ℝ≥0} (hε : ε ≠ 0) (hεA : (ε : ℝ≥0∞) ≤ ediam A) :
    ∑ x ∈ (finite_minimalCover (ε := ε) (A := A)).toFinset,
        ediam (closedEBall x (ε : ℝ≥0∞)) ^ d ≤ (2 : ℝ≥0∞) ^ d * c := by
  classical
  let s := (finite_minimalCover (ε := ε) (A := A)).toFinset
  have hNtop : coveringNumber ε A ≠ ⊤ := h.coveringNumber_ne_top hε hc hd
  have hcard : (s.card : ℝ≥0∞) = (coveringNumber ε A : ℝ≥0∞) := by
    dsimp [s]
    rw [← encard_minimalCover hNtop, finite_minimalCover.encard_eq_coe_toFinset_card]
    simp
  calc
    ∑ x ∈ s, ediam (closedEBall x (ε : ℝ≥0∞)) ^ d
        ≤ ∑ _x ∈ s, (2 * (ε : ℝ≥0∞)) ^ d := by
      exact Finset.sum_le_sum fun _ _ => ENNReal.rpow_le_rpow ediam_closedEBall_le hd
    _ = (coveringNumber ε A : ℝ≥0∞) * (2 * (ε : ℝ≥0∞)) ^ d := by
      simp only [Finset.sum_const, nsmul_eq_mul, hcard]
    _ = (2 : ℝ≥0∞) ^ d * ((coveringNumber ε A : ℝ≥0∞) * (ε : ℝ≥0∞) ^ d) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hd]
      ac_rfl
    _ ≤ (2 : ℝ≥0∞) ^ d * c := by
      gcongr
      exact coveringNumber_mul_rpow_le h hε hεA

end Metric

namespace MeasureTheory

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Bounded covering exponent `d` gives an explicit upper bound for `d`-dimensional
Hausdorff measure. -/
theorem hausdorffMeasure_le_of_hasCoveringExponent
    {A : Set X} {c : ℝ≥0∞} {d : ℝ}
    (h : Metric.HasCoveringExponent A c d) (hd : 0 < d) (hc : c ≠ ⊤) :
    μH[d] A ≤ (2 : ℝ≥0∞) ^ d * c := by
  classical
  by_cases hA0 : Metric.ediam A = 0
  · have hsub : A.Subsingleton := Metric.ediam_eq_zero_iff.mp hA0
    rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hAx : A = {x} := (subsingleton_iff_singleton hx).1 hsub
      rw [hAx]
      letI := Measure.nullSingletonClass_hausdorff X hd
      simp
  · have hApos : 0 < Metric.ediam A := pos_iff_ne_zero.mpr hA0
    let ε : ℕ → ℝ≥0 := fun k => ((k + 1 : ℕ) : ℝ≥0)⁻¹
    have hεcast (k : ℕ) : (ε k : ℝ≥0∞) = ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      dsimp [ε]
      rw [ENNReal.coe_inv (by simp : (((k + 1 : ℕ) : ℝ≥0)) ≠ 0)]
      simp
    have hε0 {k : ℕ} : ε k ≠ 0 := by simp [ε]
    letI (k : ℕ) : Fintype (Metric.minimalCover (ε k) A) :=
      Metric.finite_minimalCover.fintype
    have hr : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    have hεA : ∀ᶠ k in atTop, (ε k : ℝ≥0∞) ≤ Metric.ediam A := by
      filter_upwards [hr.eventually (gt_mem_nhds hApos)] with k hk
      rw [hεcast]
      exact hk.le
    apply hausdorffMeasure_le_of_finite_cover_cost A
      (fun k => 2 * ((k + 1 : ℕ) : ℝ≥0∞)⁻¹)
      (by
        simpa using ENNReal.Tendsto.const_mul hr (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ⊤)))
      (fun k (x : Metric.minimalCover (ε k) A) =>
        Metric.closedEBall (x : X) (ε k : ℝ≥0∞))
    · exact Eventually.of_forall fun k i => by
        simpa [hεcast] using
          (Metric.ediam_closedEBall_le (x := (i : X)) (r := (ε k : ℝ≥0∞)))
    · refine Eventually.of_forall (fun k => ?_)
      have hNtop : Metric.coveringNumber (ε k) A ≠ ⊤ :=
        h.coveringNumber_ne_top (hε0 (k := k)) hc hd.le
      have hcov := Metric.isCover_minimalCover hNtop
      rw [Metric.isCover_iff_subset_iUnion_closedEBall] at hcov
      rw [Set.iUnion_coe_set]
      simpa only [hεcast] using hcov
    · filter_upwards [hεA] with k hεk
      have hbound := Metric.sum_ediam_closedEBall_minimalCover_rpow_le h hd.le hc hε0 hεk
      have hmem : ∀ x : X,
          x ∈ (Metric.finite_minimalCover (ε := ε k) (A := A)).toFinset ↔
            x ∈ Metric.minimalCover (ε k) A := fun x => by simp
      rw [Finset.sum_subtype _ hmem
        (fun x => Metric.ediam (Metric.closedEBall x (ε k : ℝ≥0∞)) ^ d)] at hbound
      exact hbound

end MeasureTheory

namespace MeasureTheory

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Finiteness of Hausdorff measure from bounded covering exponent. -/
theorem hausdorffMeasure_ne_top_of_hasCoveringExponent
    {A : Set X} {c : ℝ≥0∞} {d : ℝ}
    (h : Metric.HasCoveringExponent A c d) (hd : 0 < d) (hc : c ≠ ⊤) :
    μH[d] A ≠ ⊤ :=
  ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hd.le (by simp)) hc)
    (hausdorffMeasure_le_of_hasCoveringExponent h hd hc)

end MeasureTheory

namespace CountingOMinimal

open MeasureTheory

/-- **Entropy sufficient condition for (T).** If the Euclidean image of a bounded set has
bounded covering exponent `d`, then its project Hausdorff measure `H n d` is finite. -/
theorem H_ne_top_of_hasCoveringExponent_toLp
    {n d : ℕ} {A : Set (Space n)} {c : ℝ≥0∞}
    (h : Metric.HasCoveringExponent (WithLp.toLp 2 '' A : Set (EuclideanSpace ℝ (Fin n)))
      c (d : ℝ))
    (hd : 0 < d) (hc : c ≠ ⊤) : H n d A ≠ ⊤ := by
  rw [H_apply, MeasureTheory.Measure.euclideanHausdorffMeasure_def,
    smul_apply, ENNReal.smul_def]
  exact ENNReal.mul_ne_top (by simp)
    (MeasureTheory.hausdorffMeasure_ne_top_of_hasCoveringExponent h (by exact_mod_cast hd) hc)

#print axioms MeasureTheory.hausdorffMeasure_le_of_finite_cover_cost
#print axioms MeasureTheory.hausdorffMeasure_ne_top_of_finite_cover_cost
#print axioms Metric.coveringNumber_mul_rpow_le
#print axioms Metric.sum_ediam_closedEBall_minimalCover_rpow_le
#print axioms MeasureTheory.hausdorffMeasure_le_of_hasCoveringExponent
#print axioms MeasureTheory.hausdorffMeasure_ne_top_of_hasCoveringExponent
#print axioms CountingOMinimal.H_ne_top_of_hasCoveringExponent_toLp

end CountingOMinimal

namespace Metric

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
variable {A : Set X} {K : ℝ≥0} {f : X → Y}

/-- An `ε/K`-cover pulls forward to an `ε`-cover under a `K`-Lipschitz map. -/
theorem coveringNumber_image_lipschitz_le (hf : LipschitzWith K f) (hK : K ≠ 0)
    (ε : ℝ≥0) :
    coveringNumber ε (f '' A) ≤ coveringNumber (K⁻¹ * ε) A := by
  classical
  by_cases hN : coveringNumber (K⁻¹ * ε) A = ⊤
  · rw [hN]
    exact le_top
  · have hcov := (isCover_minimalCover hN).image_lipschitz hf
    have hradius : K * (K⁻¹ * ε) = ε := by
      rw [← mul_assoc, mul_inv_cancel₀ hK, one_mul]
    rw [hradius] at hcov
    calc
      coveringNumber ε (f '' A) ≤ (f '' minimalCover (K⁻¹ * ε) A).encard :=
        hcov.coveringNumber_le_encard (Set.image_mono minimalCover_subset)
      _ ≤ (minimalCover (K⁻¹ * ε) A).encard := encard_image_le _ _
      _ = coveringNumber (K⁻¹ * ε) A := encard_minimalCover hN

end Metric

namespace Metric

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
variable {A : Set X} {c : ℝ≥0∞} {d : ℝ} {K : ℝ≥0} {f : X → Y}

/-- Covering exponent is preserved by Lipschitz images, with the expected scaling of the
constant. -/
theorem HasCoveringExponent.image_lipschitz
    (h : HasCoveringExponent A c d) (hf : LipschitzWith K f) (hK : K ≠ 0) (hd : 0 ≤ d) :
    HasCoveringExponent (f '' A) ((K : ℝ≥0∞) ^ d * c) d where
  ediam_lt_top := (hf.ediam_image_le A).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top h.ediam_lt_top)
  coveringNumber_le ε hε := by
    have hK0 : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast hK
    have hKtop : (K : ℝ≥0∞) ≠ ⊤ := by simp
    have hδcast : ((K⁻¹ * ε : ℝ≥0) : ℝ≥0∞) =
        (K : ℝ≥0∞)⁻¹ * (ε : ℝ≥0∞) := by
      rw [ENNReal.coe_mul, ENNReal.coe_inv hK]
    have hδA : ((K⁻¹ * ε : ℝ≥0) : ℝ≥0∞) ≤ ediam A := by
      calc
        ((K⁻¹ * ε : ℝ≥0) : ℝ≥0∞) = (K : ℝ≥0∞)⁻¹ * (ε : ℝ≥0∞) := hδcast
        _ ≤ (K : ℝ≥0∞)⁻¹ * ediam (f '' A) := by gcongr
        _ ≤ (K : ℝ≥0∞)⁻¹ * ((K : ℝ≥0∞) * ediam A) := by
          gcongr
          exact hf.ediam_image_le A
        _ = ediam A := ENNReal.inv_mul_cancel_left hK0 hKtop
    calc
      (coveringNumber ε (f '' A) : ℝ≥0∞) ≤ (coveringNumber (K⁻¹ * ε) A : ℝ≥0∞) := by
        exact_mod_cast coveringNumber_image_lipschitz_le hf hK ε
      _ ≤ c * ((K⁻¹ * ε : ℝ≥0) : ℝ≥0∞)⁻¹ ^ d := h.coveringNumber_le _ hδA
      _ = ((K : ℝ≥0∞) ^ d * c) * (ε : ℝ≥0∞)⁻¹ ^ d := by
        rw [hδcast, ENNReal.mul_inv
          (Or.inl (ENNReal.inv_ne_zero.mpr hKtop))
          (Or.inl (ENNReal.inv_ne_top.mpr hK0)), inv_inv,
          ENNReal.mul_rpow_of_nonneg _ _ hd]
        ac_rfl

#print axioms Metric.coveringNumber_image_lipschitz_le
#print axioms Metric.HasCoveringExponent.image_lipschitz

end Metric

namespace Metric

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
variable {A : Set X} {c : ℝ≥0∞} {d : ℝ} {K : ℝ≥0} {f : X → Y}

/-- On-set Lipschitz maps control the diameter of the image. -/
theorem ediam_image_lipschitzOn_le (hf : LipschitzOnWith K f A) :
    ediam (f '' A) ≤ (K : ℝ≥0∞) * ediam A := by
  apply ediam_le
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  calc
    edist (f x) (f y) ≤ (K : ℝ≥0∞) * edist x y := hf hx hy
    _ ≤ (K : ℝ≥0∞) * ediam A := by
      gcongr
      exact edist_le_ediam_of_mem hx hy

/-- On-set Lipschitz form of `coveringNumber_image_lipschitz_le`. -/
theorem coveringNumber_image_lipschitzOn_le (hf : LipschitzOnWith K f A) (hK : K ≠ 0)
    (ε : ℝ≥0) :
    coveringNumber ε (f '' A) ≤ coveringNumber (K⁻¹ * ε) A := by
  classical
  by_cases hN : coveringNumber (K⁻¹ * ε) A = ⊤
  · rw [hN]
    exact le_top
  · have hcov : IsCover (K * (K⁻¹ * ε)) (f '' A)
        (f '' minimalCover (K⁻¹ * ε) A) := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, hz, hxz⟩ := isCover_minimalCover hN hx
      change edist x z ≤ ((K⁻¹ * ε : ℝ≥0) : ℝ≥0∞) at hxz
      refine ⟨f z, ⟨z, hz, rfl⟩, ?_⟩
      calc
        edist (f x) (f z) ≤ (K : ℝ≥0∞) * edist x z := hf hx (minimalCover_subset hz)
        _ ≤ (K : ℝ≥0∞) * ((K⁻¹ * ε : ℝ≥0) : ℝ≥0∞) := by gcongr
    have hradius : K * (K⁻¹ * ε) = ε := by
      rw [← mul_assoc, mul_inv_cancel₀ hK, one_mul]
    rw [hradius] at hcov
    calc
      coveringNumber ε (f '' A) ≤ (f '' minimalCover (K⁻¹ * ε) A).encard :=
        hcov.coveringNumber_le_encard (Set.image_mono minimalCover_subset)
      _ ≤ (minimalCover (K⁻¹ * ε) A).encard := encard_image_le _ _
      _ = coveringNumber (K⁻¹ * ε) A := encard_minimalCover hN

/-- Covering exponent transports through a map that is Lipschitz only on the source set. -/
theorem HasCoveringExponent.image_lipschitzOn
    (h : HasCoveringExponent A c d) (hf : LipschitzOnWith K f A) (hK : K ≠ 0) (hd : 0 ≤ d) :
    HasCoveringExponent (f '' A) ((K : ℝ≥0∞) ^ d * c) d where
  ediam_lt_top := (ediam_image_lipschitzOn_le hf).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top h.ediam_lt_top)
  coveringNumber_le ε hε := by
    have hK0 : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast hK
    have hKtop : (K : ℝ≥0∞) ≠ ⊤ := by simp
    have hδcast : ((K⁻¹ * ε : ℝ≥0) : ℝ≥0∞) =
        (K : ℝ≥0∞)⁻¹ * (ε : ℝ≥0∞) := by
      rw [ENNReal.coe_mul, ENNReal.coe_inv hK]
    have hδA : ((K⁻¹ * ε : ℝ≥0) : ℝ≥0∞) ≤ ediam A := by
      calc
        ((K⁻¹ * ε : ℝ≥0) : ℝ≥0∞) = (K : ℝ≥0∞)⁻¹ * (ε : ℝ≥0∞) := hδcast
        _ ≤ (K : ℝ≥0∞)⁻¹ * ediam (f '' A) := by gcongr
        _ ≤ (K : ℝ≥0∞)⁻¹ * ((K : ℝ≥0∞) * ediam A) := by
          gcongr
          exact ediam_image_lipschitzOn_le hf
        _ = ediam A := ENNReal.inv_mul_cancel_left hK0 hKtop
    calc
      (coveringNumber ε (f '' A) : ℝ≥0∞) ≤ (coveringNumber (K⁻¹ * ε) A : ℝ≥0∞) := by
        exact_mod_cast coveringNumber_image_lipschitzOn_le hf hK ε
      _ ≤ c * ((K⁻¹ * ε : ℝ≥0) : ℝ≥0∞)⁻¹ ^ d := h.coveringNumber_le _ hδA
      _ = ((K : ℝ≥0∞) ^ d * c) * (ε : ℝ≥0∞)⁻¹ ^ d := by
        rw [hδcast, ENNReal.mul_inv
          (Or.inl (ENNReal.inv_ne_zero.mpr hKtop))
          (Or.inl (ENNReal.inv_ne_top.mpr hK0)), inv_inv,
          ENNReal.mul_rpow_of_nonneg _ _ hd]
        ac_rfl

#print axioms Metric.coveringNumber_image_lipschitzOn_le
#print axioms Metric.HasCoveringExponent.image_lipschitzOn

end Metric

namespace CountingOMinimal

/-- Finite project Hausdorff measure for an on-set Lipschitz image of a set with bounded
covering exponent. The transported Lipschitz constant is enlarged to `max KE 1`, so no
nonvanishing or positive-ambient-dimension hypothesis is needed. -/
theorem H_ne_top_of_lipschitzOnWith_image_of_hasCoveringExponent
    {m n j : ℕ} {B : Set (Space m)} {f : Space m → Space n} {K : ℝ≥0} {c : ℝ≥0∞}
    (h : Metric.HasCoveringExponent (WithLp.toLp 2 '' B : Set (EuclideanSpace ℝ (Fin m)))
      c (j : ℝ))
    (hf : LipschitzOnWith K f B) (hj : 0 < j) (hc : c ≠ ⊤) :
    H n j (f '' B) ≠ ⊤ := by
  let eDom := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)
  let eCod := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  let BE : Set (EuclideanSpace ℝ (Fin m)) := eDom.symm '' B
  change Metric.HasCoveringExponent BE c (j : ℝ) at h
  let fE : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) :=
    fun x => eCod.symm (f (eDom x))
  let KE : ℝ≥0 := ‖(eCod.symm : Space n →L[ℝ] EuclideanSpace ℝ (Fin n))‖₊ *
    (K * ‖(eDom : EuclideanSpace ℝ (Fin m) →L[ℝ] Space m)‖₊)
  have hmaps : MapsTo eDom BE B := by
    rintro x ⟨b, hb, rfl⟩
    simpa [BE] using hb
  have hfcomp : LipschitzOnWith
      (K * ‖(eDom : EuclideanSpace ℝ (Fin m) →L[ℝ] Space m)‖₊) (f ∘ eDom) BE :=
    hf.comp eDom.lipschitzWith.lipschitzOnWith hmaps
  have hfE : LipschitzOnWith KE fE BE := by
    exact eCod.symm.lipschitzWith.comp_lipschitzOnWith hfcomp
  have hKE : max KE 1 ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right KE 1))
  have himage : (WithLp.toLp 2 '' (f '' B) : Set (EuclideanSpace ℝ (Fin n))) =
      fE '' BE := by
    simp only [BE, fE, Set.image_image]
    congr 1
  rw [H_apply, himage, MeasureTheory.Measure.euclideanHausdorffMeasure_def,
    smul_apply, ENNReal.smul_def]
  apply ENNReal.mul_ne_top (by simp)
  apply MeasureTheory.hausdorffMeasure_ne_top_of_hasCoveringExponent
    (h.image_lipschitzOn (hfE.weaken (le_max_left KE 1)) hKE (by positivity))
    (by exact_mod_cast hj)
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simp)) hc

#print axioms CountingOMinimal.H_ne_top_of_lipschitzOnWith_image_of_hasCoveringExponent

end CountingOMinimal

namespace Metric

/-- The closed unit interval. -/
def unitInterval : Set ℝ := Set.Icc 0 1

/-- An explicit covering-number bound for the unit interval by `N + 1` grid points,
where `N = ceil(1/ε)`. -/
theorem coveringNumber_unitInterval_le (ε : ℝ≥0) (hε : ε ≠ 0) :
    coveringNumber ε unitInterval ≤ ((Nat.ceil ((ε : ℝ)⁻¹) + 1 : ℕ) : ℕ∞) := by
  classical
  have hεpos : (0 : ℝ) < ε := by exact_mod_cast (pos_iff_ne_zero.mpr hε)
  let N : ℕ := Nat.ceil ((ε : ℝ)⁻¹)
  have hN : 0 < N := by
    dsimp [N]
    exact Nat.ceil_pos.mpr (inv_pos.mpr hεpos)
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hstep : 1 / (N : ℝ) ≤ (ε : ℝ) := by
    have hceil : (ε : ℝ)⁻¹ ≤ (N : ℝ) := by
      dsimp [N]
      exact Nat.le_ceil _
    have hprod : 1 ≤ (ε : ℝ) * (N : ℝ) := by
      calc
        1 = (ε : ℝ) * (ε : ℝ)⁻¹ := by field_simp
        _ ≤ (ε : ℝ) * (N : ℝ) := by gcongr
    exact (div_le_iff₀ hNreal).2 (by simpa [mul_comm] using hprod)
  let C : Set ℝ := Set.range (fun k : Fin (N + 1) => (k.val : ℝ) / (N : ℝ))
  have hCsub : C ⊆ unitInterval := by
    rintro _ ⟨k, rfl⟩
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) hNreal.le
    · apply (div_le_one hNreal).2
      exact_mod_cast (Nat.le_of_lt_succ k.isLt)
  have hcover : IsCover ε unitInterval C := by
    intro x hx
    change x ∈ Set.Icc (0 : ℝ) 1 at hx
    let k : ℕ := Nat.ceil (x * (N : ℝ))
    have hxNnonneg : 0 ≤ x * (N : ℝ) := mul_nonneg hx.1 hNreal.le
    have hxN : x * (N : ℝ) ≤ (N : ℝ) := by
      simpa using mul_le_mul_of_nonneg_right hx.2 hNreal.le
    have hkN : k ≤ N := by
      dsimp [k]
      exact Nat.ceil_le.mpr hxN
    have hxk : x ≤ (k : ℝ) / (N : ℝ) := by
      apply (le_div_iff₀ hNreal).2
      have hk := Nat.le_ceil (x * (N : ℝ))
      simpa [k, mul_comm] using hk
    have hklt : (k : ℝ) / (N : ℝ) < x + 1 / (N : ℝ) := by
      apply (div_lt_iff₀ hNreal).2
      calc
        (k : ℝ) < x * (N : ℝ) + 1 := by
          dsimp [k]
          exact Nat.ceil_lt_add_one hxNnonneg
        _ = (x + 1 / (N : ℝ)) * (N : ℝ) := by
          field_simp
    have hdist : dist x ((k : ℝ) / (N : ℝ)) ≤ (ε : ℝ) := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxk)]
      linarith
    refine ⟨(k : ℝ) / (N : ℝ), ⟨⟨k, Nat.lt_succ_of_le hkN⟩, rfl⟩, ?_⟩
    change edist x ((k : ℝ) / (N : ℝ)) ≤ (ε : ℝ≥0∞)
    simpa using (edist_le_ofReal hεpos.le).2 hdist
  have hcard : C.encard ≤ ((N + 1 : ℕ) : ℕ∞) := by
    calc
      C.encard ≤ ENat.card (Fin (N + 1)) := by
        dsimp [C]
        rw [← Set.image_univ]
        exact (encard_image_le _ _).trans_eq (encard_univ _)
      _ = ((N + 1 : ℕ) : ℕ∞) := by simp
  exact (hcover.coveringNumber_le_encard hCsub).trans (by simpa [N] using hcard)

end Metric

namespace Metric

@[simp] theorem ediam_unitInterval : ediam unitInterval = 1 := by
  rw [unitInterval, Real.ediam_Icc]
  norm_num

/-- The unit interval has covering exponent one with constant four. -/
theorem hasCoveringExponent_unitInterval : HasCoveringExponent unitInterval 4 1 where
  ediam_lt_top := by simp
  coveringNumber_le ε hε := by
    rw [ediam_unitInterval] at hε
    have hε1 : (ε : ℝ) ≤ 1 := by exact_mod_cast hε
    by_cases hε0 : ε = 0
    · subst ε
      simp
    · have hεpos : (0 : ℝ) < ε := by exact_mod_cast (pos_iff_ne_zero.mpr hε0)
      have hNbound : ((Nat.ceil ((ε : ℝ)⁻¹) + 1 : ℕ) : ℝ) ≤
          4 * (ε : ℝ)⁻¹ := by
        have hceil : ((Nat.ceil ((ε : ℝ)⁻¹) : ℕ) : ℝ) < (ε : ℝ)⁻¹ + 1 :=
          Nat.ceil_lt_add_one (inv_nonneg.mpr hεpos.le)
        have hinv : 1 ≤ (ε : ℝ)⁻¹ := (one_le_inv₀ hεpos).2 hε1
        rw [Nat.cast_add, Nat.cast_one]
        nlinarith
      calc
        (coveringNumber ε unitInterval : ℝ≥0∞)
            ≤ ((((Nat.ceil ((ε : ℝ)⁻¹) + 1 : ℕ) : ℕ∞)) : ℝ≥0∞) := by
          exact_mod_cast coveringNumber_unitInterval_le ε hε0
        _ = ((Nat.ceil ((ε : ℝ)⁻¹) + 1 : ℕ) : ℝ≥0∞) := by simp
        _ = ENNReal.ofReal (((Nat.ceil ((ε : ℝ)⁻¹) + 1 : ℕ) : ℝ)) := by
          exact (ENNReal.ofReal_natCast (Nat.ceil ((ε : ℝ)⁻¹) + 1)).symm
        _ ≤ ENNReal.ofReal (4 * (ε : ℝ)⁻¹) := ENNReal.ofReal_le_ofReal hNbound
        _ = 4 * (ε : ℝ≥0∞)⁻¹ ^ (1 : ℝ) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
            ENNReal.ofReal_inv_of_pos hεpos, ENNReal.rpow_one]
          simp

end Metric

namespace Metric

/-- Every nondegenerate real interval has covering exponent one with a finite constant
proportional to its length. -/
theorem hasCoveringExponent_Icc {a b : ℝ} (hab : a < b) :
    HasCoveringExponent (Set.Icc a b)
      (((Real.toNNReal (b - a) : ℝ≥0) : ℝ≥0∞) * 4) 1 := by
  let g : ℝ → ℝ := fun x => (b - a) * x + a
  have hg : LipschitzWith (Real.toNNReal (b - a)) g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq]
    rw [show (b - a) * x + a - ((b - a) * y + a) = (b - a) * (x - y) by ring,
      abs_mul, abs_of_pos (sub_pos.mpr hab), Real.coe_toNNReal _ (sub_nonneg.mpr hab.le)]
  have hK : Real.toNNReal (b - a) ≠ 0 := (Real.toNNReal_pos.mpr (sub_pos.mpr hab)).ne'
  have himage : g '' unitInterval = Set.Icc a b := by
    simpa [g, unitInterval] using (Set.image_affine_Icc' (sub_pos.mpr hab) a 0 1)
  have h := hasCoveringExponent_unitInterval.image_lipschitz hg hK (by norm_num : (0 : ℝ) ≤ 1)
  rw [himage] at h
  simpa [ENNReal.rpow_one] using h

/-- Every bounded subset of `ℝ` has covering exponent one with some finite constant. -/
theorem exists_hasCoveringExponent_one_of_isBounded {A : Set ℝ}
    (hA : Bornology.IsBounded A) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ HasCoveringExponent A c 1 := by
  let a : ℝ := sInf A
  let u : ℝ := max (a + 1) (sSup A)
  have hau : a - 1 < u := by
    apply lt_of_lt_of_le (show a - 1 < a + 1 by linarith)
    exact le_max_left _ _
  have hcontain : A ⊆ Set.Icc (a - 1) u := by
    intro x hx
    have hx' := hA.subset_Icc_sInf_sSup hx
    constructor
    · dsimp [a]
      linarith [hx'.1]
    · exact hx'.2.trans (le_max_right _ _)
  exact ⟨_, by finiteness, (hasCoveringExponent_Icc hau).subset hcontain (by norm_num)⟩

#print axioms Metric.coveringNumber_unitInterval_le
#print axioms Metric.hasCoveringExponent_unitInterval
#print axioms Metric.hasCoveringExponent_Icc
#print axioms Metric.exists_hasCoveringExponent_one_of_isBounded

end Metric

#print axioms Metric.ediam_image_lipschitzOn_le
