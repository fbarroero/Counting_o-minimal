/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: finite Hausdorff measure from uniformly bounded finite-cover costs

Paper context: §5, Proposition 5.6.  A Hausdorff measure is finite as soon as some family of covers has
a *uniformly bounded* cost `Σ (diam)^d`, with the diameters tending to zero:

* `hausdorffMeasure_le_of_finite_cover_bound`, `hausdorffMeasure_ne_top_of_finite_cover_bound` — in a
  general metric space;
* `H_ne_top_of_toLp_finite_cover_bound` and `H_ne_top_of_finite_cover_bound` — the same for the
  paper's `H n d` on `Space n`, with covers taken directly in `Space n` (the norm-equivalence constant
  is absorbed once), and no measurability assumption anywhere.

This is the interface a slab or grid cover is meant to feed: it is what turns an explicit ε-uniform
covering count into `H n d A ≠ ⊤`, which is the only clause missing in Proposition 5.6 in general
dimension (`Section5/GeneralDimAssembly.lean`).

Provenance: swarm `smxg1v05h`, member m3; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.Measure

namespace CountingOMinimal

open MeasureTheory Set Function Filter Metric
open scoped ENNReal NNReal MeasureTheory Topology

noncomputable section

/-- A uniformly bounded sequence of finite-cover costs bounds Hausdorff measure.
The cover diameters must tend to zero; neither measurability nor a bound on the
individual sets other than their diameter is required. -/
theorem hausdorffMeasure_le_of_finite_cover_bound
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : ℕ → Type*} [∀ N, Fintype (ι N)] (d : ℝ) (s : Set X)
    (r : ℕ → ℝ≥0∞) (hr : Tendsto r atTop (𝓝 0)) (t : ∀ N, ι N → Set X)
    (ht : ∀ᶠ N in atTop, ∀ i, ediam (t N i) ≤ r N)
    (hst : ∀ᶠ N in atTop, s ⊆ ⋃ i, t N i) {C : ℝ≥0∞}
    (hC : ∀ᶠ N in atTop, (∑ i, ediam (t N i) ^ d) ≤ C) :
    μH[d] s ≤ C := by
  have hle := Measure.hausdorffMeasure_le_liminf_sum d s r hr t ht hst
  apply hle.trans
  exact liminf_le_of_frequently_le' hC.frequently

/-- Finite-cover criterion for Hausdorff-measure finiteness. -/
theorem hausdorffMeasure_ne_top_of_finite_cover_bound
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : ℕ → Type*} [∀ N, Fintype (ι N)] (d : ℝ) (s : Set X)
    (r : ℕ → ℝ≥0∞) (hr : Tendsto r atTop (𝓝 0)) (t : ∀ N, ι N → Set X)
    (ht : ∀ᶠ N in atTop, ∀ i, ediam (t N i) ≤ r N)
    (hst : ∀ᶠ N in atTop, s ⊆ ⋃ i, t N i) {C : ℝ≥0∞}
    (hC : ∀ᶠ N in atTop, (∑ i, ediam (t N i) ^ d) ≤ C) (hCtop : C ≠ ⊤) :
    μH[d] s ≠ ⊤ :=
  ne_top_of_le_ne_top hCtop
    (hausdorffMeasure_le_of_finite_cover_bound d s r hr t ht hst hC)

/-- The normalization factor in Euclidean Hausdorff measure preserves any
finiteness bound for the unnormalized metric Hausdorff measure. -/
theorem euclideanHausdorffMeasure_ne_top_of_hausdorffMeasure_ne_top
    {ι : Type*} [Fintype ι] {d : ℕ} {A : Set (EuclideanSpace ℝ ι)}
    (hA : μH[(d : ℝ)] A ≠ ⊤) : Measure.euclideanHausdorffMeasure d A ≠ ⊤ := by
  rw [Measure.euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def]
  exact ENNReal.mul_ne_top (by simp) hA

/-- Finite metric-Hausdorff measure after the standard `WithLp` transport gives
finiteness of the project's transported measure `H`. -/
theorem H_ne_top_of_toLp_hausdorffMeasure_ne_top
    {n d : ℕ} {A : Set (Space n)}
    (hA : μH[(d : ℝ)] (WithLp.toLp 2 '' A : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤) :
    H n d A ≠ ⊤ := by
  rw [H_apply]
  exact euclideanHausdorffMeasure_ne_top_of_hausdorffMeasure_ne_top hA

/-- Finite-cover criterion stated directly for the project's measure `H`. -/
theorem H_ne_top_of_toLp_finite_cover_bound
    {n d : ℕ} {A : Set (Space n)} {ι : ℕ → Type*} [∀ N, Fintype (ι N)]
    (r : ℕ → ℝ≥0∞) (hr : Tendsto r atTop (𝓝 0))
    (t : ∀ N, ι N → Set (EuclideanSpace ℝ (Fin n)))
    (ht : ∀ᶠ N in atTop, ∀ i, ediam (t N i) ≤ r N)
    (hst : ∀ᶠ N in atTop,
      (WithLp.toLp 2 '' A : Set (EuclideanSpace ℝ (Fin n))) ⊆ ⋃ i, t N i)
    {C : ℝ≥0∞}
    (hC : ∀ᶠ N in atTop, (∑ i, ediam (t N i) ^ (d : ℝ)) ≤ C) (hCtop : C ≠ ⊤) :
    H n d A ≠ ⊤ :=
  H_ne_top_of_toLp_hausdorffMeasure_ne_top
    (hausdorffMeasure_ne_top_of_finite_cover_bound (d : ℝ) _ r hr t ht hst hC hCtop)

/-- Finite-cover criterion for `H` with covers directly in `Space n` (the
sup-metric model). The fixed equivalence to the Euclidean norm contributes
only a finite multiplicative constant. -/
theorem H_ne_top_of_finite_cover_bound
    {n d : ℕ} {A : Set (Space n)} {ι : ℕ → Type*} [∀ N, Fintype (ι N)]
    (r : ℕ → ℝ≥0∞) (hr : Tendsto r atTop (𝓝 0)) (t : ∀ N, ι N → Set (Space n))
    (ht : ∀ᶠ N in atTop, ∀ i, ediam (t N i) ≤ r N)
    (hst : ∀ᶠ N in atTop, A ⊆ ⋃ i, t N i) {C : ℝ≥0∞}
    (hC : ∀ᶠ N in atTop, (∑ i, ediam (t N i) ^ (d : ℝ)) ≤ C) (hCtop : C ≠ ⊤) :
    H n d A ≠ ⊤ := by
  let eCod := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  let K : NNReal := ‖(eCod.symm : Space n →L[ℝ] EuclideanSpace ℝ (Fin n))‖₊
  let tE : ∀ N, ι N → Set (EuclideanSpace ℝ (Fin n)) :=
    fun N i => WithLp.toLp 2 '' t N i
  let rE : ℕ → ℝ≥0∞ := fun N => (K : ℝ≥0∞) * r N
  have hrE : Tendsto rE atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul hr
      (Or.inr (ENNReal.coe_ne_top : (K : ℝ≥0∞) ≠ ⊤))
    simpa [rE] using h
  have hdiam (N : ℕ) (i : ι N) :
      ediam (tE N i) ≤ (K : ℝ≥0∞) * ediam (t N i) := by
    change ediam ((eCod.symm : Space n →L[ℝ] EuclideanSpace ℝ (Fin n)) '' t N i) ≤ _
    exact eCod.symm.lipschitzWith.ediam_image_le (t N i)
  have htE : ∀ᶠ N in atTop, ∀ i, ediam (tE N i) ≤ rE N := by
    filter_upwards [ht] with N hN
    intro i
    apply (hdiam N i).trans
    change (K : ℝ≥0∞) * ediam (t N i) ≤ (K : ℝ≥0∞) * r N
    gcongr
    exact hN i
  have hstE : ∀ᶠ N in atTop,
      (WithLp.toLp 2 '' A : Set (EuclideanSpace ℝ (Fin n))) ⊆ ⋃ i, tE N i := by
    filter_upwards [hst] with N hN
    rintro _ ⟨x, hxA, rfl⟩
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hN hxA)
    exact mem_iUnion.mpr ⟨i, ⟨x, hxi, rfl⟩⟩
  have hCE : ∀ᶠ N in atTop,
      (∑ i, ediam (tE N i) ^ (d : ℝ)) ≤ (K : ℝ≥0∞) ^ (d : ℝ) * C := by
    filter_upwards [hC] with N hN
    calc
      (∑ i, ediam (tE N i) ^ (d : ℝ))
          ≤ ∑ i, ((K : ℝ≥0∞) * ediam (t N i)) ^ (d : ℝ) := by
            apply Finset.sum_le_sum
            intro i _
            exact ENNReal.rpow_le_rpow (hdiam N i) (by positivity)
      _ = ∑ i, (K : ℝ≥0∞) ^ (d : ℝ) * ediam (t N i) ^ (d : ℝ) := by
            apply Finset.sum_congr rfl
            intro i _
            exact ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ = (K : ℝ≥0∞) ^ (d : ℝ) * ∑ i, ediam (t N i) ^ (d : ℝ) := by
            rw [Finset.mul_sum]
      _ ≤ (K : ℝ≥0∞) ^ (d : ℝ) * C := by gcongr
  have hCEtop : (K : ℝ≥0∞) ^ (d : ℝ) * C ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top) hCtop
  exact H_ne_top_of_toLp_finite_cover_bound rE hrE tE htE hstE hCE hCEtop

end

end CountingOMinimal

#print axioms CountingOMinimal.hausdorffMeasure_le_of_finite_cover_bound
#print axioms CountingOMinimal.hausdorffMeasure_ne_top_of_finite_cover_bound
#print axioms CountingOMinimal.euclideanHausdorffMeasure_ne_top_of_hausdorffMeasure_ne_top
#print axioms CountingOMinimal.H_ne_top_of_toLp_hausdorffMeasure_ne_top
#print axioms CountingOMinimal.H_ne_top_of_toLp_finite_cover_bound
#print axioms CountingOMinimal.H_ne_top_of_finite_cover_bound
