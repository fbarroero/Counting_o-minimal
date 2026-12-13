/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: a map with zero derivative everywhere has null image — the rank-zero step

Paper context: §5, Proposition 5.6; the area-formula and Jacobian routes to the missing finiteness
clause.

* `H_image_le_of_hasFDerivAt_zero` — if `f : Space d → Space n` has **full ambient** derivative `0` at
  every point of a bounded measurable `B`, then for every `ε > 0`,
  `H n d (f '' B) ≤ ((lipschitzScale d n)^d · volume B) · ε^d`;
* `H_image_eq_zero_of_hasFDerivAt_zero` — hence `H n d (f '' B) = 0` when `d > 0`.

Proof: the measurable linear-approximation partition with zero linear approximants gives a common
Lipschitz constant `ε` piecewise; sum the pieces and let `ε → 0`.  The derivative hypothesis is on the
*ambient* derivative everywhere — the file correctly does not claim a within-derivative version on an
arbitrary disconnected set.

This is the rank-zero piece of a rank-split proof that a bounded definable `C¹` image has finite
`H^d`; rank one, the sum-of-minors area majorant, and `(T)` itself remain open.

Provenance: swarm `smxg3lrvs`, member m4; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.AreaFiniteness
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace CountingOMinimal

open MeasureTheory Set Function Filter Metric
open scoped ENNReal NNReal MeasureTheory Topology

noncomputable section

/-- The norm-equivalence factor in the quantitative zero-derivative estimate. -/
def lipschitzScale (d n : ℕ) : ℝ≥0 :=
  let eDom := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  let eCod := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  ‖(eCod.symm : Space n →L[ℝ] EuclideanSpace ℝ (Fin n))‖₊ *
    ‖(eDom : EuclideanSpace ℝ (Fin d) →L[ℝ] Space d)‖₊

/-- A zero ambient derivative gives arbitrarily small common Lipschitz constants
on a measurable partition, hence a quantitative bound at every positive scale. -/
theorem H_image_le_of_hasFDerivAt_zero {d n : ℕ} {B : Set (Space d)}
    {f : Space d → Space n}
    (hBmeas : MeasurableSet B) (hBbdd : Bornology.IsBounded B)
    (hf : ∀ x ∈ B, HasFDerivAt f (0 : Space d →L[ℝ] Space n) x)
    (ε : ℝ≥0) (hε : 0 < ε) :
    H n d (f '' B) ≤ ((lipschitzScale d n : ℝ≥0∞) ^ (d : ℝ) * volume B) *
      (ε : ℝ≥0∞) ^ (d : ℝ) := by
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · simp
  obtain ⟨t, A, htdisj, htmeas, hBcover, htapprox, hA⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f B
      (fun _ => (0 : Space d →L[ℝ] Space n))
      (fun x hx => (hf x hx).hasFDerivWithinAt)
      (fun _ => ε) (fun _ => hε.ne')
  have hA0 (k : ℕ) : A k = 0 := by
    obtain ⟨y, hy, hAy⟩ := hA hBne k
    simpa using hAy
  have hlip (k : ℕ) : LipschitzOnWith ε f (B ∩ t k) := by
    have h : LipschitzOnWith (‖A k‖₊ + ε) f (B ∩ t k) :=
      lipschitzOnWith_iff_restrict.mpr (by simpa using (htapprox k).lipschitzWith)
    simpa only [hA0 k, nnnorm_zero, zero_add] using h
  let eDom := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  let eCod := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  let C : ℝ≥0 := ‖(eCod.symm : Space n →L[ℝ] EuclideanSpace ℝ (Fin n))‖₊ *
    (ε * ‖(eDom : EuclideanSpace ℝ (Fin d) →L[ℝ] Space d)‖₊)
  have hCEq : C = ε * lipschitzScale d n := by
    apply NNReal.eq
    simp only [C, lipschitzScale, eDom, eCod, NNReal.coe_mul]
    ring
  have hpiece (k : ℕ) : H n d (f '' (B ∩ t k)) ≤
      (C : ℝ≥0∞) ^ (d : ℝ) * volume (B ∩ t k) := by
    exact H_image_le_of_lipschitzOnWith (hlip k)
  have hmeas (k : ℕ) : MeasurableSet (B ∩ t k) := hBmeas.inter (htmeas k)
  have hdisj : Pairwise (Disjoint on fun k => B ∩ t k) :=
    pairwise_disjoint_mono htdisj fun _ => inter_subset_right
  have hcover : (⋃ k, B ∩ t k) = B := by
    rw [← inter_iUnion, inter_eq_left]
    exact hBcover
  calc
    H n d (f '' B) = H n d (⋃ k, f '' (B ∩ t k)) := by
      rw [← image_iUnion, hcover]
    _ ≤ ∑' k, H n d (f '' (B ∩ t k)) := measure_iUnion_le _
    _ ≤ ∑' k, (C : ℝ≥0∞) ^ (d : ℝ) * volume (B ∩ t k) :=
      tsum_le_tsum hpiece
    _ = (C : ℝ≥0∞) ^ (d : ℝ) * ∑' k, volume (B ∩ t k) := ENNReal.tsum_mul_left
    _ = (C : ℝ≥0∞) ^ (d : ℝ) * volume (⋃ k, B ∩ t k) := by
      rw [measure_iUnion hdisj hmeas]
    _ = (C : ℝ≥0∞) ^ (d : ℝ) * volume B := by rw [hcover]
    _ = ((lipschitzScale d n : ℝ≥0∞) ^ (d : ℝ) * volume B) *
        (ε : ℝ≥0∞) ^ (d : ℝ) := by
      rw [hCEq, ENNReal.coe_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      ac_rfl

/-- The image of a bounded measurable zero-ambient-derivative locus is
Hausdorff-null at the source dimension. -/
theorem H_image_eq_zero_of_hasFDerivAt_zero {d n : ℕ} (hd : 0 < d)
    {B : Set (Space d)} {f : Space d → Space n}
    (hBmeas : MeasurableSet B) (hBbdd : Bornology.IsBounded B)
    (hf : ∀ x ∈ B, HasFDerivAt f (0 : Space d →L[ℝ] Space n) x) :
    H n d (f '' B) = 0 := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hvol : volume B ≠ ⊤ := hBbdd.measure_lt_top.ne
  have hconst : ((lipschitzScale d n : ℝ≥0∞) ^ (d : ℝ) * volume B) ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top) hvol
  have hcoe : Tendsto (fun ε : ℝ≥0 => (ε : ℝ≥0∞)) (𝓝[>] 0) (𝓝 0) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    exact ENNReal.tendsto_coe.2 tendsto_id
  have hlim : Tendsto
      (fun ε : ℝ≥0 => ((lipschitzScale d n : ℝ≥0∞) ^ (d : ℝ) * volume B) *
        (ε : ℝ≥0∞) ^ (d : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    exact (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hconst hd').comp hcoe
  rw [← nonpos_iff_eq_zero]
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact H_image_le_of_hasFDerivAt_zero hBmeas hBbdd hf ε hε

#print axioms CountingOMinimal.H_image_le_of_hasFDerivAt_zero
#print axioms CountingOMinimal.H_image_eq_zero_of_hasFDerivAt_zero

end
end CountingOMinimal
