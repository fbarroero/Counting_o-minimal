/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # Passing a finite sum of squares from extended nonnegative reals to reals -/

namespace CountingOMinimal.Federer.Lower

open scoped ENNReal NNReal BigOperators

noncomputable section

/-- If a nonnegative square root is bounded by a finite extended nonnegative real,
then the original finite sum of squares is finite. -/
lemma sum_sq_ne_top_of_rpow_half_le {ι : Type*} (s : Finset ι)
    (a : ι → ℝ≥0∞) {x : ℝ≥0∞} (hx : x ≠ ⊤)
    (h : (∑ i ∈ s, a i ^ 2) ^ (1 / 2 : ℝ) ≤ x) :
    ∑ i ∈ s, a i ^ 2 ≠ ⊤ := by
  have hroot : (∑ i ∈ s, a i ^ 2) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ne_top_of_le_ne_top hx h
  exact ne_of_lt ((ENNReal.rpow_lt_top_iff_of_pos
    (by norm_num : (0 : ℝ) < 1 / 2)).mp (lt_top_iff_ne_top.mpr hroot))

lemma summand_ne_top_of_sum_sq_ne_top {ι : Type*} {s : Finset ι}
    {a : ι → ℝ≥0∞} (h : ∑ i ∈ s, a i ^ 2 ≠ ⊤) {i : ι} (hi : i ∈ s) :
    a i ≠ ⊤ := by
  have hsq : a i ^ 2 ≠ ⊤ := (ENNReal.sum_ne_top.mp h) i hi
  intro hai
  apply hsq
  simp [hai]

/-- `ENNReal.toReal` turns an ENNReal `ℓ²` norm of a finite family into the
ordinary real square root of the sum of squares, provided all entries are finite. -/
lemma real_sqrt_sum_toReal_sq {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞)
    (ha : ∀ i ∈ s, a i ≠ ⊤) :
    Real.sqrt (∑ i ∈ s, (a i).toReal ^ 2) =
      ((∑ i ∈ s, a i ^ 2) ^ (1 / 2 : ℝ)).toReal := by
  rw [Real.sqrt_eq_rpow, ← ENNReal.toReal_rpow]
  congr 1
  have hsum := ENNReal.toReal_sum (s := s) (f := fun i => a i ^ 2)
    (fun i hi => by simp [ha i hi])
  simp only [ENNReal.toReal_pow] at hsum
  exact hsum.symm

/-- Real-valued form of an ENNReal lower bound for the `ℓ²` norm. -/
lemma real_sqrt_sum_toReal_sq_le {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞)
    {x : ℝ≥0∞} (hx : x ≠ ⊤)
    (h : (∑ i ∈ s, a i ^ 2) ^ (1 / 2 : ℝ) ≤ x) :
    Real.sqrt (∑ i ∈ s, (a i).toReal ^ 2) ≤ x.toReal := by
  have hsum := sum_sq_ne_top_of_rpow_half_le s a hx h
  have ha : ∀ i ∈ s, a i ≠ ⊤ := fun i hi =>
    summand_ne_top_of_sum_sq_ne_top hsum hi
  rw [real_sqrt_sum_toReal_sq s a ha]
  exact ENNReal.toReal_mono hx h

/-- `ENNReal.ofReal` of the real `ℓ²` norm is the corresponding ENNReal
half-power, for a finite family of finite entries. -/
lemma ofReal_real_sqrt_sum_toReal_sq {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞)
    (ha : ∀ i ∈ s, a i ≠ ⊤) :
    ENNReal.ofReal (Real.sqrt (∑ i ∈ s, (a i).toReal ^ 2)) =
      (∑ i ∈ s, a i ^ 2) ^ (1 / 2 : ℝ) := by
  rw [real_sqrt_sum_toReal_sq s a ha]
  apply ENNReal.ofReal_toReal
  apply ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
  exact ENNReal.sum_ne_top.mpr (fun i hi => by simp [ha i hi])

/-- Real-valued form of a squared ENNReal lower bound. -/
lemma real_sqrt_sum_toReal_sq_le_of_sum_sq_le_sq {ι : Type*}
    (s : Finset ι) (a : ι → ℝ≥0∞) {x : ℝ≥0∞} (hx : x ≠ ⊤)
    (h : ∑ i ∈ s, a i ^ 2 ≤ x ^ 2) :
    Real.sqrt (∑ i ∈ s, (a i).toReal ^ 2) ≤ x.toReal := by
  have hxsq : x ^ 2 ≠ ⊤ := by simp [hx]
  have hsum : ∑ i ∈ s, a i ^ 2 ≠ ⊤ := ne_top_of_le_ne_top hxsq h
  have ha : ∀ i ∈ s, a i ≠ ⊤ := fun i hi =>
    summand_ne_top_of_sum_sq_ne_top hsum hi
  have hreal : (∑ i ∈ s, (a i).toReal ^ 2) ≤ x.toReal ^ 2 := by
    have hsumreal := ENNReal.toReal_sum (s := s) (f := fun i => a i ^ 2)
      (fun i hi => by simp [ha i hi])
    simp only [ENNReal.toReal_pow] at hsumreal
    rw [← hsumreal, ← ENNReal.toReal_pow]
    exact ENNReal.toReal_mono hxsq h
  calc
    Real.sqrt (∑ i ∈ s, (a i).toReal ^ 2) ≤ Real.sqrt (x.toReal ^ 2) :=
      Real.sqrt_le_sqrt hreal
    _ = x.toReal := Real.sqrt_sq ENNReal.toReal_nonneg

end
end CountingOMinimal.Federer.Lower
