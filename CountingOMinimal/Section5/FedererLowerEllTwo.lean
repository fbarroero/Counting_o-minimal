/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The mixed `L¹`/`ℓ²` inequality used in the lower Crofton estimate

For finitely many nonnegative measurable functions, the `ℓ²` norm of their
`L¹` norms is at most the `L¹` norm of their pointwise `ℓ²` norm.  The proof
is duality in the finite-dimensional `ℓ²` space, with the optimal unit vector
given by the vector of `L¹` norms.
-/

namespace CountingOMinimal.Federer

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

/-- **The finite-dimensional duality step for the lower Crofton inequality.**
If all the displayed integrals are finite, the `ℓ²` norm of the vector of
integrals is bounded by the integral of the pointwise `ℓ²` norm. -/
theorem rpow_sum_sq_lintegral_le_lintegral_rpow_sum_sq
    {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (g : ι → α → ℝ≥0∞)
    (hg : ∀ i ∈ s, AEMeasurable (g i) μ)
    (hfin : ∀ i ∈ s, (∫⁻ x, g i x ∂μ) ≠ ∞) :
    (∑ i ∈ s, (∫⁻ x, g i x ∂μ) ^ 2) ^ (1 / (2 : ℝ)) ≤
      ∫⁻ x, (∑ i ∈ s, g i x ^ 2) ^ (1 / (2 : ℝ)) ∂μ := by
  classical
  let a : ι → ℝ≥0∞ := fun i => ∫⁻ x, g i x ∂μ
  let S : ℝ≥0∞ := ∑ i ∈ s, a i ^ 2
  let A : ℝ≥0∞ := S ^ (1 / (2 : ℝ))
  change A ≤ ∫⁻ x, (∑ i ∈ s, g i x ^ 2) ^ (1 / (2 : ℝ)) ∂μ
  have hStop : S ≠ ∞ := by
    dsimp only [S, a]
    exact ENNReal.sum_ne_top.mpr fun i hi => ENNReal.pow_ne_top (hfin i hi)
  have hAtop : A ≠ ∞ := by
    intro hA
    apply hStop
    exact (ENNReal.rpow_eq_top_iff_of_pos
      (by norm_num : (0 : ℝ) < 1 / 2)).mp hA
  by_cases hA : A = 0
  · rw [hA]
    exact bot_le
  have hdivpow (x y : ℝ≥0∞) : (x / y) ^ 2 = x ^ 2 / y ^ 2 := by
    rw [← ENNReal.rpow_two, ENNReal.div_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.rpow_two, ENNReal.rpow_two]
  have hA2 : A ^ 2 = S := by
    change (S ^ (1 / (2 : ℝ))) ^ 2 = S
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  have hnorm : ∑ i ∈ s, (a i / A) ^ 2 = 1 := by
    simp_rw [hdivpow]
    rw [← ENNReal.sum_div]
    change S / A ^ 2 = 1
    rw [← hA2]
    exact ENNReal.div_self (pow_ne_zero 2 hA) (ENNReal.pow_ne_top hAtop)
  have hdual : ∑ i ∈ s, (a i / A) * a i = A := by
    have hterm (i : ι) : (a i / A) * a i = a i ^ 2 / A := by
      simp only [pow_two, div_eq_mul_inv]
      ac_rfl
    simp_rw [hterm]
    rw [← ENNReal.sum_div]
    change S / A = A
    rw [← hA2, pow_two, mul_div_assoc, ENNReal.div_self hA hAtop, mul_one]
  have hpoint (x : α) :
      ∑ i ∈ s, (a i / A) * g i x ≤
        (∑ i ∈ s, g i x ^ 2) ^ (1 / (2 : ℝ)) := by
    have hcs := ENNReal.inner_le_Lp_mul_Lq s (fun i => a i / A)
      (fun i => g i x) (p := 2) (q := 2) Real.HolderConjugate.two_two
    simpa only [ENNReal.rpow_two, hnorm, ENNReal.one_rpow, one_mul] using hcs
  calc
    A = ∑ i ∈ s, (a i / A) * a i := hdual.symm
    _ = ∑ i ∈ s, ∫⁻ x, (a i / A) * g i x ∂μ := by
      apply Finset.sum_congr rfl
      intro i hi
      dsimp only [a]
      rw [lintegral_const_mul'' _ (hg i hi)]
    _ = ∫⁻ x, ∑ i ∈ s, (a i / A) * g i x ∂μ := by
      symm
      apply lintegral_finsetSum'
      intro i hi
      exact (hg i hi).const_mul _
    _ ≤ ∫⁻ x, (∑ i ∈ s, g i x ^ 2) ^ (1 / (2 : ℝ)) ∂μ :=
      lintegral_mono hpoint

/-- Real-valued form of `rpow_sum_sq_lintegral_le_lintegral_rpow_sum_sq`.
The finiteness assumptions also make the integral on the right finite, so no
information is lost by taking `ENNReal.toReal`. -/
theorem sqrt_sum_sq_lintegral_toReal_le_lintegral_rpow_sum_sq_toReal
    {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (g : ι → α → ℝ≥0∞)
    (hg : ∀ i ∈ s, AEMeasurable (g i) μ)
    (hfin : ∀ i ∈ s, (∫⁻ x, g i x ∂μ) ≠ ∞) :
    Real.sqrt (∑ i ∈ s, (∫⁻ x, g i x ∂μ).toReal ^ 2) ≤
      (∫⁻ x, (∑ i ∈ s, g i x ^ 2) ^ (1 / (2 : ℝ)) ∂μ).toReal := by
  classical
  have hsquare (z : ℝ≥0∞) : (z ^ 2) ^ (1 / (2 : ℝ)) = z := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  have hnorm_le (x : α) :
      (∑ i ∈ s, g i x ^ 2) ^ (1 / (2 : ℝ)) ≤ ∑ i ∈ s, g i x := by
    have h := ENNReal.rpow_sum_le_sum_rpow s (fun i => g i x ^ 2)
      (p := 1 / (2 : ℝ)) (by norm_num) (by norm_num)
    simpa only [hsquare] using h
  have hsumtop : (∑ i ∈ s, ∫⁻ x, g i x ∂μ) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr hfin
  have hB : (∫⁻ x, (∑ i ∈ s, g i x ^ 2) ^ (1 / (2 : ℝ)) ∂μ) ≠ ∞ := by
    apply ne_top_of_le_ne_top hsumtop
    calc
      (∫⁻ x, (∑ i ∈ s, g i x ^ 2) ^ (1 / (2 : ℝ)) ∂μ) ≤
          ∫⁻ x, ∑ i ∈ s, g i x ∂μ := lintegral_mono hnorm_le
      _ = ∑ i ∈ s, ∫⁻ x, g i x ∂μ := lintegral_finsetSum' s hg
  have hmain := rpow_sum_sq_lintegral_le_lintegral_rpow_sum_sq s g hg hfin
  have hreal :
      ((∑ i ∈ s, (∫⁻ x, g i x ∂μ) ^ 2) ^ (1 / (2 : ℝ))).toReal =
        Real.sqrt (∑ i ∈ s, (∫⁻ x, g i x ∂μ).toReal ^ 2) := by
    calc
      ((∑ i ∈ s, (∫⁻ x, g i x ∂μ) ^ 2) ^ (1 / (2 : ℝ))).toReal =
          (∑ i ∈ s, (∫⁻ x, g i x ∂μ) ^ 2).toReal ^ (1 / (2 : ℝ)) :=
        (ENNReal.toReal_rpow _ _).symm
      _ = (∑ i ∈ s, (∫⁻ x, g i x ∂μ).toReal ^ 2) ^ (1 / (2 : ℝ)) := by
        rw [ENNReal.toReal_sum]
        · apply congrArg (· ^ (1 / (2 : ℝ)))
          apply Finset.sum_congr rfl
          intro i hi
          exact ENNReal.toReal_pow _ _
        · intro i hi
          exact ENNReal.pow_ne_top (hfin i hi)
      _ = Real.sqrt (∑ i ∈ s, (∫⁻ x, g i x ∂μ).toReal ^ 2) :=
        (Real.sqrt_eq_rpow _).symm
  rw [← hreal]
  exact ENNReal.toReal_mono hB hmain

/-- The same inequality for nonnegative real-valued functions.  This is the
form used with `g_I x = |det (D(σ_I ∘ f) x)|`: the right-hand integrand is
literally the real square root occurring in Cauchy--Binet. -/
theorem sqrt_sum_sq_lintegral_ofReal_toReal_le
    {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (g : ι → α → ℝ)
    (hg0 : ∀ i ∈ s, ∀ x, 0 ≤ g i x)
    (hg : ∀ i ∈ s, AEMeasurable (fun x => ENNReal.ofReal (g i x)) μ)
    (hfin : ∀ i ∈ s, (∫⁻ x, ENNReal.ofReal (g i x) ∂μ) ≠ ∞) :
    Real.sqrt (∑ i ∈ s, (∫⁻ x, ENNReal.ofReal (g i x) ∂μ).toReal ^ 2) ≤
      (∫⁻ x, ENNReal.ofReal (Real.sqrt (∑ i ∈ s, g i x ^ 2)) ∂μ).toReal := by
  have hmain := sqrt_sum_sq_lintegral_toReal_le_lintegral_rpow_sum_sq_toReal
    s (fun i x => ENNReal.ofReal (g i x)) hg hfin
  refine hmain.trans_eq ?_
  congr 2
  funext x
  calc
    (∑ i ∈ s, ENNReal.ofReal (g i x) ^ 2) ^ (1 / (2 : ℝ)) =
        (ENNReal.ofReal (∑ i ∈ s, g i x ^ 2)) ^ (1 / (2 : ℝ)) := by
      congr 1
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg (g i x))]
      apply Finset.sum_congr rfl
      intro i hi
      rw [ENNReal.ofReal_pow (hg0 i hi x)]
    _ = ENNReal.ofReal ((∑ i ∈ s, g i x ^ 2) ^ (1 / (2 : ℝ))) :=
      ENNReal.ofReal_rpow_of_nonneg
        (Finset.sum_nonneg fun i _ => sq_nonneg (g i x)) (by norm_num)
    _ = ENNReal.ofReal (Real.sqrt (∑ i ∈ s, g i x ^ 2)) := by
      rw [Real.sqrt_eq_rpow]

#print axioms rpow_sum_sq_lintegral_le_lintegral_rpow_sum_sq
#print axioms sqrt_sum_sq_lintegral_toReal_le_lintegral_rpow_sum_sq_toReal
#print axioms sqrt_sum_sq_lintegral_ofReal_toReal_le

end
end CountingOMinimal.Federer
