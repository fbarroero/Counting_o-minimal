/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: a large partial does *not* give injectivity of the corresponding projection

Paper context: §5, Proposition 5.6, and the `d = 2` finiteness plan (`docs/plan.md` §5w).

A machine-checked obstruction to the naive route: on the open bounded rectangle `(-2,2) × (-1,1)`,
the polynomial `p ↦ p₀³ - 3p₀` is `C¹` with bounded image, its first partial equals `6` at
`p = (√3, 0)` and `q = (-√3, 0)`, and yet `f` takes the same value at both — so the height-first
projection `p ↦ (f p, p₁)` is **not** injective on the locus where the first partial exceeds 1:

`FinitenessTwo.large_partial_not_injective_counterexample`.

Consequence for the plan: a valid finiteness proof cannot infer injectivity from `|f_x| > 1` alone,
even on a rectangle.  It needs, in addition, a monotonicity or order-connectedness hypothesis on the
slice (which is why the landed proof of `PlanarGraphFiniteness.lean` refines the base *adapted to the
signs* of the partials, so that each cell carries a constant sign and vertical order-connectedness).

Provenance: swarm `smxena9sl`, member m5; the declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.FinitenessTwo

namespace CountingOMinimal.FinitenessTwo

open Set Function Bornology
open scoped ENNReal NNReal

noncomputable section

private def badPoly (p : Plane) : ℝ := (p 0) ^ 3 - 3 * p 0

private lemma fderiv_badPoly (p : Plane) :
    fderiv ℝ badPoly p ![1, 0] = 3 * (p 0) ^ 2 - 3 := by
  have hcoord : HasFDerivAt (𝕜 := ℝ) (fun p : Plane => p 0)
      (ContinuousLinearMap.proj 0) p := hasFDerivAt_apply 0 p
  have hpoly : HasFDerivAt (𝕜 := ℝ) badPoly
      (((3 : ℕ) • (p 0) ^ (3 - 1)) • (ContinuousLinearMap.proj 0) -
        (3 : ℝ) • (ContinuousLinearMap.proj 0)) p := by
    exact (hcoord.pow 3).sub (hcoord.const_mul 3)
  rw [hpoly.fderiv]
  simp

private def badBase : Set Plane :=
  {p | -2 < p 0 ∧ p 0 < 2 ∧ -1 < p 1 ∧ p 1 < 1}

private lemma badBase_open : IsOpen badBase := by
  have h0 : Continuous (fun p : Plane => p 0) := continuous_apply 0
  have h1 : Continuous (fun p : Plane => p 1) := continuous_apply 1
  rw [show badBase = {p : Plane | -2 < p 0} ∩ ({p : Plane | p 0 < 2} ∩
      ({p : Plane | -1 < p 1} ∩ {p : Plane | p 1 < 1})) by ext p; rfl]
  exact (isOpen_lt continuous_const h0).inter
    ((isOpen_lt h0 continuous_const).inter
      ((isOpen_lt continuous_const h1).inter
        (isOpen_lt h1 continuous_const)))

private lemma badBase_bounded : Bornology.IsBounded badBase := by
  apply Bornology.forall_isBounded_image_eval_iff.1
  intro i
  fin_cases i
  · apply (Metric.isBounded_Ioo (-2 : ℝ) 2).subset
    rintro r ⟨p, hp, rfl⟩
    exact ⟨hp.1, hp.2.1⟩
  · apply (Metric.isBounded_Ioo (-1 : ℝ) 1).subset
    rintro r ⟨p, hp, rfl⟩
    exact ⟨hp.2.2.1, hp.2.2.2⟩

private lemma badPoly_contDiff : ContDiff ℝ 1 badPoly := by
  unfold badPoly
  fun_prop

private lemma badPoly_image_bounded : Bornology.IsBounded (badPoly '' badBase) := by
  have hcompact : IsCompact (badPoly '' closure badBase) :=
    badBase_bounded.isCompact_closure.image_of_continuousOn
      badPoly_contDiff.continuous.continuousOn
  exact hcompact.isBounded.subset (image_mono subset_closure)

/-- The large-first-partial locus need not have injective height-first projection,
even with every other standing open/bounded/C1 hypothesis. -/
theorem large_partial_not_injective_counterexample :
    IsOpen badBase ∧ Bornology.IsBounded badBase ∧
      ContDiffOn ℝ 1 badPoly badBase ∧
      Bornology.IsBounded (badPoly '' badBase) ∧
      ¬ InjOn (heightFirst badPoly)
        (badBase ∩ {p | 1 < ‖fderiv ℝ badPoly p ![1, 0]‖}) := by
  refine ⟨badBase_open, badBase_bounded, badPoly_contDiff.contDiffOn,
    badPoly_image_bounded, ?_⟩
  let a : ℝ := Real.sqrt 3
  let p : Plane := ![a, 0]
  let q : Plane := ![-a, 0]
  have ha_sq : a ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ha_pos : 0 < a := Real.sqrt_pos.2 (by norm_num)
  have ha_bounds : -2 < a ∧ a < 2 := by
    have ha : a < 2 := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).2 (by norm_num)
    exact ⟨by linarith, ha⟩
  have hpa : badPoly p = 0 := by
    simp only [badPoly, p, Matrix.cons_val_zero]
    rw [show a ^ 3 = a * a ^ 2 by ring, ha_sq]
    ring
  have hqa : badPoly q = 0 := by
    simp only [badPoly, q, Matrix.cons_val_zero]
    rw [show (-a) ^ 3 = -(a * a ^ 2) by ring, ha_sq]
    ring
  have hpderiv : 1 < ‖fderiv ℝ badPoly p ![1, 0]‖ := by
    rw [fderiv_badPoly]
    simp only [p, Matrix.cons_val_zero, ha_sq]
    norm_num
  have hqderiv : 1 < ‖fderiv ℝ badPoly q ![1, 0]‖ := by
    rw [fderiv_badPoly]
    simp only [q, Matrix.cons_val_zero]
    rw [show (-a) ^ 2 = a ^ 2 by ring, ha_sq]
    norm_num
  intro hinj
  have hpB : p ∈ badBase := by
    exact ⟨ha_bounds.1, ha_bounds.2, by norm_num [p], by norm_num [p]⟩
  have hqB : q ∈ badBase := by
    exact ⟨by simpa [q] using (neg_lt_neg ha_bounds.2),
      by simp [q]; linarith [ha_pos], by norm_num [q], by norm_num [q]⟩
  have heq : heightFirst badPoly p = heightFirst badPoly q := by
    funext i
    fin_cases i <;> simp [heightFirst, hpa, hqa, p, q]
  have hpq := hinj ⟨hpB, hpderiv⟩ ⟨hqB, hqderiv⟩ heq
  have := congrArg (fun r : Plane => r 0) hpq
  simp only [p, q, Matrix.cons_val_zero] at this
  linarith

end
end CountingOMinimal.FinitenessTwo

#print axioms CountingOMinimal.FinitenessTwo.large_partial_not_injective_counterexample
