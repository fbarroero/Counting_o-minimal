/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

Portions of this file are adapted from the Tau Ceti library
(https://github.com/TauCetiProject/TauCeti, commit fe8dc1699e1f6211a389ed63ec82ce109065427c,
2026-12-06), released under the Apache License, Version 2.0. The upstream files carry the notice

  Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: The Tau Ceti contributors

From `TauCeti/MeasureTheory/Function/AreaFormula/Basic.lean`:
`ApproximatesLinearOn.injOn_of_antilipschitz`, adapted from part of the proof of
`ApproximatesLinearOn.ofReal_normDet_mul_volume_le`.
These declarations were modified for this repository: they were placed in its namespaces, renamed
where an upstream name is given in parentheses, and edited, to a degree that varies from one
declaration to the next. See NOTICE.
-/
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.InnerProductSpace.NormDet

/-! # Countable measurable injective cover of the full-rank locus -/

namespace CountingOMinimal.Federer

open MeasureTheory Measure Set Function Filter Topology Module
open scoped ENNReal NNReal MeasureTheory BigOperators RealInnerProductSpace

noncomputable section

/-- Small approximation to an antilipschitz linear map preserves injectivity. -/
lemma ApproximatesLinearOn.injOn_of_antilipschitz
    {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : U → V} {A : U →L[ℝ] V} {s : Set U} {δ K : ℝ≥0}
    (hf : ApproximatesLinearOn f A s δ) (hA : AntilipschitzWith K A)
    (hδ : δ * K < 1) : InjOn f s := by
  have hδ' : (δ : ℝ) * K < 1 := by exact_mod_cast hδ
  have hkey : ∀ x ∈ s, ∀ y ∈ s,
      (1 - δ * K) * ‖A x - A y‖ ≤ ‖f x - f y‖ := by
    intro x hx y hy
    have hxy : ‖x - y‖ ≤ K * ‖A x - A y‖ := by
      simpa [dist_eq_norm] using hA.le_mul_dist x y
    have h1 : ‖A x - A y‖ ≤ ‖f x - f y‖ + ‖f x - f y - A (x - y)‖ := by
      calc
        ‖A x - A y‖ = ‖(f x - f y) - (f x - f y - A (x - y))‖ := by rw [map_sub]; abel_nf
        _ ≤ ‖f x - f y‖ + ‖f x - f y - A (x - y)‖ := norm_sub_le _ _
    have h2 : ‖f x - f y - A (x - y)‖ ≤ δ * (K * ‖A x - A y‖) :=
      (hf x hx y hy).trans (by gcongr)
    nlinarith
  intro x hx y hy hxy
  have h := hkey x hx y hy
  rw [hxy, sub_self, norm_zero] at h
  exact hA.injective (sub_eq_zero.1 (norm_le_zero_iff.1
    (nonpos_of_mul_nonpos_right h (sub_pos.2 hδ'))))

/-- An accuracy which is positive for every linear map and ensures the preceding injectivity
criterion whenever the map is antilipschitz. -/
noncomputable def fullRankAccuracy {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : U →L[ℝ] V) : ℝ≥0 := by
  classical
  exact if hA : ∃ K : ℝ≥0, 0 < K ∧ AntilipschitzWith K A then
    (2 * (Classical.choose hA + 1))⁻¹ else 1

lemma fullRankAccuracy_ne_zero {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : U →L[ℝ] V) : fullRankAccuracy A ≠ 0 := by
  classical
  rw [fullRankAccuracy]
  split_ifs with hA
  · exact inv_ne_zero (by positivity)
  · exact one_ne_zero

lemma fullRankAccuracy_spec {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : U →L[ℝ] V} (hA : ∃ K : ℝ≥0, 0 < K ∧ AntilipschitzWith K A) :
    let K := Classical.choose hA
    0 < K ∧ AntilipschitzWith K A ∧ fullRankAccuracy A * K < 1 := by
  classical
  dsimp only
  let K : ℝ≥0 := Classical.choose hA
  have hKspec := Classical.choose_spec hA
  rw [fullRankAccuracy, dite_eq_left hA]
  change 0 < K ∧ AntilipschitzWith K A ∧ (2 * (K + 1))⁻¹ * K < 1
  refine ⟨hKspec.1, hKspec.2, ?_⟩
  have hreal : (((2 * (K + 1))⁻¹ * K : ℝ≥0) : ℝ) < 1 := by
    push_cast
    have hpos : 0 < (2 * ((K : ℝ) + 1)) := by positivity
    rw [inv_mul_eq_div, div_lt_one hpos]
    linarith [NNReal.coe_nonneg K]
  exact_mod_cast hreal

/-- A measurable domain on which the full derivative is injective is a countable union of
measurable domains on which the parametrisation itself is injective. -/
theorem exists_injective_linearization_cover
    {j n : ℕ} {f : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n)}
    {s : Set (EuclideanSpace ℝ (Fin j))} (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hdi : ∀ x ∈ s, Injective (fderiv ℝ f x)) :
    ∃ Q : ℕ → Set (EuclideanSpace ℝ (Fin j)),
      (∀ k, MeasurableSet (Q k)) ∧ (∀ k, InjOn f (Q k)) ∧
      (∀ k, Q k ⊆ s) ∧ (⋃ k, Q k) = s := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · exact ⟨fun _ => ∅, fun _ => MeasurableSet.empty, fun _ => injOn_empty _,
      fun _ => empty_subset _, by simp⟩
  obtain ⟨t, A, htdisj, htmeas, htcover, htapprox, htA⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f s (fderiv ℝ f)
      (fun x hx => (hd x hx).hasFDerivAt.hasFDerivWithinAt)
      fullRankAccuracy fullRankAccuracy_ne_zero
  refine ⟨fun k => s ∩ t k, fun k => hs.inter (htmeas k), ?_, fun _ => inter_subset_left, ?_⟩
  · intro k
    obtain ⟨x, hx, hAx⟩ := htA hsne k
    have hAinj : Injective (A k) := by simpa only [hAx] using hdi x hx
    have hex : ∃ K : ℝ≥0, 0 < K ∧ AntilipschitzWith K (A k) :=
      (A k : EuclideanSpace ℝ (Fin j) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).exists_antilipschitzWith
        (LinearMap.ker_eq_bot.2 hAinj)
    obtain ⟨hKpos, hKanti, hδK⟩ := fullRankAccuracy_spec hex
    exact CountingOMinimal.Federer.ApproximatesLinearOn.injOn_of_antilipschitz
      (htapprox k) hKanti hδK
  · rw [← inter_iUnion, inter_eq_left]
    exact htcover

end
end CountingOMinimal.Federer
