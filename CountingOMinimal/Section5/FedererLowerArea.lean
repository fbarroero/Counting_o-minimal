/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

Portions of this file are adapted from the Tau Ceti library
(https://github.com/TauCetiProject/TauCeti, commit fe8dc1699e1f6211a389ed63ec82ce109065427c,
2026-12-06), released under the Apache License, Version 2.0. The upstream files carry the notice

  Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: The Tau Ceti contributors

From `TauCeti/MeasureTheory/Function/AreaFormula/Basic.lean`: `exists_seq_ball_cover_lower_aux`
(`exists_seq_ball_cover`), `exists_partition_lower_aux` (`exists_partition_le_and_le`) and
`lintegral_normDet_le_euclideanHausdorffMeasure_image_aux`
(`euclideanHausdorffMeasure_image_le_lintegral_normDet`).
These declarations were modified for this repository: they were placed in its namespaces, renamed
where an upstream name is given in parentheses, and edited, to a degree that varies from one
declaration to the next. See NOTICE.
-/
import CountingOMinimal.Section5.FedererMain
import CountingOMinimal.Section5.FedererSingularNullity

namespace CountingOMinimal.Federer

open MeasureTheory Measure Set Filter Metric Module Function
open scoped NNReal ENNReal Topology BigOperators

noncomputable section

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
  [MeasurableSpace U] [BorelSpace U] [MeasurableSpace V] [BorelSpace V]
  {f : U → V} {s : Set U}

/-- A countable cover of injective derivative values, with uniform antilipschitz
and Jacobian bounds and accuracy adapted to the lower area inequality. -/
theorem exists_seq_ball_cover_lower_aux {W : Set (U →L[ℝ] V)} (hW : W.Nonempty)
    (hWinj : ∀ C ∈ W, Injective C) {τ : ℝ} (hτ : 1 < τ) :
    ∃ (B : ℕ → U →L[ℝ] V) (ρ : ℕ → ℝ) (K δ : ℕ → ℝ≥0),
      (∀ k, 0 < δ k ∧ δ k * K k < 1 ∧
        (((((1 - δ k * K k)⁻¹) ^ finrank ℝ U : ℝ≥0) : ℝ) ≤ τ)) ∧
      (∀ k, ∀ C : U →L[ℝ] V, dist C (B k) < ρ k →
        AntilipschitzWith (K k) C ∧ C.normDet ≤ τ * (B k).normDet ∧
          (B k).normDet ≤ τ * C.normDet) ∧
      ∀ C ∈ W, ∃ k, dist C (B k) < ρ k := by
  have hδex (K : ℝ≥0) (m : ℕ) : ∃ δ : ℝ≥0, 0 < δ ∧ δ * K < 1 ∧
      (((((1 - δ * K)⁻¹) ^ m : ℝ≥0) : ℝ) ≤ τ) := by
    have hc : ContinuousAt (fun r : ℝ => ((1 - r * (K : ℝ))⁻¹) ^ m) 0 := by
      have hbase : ContinuousAt (fun r : ℝ => 1 - r * (K : ℝ)) 0 := by fun_prop
      have hne : (1 : ℝ) - 0 * (K : ℝ) ≠ 0 := by simp
      exact (hbase.inv₀ hne).pow m
    have ht : Tendsto (fun r : ℝ => ((1 - r * (K : ℝ))⁻¹) ^ m) (𝓝 0) (𝓝 1) := by
      convert hc.tendsto using 1 <;> simp
    have h₁ : ∀ᶠ r : ℝ in 𝓝 0, ((1 - r * (K : ℝ))⁻¹) ^ m < τ :=
      ht.eventually_lt_const hτ
    have h₂ : ∀ᶠ r : ℝ in 𝓝 0, r * (K : ℝ) < 1 := by
      have hc₂ : ContinuousAt (fun r : ℝ => r * (K : ℝ)) 0 := by fun_prop
      have ht₂ : Tendsto (fun r : ℝ => r * (K : ℝ)) (𝓝 0) (𝓝 0) := by
        simpa using hc₂.tendsto
      exact ht₂.eventually_lt_const zero_lt_one
    obtain ⟨r, ⟨hrτ, hrK⟩, hr⟩ := ((h₁.and h₂).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) |>.exists
    refine ⟨r.toNNReal, Real.toNNReal_pos.2 hr, ?_, ?_⟩
    · rw [← NNReal.coe_lt_coe]
      simpa [Real.coe_toNNReal _ hr.le] using hrK
    · have hle : (r.toNNReal * K : ℝ≥0) ≤ 1 := by
        rw [← NNReal.coe_le_coe]
        simpa [Real.coe_toNNReal _ hr.le] using hrK.le
      rw [NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_sub hle,
        NNReal.coe_one, NNReal.coe_mul, Real.coe_toNNReal _ hr.le]
      exact hrτ.le
  set G := {B : U →L[ℝ] V | Injective B}
  choose ρ hρ K hK using fun B : G =>
    exists_ball_antilipschitzWith_normDet_le_aux (B : U →L[ℝ] V) B.property hτ
  choose δ hδ using fun B : G => hδex (K B) (finrank ℝ U)
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun B : G => ball (B : U →L[ℝ] V) (ρ B)) fun _ => isOpen_ball
  have hcover : ∀ C ∈ W, ∃ B ∈ T, C ∈ ball (B : U →L[ℝ] V) (ρ B) := by
    intro C hC
    have hmem : C ∈ ⋃ B : G, ball (B : U →L[ℝ] V) (ρ B) :=
      mem_iUnion.2 ⟨⟨C, hWinj C hC⟩, mem_ball_self (hρ _)⟩
    rw [← hTU] at hmem
    simpa only [mem_iUnion, exists_prop] using hmem
  obtain ⟨C₀, hC₀⟩ := hW
  obtain ⟨b, rfl⟩ := hTc.exists_eq_range (let ⟨B, hB, _⟩ := hcover C₀ hC₀; ⟨B, hB⟩)
  refine ⟨fun k => b k, fun k => ρ (b k), fun k => K (b k), fun k => δ (b k),
    fun k => hδ (b k), fun k => hK (b k), fun C hC => ?_⟩
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hcover C hC
  exact ⟨k, hk⟩

end
end CountingOMinimal.Federer

namespace CountingOMinimal.Federer

open MeasureTheory Measure Set Filter Metric Module Function
open scoped NNReal ENNReal Topology BigOperators

noncomputable section

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
  [MeasurableSpace U] [BorelSpace U] [MeasurableSpace V] [BorelSpace V]
  {f : U → V} {s : Set U}

/-- Partition a regular locus into pieces with a lower area estimate, up to the
arbitrary factor `τ⁻³`. -/
theorem exists_partition_lower_aux (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x) (hinj : ∀ x ∈ s, Injective (fderiv ℝ f x))
    (hsne : s.Nonempty) {τ : ℝ} (hτ : 1 < τ) :
    ∃ P : ℕ × ℕ → Set U, (∀ p, MeasurableSet (P p)) ∧ Pairwise (Disjoint on P) ∧
      ⋃ p, P p = s ∧ ∀ p, ENNReal.ofReal ((τ⁻¹) ^ 3) *
        (∫⁻ x in P p, ENNReal.ofReal (fderiv ℝ f x).normDet) ≤
          μHE[finrank ℝ U] (f '' P p) := by
  obtain ⟨B, ρ, K, δ, hδ, hK, hcover⟩ :=
    exists_seq_ball_cover_lower_aux (hsne.image (fderiv ℝ f))
      (by rintro _ ⟨x, hx, rfl⟩; exact hinj x hx) hτ
  set S : ℕ → Set U := fun k => s ∩ fderiv ℝ f ⁻¹' ball (B k) (ρ k)
  have hSm (k : ℕ) : MeasurableSet (S k) :=
    hs.inter (measurable_fderiv ℝ f isOpen_ball.measurableSet)
  set D := disjointed S
  have hDS (k : ℕ) : D k ⊆ S k := disjointed_subset S k
  choose t A ht_disj ht_meas ht_cover ht_approx ht_A using fun k =>
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f (D k) (fderiv ℝ f)
      (fun x hx => (hd x (hDS k hx).1).hasFDerivAt.hasFDerivWithinAt) (fun _ => δ k)
      fun _ => (hδ k).1.ne'
  refine ⟨fun p => D p.1 ∩ t p.1 p.2,
    fun p => (MeasurableSet.disjointed hSm p.1).inter (ht_meas p.1 p.2), ?_, ?_, ?_⟩
  · rintro ⟨k, n⟩ ⟨k', n'⟩ hne
    by_cases hk : k = k'
    · subst hk
      exact (ht_disj k fun hn => hne (Prod.ext rfl hn)).mono inter_subset_right
        inter_subset_right
    · exact (disjoint_disjointed S hk).mono inter_subset_left inter_subset_left
  · refine Subset.antisymm (iUnion_subset fun p => inter_subset_left.trans
      ((hDS p.1).trans inter_subset_left)) fun x hx => ?_
    obtain ⟨k, hk⟩ := hcover _ (mem_image_of_mem _ hx)
    obtain ⟨k', hk'⟩ := mem_iUnion.1 (by rw [iUnion_disjointed]; exact mem_iUnion.2 ⟨k, hx, hk⟩ :
      x ∈ ⋃ k, D k)
    obtain ⟨n, hn⟩ := mem_iUnion.1 (ht_cover k' hk')
    exact mem_iUnion.2 ⟨(k', n), hk', hn⟩
  · rintro ⟨k, n⟩
    rcases (D k ∩ t k n).eq_empty_or_nonempty with h | ⟨x₁, hx₁⟩
    · simp [h]
    obtain ⟨y, hy, hAy⟩ := ht_A k ⟨x₁, hx₁.1⟩ n
    obtain ⟨hAanti, -, hBA⟩ := hK k (A k n) (by rw [hAy]; exact (hDS k hy).2)
    have hlow := CountingOMinimal.FedererMain.ApproximatesLinearOn.ofReal_normDet_mul_volume_le
      (ht_approx k n) hAanti (hδ k).2.1
    let c : ℝ≥0 := ((1 - δ k * K k)⁻¹) ^ finrank ℝ U
    change ENNReal.ofReal (A k n).normDet * volume (D k ∩ t k n) ≤
      (c : ℝ≥0∞) * μHE[finrank ℝ U] (f '' (D k ∩ t k n)) at hlow
    have hτ0 : 0 ≤ τ := zero_le_one.trans hτ.le
    have hu0 : 0 ≤ τ⁻¹ := inv_nonneg.2 hτ0
    have hJA (x : U) (hx : x ∈ D k ∩ t k n) :
        (τ⁻¹) ^ 2 * (fderiv ℝ f x).normDet ≤ (A k n).normDet := by
      obtain ⟨-, hJB, -⟩ := hK k (fderiv ℝ f x) (hDS k hx.1).2
      have hJ : (fderiv ℝ f x).normDet ≤ τ ^ 2 * (A k n).normDet := by
        calc
          (fderiv ℝ f x).normDet ≤ τ * (B k).normDet := hJB
          _ ≤ τ * (τ * (A k n).normDet) := by gcongr
          _ = τ ^ 2 * (A k n).normDet := by ring
      calc
        (τ⁻¹) ^ 2 * (fderiv ℝ f x).normDet ≤
            (τ⁻¹) ^ 2 * (τ ^ 2 * (A k n).normDet) := by gcongr
        _ = (A k n).normDet := by
          field_simp [ne_of_gt (zero_lt_one.trans hτ)]
    have hcompare : ENNReal.ofReal ((τ⁻¹) ^ 2) *
          (∫⁻ x in D k ∩ t k n, ENNReal.ofReal (fderiv ℝ f x).normDet) ≤
        ENNReal.ofReal (A k n).normDet * volume (D k ∩ t k n) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← setLIntegral_const]
      refine setLIntegral_mono' ((MeasurableSet.disjointed hSm k).inter (ht_meas k n))
        fun x hx => ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg (τ⁻¹))]
      exact ENNReal.ofReal_le_ofReal (hJA x hx)
    have hfactor : ENNReal.ofReal (τ⁻¹) * (c : ℝ≥0∞) ≤ 1 := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hu0, ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      calc
        τ⁻¹ * (c : ℝ) ≤ τ⁻¹ * τ := by
          gcongr
          exact (hδ k).2.2
        _ = 1 := inv_mul_cancel₀ (ne_of_gt (zero_lt_one.trans hτ))
    calc
      ENNReal.ofReal ((τ⁻¹) ^ 3) *
          (∫⁻ x in D k ∩ t k n, ENNReal.ofReal (fderiv ℝ f x).normDet) =
          ENNReal.ofReal (τ⁻¹) * (ENNReal.ofReal ((τ⁻¹) ^ 2) *
            (∫⁻ x in D k ∩ t k n, ENNReal.ofReal (fderiv ℝ f x).normDet)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hu0]
        congr 2
        ring
      _ ≤ ENNReal.ofReal (τ⁻¹) *
          (ENNReal.ofReal (A k n).normDet * volume (D k ∩ t k n)) := by gcongr
      _ ≤ ENNReal.ofReal (τ⁻¹) *
          ((c : ℝ≥0∞) * μHE[finrank ℝ U] (f '' (D k ∩ t k n))) := by gcongr
      _ = (ENNReal.ofReal (τ⁻¹) * (c : ℝ≥0∞)) *
          μHE[finrank ℝ U] (f '' (D k ∩ t k n)) := by rw [mul_assoc]
      _ ≤ 1 * μHE[finrank ℝ U] (f '' (D k ∩ t k n)) := by gcongr
      _ = μHE[finrank ℝ U] (f '' (D k ∩ t k n)) := one_mul _

end
end CountingOMinimal.Federer

namespace CountingOMinimal.Federer

open MeasureTheory Measure Set Filter Metric Module Function
open scoped NNReal ENNReal Topology BigOperators

noncomputable section

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
  [MeasurableSpace U] [BorelSpace U] [MeasurableSpace V] [BorelSpace V]
  {f : U → V} {s : Set U}

/-- Lower area estimate on an injective regular locus, up to `τ⁻³`. -/
theorem ofReal_inv_three_mul_lintegral_normDet_le_euclideanHausdorffMeasure_image_aux
    (hs : MeasurableSet s) (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hinj : ∀ x ∈ s, Injective (fderiv ℝ f x)) (hfi : InjOn f s)
    {τ : ℝ} (hτ : 1 < τ) :
    ENNReal.ofReal ((τ⁻¹) ^ 3) *
        (∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).normDet) ≤
      μHE[finrank ℝ U] (f '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · simp
  obtain ⟨P, hPm, hPd, hPU, hpiece⟩ := exists_partition_lower_aux hs hd hinj hsne hτ
  have hPs (p : ℕ × ℕ) : P p ⊆ s := by
    intro x hx
    rw [← hPU]
    exact mem_iUnion.2 ⟨p, hx⟩
  have him (p : ℕ × ℕ) : MeasurableSet (f '' P p) := by
    apply (hPm p).image_of_continuousOn_injOn _ (hfi.mono (hPs p))
    intro x hx
    exact (hd x (hPs p hx)).continuousAt.continuousWithinAt
  have hid : Pairwise (Disjoint on fun p => f '' P p) := by
    intro p q hpq
    change Disjoint (f '' P p) (f '' P q)
    rw [Set.disjoint_left]
    intro z hzP hzQ
    obtain ⟨x, hxP, rfl⟩ := hzP
    obtain ⟨y, hyQ, hyx⟩ := hzQ
    have hxy : x = y := hfi (hPs p hxP) (hPs q hyQ) hyx.symm
    subst y
    exact Set.disjoint_left.1 (hPd hpq) hxP hyQ
  calc
    ENNReal.ofReal ((τ⁻¹) ^ 3) *
        (∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).normDet) =
        ENNReal.ofReal ((τ⁻¹) ^ 3) * ∑' p,
          (∫⁻ x in P p, ENNReal.ofReal (fderiv ℝ f x).normDet) := by
      rw [← lintegral_iUnion hPm hPd, hPU]
    _ = ∑' p, ENNReal.ofReal ((τ⁻¹) ^ 3) *
          (∫⁻ x in P p, ENNReal.ofReal (fderiv ℝ f x).normDet) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' p, μHE[finrank ℝ U] (f '' P p) := tsum_le_tsum hpiece
    _ = μHE[finrank ℝ U] (⋃ p, f '' P p) := (measure_iUnion hid him).symm
    _ = μHE[finrank ℝ U] (f '' s) := by rw [← image_iUnion, hPU]

end
end CountingOMinimal.Federer

namespace CountingOMinimal.Federer

open MeasureTheory Measure Set Filter Metric Module Function
open scoped NNReal ENNReal Topology BigOperators

noncomputable section

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
  [MeasurableSpace U] [BorelSpace U] [MeasurableSpace V] [BorelSpace V]
  {f : U → V} {s : Set U}

/-- **Sharp lower area inequality.**  On a measurable set where `f` has an
injective full derivative and is itself injective, the source-dimensional
Jacobian integral is at most the normalised Hausdorff measure of the image. -/
theorem lintegral_normDet_fderiv_le_euclideanHausdorffMeasure_image_aux
    (hs : MeasurableSet s) (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hinj : ∀ x ∈ s, Injective (fderiv ℝ f x)) (hfi : InjOn f s) :
    (∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).normDet) ≤
      μHE[finrank ℝ U] (f '' s) := by
  have hlim {a b : ℝ≥0∞}
      (h : ∀ τ : ℝ, 1 < τ → ENNReal.ofReal ((τ⁻¹) ^ 3) * a ≤ b) : a ≤ b := by
    have hi : ContinuousAt (fun τ : ℝ => τ⁻¹) 1 :=
      continuousAt_id.inv₀ (by norm_num)
    have hcont : ContinuousAt (fun τ : ℝ => (τ⁻¹) ^ 3) 1 := hi.pow 3
    have ht : Tendsto (fun τ : ℝ => (τ⁻¹) ^ 3) (𝓝[>] 1) (𝓝 1) := by
      convert hcont.tendsto.mono_left nhdsWithin_le_nhds using 1 <;> simp
    have hof : Tendsto (fun τ : ℝ => ENNReal.ofReal ((τ⁻¹) ^ 3))
        (𝓝[>] 1) (𝓝 1) := by
      simpa using ENNReal.tendsto_ofReal ht
    have hmul : Tendsto (fun τ : ℝ => ENNReal.ofReal ((τ⁻¹) ^ 3) * a)
        (𝓝[>] 1) (𝓝 a) := by
      simpa using ENNReal.Tendsto.mul_const hof
        (Or.inl (by simp : (1 : ℝ≥0∞) ≠ 0))
    exact le_of_tendsto hmul (eventually_nhdsWithin_of_forall fun τ hτ => h τ hτ)
  exact hlim fun _ hτ =>
    ofReal_inv_three_mul_lintegral_normDet_le_euclideanHausdorffMeasure_image_aux
      hs hd hinj hfi hτ

/-- Sharp lower area inequality with a supplied derivative. -/
theorem lintegral_normDet_le_euclideanHausdorffMeasure_image_aux
    {g : U → V} {g' : U → U →L[ℝ] V} (hs : MeasurableSet s)
    (hg : ∀ x ∈ s, HasFDerivAt g (g' x) x) (hg' : ∀ x ∈ s, Injective (g' x))
    (hgi : InjOn g s) :
    (∫⁻ x in s, ENNReal.ofReal (g' x).normDet) ≤
      μHE[finrank ℝ U] (g '' s) := by
  calc
    (∫⁻ x in s, ENNReal.ofReal (g' x).normDet) =
        ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ g x).normDet :=
      setLIntegral_congr_fun hs fun x hx => by rw [(hg x hx).fderiv]
    _ ≤ μHE[finrank ℝ U] (g '' s) :=
      lintegral_normDet_fderiv_le_euclideanHausdorffMeasure_image_aux hs
        (fun x hx => (hg x hx).differentiableAt)
        (fun x hx => (hg x hx).fderiv ▸ hg' x hx) hgi

#print axioms exists_seq_ball_cover_lower_aux
#print axioms exists_partition_lower_aux
#print axioms ofReal_inv_three_mul_lintegral_normDet_le_euclideanHausdorffMeasure_image_aux
#print axioms lintegral_normDet_fderiv_le_euclideanHausdorffMeasure_image_aux
#print axioms lintegral_normDet_le_euclideanHausdorffMeasure_image_aux

end
end CountingOMinimal.Federer
