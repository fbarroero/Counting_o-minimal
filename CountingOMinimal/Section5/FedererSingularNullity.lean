/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

Portions of this file are adapted from the Tau Ceti library
(https://github.com/TauCetiProject/TauCeti, commit fe8dc1699e1f6211a389ed63ec82ce109065427c,
2026-12-06), released under the Apache License, Version 2.0. The upstream files carry the notice

  Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: The Tau Ceti contributors

From `TauCeti/MeasureTheory/Function/AreaFormula/Basic.lean`:
`approximatesLinearOn_euclideanHausdorffMeasure_image_le_aux`
(`ApproximatesLinearOn.euclideanHausdorffMeasure_image_le`), `exists_seq_ball_cover_upper_aux`
(`exists_seq_ball_cover`), `exists_partition_upper_aux` (`exists_partition_le_and_le`),
`euclideanHausdorffMeasure_image_le_lintegral_normDet_of_one_lt_aux`
(`euclideanHausdorffMeasure_image_le_and_lintegral_le_of_one_lt`),
`euclideanHausdorffMeasure_image_le_lintegral_normDet_fderiv_aux`
(`lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image`),
`euclideanHausdorffMeasure_image_le_lintegral_normDet_aux` and
`euclideanHausdorffMeasure_image_le_lintegral_normDet_factor_aux`
(`euclideanHausdorffMeasure_image_le_lintegral_normDet`).
From `TauCeti/MeasureTheory/Function/AreaFormula/Lipschitz.lean`:
`euclideanHausdorffMeasure_image_eq_zero_of_bounded_aux`
(`euclideanHausdorffMeasure_image_eq_zero_of_bounded`),
`measurableSet_setOf_differentiableAt_normDet_ne_zero_aux`
(`measurableSet_setOf_differentiableAt_normDet_ne_zero`),
`euclideanHausdorffMeasure_image_eq_zero_of_normDet_fderiv_eq_zero`,
`lipschitzWith_euclideanHausdorffMeasure_image_compl_regular_aux`
(`LipschitzWith.euclideanHausdorffMeasure_image_compl_setOf_regular`) and
`lipschitzWith_euclideanHausdorffMeasure_image_zero_jacobian_aux`
(`LipschitzWith.euclideanHausdorffMeasure_image_setOf_normDet_fderiv_eq_zero`).
From `TauCeti/Analysis/InnerProductSpace/NormDet.lean`: `continuous_normDet_aux`
(`ContinuousLinearMap.continuous_normDet`) and `exists_ball_antilipschitzWith_normDet_le_aux`
(`ContinuousLinearMap.exists_ball_antilipschitzWith_normDet_le`).
These declarations were modified for this repository: they were placed in its namespaces, renamed
where an upstream name is given in parentheses, and edited, to a degree that varies from one
declaration to the next. See NOTICE.

# §5: the singular locus of a Lipschitz map is null, and the upper area inequality

Theorem 5.7 (Federer 3.2.27) needs two facts about a Lipschitz `f : U → V` between inner product
spaces of dimensions `j ≤ n` that are *not* in Mathlib at this pin:

* `euclideanHausdorffMeasure_image_le_lintegral_normDet_aux` — the **upper area inequality**
  `μHE[j] (f '' s) ≤ ∫⁻ x in s, ofReal (normDet (fderiv f x))` on a measurable set where `f` is
  differentiable with injective derivative.  This is the codimension form of Mathlib's
  equal-dimension result;
* `euclideanHausdorffMeasure_image_eq_zero_of_normDet_fderiv_eq_zero` — **the singular locus is
  null**: if `f` is differentiable at every point of `s` and `normDet (fderiv f x) = 0` there, then
  `μHE[j] (f '' s) = 0`.  The proof is the lifting trick: the map `x ↦ (f x, ε x)` has injective
  linearisation `ι₁ ∘ Df + ε ι₂`, the upper area inequality bounds the image by the integral of its
  Jacobian, and `normDet (ι₁ ∘ Df) = normDet Df = 0` while the Jacobians converge boundedly as
  `ε → 0`.  `s` need not be measurable and `f` need not be Lipschitz;
* `lipschitzWith_euclideanHausdorffMeasure_image_compl_regular_aux`,
  `lipschitzWith_euclideanHausdorffMeasure_image_zero_jacobian_aux` — the same for a globally
  Lipschitz map, including the non-differentiable locus.

Provenance: swarm `smxg6gcoz`, member m4; recompiled and axiom-audited by the coordinator.  Every
declaration prints only [propext, Classical.choice, Quot.sound].
-/
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Topology.Instances.Matrix

namespace CountingOMinimal.Federer

open MeasureTheory Measure Set Filter Metric Module Function
open scoped NNReal ENNReal Topology

noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

/-- Normalised Hausdorff measure under a Lipschitz map. -/
theorem lipschitzOnWith_euclideanHausdorffMeasure_image_le_aux {f : X → Y} {s : Set X}
    {K : ℝ≥0} (hf : LipschitzOnWith K f s) (d : ℕ) :
    μHE[d] (f '' s) ≤ (K : ℝ≥0∞) ^ d * μHE[d] s := by
  have h := hf.hausdorffMeasure_image_le (d := (d : ℝ)) (by positivity)
  rw [MeasureTheory.Measure.euclideanHausdorffMeasure_def,
    MeasureTheory.Measure.euclideanHausdorffMeasure_def]
  simp only [smul_apply]
  calc MeasureTheory.Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d)))
        μH[d] * μH[d] (f '' s)
      ≤ MeasureTheory.Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d)))
          μH[d] * ((K : ℝ≥0∞) ^ (d : ℝ) * μH[d] s) := by gcongr
    _ = (K : ℝ≥0∞) ^ (d : ℝ) *
          (MeasureTheory.Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d)))
            μH[d] * μH[d] s) := by rw [mul_left_comm]
    _ = (K : ℝ≥0∞) ^ d * μHE[d] s := by
      rw [ENNReal.rpow_natCast, MeasureTheory.Measure.euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def, smul_eq_mul]

/-- Upper area estimate on a piece with an injective linear approximation. -/
theorem approximatesLinearOn_euclideanHausdorffMeasure_image_le_aux
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [InnerProductSpace ℝ Y]
    {f : X → Y} {A : X →L[ℝ] Y} {s : Set X} {δ K : ℝ≥0}
    (hf : ApproximatesLinearOn f A s δ) (hA : AntilipschitzWith K A) :
    μHE[finrank ℝ X] (f '' s) ≤
      ((1 + δ * K) ^ finrank ℝ X : ℝ≥0) * (ENNReal.ofReal A.normDet * volume s) := by
  classical
  set g : Y → Y := f ∘ Function.invFun A with hg_def
  have hg (x : X) : g (A x) = f x := by
    simp only [hg_def, Function.comp_apply]
    rw [Function.leftInverse_invFun hA.injective x]
  have himage : f '' s = g '' (A '' s) := by
    rw [image_image]
    simp only [hg]
  have hlip : LipschitzOnWith (1 + δ * K) g (A '' s) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hxy : ‖x - y‖ ≤ K * ‖A x - A y‖ := by
      simpa [dist_eq_norm] using hA.le_mul_dist x y
    rw [hg, hg, dist_eq_norm, dist_eq_norm, NNReal.coe_add, NNReal.coe_one, NNReal.coe_mul]
    calc ‖f x - f y‖ = ‖(A x - A y) + (f x - f y - A (x - y))‖ := by rw [map_sub]; abel_nf
      _ ≤ ‖A x - A y‖ + ‖f x - f y - A (x - y)‖ := norm_add_le _ _
      _ ≤ ‖A x - A y‖ + δ * (K * ‖A x - A y‖) := by
          gcongr
          exact (hf x hx y hy).trans (by gcongr)
      _ = (1 + δ * K) * ‖A x - A y‖ := by ring
  rw [himage, ENNReal.coe_pow,
    ← (A : X →ₗ[ℝ] Y).euclideanHausdorffMeasure_image_eq_normDet_mul_volume]
  exact lipschitzOnWith_euclideanHausdorffMeasure_image_le_aux hlip _
variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- The source-dimensional Jacobian depends continuously on a continuous linear map. -/
theorem continuous_normDet_aux :
    Continuous fun A : U →L[ℝ] V => A.normDet := by
  let b := stdOrthonormalBasis ℝ U
  have h (A : U →L[ℝ] V) :
      A.normDet = √(Matrix.gram ℝ fun i => A (b i)).det := by
    have hsq := (A : U →ₗ[ℝ] V).normDet_sq_eq_det_gram b
    simp only [RCLike.ofReal_real_eq_id, id] at hsq
    exact (hsq ▸ Real.sqrt_sq A.normDet_nonneg).symm
  simp_rw [h]
  refine Continuous.sqrt (Continuous.matrix_det (continuous_matrix fun i j => ?_))
  simp only [Matrix.gram_apply]
  fun_prop

omit [FiniteDimensional ℝ V] in
/-- A neighbourhood of an injective linear map with uniform antilipschitz and Jacobian bounds. -/
theorem exists_ball_antilipschitzWith_normDet_le_aux (B : U →L[ℝ] V)
    (hB : Injective B) {τ : ℝ} (hτ : 1 < τ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ K : ℝ≥0, ∀ C : U →L[ℝ] V, dist C B < ρ →
      AntilipschitzWith K C ∧ C.normDet ≤ τ * B.normDet ∧ B.normDet ≤ τ * C.normDet := by
  obtain ⟨K₀, hK₀pos, hK₀⟩ :=
    (B : U →ₗ[ℝ] V).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hB)
  have hJ : 0 < B.normDet := lt_of_le_of_ne B.normDet_nonneg
    (Ne.symm fun h => (LinearMap.normDet_eq_zero_iff_ker_ne_bot.1 h)
      (LinearMap.ker_eq_bot.2 hB))
  have hev : ∀ᶠ C in 𝓝 B, C.normDet ∈ Ioo (B.normDet / τ) (τ * B.normDet) :=
    (continuous_normDet_aux.tendsto B).eventually
      (Ioo_mem_nhds (div_lt_self hJ hτ) (lt_mul_of_one_lt_left hJ hτ))
  obtain ⟨ε, hε, hεJ⟩ := Metric.eventually_nhds_iff.1 hev
  have hK₀' : (0 : ℝ) < K₀ := hK₀pos
  refine ⟨min ε (1 / (2 * K₀)), lt_min hε (by positivity), 2 * K₀,
    fun C hC => ⟨?_, ?_, ?_⟩⟩
  · refine ContinuousLinearMap.antilipschitz_of_bound C fun x => ?_
    have h1 : ‖x‖ ≤ K₀ * ‖B x‖ := by simpa using hK₀.le_mul_dist x 0
    have h2 : ‖B - C‖ ≤ 1 / (2 * K₀) := by
      rw [← dist_eq_norm, dist_comm]
      exact hC.le.trans (min_le_right _ _)
    have h3 : ‖B x‖ ≤ ‖C x‖ + 1 / (2 * K₀) * ‖x‖ := by
      calc ‖B x‖ = ‖C x + (B - C) x‖ := by simp
        _ ≤ ‖C x‖ + ‖(B - C) x‖ := norm_add_le _ _
        _ ≤ ‖C x‖ + 1 / (2 * K₀) * ‖x‖ := by
            gcongr
            exact ((B - C).le_opNorm x).trans (by gcongr)
    have h4 : K₀ * (1 / (2 * K₀) * ‖x‖) = ‖x‖ / 2 := by field_simp
    push_cast
    nlinarith
  · exact (hεJ (hC.trans_le (min_le_left _ _))).2.le
  · have h := (hεJ (hC.trans_le (min_le_left _ _))).1
    rw [div_lt_iff₀ (zero_lt_one.trans hτ)] at h
    linarith


variable [MeasurableSpace U] [BorelSpace U] [MeasurableSpace V] [BorelSpace V]
  {f : U → V} {s : Set U}

/-- A countable cover of injective derivative values, with uniform one-sided area controls. -/
theorem exists_seq_ball_cover_upper_aux {W : Set (U →L[ℝ] V)} (hW : W.Nonempty)
    (hWinj : ∀ C ∈ W, Injective C) {τ : ℝ} (hτ : 1 < τ) :
    ∃ (B : ℕ → U →L[ℝ] V) (ρ : ℕ → ℝ) (K δ : ℕ → ℝ≥0),
      (∀ k, 0 < δ k ∧ (((1 + δ k * K k) ^ finrank ℝ U : ℝ≥0) : ℝ) ≤ τ) ∧
      (∀ k, ∀ C : U →L[ℝ] V, dist C (B k) < ρ k →
        AntilipschitzWith (K k) C ∧ C.normDet ≤ τ * (B k).normDet ∧
          (B k).normDet ≤ τ * C.normDet) ∧
      ∀ C ∈ W, ∃ k, dist C (B k) < ρ k := by
  set G := {B : U →L[ℝ] V | Injective B}
  choose ρ hρ K hK using fun B : G =>
    exists_ball_antilipschitzWith_normDet_le_aux (B : U →L[ℝ] V) B.property hτ
  have hδex (K : ℝ≥0) (m : ℕ) : ∃ δ : ℝ≥0, 0 < δ ∧
      (((1 + δ * K) ^ m : ℝ≥0) : ℝ) ≤ τ := by
    have hc : ContinuousAt (fun δ : ℝ => (1 + δ * (K : ℝ)) ^ m) 0 := by fun_prop
    have ht : Tendsto (fun δ : ℝ => (1 + δ * (K : ℝ)) ^ m) (𝓝 0) (𝓝 1) := by
      simpa using hc.tendsto
    have h₁ : ∀ᶠ δ : ℝ in 𝓝 0, (1 + δ * K) ^ m < τ :=
      ht.eventually_lt_const hτ
    obtain ⟨δ, h₁, hδ⟩ :=
      ((h₁.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    refine ⟨δ.toNNReal, Real.toNNReal_pos.2 hδ, ?_⟩
    rw [NNReal.coe_pow, NNReal.coe_add, NNReal.coe_one, NNReal.coe_mul,
      Real.coe_toNNReal _ (le_of_lt hδ)]
    exact h₁.le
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


/-- Partition a regular locus into pieces with an upper area estimate, up to an arbitrary
factor `τ³`. -/
theorem exists_partition_upper_aux (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x) (hinj : ∀ x ∈ s, Injective (fderiv ℝ f x))
    (hsne : s.Nonempty) {τ : ℝ} (hτ : 1 < τ) :
    ∃ P : ℕ × ℕ → Set U, (∀ p, MeasurableSet (P p)) ∧ Pairwise (Disjoint on P) ∧
      ⋃ p, P p = s ∧ ∀ p, μHE[finrank ℝ U] (f '' P p) ≤
        ENNReal.ofReal (τ ^ 3) * ∫⁻ x in P p, ENNReal.ofReal (fderiv ℝ f x).normDet := by
  obtain ⟨B, ρ, K, δ, hδ, hK, hcover⟩ :=
    exists_seq_ball_cover_upper_aux (hsne.image (fderiv ℝ f))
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
    obtain ⟨hAanti, hA₁, hA₂⟩ := hK k (A k n) (by rw [hAy]; exact (hDS k hy).2)
    have hτ0 : 0 ≤ τ := zero_le_one.trans hτ.le
    have hfactor : (((1 + δ k * K k) ^ finrank ℝ U : ℝ≥0) : ℝ≥0∞) ≤
        ENNReal.ofReal τ := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (hδ k).2
    have hτ3 : τ ^ 3 = τ * τ ^ 2 := by ring
    rw [hτ3]
    calc μHE[finrank ℝ U] (f '' (D k ∩ t k n))
        ≤ ((1 + δ k * K k) ^ finrank ℝ U : ℝ≥0) *
            (ENNReal.ofReal (A k n).normDet * volume (D k ∩ t k n)) :=
          approximatesLinearOn_euclideanHausdorffMeasure_image_le_aux (ht_approx k n) hAanti
      _ ≤ ENNReal.ofReal τ * ∫⁻ x in D k ∩ t k n,
            ENNReal.ofReal (τ ^ 2) * ENNReal.ofReal (fderiv ℝ f x).normDet := by
          rw [← setLIntegral_const]
          refine mul_le_mul' hfactor (setLIntegral_mono'
            ((MeasurableSet.disjointed hSm k).inter (ht_meas k n)) fun x hx => ?_)
          obtain ⟨-, hx₁', hx₂'⟩ := hK k (fderiv ℝ f x) (hDS k hx.1).2
          rw [← ENNReal.ofReal_mul (sq_nonneg τ)]
          apply ENNReal.ofReal_le_ofReal
          calc (A k n).normDet ≤ τ * (B k).normDet := hA₁
            _ ≤ τ * (τ * (fderiv ℝ f x).normDet) := by gcongr
            _ = τ ^ 2 * (fderiv ℝ f x).normDet := by ring
      _ = ENNReal.ofReal (τ * τ ^ 2) *
            ∫⁻ x in D k ∩ t k n, ENNReal.ofReal (fderiv ℝ f x).normDet := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
            ENNReal.ofReal_mul hτ0]


/-- Upper area estimate on a regular locus, up to `τ³`. -/
theorem euclideanHausdorffMeasure_image_le_lintegral_normDet_of_one_lt_aux
    (hs : MeasurableSet s) (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hinj : ∀ x ∈ s, Injective (fderiv ℝ f x)) {τ : ℝ} (hτ : 1 < τ) :
    μHE[finrank ℝ U] (f '' s) ≤
      ENNReal.ofReal (τ ^ 3) * ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).normDet := by
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · simp
  obtain ⟨P, hPm, hPd, hPU, hpiece⟩ := exists_partition_upper_aux hs hd hinj hsne hτ
  calc μHE[finrank ℝ U] (f '' s) = μHE[finrank ℝ U] (⋃ p, f '' P p) := by
        rw [← image_iUnion, hPU]
    _ ≤ ∑' p, μHE[finrank ℝ U] (f '' P p) := measure_iUnion_le _
    _ ≤ ∑' p, ENNReal.ofReal (τ ^ 3) *
          ∫⁻ x in P p, ENNReal.ofReal (fderiv ℝ f x).normDet := tsum_le_tsum hpiece
    _ = ENNReal.ofReal (τ ^ 3) * ∑' p,
          ∫⁻ x in P p, ENNReal.ofReal (fderiv ℝ f x).normDet := ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (τ ^ 3) * ∫⁻ x in ⋃ p, P p,
          ENNReal.ofReal (fderiv ℝ f x).normDet := by rw [lintegral_iUnion hPm hPd]
    _ = ENNReal.ofReal (τ ^ 3) * ∫⁻ x in s,
          ENNReal.ofReal (fderiv ℝ f x).normDet := by rw [hPU]

/-- Upper area formula on a measurable set where the full derivative exists and is injective.
Neither global injectivity nor a Lipschitz hypothesis is needed. -/
theorem euclideanHausdorffMeasure_image_le_lintegral_normDet_fderiv_aux
    (hs : MeasurableSet s) (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hinj : ∀ x ∈ s, Injective (fderiv ℝ f x)) :
    μHE[finrank ℝ U] (f '' s) ≤
      ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).normDet := by
  have hlim {a b : ℝ≥0∞} (h : ∀ τ : ℝ, 1 < τ → a ≤ ENNReal.ofReal (τ ^ 3) * b) :
      a ≤ b := by
    rcases eq_or_ne b ⊤ with rfl | hb
    · exact le_top
    have ht : Tendsto (fun τ : ℝ => ENNReal.ofReal (τ ^ 3) * b) (𝓝[>] 1) (𝓝 b) := by
      have h1 : Tendsto (fun τ : ℝ => ENNReal.ofReal (τ ^ 3)) (𝓝[>] 1) (𝓝 1) := by
        simpa using (ENNReal.tendsto_ofReal ((continuous_pow 3).tendsto (1 : ℝ))).mono_left
          nhdsWithin_le_nhds
      simpa using ENNReal.Tendsto.mul_const h1 (Or.inr hb)
    exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun τ hτ => h τ hτ)
  exact hlim fun _ hτ =>
    euclideanHausdorffMeasure_image_le_lintegral_normDet_of_one_lt_aux hs hd hinj hτ

/-- Upper area bound with a supplied derivative. -/
theorem euclideanHausdorffMeasure_image_le_lintegral_normDet_aux
    {g : U → V} {g' : U → U →L[ℝ] V} (hs : MeasurableSet s)
    (hg : ∀ x ∈ s, HasFDerivAt g (g' x) x) (hg' : ∀ x ∈ s, Injective (g' x)) :
    μHE[finrank ℝ U] (g '' s) ≤ ∫⁻ x in s, ENNReal.ofReal (g' x).normDet := by
  calc μHE[finrank ℝ U] (g '' s) ≤
        ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ g x).normDet :=
      euclideanHausdorffMeasure_image_le_lintegral_normDet_fderiv_aux hs
        (fun x hx => (hg x hx).differentiableAt)
        (fun x hx => (hg x hx).fderiv ▸ hg' x hx)
    _ = ∫⁻ x in s, ENNReal.ofReal (g' x).normDet :=
      setLIntegral_congr_fun hs fun x hx => by rw [(hg x hx).fderiv]

/-- Upper area bound through a `1`-Lipschitz factorization. -/
theorem euclideanHausdorffMeasure_image_le_lintegral_normDet_factor_aux
    {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    {h : U → X} {g : U → V} {g' : U → U →L[ℝ] V} {p : V → X}
    (hs : MeasurableSet s) (hp : LipschitzOnWith 1 p (g '' s))
    (hpg : ∀ x ∈ s, p (g x) = h x) (hg : ∀ x ∈ s, HasFDerivAt g (g' x) x)
    (hg' : ∀ x ∈ s, Injective (g' x)) :
    μHE[finrank ℝ U] (h '' s) ≤ ∫⁻ x in s, ENNReal.ofReal (g' x).normDet := by
  have himage : h '' s = p '' (g '' s) := by
    rw [image_image]
    exact (image_congr fun x hx => hpg x hx).symm
  calc μHE[finrank ℝ U] (h '' s) ≤ 1 ^ finrank ℝ U * μHE[finrank ℝ U] (g '' s) := by
        rw [himage]
        simpa using lipschitzOnWith_euclideanHausdorffMeasure_image_le_aux hp (finrank ℝ U)
    _ ≤ ∫⁻ x in s, ENNReal.ofReal (g' x).normDet := by
        rw [one_pow, one_mul]
        exact euclideanHausdorffMeasure_image_le_lintegral_normDet_aux hs hg hg'


/-- Zero-Jacobian nullity on a bounded measurable piece with bounded derivative. -/
theorem euclideanHausdorffMeasure_image_eq_zero_of_bounded_aux
    (hs : MeasurableSet s) (R : ℝ) (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (h0 : ∀ x ∈ s, (fderiv ℝ f x).normDet = 0)
    (hR : ∀ x ∈ s, ‖x‖ ≤ R) (hR' : ∀ x ∈ s, ‖fderiv ℝ f x‖ ≤ R) :
    μHE[finrank ℝ U] (f '' s) = 0 := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ V U).symm.toContinuousLinearMap
  let ι₁ : V →L[ℝ] WithLp 2 (V × U) := e ∘L ContinuousLinearMap.inl ℝ V U
  let ι₂ : U →L[ℝ] WithLp 2 (V × U) := e ∘L ContinuousLinearMap.inr ℝ V U
  let D : ℝ → (U →L[ℝ] V) → U →L[ℝ] WithLp 2 (V × U) :=
    fun ε A => ι₁ ∘L A + ε • ι₂
  have hDsnd (ε : ℝ) (A : U →L[ℝ] V) (v : U) : (D ε A v).snd = ε • v := by
    simp [D, ι₁, ι₂, e]
  have hfst : LipschitzWith 1 (WithLp.fst : WithLp 2 (V × U) → V) :=
    LipschitzWith.of_edist_le WithLp.edist_fst_le
  have hle (ε : ℝ) (hε : ε ≠ 0) : μHE[finrank ℝ U] (f '' s) ≤
      ∫⁻ x in s, ENNReal.ofReal (D ε (fderiv ℝ f x)).normDet :=
    euclideanHausdorffMeasure_image_le_lintegral_normDet_factor_aux hs
      hfst.lipschitzOnWith (fun x _ => by simp [ι₁, ι₂, e])
      (fun x hx => (ι₁.hasFDerivAt.comp x (hd x hx).hasFDerivAt).add
        (ι₂.hasFDerivAt.const_smul ε))
      (fun x _ v w h => smul_right_injective U hε
        (by simpa [hDsnd] using congrArg WithLp.snd h))
  have hcont : Continuous fun B : U →L[ℝ] WithLp 2 (V × U) => B.normDet :=
    continuous_normDet_aux
  have hDcont : Continuous fun p : ℝ × (U →L[ℝ] V) => D p.1 p.2 :=
    (continuous_const.clm_comp continuous_snd).add (continuous_fst.smul continuous_const)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : U →L[ℝ] V) R))
    |>.exists_bound_of_continuousOn (hcont.comp hDcont).continuousOn
  have hlim : Tendsto (fun ε => ∫⁻ x in s, ENNReal.ofReal (D ε (fderiv ℝ f x)).normDet)
      (𝓝 0) (𝓝 (∫⁻ x in s, ENNReal.ofReal (D 0 (fderiv ℝ f x)).normDet)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => ENNReal.ofReal C)
      (Eventually.of_forall fun ε => ?_) ?_ ?_ (Eventually.of_forall fun x => ?_)
    · exact ENNReal.measurable_ofReal.comp ((hcont.comp (continuous_const.clm_comp
        continuous_id |>.add continuous_const)).measurable.comp (measurable_fderiv ℝ f))
    · filter_upwards [Icc_mem_nhds (neg_one_lt_zero : (-1 : ℝ) < 0) zero_lt_one] with ε hε
      refine (ae_restrict_iff' hs).2 (Eventually.of_forall fun x hx => ?_)
      exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans
        (hC (ε, fderiv ℝ f x) ⟨hε, mem_closedBall_zero_iff.2 (hR' x hx)⟩))
    · rw [setLIntegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((measure_mono fun x hx =>
        mem_closedBall_zero_iff.2 (hR x hx)).trans_lt measure_closedBall_lt_top).ne
    · exact (ENNReal.continuous_ofReal.comp (hcont.comp
        (hDcont.comp (continuous_id.prodMk continuous_const)))).tendsto 0
  have hzero : ∫⁻ x in s, ENNReal.ofReal (D 0 (fderiv ℝ f x)).normDet = 0 := by
    refine (setLIntegral_congr_fun hs fun x hx => ?_).trans lintegral_zero
    have h : (D 0 (fderiv ℝ f x) : U →ₗ[ℝ] WithLp 2 (V × U)) =
        (ι₁ : V →ₗ[ℝ] WithLp 2 (V × U)) ∘ₗ (fderiv ℝ f x : U →ₗ[ℝ] V) := by
      simp [D]
    rw [h, LinearMap.normDet_comp]
    simp [h0 x hx]
  rw [hzero] at hlim
  exact le_antisymm (ge_of_tendsto (hlim.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
    (eventually_nhdsWithin_of_forall fun ε hε => hle ε hε)) bot_le


/-- The regular locus is Borel measurable. -/
theorem measurableSet_setOf_differentiableAt_normDet_ne_zero_aux (f : U → V) :
    MeasurableSet {x | DifferentiableAt ℝ f x ∧ (fderiv ℝ f x).normDet ≠ 0} :=
  (measurableSet_of_differentiableAt ℝ f).inter
    (measurableSet_eq_fun (continuous_normDet_aux.measurable.comp
      (measurable_fderiv ℝ f)) measurable_const).compl

/-- **Singular-locus nullity.** If `f` has full derivative at every point of `s` and its
source-dimensional Jacobian vanishes there, then `f '' s` has zero source-dimensional
Euclidean Hausdorff measure. The set `s` need not be measurable. -/
theorem euclideanHausdorffMeasure_image_eq_zero_of_normDet_fderiv_eq_zero
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (h0 : ∀ x ∈ s, (fderiv ℝ f x).normDet = 0) :
    μHE[finrank ℝ U] (f '' s) = 0 := by
  let t : ℕ → Set U := fun n => {x | DifferentiableAt ℝ f x} ∩
    {x | (fderiv ℝ f x).normDet = 0} ∩ {x | ‖x‖ ≤ n} ∩ {x | ‖fderiv ℝ f x‖ ≤ n}
  have ht (n : ℕ) : MeasurableSet (t n) :=
    (((measurableSet_of_differentiableAt ℝ f).inter
      (measurableSet_eq_fun (continuous_normDet_aux.measurable.comp
        (measurable_fderiv ℝ f)) measurable_const)).inter
      (measurableSet_le measurable_norm measurable_const)).inter
      (measurableSet_le (measurable_fderiv ℝ f).norm measurable_const)
  have hst : s ⊆ ⋃ n, t n := fun x hx => by
    obtain ⟨n, hn⟩ := exists_nat_ge (max ‖x‖ ‖fderiv ℝ f x‖)
    exact mem_iUnion.2 ⟨n, ⟨⟨hd x hx, h0 x hx⟩, (le_max_left _ _).trans hn⟩,
      (le_max_right _ _).trans hn⟩
  refine measure_mono_null (image_mono hst) ?_
  rw [image_iUnion]
  exact measure_iUnion_null fun n => euclideanHausdorffMeasure_image_eq_zero_of_bounded_aux
    (ht n) n (fun x hx => hx.1.1.1) (fun x hx => hx.1.1.2)
    (fun x hx => hx.1.2) (fun x hx => hx.2)

/-- A Lipschitz map sends the complement of its differentiability-and-nonzero-Jacobian locus to
a null set. -/
theorem lipschitzWith_euclideanHausdorffMeasure_image_compl_regular_aux
    {K : ℝ≥0} (hf : LipschitzWith K f) :
    μHE[finrank ℝ U]
      (f '' {x | DifferentiableAt ℝ f x ∧ (fderiv ℝ f x).normDet ≠ 0}ᶜ) = 0 := by
  have hN : μHE[finrank ℝ U] {x | ¬DifferentiableAt ℝ f x} = 0 := by
    rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
    exact ae_iff.1 hf.ae_differentiableAt
  have hsub : {x | DifferentiableAt ℝ f x ∧ (fderiv ℝ f x).normDet ≠ 0}ᶜ ⊆
      {x | DifferentiableAt ℝ f x ∧ (fderiv ℝ f x).normDet = 0} ∪
        {x | ¬DifferentiableAt ℝ f x} := fun x hx => by
    by_cases h : DifferentiableAt ℝ f x
    exacts [Or.inl ⟨h, not_not.1 fun h' => hx ⟨h, h'⟩⟩, Or.inr h]
  refine measure_mono_null ((image_mono hsub).trans (image_union _ _ _).subset)
    (measure_union_null ?_ ?_)
  · exact euclideanHausdorffMeasure_image_eq_zero_of_normDet_fderiv_eq_zero
      (fun x hx => hx.1) (fun x hx => hx.2)
  · exact le_antisymm ((lipschitzOnWith_euclideanHausdorffMeasure_image_le_aux
      hf.lipschitzOnWith (finrank ℝ U)).trans (by rw [hN, mul_zero])) bot_le

/-- Sard-nullity of the zero-Jacobian locus of a globally Lipschitz map. -/
theorem lipschitzWith_euclideanHausdorffMeasure_image_zero_jacobian_aux
    {K : ℝ≥0} (hf : LipschitzWith K f) :
    μHE[finrank ℝ U] (f '' {x | (fderiv ℝ f x).normDet = 0}) = 0 := by
  refine measure_mono_null (image_mono ?_)
    (lipschitzWith_euclideanHausdorffMeasure_image_compl_regular_aux hf)
  exact fun x hx h => h.2 hx

#print axioms euclideanHausdorffMeasure_image_le_lintegral_normDet_factor_aux
#print axioms euclideanHausdorffMeasure_image_eq_zero_of_normDet_fderiv_eq_zero
#print axioms lipschitzWith_euclideanHausdorffMeasure_image_compl_regular_aux
#print axioms lipschitzWith_euclideanHausdorffMeasure_image_zero_jacobian_aux

end
end CountingOMinimal.Federer
