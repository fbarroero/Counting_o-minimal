/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: the `j = 1` case of Lemma 5.8 — sharp one-chart bound and finite-chart assembly

* `H_one_chart_le`, `H_one_chart_real_le` — **the single-chart inequality with coefficient
  `chartConst n`**: for a curve `γ : ℝ → Space n` on an interval, each coordinate of which is monotone
  up to a sign and continuous, and whose signed-speed parametrization `pureSpeed σ γ = ∑ᵢ σᵢ γᵢ` is
  strictly monotone,
  `(H n 1).real (γ '' Icc a b) ≤ ∑_{|I| = 1} chartConst n · volume.real (I.restrict '' (γ '' Icc a b))`.
  The reparametrization is genuinely Euclidean 1-Lipschitz and its parameter length is exactly the
  sum of the coordinate projected lengths, so there is no `√n` loss.
* `H_one_curve_of_coordinate_pieces` — the same for a curve whose coordinate is piecewise monotone
  (finitely many pieces), which is what the one-variable monotonicity theorem supplies;
* `H_real_le_of_finite_one_charts` — a finite union of `K` such charts costs a factor `K`;
* `UniformFiniteOneChartCover Z` — **the covering hypothesis**: one `K` (independent of `T`) with each
  fibre `Z_T` covered by at most `K` monotone-coordinate curve charts;
* `lemma_5_8_one_of_uniformFiniteOneChartCover` — **Lemma 5.8 at `j = 1`** from that hypothesis.

What is not proved here: the covering hypothesis itself.  It should follow from a cell decomposition
of the family (each 1-cell of a fibre is a graph over an interval, broken into monotone pieces by
`exists_breakpoints`, with the number of cells uniform in `T`), but that assembly is not in this file.
-/import CountingOMinimal.Section5.AreaFiniteness
import CountingOMinimal.Section5.Lemma54Projections

namespace CountingOMinimal.SmallDimCrofton

open MeasureTheory Set Function Bornology Filter Topology
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

open CountingOMinimal

/-- A chart parameter made from signed coordinate variations, with no artificial
linear term.  Strict monotonicity has to come from a nonconstant coordinate. -/
def pureSpeed {n : ℕ} (σ : Fin n → ℝ) (γ : ℝ → Space n) (t : ℝ) : ℝ :=
  ∑ i, σ i * γ t i

/-- The inverse reparametrization by `pureSpeed`. -/
def pureCurveParam {n : ℕ} (σ : Fin n → ℝ) (γ : ℝ → Space n) (I : Set ℝ)
    (u : Space 1) : Space n :=
  γ (Function.invFunOn (pureSpeed σ γ) I (u 0))

def oneR (t : ℝ) : Space 1 := fun _ => t

lemma pureSpeed_sub {n : ℕ} (σ : Fin n → ℝ) (γ : ℝ → Space n) (s t : ℝ) :
    pureSpeed σ γ t - pureSpeed σ γ s = ∑ i, (σ i * γ t i - σ i * γ s i) := by
  simp only [pureSpeed, Finset.sum_sub_distrib]

lemma coord_dist_le_pureSpeed_sub {n : ℕ} {σ : Fin n → ℝ} {γ : ℝ → Space n}
    {a b : ℝ} {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hmono : ∀ i, MonotoneOn (fun t => σ i * γ t i) (Icc a b)) (i : Fin n) :
    dist (γ t i) (γ s i) ≤ pureSpeed σ γ t - pureSpeed σ γ s := by
  have hdiff (j : Fin n) : 0 ≤ σ j * γ t j - σ j * γ s j :=
    sub_nonneg.mpr (hmono j hs ht hst)
  have heq : |γ t i - γ s i| = σ i * γ t i - σ i * γ s i := by
    have hd := hdiff i
    rcases hσ i with hi | hi
    · simp only [hi, one_mul] at hd ⊢
      exact abs_of_nonneg hd
    · simp only [hi, neg_mul, one_mul] at hd ⊢
      rw [abs_of_nonpos (by linarith : γ t i - γ s i ≤ 0)]
      ring
  rw [Real.dist_eq, heq, pureSpeed_sub]
  exact Finset.single_le_sum (fun j _ => hdiff j) (Finset.mem_univ i)

lemma pureCurveParam_oneR {n : ℕ} {σ : Fin n → ℝ} {γ : ℝ → Space n}
    {a b s : ℝ} (hs : s ∈ Icc a b)
    (hg : StrictMonoOn (pureSpeed σ γ) (Icc a b)) :
    pureCurveParam σ γ (Icc a b) (oneR (pureSpeed σ γ s)) = γ s := by
  have hmem : Function.invFunOn (pureSpeed σ γ) (Icc a b) (pureSpeed σ γ s) ∈
      Icc a b := Function.invFunOn_mem ⟨s, hs, rfl⟩
  have heq := Function.invFunOn_eq (f := pureSpeed σ γ) ⟨s, hs, rfl⟩
  have hrs : Function.invFunOn (pureSpeed σ γ) (Icc a b) (pureSpeed σ γ s) = s :=
    hg.injOn hmem hs heq
  simp only [pureCurveParam, oneR]
  rw [hrs]

lemma lipschitzOnWith_pureCurveParam {n : ℕ} {σ : Fin n → ℝ} {γ : ℝ → Space n}
    {a b : ℝ}
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hmono : ∀ i, MonotoneOn (fun t => σ i * γ t i) (Icc a b))
    (hg : StrictMonoOn (pureSpeed σ γ) (Icc a b)) :
    LipschitzOnWith 1 (pureCurveParam σ γ (Icc a b))
      (oneR '' (pureSpeed σ γ '' Icc a b)) := by
  apply LipschitzOnWith.of_dist_le_mul
  rintro u ⟨v, ⟨s, hs, rfl⟩, rfl⟩ w ⟨z, ⟨t, ht, rfl⟩, rfl⟩
  simp only [NNReal.coe_one, one_mul]
  rw [pureCurveParam_oneR hs hg, pureCurveParam_oneR ht hg]
  have hdist : dist (oneR (pureSpeed σ γ s)) (oneR (pureSpeed σ γ t)) =
      dist (pureSpeed σ γ s) (pureSpeed σ γ t) := by
    change dist (fun _ : Fin 1 => pureSpeed σ γ s)
      (fun _ : Fin 1 => pureSpeed σ γ t) = dist (pureSpeed σ γ s) (pureSpeed σ γ t)
    exact dist_pi_const _ _
  rw [hdist]
  apply (dist_pi_le_iff dist_nonneg).2
  intro i
  rcases le_total s t with hst | hts
  · have hc := coord_dist_le_pureSpeed_sub hs ht hst hσ hmono i
    have hgs : pureSpeed σ γ s ≤ pureSpeed σ γ t := hg.monotoneOn hs ht hst
    rw [Real.dist_eq (pureSpeed σ γ s) (pureSpeed σ γ t),
      abs_of_nonpos (sub_nonpos.mpr hgs)]
    rw [dist_comm (γ s i) (γ t i)]
    simpa only [neg_sub] using hc
  · have hc := coord_dist_le_pureSpeed_sub ht hs hts hσ hmono i
    have hgs : pureSpeed σ γ t ≤ pureSpeed σ γ s := hg.monotoneOn ht hs hts
    rw [Real.dist_eq (pureSpeed σ γ s) (pureSpeed σ γ t),
      abs_of_nonneg (sub_nonneg.mpr hgs)]
    exact hc

lemma pureCurveParam_image {n : ℕ} {σ : Fin n → ℝ} {γ : ℝ → Space n}
    {a b : ℝ} (hg : StrictMonoOn (pureSpeed σ γ) (Icc a b)) :
    pureCurveParam σ γ (Icc a b) '' (oneR '' (pureSpeed σ γ '' Icc a b)) =
      γ '' Icc a b := by
  ext p
  constructor
  · rintro ⟨u, ⟨v, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩
    rw [pureCurveParam_oneR hs hg]
    exact ⟨s, hs, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨oneR (pureSpeed σ γ s),
      ⟨pureSpeed σ γ s, ⟨s, hs, rfl⟩, rfl⟩, pureCurveParam_oneR hs hg⟩

lemma volume_oneR_image {s : Set ℝ} (hs : MeasurableSet s) :
    volume (oneR '' s) = volume s := by
  have hpre : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' s = oneR '' s := by
    ext u
    constructor
    · intro hu
      refine ⟨u 0, hu, ?_⟩
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
    · rintro ⟨t, ht, rfl⟩
      simpa [MeasurableEquiv.funUnique, oneR] using ht
  rw [← hpre]
  exact (volume_preserving_funUnique (Fin 1) ℝ).measure_preimage hs.nullMeasurableSet

lemma continuousOn_pureSpeed {n : ℕ} {σ : Fin n → ℝ} {γ : ℝ → Space n} {a b : ℝ}
    (hcont : ∀ i, ContinuousOn (fun t => γ t i) (Icc a b)) :
    ContinuousOn (pureSpeed σ γ) (Icc a b) := by
  exact continuousOn_finsetSum _ fun i _ => (hcont i).const_mul (σ i)

/-- The norm-equivalence constant for a one-dimensional chart. -/
def chartConst (n : ℕ) : NNReal :=
  ‖((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm :
      Space n →L[ℝ] EuclideanSpace ℝ (Fin n))‖₊ *
    ‖(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ) :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] Space 1)‖₊

/-- Quantitative H¹ bound for a signed-monotone compact parameter chart. -/
theorem H_one_chart_le {n : ℕ} {σ : Fin n → ℝ} {γ : ℝ → Space n} {a b : ℝ}
    (hab : a ≤ b)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hmono : ∀ i, MonotoneOn (fun t => σ i * γ t i) (Icc a b))
    (hg : StrictMonoOn (pureSpeed σ γ) (Icc a b))
    (hcont : ∀ i, ContinuousOn (fun t => γ t i) (Icc a b)) :
    H n 1 (γ '' Icc a b) ≤
      (chartConst n : ℝ≥0∞) * volume (pureSpeed σ γ '' Icc a b) := by
  let eDom := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)
  let eCod := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  let C : NNReal := ‖(eCod.symm : Space n →L[ℝ] EuclideanSpace ℝ (Fin n))‖₊ *
    (1 * ‖(eDom : EuclideanSpace ℝ (Fin 1) →L[ℝ] Space 1)‖₊)
  have h := H_image_le_of_lipschitzOnWith
    (lipschitzOnWith_pureCurveParam hσ hmono hg)
  rw [pureCurveParam_image hg] at h
  have hdom : volume (oneR '' (pureSpeed σ γ '' Icc a b)) =
      volume (pureSpeed σ γ '' Icc a b) := by
    apply volume_oneR_image
    rw [(continuousOn_pureSpeed hcont).image_Icc_of_monotoneOn hab hg.monotoneOn]
    exact measurableSet_Icc
  dsimp only [C, eDom, eCod] at h
  simp only [one_mul, Nat.cast_one, ENNReal.rpow_one] at h
  rw [hdom] at h
  simpa only [chartConst, one_mul] using h

lemma volume_pureSpeed_image {n : ℕ} {σ : Fin n → ℝ} {γ : ℝ → Space n} {a b : ℝ}
    (hab : a ≤ b) (hg : StrictMonoOn (pureSpeed σ γ) (Icc a b))
    (hcont : ∀ i, ContinuousOn (fun t => γ t i) (Icc a b)) :
    volume (pureSpeed σ γ '' Icc a b) =
      ENNReal.ofReal (∑ i, (σ i * γ b i - σ i * γ a i)) := by
  rw [(continuousOn_pureSpeed hcont).image_Icc_of_monotoneOn hab hg.monotoneOn,
    Real.volume_Icc, pureSpeed_sub]

lemma volume_real_image_Icc_of_sign_monotone {f : ℝ → ℝ} {σ a b : ℝ}
    (hab : a ≤ b) (hσ : σ = 1 ∨ σ = -1)
    (hmono : MonotoneOn (fun t => σ * f t) (Icc a b))
    (hcont : ContinuousOn f (Icc a b)) :
    volume.real (f '' Icc a b) = σ * f b - σ * f a := by
  rcases hσ with rfl | rfl
  · simp only [one_mul] at hmono ⊢
    rw [hcont.image_Icc_of_monotoneOn hab hmono, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal]
    exact sub_nonneg.mpr (hmono (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab)
  · simp only [neg_mul, one_mul] at hmono ⊢
    have hanti : AntitoneOn f (Icc a b) := by
      intro x hx y hy hxy
      have h := hmono hx hy hxy
      linarith
    rw [hcont.image_Icc_of_antitoneOn hab hanti, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal]
    · ring
    · exact sub_nonneg.mpr (hanti (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab)

lemma volume_singleton_restrict_image {n : ℕ} (i : Fin n) (A : Set (Space n))
    (hmeas : MeasurableSet ((fun x : Space n => x i) '' A)) :
    volume (({i} : Finset (Fin n)).restrict '' A) =
      volume ((fun x : Space n => x i) '' A) := by
  let e := MeasurableEquiv.funUnique (↥({i} : Finset (Fin n))) ℝ
  have hpre : e ⁻¹' ((fun x : Space n => x i) '' A) =
      ({i} : Finset (Fin n)).restrict '' A := by
    ext u
    constructor
    · intro hu
      change u default ∈ (fun x : Space n => x i) '' A at hu
      obtain ⟨x, hxA, hxu⟩ := hu
      refine ⟨x, hxA, ?_⟩
      funext j
      have hj : j = ⟨i, by simp⟩ := Subsingleton.elim _ _
      subst j
      change x i = u ⟨i, by simp⟩
      have hd : (default : ↥({i} : Finset (Fin n))) = ⟨i, by simp⟩ :=
        Subsingleton.elim _ _
      rw [← hd]
      exact hxu
    · rintro ⟨x, hxA, rfl⟩
      refine ⟨x, hxA, ?_⟩
      change x i = (({i} : Finset (Fin n)).restrict x) default
      change x i = x (default : ↥({i} : Finset (Fin n))).1
      have hd : (default : ↥({i} : Finset (Fin n))) = ⟨i, by simp⟩ :=
        Subsingleton.elim _ _
      rw [hd]
  rw [← hpre]
  exact (volume_preserving_funUnique (↥({i} : Finset (Fin n))) ℝ).measure_preimage
    hmeas.nullMeasurableSet

/-- Coordinate Crofton for one continuous signed-monotone compact chart, with an
explicit constant depending only on the ambient dimension. -/
theorem H_one_chart_real_le {n : ℕ} {σ : Fin n → ℝ} {γ : ℝ → Space n} {a b : ℝ}
    (hab : a ≤ b)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hmono : ∀ i, MonotoneOn (fun t => σ i * γ t i) (Icc a b))
    (hg : StrictMonoOn (pureSpeed σ γ) (Icc a b))
    (hcont : ∀ i, ContinuousOn (fun t => γ t i) (Icc a b)) :
    (H n 1).real (γ '' Icc a b) ≤
      ∑ I ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin n)),
        (chartConst n : ℝ) * volume.real (I.restrict '' (γ '' Icc a b)) := by
  let A : Set (Space n) := γ '' Icc a b
  have hscalar (i : Fin n) : (fun x : Space n => x i) '' A =
      (fun t : ℝ => γ t i) '' Icc a b := by
    simp only [A, Set.image_image, Function.comp_def]
  have hscalar_meas (i : Fin n) : MeasurableSet ((fun x : Space n => x i) '' A) := by
    rw [hscalar]
    exact (isCompact_Icc.image_of_continuousOn (hcont i)).measurableSet
  have hvolreal (i : Fin n) :
      volume.real (({i} : Finset (Fin n)).restrict '' A) =
        volume.real ((fun x : Space n => x i) '' A) := by
    simpa only [Measure.real_def] using
      congrArg ENNReal.toReal (volume_singleton_restrict_image i A (hscalar_meas i))
  have hsum :
      (∑ I ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin n)),
        (chartConst n : ℝ) * volume.real (I.restrict '' A)) =
      (chartConst n : ℝ) * ∑ i : Fin n, volume.real ((fun x : Space n => x i) '' A) := by
    rw [Finset.powersetCard_one, Finset.sum_map, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (chartConst n : ℝ) *
      volume.real (({i} : Finset (Fin n)).restrict '' A) = _
    rw [hvolreal]
  have hvar (i : Fin n) :
      volume.real ((fun x : Space n => x i) '' A) = σ i * γ b i - σ i * γ a i := by
    rw [hscalar]
    exact volume_real_image_Icc_of_sign_monotone hab (hσ i) (hmono i) (hcont i)
  have hspeedvol : volume (pureSpeed σ γ '' Icc a b) =
      ENNReal.ofReal (∑ i : Fin n, volume.real ((fun x : Space n => x i) '' A)) := by
    rw [volume_pureSpeed_image hab hg hcont]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact (hvar i).symm
  have hH := H_one_chart_le hab hσ hmono hg hcont
  rw [hspeedvol] at hH
  have hV : 0 ≤ ∑ i : Fin n, volume.real ((fun x : Space n => x i) '' A) := by
    exact Finset.sum_nonneg fun i _ => measureReal_nonneg
  have hne : ((chartConst n : ℝ≥0∞) *
      ENNReal.ofReal (∑ i : Fin n, volume.real ((fun x : Space n => x i) '' A))) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have hreal := ENNReal.toReal_mono hne hH
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hV] at hreal
  simp only [ENNReal.coe_toReal] at hreal
  change (H n 1).real A ≤ _ at hreal
  change (H n 1).real A ≤ _
  rw [hsum]
  exact hreal

lemma strictMonoOn_pureSpeed_of_coordinate {n : ℕ} {σ : Fin n → ℝ}
    {γ : ℝ → Space n} {a b : ℝ}
    (hmono : ∀ i, MonotoneOn (fun t => σ i * γ t i) (Icc a b)) (i : Fin n)
    (hi : StrictMonoOn (fun t => σ i * γ t i) (Icc a b)) :
    StrictMonoOn (pureSpeed σ γ) (Icc a b) := by
  intro s hs t ht hst
  have hdiff (j : Fin n) : 0 ≤ σ j * γ t j - σ j * γ s j :=
    sub_nonneg.mpr (hmono j hs ht hst.le)
  have hipos : 0 < σ i * γ t i - σ i * γ s i := sub_pos.mpr (hi hs ht hst)
  have hsingle := Finset.single_le_sum (fun j _ => hdiff j) (Finset.mem_univ i)
  rw [← sub_pos, pureSpeed_sub]
  linarith

lemma H_one_eq_zero_of_subsingleton {n : ℕ} {A : Set (Space n)}
    (hA : A.Subsingleton) : H n 1 A = 0 := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · rw [(subsingleton_iff_singleton hx).1 hA]
    letI : NullSingletonClass (μH[(1 : ℝ)] :
        Measure (EuclideanSpace ℝ (Fin n))) :=
      MeasureTheory.Measure.nullSingletonClass_hausdorff _ (by norm_num)
    simp [H_apply, MeasureTheory.Measure.euclideanHausdorffMeasure_def]

/-- The same chart bound directly from the strict-monotone/strict-antitone/constant
alternative supplied by one-variable definable monotonicity. -/
theorem H_one_curve_of_coordinate_pieces {n : ℕ} {γ : ℝ → Space n} {a b : ℝ}
    (hab : a ≤ b)
    (hpiece : ∀ i, ((∀ u ∈ Icc a b, ∀ v ∈ Icc a b, γ u i = γ v i) ∨
      StrictMonoOn (fun t => γ t i) (Icc a b) ∨
      StrictAntiOn (fun t => γ t i) (Icc a b)))
    (hcont : ∀ i, ContinuousOn (fun t => γ t i) (Icc a b)) :
    (H n 1).real (γ '' Icc a b) ≤
      ∑ I ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin n)),
        (chartConst n : ℝ) * volume.real (I.restrict '' (γ '' Icc a b)) := by
  classical
  let σ : Fin n → ℝ := fun i =>
    if StrictMonoOn (fun t => γ t i) (Icc a b) then 1
    else if StrictAntiOn (fun t => γ t i) (Icc a b) then -1 else 1
  have hσ (i : Fin n) : σ i = 1 ∨ σ i = -1 := by
    simp only [σ]
    split_ifs <;> simp
  have hmono (i : Fin n) : MonotoneOn (fun t => σ i * γ t i) (Icc a b) := by
    by_cases hsm : StrictMonoOn (fun t => γ t i) (Icc a b)
    · simpa only [σ, hsm, if_true, one_mul] using hsm.monotoneOn
    · by_cases hsa : StrictAntiOn (fun t => γ t i) (Icc a b)
      · have hanti := hsa.antitoneOn
        simp only [σ, hsm, hsa, if_false, if_true, neg_mul, one_mul]
        intro x hx y hy hxy
        exact neg_le_neg (hanti hx hy hxy)
      · have hc : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, γ u i = γ v i := by
          rcases hpiece i with hc | hsm' | hsa'
          · exact hc
          · exact (hsm hsm').elim
          · exact (hsa hsa').elim
        simp only [σ, hsm, hsa, if_false, if_true, one_mul]
        intro x hx y hy _
        exact le_of_eq (hc x hx y hy)
  by_cases hvar : ∃ i, StrictMonoOn (fun t => γ t i) (Icc a b) ∨
      StrictAntiOn (fun t => γ t i) (Icc a b)
  · obtain ⟨i, hi⟩ := hvar
    have hispeed : StrictMonoOn (fun t => σ i * γ t i) (Icc a b) := by
      rcases hi with hsm | hsa
      · simpa only [σ, hsm, if_true, one_mul] using hsm
      · by_cases hsm : StrictMonoOn (fun t => γ t i) (Icc a b)
        · simpa only [σ, hsm, if_true, one_mul] using hsm
        · simp only [σ, hsm, hsa, if_false, if_true, neg_mul, one_mul]
          intro x hx y hy hxy
          exact neg_lt_neg (hsa hx hy hxy)
    exact H_one_chart_real_le hab hσ hmono
      (strictMonoOn_pureSpeed_of_coordinate hmono i hispeed) hcont
  · have hconst (i : Fin n) : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, γ u i = γ v i := by
      rcases hpiece i with hc | hsm | hsa
      · exact hc
      · exact (hvar ⟨i, Or.inl hsm⟩).elim
      · exact (hvar ⟨i, Or.inr hsa⟩).elim
    have hsub : (γ '' Icc a b).Subsingleton := by
      rintro p ⟨s, hs, rfl⟩ q ⟨t, ht, rfl⟩
      funext i
      exact hconst i s hs t ht
    have hzero : (H n 1).real (γ '' Icc a b) = 0 := by
      rw [Measure.real_def, H_one_eq_zero_of_subsingleton hsub]
      simp
    rw [hzero]
    exact Finset.sum_nonneg fun I _ => mul_nonneg (NNReal.coe_nonneg _) measureReal_nonneg

#print axioms H_one_chart_real_le
#print axioms H_one_curve_of_coordinate_pieces
#print axioms H_one_chart_le

end
end CountingOMinimal.SmallDimCrofton
namespace CountingOMinimal.SmallDimCrofton

open MeasureTheory Set Function Bornology Filter Topology
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

open CountingOMinimal

/-- Assemble at most `K` chart inequalities, using only inclusion of each chart in
the covered set and finiteness of the latter's coordinate projection volumes. -/
theorem H_real_le_of_finite_one_charts {n K : ℕ} {A : Set (Space n)}
    {𝔇 : Finset (Set (Space n))} {C : ℝ} (hC : 0 ≤ C)
    (hcard : 𝔇.card ≤ K) (hcover : A = ⋃₀ (𝔇 : Set (Set (Space n))))
    (hsub : ∀ B ∈ 𝔇, B ⊆ A)
    (hvol : ∀ I ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin n)),
      volume (I.restrict '' A) ≠ ⊤)
    (hbound : ∀ B ∈ 𝔇, (H n 1).real B ≤
      ∑ I ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin n)),
        C * volume.real (I.restrict '' B)) :
    (H n 1).real A ≤
      ∑ I ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin n)),
        (K : ℝ) * C * volume.real (I.restrict '' A) := by
  classical
  have hcover' : A = ⋃ B ∈ 𝔇, B := by
    rw [hcover]
    ext x
    simp
  calc
    (H n 1).real A = (H n 1).real (⋃ B ∈ 𝔇, B) := congrArg _ hcover'
    _ ≤ ∑ B ∈ 𝔇, (H n 1).real B :=
      measureReal_biUnion_finset_le 𝔇 (fun B => B)
    _ ≤ ∑ B ∈ 𝔇, ∑ I ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin n)),
          C * volume.real (I.restrict '' B) := by
      exact Finset.sum_le_sum hbound
    _ = ∑ I ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin n)),
          C * ∑ B ∈ 𝔇, volume.real (I.restrict '' B) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro I hI
      rw [Finset.mul_sum]
    _ ≤ ∑ I ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin n)),
          C * ((𝔇.card : ℝ) * volume.real (I.restrict '' A)) := by
      apply Finset.sum_le_sum
      intro I hI
      apply mul_le_mul_of_nonneg_left _ hC
      calc
        (∑ B ∈ 𝔇, volume.real (I.restrict '' B)) ≤
            ∑ _B ∈ 𝔇, volume.real (I.restrict '' A) := by
          apply Finset.sum_le_sum
          intro B hB
          exact measureReal_mono (Set.image_mono (hsub B hB)) (hvol I hI)
        _ = (𝔇.card : ℝ) * volume.real (I.restrict '' A) := by
          simp [nsmul_eq_mul]
    _ ≤ ∑ I ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin n)),
          C * ((K : ℝ) * volume.real (I.restrict '' A)) := by
      apply Finset.sum_le_sum
      intro I hI
      apply mul_le_mul_of_nonneg_left _ hC
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) measureReal_nonneg
    _ = ∑ I ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin n)),
          (K : ℝ) * C * volume.real (I.restrict '' A) := by
      apply Finset.sum_congr rfl
      intro I hI
      ring

/-- The remaining decomposition input for the one-dimensional family theorem:
one uniform number bounds, independently of `T`, the number of compact
coordinate-monotone charts needed to cover the fibre. -/
def UniformFiniteOneChartCover {m n : ℕ} (Z : Set (Space (m + n))) : Prop :=
  ∃ K : ℕ, ∀ T : Space m, ∃ 𝔇 : Finset (Set (Space n)),
    𝔇.card ≤ K ∧ fiber Z T = ⋃₀ (𝔇 : Set (Set (Space n))) ∧
    ∀ B ∈ 𝔇, B ⊆ fiber Z T ∧
      ∃ (γ : ℝ → Space n) (a b : ℝ), a ≤ b ∧ B = γ '' Icc a b ∧
        (∀ i, ((∀ u ∈ Icc a b, ∀ v ∈ Icc a b, γ u i = γ v i) ∨
          StrictMonoOn (fun t => γ t i) (Icc a b) ∨
          StrictAntiOn (fun t => γ t i) (Icc a b))) ∧
        (∀ i, ContinuousOn (fun t => γ t i) (Icc a b))

/-- Lemma 5.8 at `j = 1`, reduced to the uniform finite chart-cover statement.
The chart inequality itself is proved; no cell-decomposition statement is assumed here. -/
theorem lemma_5_8_one_of_uniformFiniteOneChartCover {m n : ℕ}
    (S : OMinStructure) (Z : Set (Space (m + n))) (hZ : S.IsDefinableFamily Z)
    (j : ℕ) (hj : j = 1) (hj1 : 1 ≤ j)
    (hbdd : ∀ T : Space m, Bornology.IsBounded (fiber Z T))
    (hdim : ∀ T : Space m, dim S n (fiber Z T) ≤ (j : WithBot ℕ))
    (hcover : UniformFiniteOneChartCover Z) :
    ∃ E : Finset (Fin n) → ℝ, ∀ T : Space m,
      (H n j).real (fiber Z T) ≤
        ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          E I * volume.real (I.restrict '' fiber Z T) := by
  subst j
  obtain ⟨K, hK⟩ := hcover
  refine ⟨fun _ => (K : ℝ) * (chartConst n : ℝ), fun T => ?_⟩
  obtain ⟨𝔇, hcard, hDcover, hD⟩ := hK T
  apply H_real_le_of_finite_one_charts (NNReal.coe_nonneg _) hcard hDcover
    (fun B hB => (hD B hB).1)
  · intro I hI
    exact (volume_restrict_image_lt_top (hbdd T) I).ne
  · intro B hB
    obtain ⟨hBA, γ, a, b, hab, hBchart, hpiece, hcont⟩ := hD B hB
    rw [hBchart]
    exact H_one_curve_of_coordinate_pieces hab hpiece hcont

#print axioms H_real_le_of_finite_one_charts
#print axioms lemma_5_8_one_of_uniformFiniteOneChartCover

end
end CountingOMinimal.SmallDimCrofton
