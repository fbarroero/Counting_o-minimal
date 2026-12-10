/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: the Banach-indicatrix formula on an arbitrary measurable set, and injective-piece Crofton

`Section5/BanachIndicatrix.lean` proves the change of variables with multiplicity for a `C¹`
self-map of an *open* set.  Theorem 5.7 (Federer 3.2.27) needs it on the pieces of a linearisation
partition, which are only measurable and on which `f` is only differentiable within itself:

* `exists_disjoint_injective_partition_regularWithin` — the regular locus
  `{x ∈ s | det (f' x) ≠ 0}` splits into countably many null-measurable pieces on which `f` is
  injective (Mathlib's `exists_partition_approximatesLinearOn_of_hasFDerivWithinAt` with an accuracy
  taken from the inverse of the linearisation, plus `ApproximatesLinearOn.injOn`);
* `lintegral_abs_det_fderivWithin_regular_eq_lintegral_card_fiber`,
  `lintegral_abs_det_fderivWithin_eq_lintegral_card_fiber` — **the Banach-indicatrix identity on a
  measurable set**: `∫⁻ x in s, |det (f' x)| = ∫⁻ y, #(s ∩ f ⁻¹' {y})`.  Neither injectivity nor an
  open domain is required; the zero-determinant part contributes nothing to the left side and has
  null image;
* `lintegral_encard_image_fiber_le_lintegral_abs_det_fderivWithin`,
  `..._eq_...` — the projected-image multiplicity is at most (respectively equal to, on an injective
  parametrisation) the corresponding Jacobian integral;
* `euclideanHausdorffMeasure_image_le_sum_encard_fibers_of_injective` — **the injective-piece
  Crofton bound**: an upper area majorant plus Cauchy–Binet for `normDet` and the change of variables
  give `μHE[j] (f '' s) ≤ ∑_I ∫⁻ N(π_I | f '' s)`.

Provenance: swarm `smxg6gcoz`, member m8; recompiled and axiom-audited by the coordinator.  Every
declaration prints only [propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.BanachIndicatrix

namespace CountingOMinimal.Federer

open MeasureTheory Set Function Filter Topology Module
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The accuracy used to linearise at a nonsingular endomorphism.  It is small
 enough to make every approximation injective (in positive dimension). -/
def regularWithinAccuracy [Nontrivial E] (A : E →L[ℝ] E) : ℝ≥0 :=
  if hA : A.det = 0 then 1
  else ‖((A.toContinuousLinearEquivOfDetNeZero hA).symm : E →L[ℝ] E)‖₊⁻¹ / 2

lemma regularWithinAccuracy_ne_zero [Nontrivial E] (A : E →L[ℝ] E) :
    regularWithinAccuracy A ≠ 0 := by
  rw [regularWithinAccuracy]
  split_ifs with hA
  · exact one_ne_zero
  · exact (half_pos (inv_pos.2
      (A.toContinuousLinearEquivOfDetNeZero hA).nnNorm_symm_pos)).ne'

lemma regularWithinAccuracy_lt [Nontrivial E] (A : E →L[ℝ] E) (hA : A.det ≠ 0) :
    regularWithinAccuracy A <
      ‖((A.toContinuousLinearEquivOfDetNeZero hA).symm : E →L[ℝ] E)‖₊⁻¹ := by
  rw [regularWithinAccuracy, dif_neg hA]
  exact NNReal.half_lt_self (ne_of_gt (inv_pos.2
    (A.toContinuousLinearEquivOfDetNeZero hA).nnNorm_symm_pos))

/-- A countable null-measurable partition of the regular locus into pieces on
which the map is injective.  Unlike the `C1` open-domain version, the regular
locus need not itself be measurable, only null-measurable. -/
theorem exists_disjoint_injective_partition_regularWithin [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {s : Set E} {f : E → E} {f' : E → E →L[ℝ] E}
    (hs : MeasurableSet s) (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) :
    ∃ r : ℕ → Set E,
      (∀ n, NullMeasurableSet (r n) μ) ∧ Pairwise (Disjoint on r) ∧
      (∀ n, InjOn f (r n)) ∧
      (∀ n, r n ⊆ {x | x ∈ s ∧ (f' x).det ≠ 0}) ∧
      (⋃ n, r n) = {x | x ∈ s ∧ (f' x).det ≠ 0} := by
  classical
  let R : Set E := {x | x ∈ s ∧ (f' x).det ≠ 0}
  have hRs : R ⊆ s := fun x hx => hx.1
  have hdet : AEMeasurable (fun x => (f' x).det) (μ.restrict s) :=
    ContinuousLinearMap.continuous_det.measurable.comp_aemeasurable
      (aemeasurable_fderivWithin μ hs hf')
  have hpre : NullMeasurableSet {x | (f' x).det ≠ 0} (μ.restrict s) :=
    hdet.nullMeasurableSet_preimage isOpen_ne.measurableSet
  have hRmeas : NullMeasurableSet R μ := by
    have h := (nullMeasurableSet_restrict hs.nullMeasurableSet).1 hpre
    convert h using 1
    ext x
    simp only [R, mem_setOf_eq, mem_inter_iff]
    tauto
  rcases R.eq_empty_or_nonempty with hR | hRne
  · refine ⟨fun _ => ∅, fun _ => MeasurableSet.empty.nullMeasurableSet, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      simp
    · exact fun n => by simp
    · exact fun n => by simp
    · change (⋃ _ : ℕ, (∅ : Set E)) = R
      rw [hR]
      simp
  have hwithin : ∀ x ∈ R, HasFDerivWithinAt f (f' x) R x :=
    fun x hx => (hf' x hx.1).mono hRs
  obtain ⟨t, A, htdisj, htmeas, hRcover, htapprox, hA⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f R f' hwithin
      regularWithinAccuracy regularWithinAccuracy_ne_zero
  refine ⟨fun n => R ∩ t n, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun n => hRmeas.inter (htmeas n).nullMeasurableSet
  · exact pairwise_disjoint_mono htdisj fun _ => inter_subset_right
  · intro n
    obtain ⟨y, hyR, hAy⟩ := hA hRne n
    have hdetA : (A n).det ≠ 0 := hAy ▸ hyR.2
    let B : E ≃L[ℝ] E := (A n).toContinuousLinearEquivOfDetNeZero hdetA
    have happrox : ApproximatesLinearOn f (B : E →L[ℝ] E) (R ∩ t n)
        (regularWithinAccuracy (A n)) := by
      simpa only [B, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero] using
        htapprox n
    exact happrox.injOn (Or.inr (regularWithinAccuracy_lt (A n) hdetA))
  · exact fun n => inter_subset_left
  · rw [← inter_iUnion, inter_eq_left]
    exact hRcover

/-- On the regular locus, the within-Jacobian integral is the integral of the
ordinary fibre cardinality. -/
theorem lintegral_abs_det_fderivWithin_regular_eq_lintegral_card_fiber [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {s : Set E} {f : E → E} {f' : E → E →L[ℝ] E}
    (hs : MeasurableSet s) (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) :
    (∫⁻ x in {x | x ∈ s ∧ (f' x).det ≠ 0},
        ENNReal.ofReal |(f' x).det| ∂μ) =
      ∫⁻ y, (ENat.card {x : E |
        x ∈ {x | x ∈ s ∧ (f' x).det ≠ 0} ∧ f x = y} : ℝ≥0∞) ∂μ := by
  classical
  let R : Set E := {x | x ∈ s ∧ (f' x).det ≠ 0}
  let J : E → ℝ≥0∞ := fun x => ENNReal.ofReal |(f' x).det|
  have hRs : R ⊆ s := fun x hx => hx.1
  obtain ⟨r, hrmeas, hrdisj, hrinj, hrsub, hrunion⟩ :=
    exists_disjoint_injective_partition_regularWithin μ hs hf'
  change (⋃ n, r n) = R at hrunion
  have hwithin (n : ℕ) (x : E) (hx : x ∈ r n) :
      HasFDerivWithinAt f (f' x) (r n) x :=
    (hf' x (hRs (hrsub n hx))).mono ((hrsub n).trans hRs)
  have himage (n : ℕ) : NullMeasurableSet (f '' r n) μ :=
    nullMeasurable_image_of_fderivWithin μ (hrmeas n) (hwithin n) (hrinj n)
  change (∫⁻ x in R, J x ∂μ) = _
  calc
    (∫⁻ x in R, J x ∂μ) = ∑' n, ∫⁻ x in r n, J x ∂μ := by
      rw [← hrunion]
      exact lintegral_iUnion₀ hrmeas hrdisj.aedisjoint J
    _ = ∑' n, μ (f '' r n) := by
      apply tsum_congr
      intro n
      exact lintegral_abs_det_fderiv_eq_addHaar_image₀ μ (hrmeas n) (hwithin n) (hrinj n)
    _ = ∑' n, ∫⁻ y, (f '' r n).indicator 1 y ∂μ := by
      apply tsum_congr
      intro n
      exact (lintegral_indicator_one₀ (himage n)).symm
    _ = ∫⁻ y, ∑' n, (f '' r n).indicator 1 y ∂μ := by
      rw [lintegral_tsum]
      exact fun n => aemeasurable_const.indicator₀ (himage n)
    _ = ∫⁻ y, (ENat.card {x : E | x ∈ R ∧ f x = y} : ℝ≥0∞) ∂μ := by
      apply lintegral_congr
      intro y
      rw [← hrunion]
      exact CroftonFiniteness.tsum_indicator_image_eq_card_fiber r f hrdisj hrinj y

/-- **Banach-indicatrix formula on a measurable set.**  If `f` is
 differentiable within the measurable set `s`, with within-derivative `f'`,
 then the integral of `|det f'|` is the integral of the ordinary cardinality
 of the fibres.  Neither global injectivity nor an open domain is required. -/
theorem lintegral_abs_det_fderivWithin_eq_lintegral_card_fiber [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {s : Set E} {f : E → E} {f' : E → E →L[ℝ] E}
    (hs : MeasurableSet s) (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) :
    (∫⁻ x in s, ENNReal.ofReal |(f' x).det| ∂μ) =
      ∫⁻ y, (ENat.card {x : E | x ∈ s ∧ f x = y} : ℝ≥0∞) ∂μ := by
  classical
  let R : Set E := {x | x ∈ s ∧ (f' x).det ≠ 0}
  let Z : Set E := s \ R
  let J : E → ℝ≥0∞ := fun x => ENNReal.ofReal |(f' x).det|
  have hRs : R ⊆ s := fun x hx => hx.1
  have hdet : AEMeasurable (fun x => (f' x).det) (μ.restrict s) :=
    ContinuousLinearMap.continuous_det.measurable.comp_aemeasurable
      (aemeasurable_fderivWithin μ hs hf')
  have hpre : NullMeasurableSet {x | (f' x).det ≠ 0} (μ.restrict s) :=
    hdet.nullMeasurableSet_preimage isOpen_ne.measurableSet
  have hRmeas : NullMeasurableSet R μ := by
    have h := (nullMeasurableSet_restrict hs.nullMeasurableSet).1 hpre
    convert h using 1
    ext x
    simp only [R, mem_setOf_eq, mem_inter_iff]
    tauto
  have hZmeas : NullMeasurableSet Z μ := hs.nullMeasurableSet.diff hRmeas
  have hZdet (x : E) (hx : x ∈ Z) : (f' x).det = 0 := by
    by_contra hne
    exact hx.2 ⟨hx.1, hne⟩
  have hZint : (∫⁻ x in Z, J x ∂μ) = 0 := by
    apply setLIntegral_eq_zero₀ hZmeas
    intro x hx
    simp [J, hZdet x hx]
  have hZimage : μ (f '' Z) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ (f' := f')
    · intro x hx
      exact (hf' x hx.1).mono sdiff_subset
    · exact hZdet
  have hfibres_ae : (fun y => (ENat.card {x : E | x ∈ R ∧ f x = y} : ℝ≥0∞)) =ᵐ[μ]
      (fun y => (ENat.card {x : E | x ∈ s ∧ f x = y} : ℝ≥0∞)) := by
    change ∀ᵐ y ∂μ, (ENat.card {x : E | x ∈ R ∧ f x = y} : ℝ≥0∞) =
      (ENat.card {x : E | x ∈ s ∧ f x = y} : ℝ≥0∞)
    rw [ae_iff]
    apply measure_mono_null ?_ hZimage
    intro y hy
    by_contra hyimage
    apply hy
    have hset : {x : E | x ∈ R ∧ f x = y} = {x : E | x ∈ s ∧ f x = y} := by
      ext x
      constructor
      · exact fun hx => ⟨hRs hx.1, hx.2⟩
      · intro hx
        by_cases hxR : x ∈ R
        · exact ⟨hxR, hx.2⟩
        · exact False.elim (hyimage ⟨x, ⟨hx.1, hxR⟩, hx.2⟩)
    rw [hset]
  change (∫⁻ x in s, J x ∂μ) = _
  calc
    (∫⁻ x in s, J x ∂μ) = (∫⁻ x in R, J x ∂μ) + ∫⁻ x in Z, J x ∂μ := by
      rw [← union_sdiff_cancel hRs]
      rw [Measure.restrict_union₀ disjoint_sdiff_right.aedisjoint hZmeas,
        lintegral_add_measure]
    _ = ∫⁻ x in R, J x ∂μ := by rw [hZint, add_zero]
    _ = ∫⁻ y, (ENat.card {x : E | x ∈ R ∧ f x = y} : ℝ≥0∞) ∂μ := by
      exact lintegral_abs_det_fderivWithin_regular_eq_lintegral_card_fiber μ hs hf'
    _ = ∫⁻ y, (ENat.card {x : E | x ∈ s ∧ f x = y} : ℝ≥0∞) ∂μ :=
      lintegral_congr_ae hfibres_ae

/-- Projecting a parametrized image can only decrease fibre cardinality
 compared with counting parameters.  Hence the projected image multiplicity
 integral is bounded by the corresponding Jacobian integral. -/
theorem lintegral_encard_image_fiber_le_lintegral_abs_det_fderivWithin [Nontrivial E]
    {F : Type*} (μ : Measure E) [μ.IsAddHaarMeasure]
    {s : Set E} {f : E → F} {p : F → E} {g' : E → E →L[ℝ] E}
    (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt (p ∘ f) (g' x) s x) :
    (∫⁻ y, ((f '' s ∩ {z | p z = y}).encard : ℝ≥0∞) ∂μ) ≤
      ∫⁻ x in s, ENNReal.ofReal |(g' x).det| ∂μ := by
  rw [lintegral_abs_det_fderivWithin_eq_lintegral_card_fiber μ hs hf']
  apply lintegral_mono
  intro y
  let P : Set E := {x | x ∈ s ∧ p (f x) = y}
  let Q : Set F := f '' s ∩ {z | p z = y}
  have himage : f '' P = Q := by
    ext z
    constructor
    · rintro ⟨x, ⟨hxs, hxy⟩, rfl⟩
      exact ⟨⟨x, hxs, rfl⟩, hxy⟩
    · rintro ⟨⟨x, hxs, rfl⟩, hxy⟩
      exact ⟨x, ⟨hxs, hxy⟩, rfl⟩
  have h := ENat.toENNReal_mono (Set.encard_image_le f P)
  rw [himage] at h
  simpa only [P, Q, ENat.card_coe_set_eq, Function.comp_apply] using h

/-- On an injective parametrization, the projected image multiplicity integral
 is exactly the projected Jacobian integral.  This is the form used on the
 injective linearisation pieces of Federer 3.2.27. -/
theorem lintegral_encard_image_fiber_eq_lintegral_abs_det_fderivWithin [Nontrivial E]
    {F : Type*} (μ : Measure E) [μ.IsAddHaarMeasure]
    {s : Set E} {f : E → F} {p : F → E} {g' : E → E →L[ℝ] E}
    (hs : MeasurableSet s) (hfinj : InjOn f s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt (p ∘ f) (g' x) s x) :
    (∫⁻ y, ((f '' s ∩ {z | p z = y}).encard : ℝ≥0∞) ∂μ) =
      ∫⁻ x in s, ENNReal.ofReal |(g' x).det| ∂μ := by
  rw [lintegral_abs_det_fderivWithin_eq_lintegral_card_fiber μ hs hf']
  apply lintegral_congr
  intro y
  let P : Set E := {x | x ∈ s ∧ p (f x) = y}
  let Q : Set F := f '' s ∩ {z | p z = y}
  have himage : f '' P = Q := by
    ext z
    constructor
    · rintro ⟨x, ⟨hxs, hxy⟩, rfl⟩
      exact ⟨⟨x, hxs, rfl⟩, hxy⟩
    · rintro ⟨⟨x, hxs, rfl⟩, hxy⟩
      exact ⟨x, ⟨hxs, hxy⟩, rfl⟩
  have hPF : InjOn f P := hfinj.mono fun x hx => hx.1
  calc
    ((Q.encard : ℕ∞) : ℝ≥0∞) = (((f '' P).encard : ℕ∞) : ℝ≥0∞) :=
      congrArg (fun t : Set F => (t.encard : ℝ≥0∞)) himage.symm
    _ = ((P.encard : ℕ∞) : ℝ≥0∞) :=
      congrArg (fun N : ℕ∞ => (N : ℝ≥0∞)) hPF.encard_image
    _ = (ENat.card {x : E | x ∈ s ∧ (p ∘ f) x = y} : ℝ≥0∞) := by
      simp only [P, ENat.card_coe_set_eq, Function.comp_apply]

/-- **Area-majorant to Crofton, on an injective parametrization.**  Once the
 ordinary upper area-majorant is available, the summed coordinate-minor bound
 and change of variables give the corresponding summed projected-fibre bound.
 The ambient area-majorant is deliberately an explicit hypothesis here. -/
theorem euclideanHausdorffMeasure_image_le_sum_encard_fibers_of_injective
    {U V ι : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] [Nontrivial U] [MeasurableSpace U] [BorelSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [Fintype ι]
    (μ : Measure U) [μ.IsAddHaarMeasure]
    {s : Set U} {f : U → V} {f' : U → U →L[ℝ] V} (p : ι → V →L[ℝ] U)
    (hs : MeasurableSet s) (hfinj : InjOn f s)
    (harea : μHE[finrank ℝ U] (f '' s) ≤
      ∫⁻ x in s, ENNReal.ofReal (f' x).normDet ∂μ)
    (hminor : ∀ x ∈ s, (f' x).normDet ≤
      ∑ i, |((p i).comp (f' x)).det|)
    (hproj : ∀ i, ∀ x ∈ s,
      HasFDerivWithinAt (p i ∘ f) ((p i).comp (f' x)) s x) :
    μHE[finrank ℝ U] (f '' s) ≤
      ∑ i, ∫⁻ y, ((f '' s ∩ {z | p i z = y}).encard : ℝ≥0∞) ∂μ := by
  classical
  have hJmeas (i : ι) :
      AEMeasurable (fun x => ENNReal.ofReal |((p i).comp (f' x)).det|)
        (μ.restrict s) :=
    aemeasurable_ofReal_abs_det_fderivWithin μ hs (hproj i)
  calc
    μHE[finrank ℝ U] (f '' s) ≤ ∫⁻ x in s, ENNReal.ofReal (f' x).normDet ∂μ := harea
    _ ≤ ∫⁻ x in s, ∑ i, ENNReal.ofReal |((p i).comp (f' x)).det| ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hs] with x hx
      calc
        ENNReal.ofReal (f' x).normDet ≤
            ENNReal.ofReal (∑ i, |((p i).comp (f' x)).det|) :=
          ENNReal.ofReal_le_ofReal (hminor x hx)
        _ = ∑ i, ENNReal.ofReal |((p i).comp (f' x)).det| := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          exact fun _ _ => abs_nonneg _
    _ = ∑ i, ∫⁻ x in s, ENNReal.ofReal |((p i).comp (f' x)).det| ∂μ := by
      exact lintegral_finsetSum' Finset.univ fun i _ => hJmeas i
    _ = ∑ i, ∫⁻ y, ((f '' s ∩ {z | p i z = y}).encard : ℝ≥0∞) ∂μ := by
      apply Finset.sum_congr rfl
      intro i _
      exact (lintegral_encard_image_fiber_eq_lintegral_abs_det_fderivWithin
        μ hs hfinj (hproj i)).symm

#print axioms CountingOMinimal.Federer.exists_disjoint_injective_partition_regularWithin
#print axioms CountingOMinimal.Federer.lintegral_abs_det_fderivWithin_regular_eq_lintegral_card_fiber
#print axioms CountingOMinimal.Federer.lintegral_abs_det_fderivWithin_eq_lintegral_card_fiber
#print axioms CountingOMinimal.Federer.lintegral_encard_image_fiber_le_lintegral_abs_det_fderivWithin
#print axioms CountingOMinimal.Federer.lintegral_encard_image_fiber_eq_lintegral_abs_det_fderivWithin
#print axioms CountingOMinimal.Federer.euclideanHausdorffMeasure_image_le_sum_encard_fibers_of_injective

end
end CountingOMinimal.Federer
