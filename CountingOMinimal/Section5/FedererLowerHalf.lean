/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section5.FedererAssembly
import CountingOMinimal.Section5.FedererLowerArea
import CountingOMinimal.Section5.FedererLowerCoordinate
import CountingOMinimal.Section5.FedererLowerMultiplicity
import CountingOMinimal.Section5.FedererLowerEllTwo
import CountingOMinimal.Section5.FedererLowerNormalization
import Mathlib.Analysis.MeanInequalities

/-!
# Integration of the lower half of Federer 3.2.27

This file is assembled from the independently checked chart, normalization,
measurability and countable-assembly arguments.  The final rectifiable theorem
is below; intermediate declarations are self-contained and axiom-audited.
-/

-- Source: LowerAssembly.lean

/-!
# The countable `ℓ²` assembly for the lower Federer inequality

The first two results are the finite and countable Minkowski inequalities for
coordinatewise sums of nonnegative real vectors.  They are then applied to the
fibre integrals of a disjoint measurable partition.
-/

namespace CountingOMinimal.Federer

open MeasureTheory Set Function Filter Topology
open scoped ENNReal NNReal MeasureTheory BigOperators RealInnerProductSpace

noncomputable section

/-- Finite Minkowski inequality, with the Euclidean norm written using `Real.sqrt`. -/
theorem sqrt_sum_sq_sum_le_sum_sqrt_sum_sq
    {ι κ : Type*} [Fintype ι] (E : Finset κ) (a : κ → ι → ℝ) :
    Real.sqrt (∑ i, (∑ k ∈ E, a k i) ^ 2) ≤
      ∑ k ∈ E, Real.sqrt (∑ i, (a k i) ^ 2) := by
  classical
  let v : κ → EuclideanSpace ℝ ι := fun k => WithLp.toLp 2 (a k)
  have hnorm (k : κ) : ‖v k‖ = Real.sqrt (∑ i, (a k i) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    simp only [v, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
  calc
    Real.sqrt (∑ i, (∑ k ∈ E, a k i) ^ 2) = ‖∑ k ∈ E, v k‖ := by
      rw [EuclideanSpace.norm_eq]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      simp only [v, WithLp.ofLp_sum, WithLp.ofLp_toLp, Finset.sum_apply,
        Real.norm_eq_abs, sq_abs]
    _ ≤ ∑ k ∈ E, ‖v k‖ := norm_sum_le _ _
    _ = ∑ k ∈ E, Real.sqrt (∑ i, (a k i) ^ 2) := by simp_rw [hnorm]

/-- Countable Minkowski inequality for nonnegative vectors.  Only the series of
bounds is assumed summable; summability of the vector series follows by comparison. -/
theorem sqrt_sum_sq_tsum_le_tsum_sqrt_sum_sq
    {ι κ : Type*} [Fintype ι] (a : κ → ι → ℝ) (h : κ → ℝ)
    (hpiece : ∀ k, Real.sqrt (∑ i, (a k i) ^ 2) ≤ h k)
    (hh : Summable h) :
    Real.sqrt (∑ i, (∑' k, a k i) ^ 2) ≤ ∑' k, h k := by
  classical
  let v : κ → EuclideanSpace ℝ ι := fun k => WithLp.toLp 2 (a k)
  have hnorm (k : κ) : ‖v k‖ = Real.sqrt (∑ i, (a k i) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    simp only [v, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
  have hv_bound (k : κ) : ‖v k‖ ≤ h k := (hnorm k).le.trans (hpiece k)
  have hv : Summable v := Summable.of_norm_bounded hh hv_bound
  have hcoord (i : ι) : (∑' k, v k) i = ∑' k, a k i := by
    have hmap := (EuclideanSpace.proj (𝕜 := ℝ) i).map_tsum hv
    exact hmap
  calc
    Real.sqrt (∑ i, (∑' k, a k i) ^ 2) = ‖∑' k, v k‖ := by
      rw [EuclideanSpace.norm_eq]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [← hcoord i]
      simp only [Real.norm_eq_abs, sq_abs]
    _ ≤ ∑' k, h k := tsum_of_norm_bounded hh.hasSum hv_bound

/-- The countable Minkowski inequality over an arbitrary finite index set. -/
theorem sqrt_sum_sq_tsum_le_tsum_sqrt_sum_sq_on
    {ι κ : Type*} (S : Finset ι) (a : κ → ι → ℝ) (h : κ → ℝ)
    (hpiece : ∀ k, Real.sqrt (∑ i ∈ S, (a k i) ^ 2) ≤ h k)
    (hh : Summable h) :
    Real.sqrt (∑ i ∈ S, (∑' k, a k i) ^ 2) ≤ ∑' k, h k := by
  classical
  have hpiece' : ∀ k, Real.sqrt (∑ i : ↥S, (a k i) ^ 2) ≤ h k := by
    intro k
    have hs : (∑ i : ↥S, (a k i) ^ 2) = ∑ i ∈ S, (a k i) ^ 2 :=
      Finset.sum_attach S (fun i => (a k i) ^ 2)
    rw [hs]
    exact hpiece k
  have hm := sqrt_sum_sq_tsum_le_tsum_sqrt_sum_sq
    (fun k (i : ↥S) => a k i) h hpiece' hh
  have hs : (∑ i : ↥S, (∑' k, a k i) ^ 2) =
      ∑ i ∈ S, (∑' k, a k i) ^ 2 :=
    Finset.sum_attach S (fun i => (∑' k, a k i) ^ 2)
  rw [← hs]
  exact hm

set_option maxHeartbeats 200000 in
/-- **Countable disjoint assembly of the real-valued lower Federer inequality.**

The local inequality is required in the same real-valued form as the conclusion.
The extra two fibre hypotheses are essential bookkeeping conditions: a.e.
measurability permits `lintegral_tsum`, and finiteness makes `toReal` commute
with the countable sum of fibre integrals.  Finiteness of the Hausdorff measure
of the union supplies the summability needed for the countable Minkowski step. -/
theorem sqrt_sum_sq_fiberIntegral_iUnion_le
    {κ : Type*} [Countable κ] {n j : ℕ} (D : κ → Set (Space n))
    (hDdisj : Pairwise (Disjoint on D)) (hDmeas : ∀ k, MeasurableSet (D k))
    (hHfin : H n j (⋃ k, D k) ≠ ⊤)
    (hfiber_meas : ∀ (I : Finset (Fin n)) k,
      AEMeasurable (fun y : I → ℝ => (fiberCount I (D k) y : ℝ≥0∞)))
    (hfiber_fin : ∀ (I : Finset (Fin n)) k,
      (∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞)) ≠ ⊤)
    (hpiece : ∀ k, Real.sqrt (∑ I ∈ Finset.powersetCard j
        (Finset.univ : Finset (Fin n)), (fiberIntegral I (D k)) ^ 2) ≤
      (H n j).real (D k)) :
    Real.sqrt (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        (fiberIntegral I (⋃ k, D k)) ^ 2) ≤ (H n j).real (⋃ k, D k) := by
  classical
  have hmeasure : H n j (⋃ k, D k) = ∑' k, H n j (D k) :=
    measure_iUnion hDdisj hDmeas
  have hsum : (∑' k, H n j (D k)) ≠ ⊤ := by rwa [← hmeasure]
  have hh : Summable (fun k => (H n j).real (D k)) := by
    simpa only [Measure.real_def] using ENNReal.summable_toReal hsum
  have hHreal : (H n j).real (⋃ k, D k) = ∑' k, (H n j).real (D k) := by
    simp only [Measure.real_def]
    rw [hmeasure, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hsum)]
  have hENN (I : Finset (Fin n)) :
      (∫⁻ y : I → ℝ, (fiberCount I (⋃ k, D k) y : ℝ≥0∞)) =
        ∑' k, ∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞) := by
    calc
      (∫⁻ y : I → ℝ, (fiberCount I (⋃ k, D k) y : ℝ≥0∞)) =
          ∫⁻ y : I → ℝ, ∑' k, (fiberCount I (D k) y : ℝ≥0∞) := by
        apply lintegral_congr
        intro y
        exact CroftonFiniteness.fiberCount_iUnion hDdisj I y
      _ = ∑' k, ∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞) :=
        lintegral_tsum (hfiber_meas I)
  have hreal (I : Finset (Fin n)) : fiberIntegral I (⋃ k, D k) =
      ∑' k, fiberIntegral I (D k) := by
    unfold fiberIntegral
    rw [hENN I, ENNReal.tsum_toReal_eq (hfiber_fin I)]
  have hmink := sqrt_sum_sq_tsum_le_tsum_sqrt_sum_sq_on
    (Finset.powersetCard j (Finset.univ : Finset (Fin n)))
    (fun k I => fiberIntegral I (D k)) (fun k => (H n j).real (D k)) hpiece hh
  have hsum_eq : (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        (∑' k, fiberIntegral I (D k)) ^ 2) =
      ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        (fiberIntegral I (⋃ k, D k)) ^ 2 := by
    apply Finset.sum_congr rfl
    intro I hI
    rw [hreal]
  rw [hHreal, ← hsum_eq]
  exact hmink

#print axioms sqrt_sum_sq_sum_le_sum_sqrt_sum_sq
#print axioms sqrt_sum_sq_tsum_le_tsum_sqrt_sum_sq
#print axioms sqrt_sum_sq_tsum_le_tsum_sqrt_sum_sq_on
#print axioms sqrt_sum_sq_fiberIntegral_iUnion_le

end
end CountingOMinimal.Federer

-- Source: ../m3/ChartIntegration.lean

/-!
# Vertical integration of the chart-level lower Federer inequality
-/

namespace CountingOMinimal.Federer

open MeasureTheory Measure Set Function Filter Topology Module
open scoped ENNReal NNReal MeasureTheory BigOperators RealInnerProductSpace

noncomputable section

/-- Exact sharp lower inequality on one fully regular injective Euclidean chart,
in the raw coordinate-multiplicity form. -/
theorem rpow_sum_sq_fiberIntegralENNReal_ofLp_image_le
    {j n : ℕ} (hj : 1 ≤ j)
    {f : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n)}
    {s : Set (EuclideanSpace ℝ (Fin j))}
    (hs : MeasurableSet s) (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hinj : ∀ x ∈ s, Injective (fderiv ℝ f x)) (hfi : InjOn f s)
    (hHfin : μHE[j] (f '' s) ≠ ⊤) :
    (∑ I : Set.powersetCard (Fin n) j,
      (∫⁻ y : ↥(I : Finset (Fin n)) → ℝ,
        (fiberCount (I : Finset (Fin n)) (WithLp.ofLp '' (f '' s)) y : ℝ≥0∞)) ^ 2) ^
        (1 / (2 : ℝ)) ≤ μHE[j] (f '' s) := by
  let g : Set.powersetCard (Fin n) j → EuclideanSpace ℝ (Fin j) → ℝ≥0∞ :=
    fun I x => ENNReal.ofReal
      |(linearCoordinateMinor (fderiv ℝ f x).toLinearMap I).det|
  have harea : (∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).normDet) ≤
      μHE[j] (f '' s) := by
    simpa using lintegral_normDet_fderiv_le_euclideanHausdorffMeasure_image_aux
      hs hd hinj hfi
  have hpoint (x : EuclideanSpace ℝ (Fin j)) :
      (∑ I : Set.powersetCard (Fin n) j, g I x ^ 2) ^ (1 / (2 : ℝ)) =
        ENNReal.ofReal (fderiv ℝ f x).normDet := by
    rw [← FedererLower.rpow_sum_sq_ofReal_abs_det_orderedCoordProj_comp (fderiv ℝ f x)]
    congr 2
    funext I
    dsimp only [g]
    rw [FedererLower.abs_det_orderedCoordProj_comp]
  have hg_le (I : Set.powersetCard (Fin n) j) (x : EuclideanSpace ℝ (Fin j)) :
      g I x ≤ ENNReal.ofReal (fderiv ℝ f x).normDet := by
    rw [← hpoint x]
    have hsq : g I x ^ 2 ≤ ∑ J : Set.powersetCard (Fin n) j, g J x ^ 2 :=
      Finset.single_le_sum
        (f := fun J : Set.powersetCard (Fin n) j => g J x ^ 2)
        (fun J _ => zero_le) (Finset.mem_univ I)
    calc
      g I x = (g I x ^ 2) ^ (1 / (2 : ℝ)) := by
        rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
        norm_num
      _ ≤ _ := ENNReal.rpow_le_rpow hsq (by norm_num)
  have hgfin (I : Set.powersetCard (Fin n) j) :
      (∫⁻ x in s, g I x) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hHfin
    exact (lintegral_mono (hg_le I)).trans harea
  have hgmeas (I : Set.powersetCard (Fin n) j) :
      AEMeasurable (g I) (volume.restrict s) := by
    apply Measurable.aemeasurable
    have hm : Measurable (fun x : EuclideanSpace ℝ (Fin j) => ENNReal.ofReal
        |((LinearMap.toContinuousLinearMap (orderedCoordProj I)).comp
          (fderiv ℝ f x)).det|) := by
      apply Measurable.ennreal_ofReal
      apply Measurable.abs
      apply ContinuousLinearMap.continuous_det.measurable.comp
      exact (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin j))
        (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin j))
        (LinearMap.toContinuousLinearMap (orderedCoordProj I))).measurable.comp
          (measurable_fderiv ℝ f)
    simpa only [g, FedererLower.abs_det_orderedCoordProj_comp] using hm
  calc
    (∑ I : Set.powersetCard (Fin n) j,
      (∫⁻ y : ↥(I : Finset (Fin n)) → ℝ,
        (fiberCount (I : Finset (Fin n)) (WithLp.ofLp '' (f '' s)) y : ℝ≥0∞)) ^ 2) ^
        (1 / (2 : ℝ)) =
      (∑ I : Set.powersetCard (Fin n) j, (∫⁻ x in s, g I x) ^ 2) ^
        (1 / (2 : ℝ)) := by
      congr 2
      funext I
      dsimp only [g]
      rw [lintegral_fiberCount_ofLp_image_eq_lintegral_linearCoordinateMinor
        hj hs hd hfi I]
    _ ≤ ∫⁻ x in s, (∑ I : Set.powersetCard (Fin n) j, g I x ^ 2) ^
        (1 / (2 : ℝ)) := by
      exact rpow_sum_sq_lintegral_le_lintegral_rpow_sum_sq
        Finset.univ g (fun I _ => hgmeas I) (fun I _ => hgfin I)
    _ = ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).normDet := by
      apply lintegral_congr
      intro x
      exact hpoint x
    _ ≤ μHE[j] (f '' s) := harea

#print axioms rpow_sum_sq_fiberIntegralENNReal_ofLp_image_le

/-- The exact real-valued lower Federer inequality on a fully regular injective
chart whose image has finite Hausdorff measure. -/
theorem sqrt_sum_sq_fiberIntegral_ofLp_image_le
    {j n : ℕ} (hj : 1 ≤ j)
    {f : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n)}
    {s : Set (EuclideanSpace ℝ (Fin j))}
    (hs : MeasurableSet s) (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hinj : ∀ x ∈ s, Injective (fderiv ℝ f x)) (hfi : InjOn f s)
    (hHfin : H n j (WithLp.ofLp '' (f '' s)) ≠ ⊤) :
    Real.sqrt (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
      (fiberIntegral I (WithLp.ofLp '' (f '' s))) ^ 2) ≤
        (H n j).real (WithLp.ofLp '' (f '' s)) := by
  have hHfin' : μHE[j] (f '' s) ≠ ⊤ := by
    simpa only [H_ofLp_image] using hHfin
  have hraw := rpow_sum_sq_fiberIntegralENNReal_ofLp_image_le
    hj hs hd hinj hfi hHfin'
  have hraw' :
      (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        (Lower.fiberIntegralENNReal I (WithLp.ofLp '' (f '' s))) ^ 2) ^
          (1 / (2 : ℝ)) ≤ H n j (WithLp.ofLp '' (f '' s)) := by
    rw [← sum_setPowersetCard_eq_sum_finsetPowersetCard]
    simpa only [Lower.fiberIntegralENNReal, H_ofLp_image] using hraw
  have hreal := Lower.real_sqrt_sum_toReal_sq_le
    (Finset.powersetCard j (Finset.univ : Finset (Fin n)))
    (fun I => Lower.fiberIntegralENNReal I (WithLp.ofLp '' (f '' s))) hHfin hraw'
  simpa only [Lower.fiberIntegral_eq_toReal, Measure.real_def] using hreal

#print axioms sqrt_sum_sq_fiberIntegral_ofLp_image_le

end
end CountingOMinimal.Federer

-- Source: FiberMeasurability.lean

namespace CountingOMinimal.Federer

open MeasureTheory Set Function Filter Topology Module
open scoped ENNReal NNReal MeasureTheory BigOperators RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The fibre cardinality of a differentiable self-map is a.e.-measurable.
This is the measurability construction underlying the Banach-indicatrix formula. -/
theorem aemeasurable_card_fiber_of_hasFDerivWithinAt [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {s : Set E} {f : E → E} {f' : E → E →L[ℝ] E}
    (hs : MeasurableSet s) (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) :
    AEMeasurable (fun y => (ENat.card {x : E | x ∈ s ∧ f x = y} : ℝ≥0∞)) μ := by
  classical
  let R : Set E := {x | x ∈ s ∧ (f' x).det ≠ 0}
  let Z : Set E := s \ R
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
  have hZimage : μ (f '' Z) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ (f' := f')
    · intro x hx
      exact (hf' x hx.1).mono sdiff_subset
    · exact hZdet
  obtain ⟨r, hrmeas, hrdisj, hrinj, hrsub, hrunion⟩ :=
    exists_disjoint_injective_partition_regularWithin μ hs hf'
  change (⋃ n, r n) = R at hrunion
  have hwithin (n : ℕ) (x : E) (hx : x ∈ r n) :
      HasFDerivWithinAt f (f' x) (r n) x :=
    (hf' x (hRs (hrsub n hx))).mono ((hrsub n).trans hRs)
  have himage (n : ℕ) : NullMeasurableSet (f '' r n) μ :=
    nullMeasurable_image_of_fderivWithin μ (hrmeas n) (hwithin n) (hrinj n)
  have hcardR : (fun y => (ENat.card {x : E | x ∈ R ∧ f x = y} : ℝ≥0∞)) =
      fun y => ∑' n, (f '' r n).indicator (fun _ => (1 : ℝ≥0∞)) y := by
    funext y
    rw [← hrunion]
    exact (CroftonFiniteness.tsum_indicator_image_eq_card_fiber
      r f hrdisj hrinj y).symm
  have hmeasR : AEMeasurable
      (fun y => (ENat.card {x : E | x ∈ R ∧ f x = y} : ℝ≥0∞)) μ := by
    rw [hcardR]
    exact AEMeasurable.tsum fun n => aemeasurable_const.indicator₀ (himage n)
  apply hmeasR.congr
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

/-- Projected-image fibre cardinality is a.e.-measurable on an injective
measurable differentiable chart. -/
theorem aemeasurable_encard_image_fiber_of_injOn [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {F : Type*} {s : Set E} {f : E → F} {p : F → E} {g' : E → E →L[ℝ] E}
    (hs : MeasurableSet s) (hfinj : InjOn f s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt (p ∘ f) (g' x) s x) :
    AEMeasurable (fun y => ((f '' s ∩ {z | p z = y}).encard : ℝ≥0∞)) μ := by
  have hm := aemeasurable_card_fiber_of_hasFDerivWithinAt μ hs hf'
  apply hm.congr
  filter_upwards [] with y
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
  change (ENat.card {x : E | x ∈ s ∧ (p ∘ f) x = y} : ℝ≥0∞) =
    ((f '' s ∩ {z | p z = y}).encard : ℝ≥0∞)
  calc
    (ENat.card {x : E | x ∈ s ∧ (p ∘ f) x = y} : ℝ≥0∞) =
        ((P.encard : ℕ∞) : ℝ≥0∞) := by
      simp only [P, ENat.card_coe_set_eq, Function.comp_apply]
    _ = (((f '' P).encard : ℕ∞) : ℝ≥0∞) :=
      congrArg (fun N : ℕ∞ => (N : ℝ≥0∞)) hPF.encard_image.symm
    _ = ((Q.encard : ℕ∞) : ℝ≥0∞) :=
      congrArg (fun t : Set F => (t.encard : ℝ≥0∞)) himage

/-- Ordered-coordinate form of chart fibre measurability. -/
theorem aemeasurable_orderedCoordProj_image_fiber
    {j n : ℕ} (hj : 1 ≤ j)
    {f : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n)}
    {s : Set (EuclideanSpace ℝ (Fin j))} (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x) (hfi : InjOn f s)
    (I : Set.powersetCard (Fin n) j) :
    AEMeasurable (fun y : EuclideanSpace ℝ (Fin j) =>
      ((f '' s ∩ {z | orderedCoordProj I z = y}).encard : ℝ≥0∞)) := by
  letI : Nonempty (Fin j) := ⟨⟨0, hj⟩⟩
  letI : Nontrivial (EuclideanSpace ℝ (Fin j)) := inferInstance
  let p : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin j) :=
    LinearMap.toContinuousLinearMap (orderedCoordProj I)
  have hproj : ∀ x ∈ s,
      HasFDerivWithinAt (p ∘ f) (p.comp (fderiv ℝ f x)) s x := by
    intro x hx
    exact (p.hasFDerivAt.comp x (hd x hx).hasFDerivAt).hasFDerivWithinAt
  exact aemeasurable_encard_image_fiber_of_injOn
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin j)))) hs hfi hproj

#print axioms aemeasurable_card_fiber_of_hasFDerivWithinAt
#print axioms aemeasurable_encard_image_fiber_of_injOn
#print axioms aemeasurable_orderedCoordProj_image_fiber

end
end CountingOMinimal.Federer

-- Source: OrderedFiber.lean

namespace CountingOMinimal.Federer

open MeasureTheory Set Function Filter Topology Module
open scoped ENNReal NNReal MeasureTheory BigOperators RealInnerProductSpace

noncomputable section

/-- Ordered Euclidean coordinate fibre integral. -/
noncomputable def orderedFiberIntegral {j n : ℕ} (I : Set.powersetCard (Fin n) j)
    (E : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ∫⁻ y : EuclideanSpace ℝ (Fin j),
    ((E ∩ {z | orderedCoordProj I z = y}).encard : ℝ≥0∞)

/-- The ordinary fibre integral is the ordered fibre integral after `toLp`. -/
theorem fiberIntegral_eq_orderedFiberIntegral_toReal
    {j n : ℕ} (I : Set.powersetCard (Fin n) j) (B : Set (Space n)) :
    fiberIntegral (I : Finset (Fin n)) B =
      (orderedFiberIntegral I (WithLp.toLp 2 '' B)).toReal := by
  have hB : WithLp.ofLp '' (WithLp.toLp 2 '' B) = B := by
    rw [Set.image_image]
    simp
  unfold fiberIntegral orderedFiberIntegral
  rw [CroftonFiniteness.lintegral_fiberCount_eq_reindex]
  have h := lintegral_fiberCount_ofLp_image_eq_orderedCoordProj I
    (WithLp.toLp 2 '' B)
  rw [hB] at h
  exact congrArg ENNReal.toReal h

/-- Pointwise exact additivity of an ordered fibre cardinality. -/
theorem encard_orderedCoordProj_fiber_iUnion
    {κ : Type*} {j n : ℕ} (E : κ → Set (EuclideanSpace ℝ (Fin n)))
    (hE : Pairwise (Disjoint on E)) (I : Set.powersetCard (Fin n) j)
    (y : EuclideanSpace ℝ (Fin j)) :
    (((⋃ k, E k) ∩ {z | orderedCoordProj I z = y}).encard : ℝ≥0∞) =
      ∑' k, ((E k ∩ {z | orderedCoordProj I z = y}).encard : ℝ≥0∞) := by
  let F : κ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun k => E k ∩ {z | orderedCoordProj I z = y}
  have hF : Set.univ.PairwiseDisjoint F := by
    intro i _ j _ hij
    exact (hE hij).mono inter_subset_left inter_subset_left
  have hunion : (⋃ k, E k) ∩ {z | orderedCoordProj I z = y} = ⋃ k, F k := by
    ext x
    constructor
    · rintro ⟨hx, hxy⟩
      obtain ⟨k, hxk⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨k, hxk, hxy⟩
    · intro hx
      obtain ⟨k, hxk, hxy⟩ := mem_iUnion.1 hx
      exact ⟨mem_iUnion.2 ⟨k, hxk⟩, hxy⟩
  rw [hunion, ← ENNReal.tsum_set_one,
    tsum_iUnion (f := fun _ : EuclideanSpace ℝ (Fin n) => (1 : ℝ≥0∞)) hF]
  simp only [ENNReal.tsum_set_one, F]

/-- Ordered fibre integrals are exactly additive on a disjoint countable union. -/
theorem orderedFiberIntegral_iUnion
    {κ : Type*} [Countable κ] {j n : ℕ}
    (E : κ → Set (EuclideanSpace ℝ (Fin n))) (hE : Pairwise (Disjoint on E))
    (I : Set.powersetCard (Fin n) j)
    (hmeas : ∀ k, AEMeasurable (fun y : EuclideanSpace ℝ (Fin j) =>
      ((E k ∩ {z | orderedCoordProj I z = y}).encard : ℝ≥0∞))) :
    orderedFiberIntegral I (⋃ k, E k) = ∑' k, orderedFiberIntegral I (E k) := by
  unfold orderedFiberIntegral
  calc
    (∫⁻ y : EuclideanSpace ℝ (Fin j),
      (((⋃ k, E k) ∩ {z | orderedCoordProj I z = y}).encard : ℝ≥0∞)) =
        ∫⁻ y : EuclideanSpace ℝ (Fin j), ∑' k,
          ((E k ∩ {z | orderedCoordProj I z = y}).encard : ℝ≥0∞) := by
      apply lintegral_congr
      intro y
      exact encard_orderedCoordProj_fiber_iUnion E hE I y
    _ = ∑' k, ∫⁻ y : EuclideanSpace ℝ (Fin j),
          ((E k ∩ {z | orderedCoordProj I z = y}).encard : ℝ≥0∞) :=
      lintegral_tsum hmeas

/-- Exact countable additivity of ordinary real fibre integrals, with the
measurability hypothesis expressed on ordered Euclidean fibres. -/
theorem fiberIntegral_iUnion_eq_tsum_of_ordered_aemeasurable
    {κ : Type*} [Countable κ] {n j : ℕ} (D : κ → Set (Space n))
    (hD : Pairwise (Disjoint on D))
    (hfiber_fin : ∀ (I : Set.powersetCard (Fin n) j) k,
      orderedFiberIntegral I (WithLp.toLp 2 '' D k) ≠ ⊤)
    (hmeas : ∀ (I : Set.powersetCard (Fin n) j) k,
      AEMeasurable (fun y : EuclideanSpace ℝ (Fin j) =>
        (((WithLp.toLp 2 '' D k) ∩ {z | orderedCoordProj I z = y}).encard : ℝ≥0∞)))
    (I : Set.powersetCard (Fin n) j) :
    fiberIntegral (I : Finset (Fin n)) (⋃ k, D k) =
      ∑' k, fiberIntegral (I : Finset (Fin n)) (D k) := by
  have hEdisj : Pairwise (Disjoint on fun k => WithLp.toLp 2 '' D k) := by
    intro k l hkl
    change Disjoint (WithLp.toLp 2 '' D k) (WithLp.toLp 2 '' D l)
    rw [Set.disjoint_left]
    intro x hxk hxl
    obtain ⟨a, ha, rfl⟩ := hxk
    obtain ⟨b, hb, hba⟩ := hxl
    have hab : a = b := (MeasurableEquiv.toLp 2 (Space n)).injective hba.symm
    subst b
    exact Set.disjoint_left.1 (hD hkl) ha hb
  have hEunion : (⋃ k, WithLp.toLp 2 '' D k) = WithLp.toLp 2 '' (⋃ k, D k) := by
    rw [Set.image_iUnion]
  have hordered : orderedFiberIntegral I (WithLp.toLp 2 '' (⋃ k, D k)) =
      ∑' k, orderedFiberIntegral I (WithLp.toLp 2 '' D k) := by
    rw [← hEunion]
    exact orderedFiberIntegral_iUnion _ hEdisj I (hmeas I)
  simp_rw [fiberIntegral_eq_orderedFiberIntegral_toReal]
  rw [hordered, ENNReal.tsum_toReal_eq (hfiber_fin I)]

#print axioms fiberIntegral_eq_orderedFiberIntegral_toReal
#print axioms encard_orderedCoordProj_fiber_iUnion
#print axioms orderedFiberIntegral_iUnion
#print axioms fiberIntegral_iUnion_eq_tsum_of_ordered_aemeasurable

end
end CountingOMinimal.Federer

-- Source: ../m8/RectifiablePreprocessing.lean

namespace CountingOMinimal.Federer

open MeasureTheory Set Function Filter Topology Module Bornology
open scoped ENNReal NNReal MeasureTheory BigOperators RealInnerProductSpace

noncomputable section

/-- A coordinate projection of an `H^j`-null set is volume-null, for a
coordinate set of cardinality `j`. -/
theorem volume_restrict_image_eq_zero_of_hausdorffMeasure_eq_zero
    {n j : ℕ} {N : Set (Space n)} (hN : H n j N = 0)
    (I : Finset (Fin n)) (hI : I.card = j) :
    volume (I.restrict '' N) = 0 := by
  let J : Set.powersetCard (Fin n) j := ⟨I, hI⟩
  let D : Set (EuclideanSpace ℝ (Fin n)) := WithLp.toLp 2 '' N
  have hDN : WithLp.ofLp '' D = N := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa using hz
    · intro hx
      exact ⟨WithLp.toLp 2 x, ⟨x, hx, rfl⟩, by simp⟩
  have hD : μHE[j] D = 0 := by
    have h := H_ofLp_image (j := j) D
    rw [hDN, hN] at h
    exact h.symm
  have hvol := volume_restrict_ofLp_image_eq_orderedCoordProj J D
  rw [hDN] at hvol
  change volume ((J : Finset (Fin n)).restrict '' N) = 0
  rw [hvol, ← EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  have hle := lipschitzOnWith_euclideanHausdorffMeasure_image_le_aux
    (f := orderedCoordProj J) (s := D)
    (LinearMap.toContinuousLinearMap (orderedCoordProj J)).lipschitzWith.lipschitzOnWith j
  rw [hD, mul_zero] at hle
  exact nonpos_iff_eq_zero.mp hle

/-- The coordinate fiber multiplicity of an `H^j`-null set integrates to zero. -/
theorem lintegral_fiberCount_eq_zero_of_hausdorffMeasure_eq_zero
    {n j : ℕ} {N : Set (Space n)} (hN : H n j N = 0)
    (I : Finset (Fin n)) (hI : I.card = j) :
    (∫⁻ y : I → ℝ, (fiberCount I N y : ℝ≥0∞)) = 0 := by
  have hsupport : {y : I → ℝ | fiberCount I N y ≠ 0} ⊆ I.restrict '' N := by
    intro y hy
    simp only [mem_setOf_eq] at hy
    by_contra hyn
    apply hy
    have hempty : N ∩ {x | I.restrict x = y} = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro x ⟨hxN, hxy⟩
      exact hyn ⟨x, hxN, hxy⟩
    simp [fiberCount, hempty]
  have hzero : volume {y : I → ℝ | fiberCount I N y ≠ 0} = 0 :=
    measure_mono_null hsupport
      (volume_restrict_image_eq_zero_of_hausdorffMeasure_eq_zero hN I hI)
  rw [← ae_iff] at hzero
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [hzero] with y hy
  have hz : fiberCount I N y = 0 := hy
  simp [hz]

/-- Real-valued form: every coordinate fiber integral of an `H^j`-null set is zero. -/
theorem fiberIntegral_eq_zero_of_hausdorffMeasure_eq_zero
    {n j : ℕ} {N : Set (Space n)} (hN : H n j N = 0)
    (I : Finset (Fin n)) (hI : I.card = j) :
    fiberIntegral I N = 0 := by
  rw [fiberIntegral, lintegral_fiberCount_eq_zero_of_hausdorffMeasure_eq_zero hN I hI]
  simp

end
end CountingOMinimal.Federer

namespace CountingOMinimal.Federer

open MeasureTheory Set Function Filter Topology Module Bornology
open scoped ENNReal NNReal MeasureTheory BigOperators RealInnerProductSpace

noncomputable section

/-- Removing an `H^j`-null relative complement does not change a coordinate
multiplicity integral, provided the retained multiplicity is a.e.-measurable. -/
theorem lintegral_fiberCount_eq_of_sdiff_hausdorffMeasure_eq_zero
    {n j : ℕ} {A B : Set (Space n)} (hBA : B ⊆ A)
    (hnull : H n j (A \ B) = 0) (I : Finset (Fin n)) (hI : I.card = j)
    (hmeas : AEMeasurable (fun y : I → ℝ => (fiberCount I B y : ℝ≥0∞))) :
    (∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞)) =
      ∫⁻ y : I → ℝ, (fiberCount I B y : ℝ≥0∞) := by
  have hdisj : Disjoint B (A \ B) := by
    rw [Set.disjoint_left]
    intro x hxB hx
    exact hx.2 hxB
  have hunion : B ∪ (A \ B) = A := union_diff_cancel hBA
  apply le_antisymm
  · apply le_of_eq
    calc
      (∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞)) =
          ∫⁻ y : I → ℝ, (fiberCount I (B ∪ (A \ B)) y : ℝ≥0∞) := by rw [hunion]
      _ = ∫⁻ y : I → ℝ, ((fiberCount I B y : ℝ≥0∞) +
          (fiberCount I (A \ B) y : ℝ≥0∞)) := by
        apply lintegral_congr
        intro y
        rw [CroftonFiniteness.fiberCount_union hdisj]
      _ = (∫⁻ y : I → ℝ, (fiberCount I B y : ℝ≥0∞)) +
          ∫⁻ y : I → ℝ, (fiberCount I (A \ B) y : ℝ≥0∞) := lintegral_add_left' hmeas _
      _ = ∫⁻ y : I → ℝ, (fiberCount I B y : ℝ≥0∞) := by
        rw [lintegral_fiberCount_eq_zero_of_hausdorffMeasure_eq_zero hnull I hI, add_zero]
  · apply lintegral_mono
    intro y
    exact fiberCount_mono_full hBA I y

/-- Real-valued form of invariance under removing an `H^j`-null relative complement. -/
theorem fiberIntegral_eq_of_sdiff_hausdorffMeasure_eq_zero
    {n j : ℕ} {A B : Set (Space n)} (hBA : B ⊆ A)
    (hnull : H n j (A \ B) = 0) (I : Finset (Fin n)) (hI : I.card = j)
    (hmeas : AEMeasurable (fun y : I → ℝ => (fiberCount I B y : ℝ≥0∞))) :
    fiberIntegral I A = fiberIntegral I B := by
  unfold fiberIntegral
  rw [lintegral_fiberCount_eq_of_sdiff_hausdorffMeasure_eq_zero hBA hnull I hI hmeas]

/-- Exact countable additivity of coordinate multiplicity integrals on pairwise
 disjoint pieces, assuming only a.e.-measurability of each multiplicity. -/
theorem lintegral_fiberCount_iUnion_of_aemeasurable
    {n : ℕ} (I : Finset (Fin n)) (D : ℕ → Set (Space n))
    (hdisj : Pairwise (Disjoint on D))
    (hmeas : ∀ k, AEMeasurable (fun y : I → ℝ => (fiberCount I (D k) y : ℝ≥0∞))) :
    (∫⁻ y : I → ℝ, (fiberCount I (⋃ k, D k) y : ℝ≥0∞)) =
      ∑' k, ∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞) := by
  calc
    (∫⁻ y : I → ℝ, (fiberCount I (⋃ k, D k) y : ℝ≥0∞)) =
        ∫⁻ y : I → ℝ, ∑' k, (fiberCount I (D k) y : ℝ≥0∞) := by
      apply lintegral_congr
      intro y
      exact CroftonFiniteness.fiberCount_iUnion hdisj I y
    _ = ∑' k, ∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞) := lintegral_tsum hmeas

/-- A countable disjoint exhaustion up to an `H^j`-null remainder gives exact
countable additivity for each coordinate multiplicity integral. -/
theorem lintegral_fiberCount_eq_tsum_of_countable_disjoint_exhaustion
    {n j : ℕ} {A : Set (Space n)} (D : ℕ → Set (Space n))
    (hdisj : Pairwise (Disjoint on D)) (hDA : ∀ k, D k ⊆ A)
    (hnull : H n j (A \ ⋃ k, D k) = 0)
    (I : Finset (Fin n)) (hI : I.card = j)
    (hmeas : ∀ k, AEMeasurable (fun y : I → ℝ => (fiberCount I (D k) y : ℝ≥0∞))) :
    (∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞)) =
      ∑' k, ∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞) := by
  have hmeasU : AEMeasurable
      (fun y : I → ℝ => (fiberCount I (⋃ k, D k) y : ℝ≥0∞)) := by
    have heq : (fun y : I → ℝ => (fiberCount I (⋃ k, D k) y : ℝ≥0∞)) =
        fun y => ∑' k, (fiberCount I (D k) y : ℝ≥0∞) := by
      funext y
      exact CroftonFiniteness.fiberCount_iUnion hdisj I y
    rw [heq]
    exact AEMeasurable.tsum hmeas
  rw [lintegral_fiberCount_eq_of_sdiff_hausdorffMeasure_eq_zero
    (iUnion_subset hDA) hnull I hI hmeasU]
  exact lintegral_fiberCount_iUnion_of_aemeasurable I D hdisj hmeas

end
end CountingOMinimal.Federer

namespace CountingOMinimal.Federer

open MeasureTheory Set Function Filter Topology Module Bornology
open scoped ENNReal NNReal MeasureTheory BigOperators RealInnerProductSpace

noncomputable section

/-- Exhaust a measurable Lipschitz parametrization, up to a null image, by
measurable domains on which the parametrization is injective and has injective
full derivative.  This exposes the geometric part of the chart construction
independently of any Crofton inequality. -/
theorem exists_injective_regular_cover_null_residual
    {j n : ℕ} {f : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n)}
    {K : ℝ≥0} {s : Set (EuclideanSpace ℝ (Fin j))}
    (hs : MeasurableSet s) (hf : LipschitzWith K f) :
    ∃ Q : ℕ → Set (EuclideanSpace ℝ (Fin j)),
      (∀ k, MeasurableSet (Q k)) ∧ (∀ k, InjOn f (Q k)) ∧
      (∀ k, Q k ⊆ s) ∧
      (∀ k, ∀ x ∈ Q k, DifferentiableAt ℝ f x ∧ Injective (fderiv ℝ f x)) ∧
      μHE[j] (f '' (s \ ⋃ k, Q k)) = 0 := by
  classical
  let G : Set (EuclideanSpace ℝ (Fin j)) :=
    {x | DifferentiableAt ℝ f x ∧ (fderiv ℝ f x).normDet ≠ 0}
  let R : Set (EuclideanSpace ℝ (Fin j)) := s ∩ G
  have hGmeas : MeasurableSet G :=
    measurableSet_setOf_differentiableAt_normDet_ne_zero_aux f
  have hRmeas : MeasurableSet R := hs.inter hGmeas
  have hRdiff : ∀ x ∈ R, DifferentiableAt ℝ f x := fun _ hx => hx.2.1
  have hRdinj : ∀ x ∈ R, Injective (fderiv ℝ f x) := by
    intro x hx
    apply (LinearMap.ker_eq_bot).1
    by_contra hk
    exact hx.2.2 (LinearMap.normDet_eq_zero_iff_ker_ne_bot.2 hk)
  obtain ⟨Q, hQmeas, hQinj, hQR, hQU⟩ :=
    exists_injective_linearization_cover hRmeas hRdiff hRdinj
  refine ⟨Q, hQmeas, hQinj, fun k => (hQR k).trans inter_subset_left, ?_, ?_⟩
  · intro k x hx
    exact ⟨hRdiff x (hQR k hx), hRdinj x (hQR k hx)⟩
  · rw [hQU]
    have hbadsub : s \ R ⊆ Gᶜ := by
      intro x hx hG
      exact hx.2 ⟨hx.1, hG⟩
    apply le_antisymm ?_ bot_le
    calc
      μHE[j] (f '' (s \ R)) ≤ μHE[j] (f '' Gᶜ) :=
        measure_mono (image_mono hbadsub)
      _ = 0 := by
        simpa only [G, finrank_euclideanSpace, Fintype.card_fin] using
          lipschitzWith_euclideanHausdorffMeasure_image_compl_regular_aux hf

end
end CountingOMinimal.Federer

namespace CountingOMinimal.Federer

open MeasureTheory Set Function Filter Topology Module Bornology
open scoped ENNReal NNReal MeasureTheory BigOperators RealInnerProductSpace

noncomputable section

/-- The concrete compact-Lipschitz cover underlying measurable rectifiability.
Every displayed piece lies in `A`, has a compact parameter domain, and the part
of `A` missed by all pieces is `H^j`-null. -/
theorem exists_compact_lipschitz_image_cover_null_residual
    {j n : ℕ} {A : Set (Space n)}
    (hA : MeasurableSet A) (hrect : IsHJRctifiable A j) :
    ∃ (P : ℕ → Set (Space n)) (F : ℕ → Space j → Space n)
      (K : ℕ → ℝ≥0) (s : ℕ → Set (Space j)),
      (∀ k, MeasurableSet (P k)) ∧ (∀ k, P k ⊆ A) ∧
      (∀ k, IsCompact (s k)) ∧ (∀ k, LipschitzWith (K k) (F k)) ∧
      (∀ k, F k '' s k = P k) ∧ H n j (A \ ⋃ k, P k) = 0 := by
  classical
  obtain ⟨T, hTcount, hTrect, hAnull, hUnull, hfin⟩ := hrect
  by_cases hT : T.Nonempty
  · choose B L f hBbdd hLip himage using fun c : T => hTrect c c.property
    choose F hF hFeq using fun c : T => (hLip c).extend_pi
    choose R hBR using fun c : T => (hBbdd c).subset_closedBall (0 : Space j)
    let S : T → Set (Space j) := fun c =>
      Metric.closedBall 0 (R c) ∩ F c ⁻¹' A
    have hSmeas : ∀ c, MeasurableSet (S c) := fun c =>
      measurableSet_closedBall.inter ((hF c).continuous.measurable hA)
    have hSbdd : ∀ c, IsBounded (S c) := fun c =>
      Metric.isBounded_closedBall.subset inter_subset_left
    have hex : ∀ c : T, ∃ C : ℕ → Set (Space j), (∀ k, C k ⊆ S c) ∧
        (∀ k, IsCompact (C k)) ∧ volume (S c \ ⋃ k, C k) = 0 :=
      fun c => CroftonFiniteness.exists_compact_exhaustion (hSmeas c) (hSbdd c)
    choose cK hcKS hcKc hcKnull using hex
    have hresnull : ∀ c : T, H n j (F c '' (S c \ ⋃ k, cK c k)) = 0 := by
      intro c
      rw [← nonpos_iff_eq_zero]
      simpa only [hcKnull c, mul_zero] using
        H_image_le_of_lipschitzOnWith (K := L c) (hF c).lipschitzOnWith
          (B := S c \ ⋃ k, cK c k) (f := F c)
    letI : Encodable T := hTcount.toEncodable
    have hUnion_res_null : H n j (⋃ c : T, F c '' (S c \ ⋃ k, cK c k)) = 0 := by
      apply measure_iUnion_null
      exact hresnull
    have hcover : A \ (⋃ q : T × ℕ, F q.1 '' cK q.1 q.2) ⊆
        (A \ ⋃₀ T) ∪ ⋃ c : T, F c '' (S c \ ⋃ k, cK c k) := by
      rintro x ⟨hxA, hxnot⟩
      by_cases hxT : x ∈ ⋃₀ T
      · obtain ⟨Z, hZT, hxZ⟩ := hxT
        let c : T := ⟨Z, hZT⟩
        have hxZ' : x ∈ f c '' B c := by simpa only [himage c] using hxZ
        obtain ⟨b, hb, hbx⟩ := hxZ'
        have hFbx : F c b = x := (hFeq c hb).symm.trans hbx
        have hbS : b ∈ S c := ⟨hBR c hb, by
          change F c b ∈ A
          rw [hFbx]
          exact hxA⟩
        have hbnot : b ∉ ⋃ k, cK c k := by
          intro hbK
          obtain ⟨k, hbk⟩ := mem_iUnion.1 hbK
          apply hxnot
          exact mem_iUnion.2 ⟨(c, k), ⟨b, hbk, hFbx⟩⟩
        exact Or.inr (mem_iUnion.2 ⟨c, ⟨b, ⟨hbS, hbnot⟩, hFbx⟩⟩)
      · exact Or.inl ⟨hxA, hxT⟩
    have hcover_null : H n j (A \ ⋃ q : T × ℕ, F q.1 '' cK q.1 q.2) = 0 :=
      measure_mono_null hcover (measure_union_null hAnull hUnion_res_null)
    letI : Nonempty T := hT.to_subtype
    obtain ⟨e, he⟩ := (Set.countable_univ : (Set.univ : Set (T × ℕ)).Countable).exists_surjective
      (Set.univ_nonempty : (Set.univ : Set (T × ℕ)).Nonempty)
    let e' : ℕ → T × ℕ := fun k => (e k).1
    have he' : Surjective e' := by
      intro q
      obtain ⟨k, hk⟩ := he ⟨q, Set.mem_univ q⟩
      exact ⟨k, congrArg Subtype.val hk⟩
    let P : ℕ → Set (Space n) := fun k => F (e' k).1 '' cK (e' k).1 (e' k).2
    let G : ℕ → Space j → Space n := fun k => F (e' k).1
    let M : ℕ → ℝ≥0 := fun k => L (e' k).1
    let Q : ℕ → Set (Space j) := fun k => cK (e' k).1 (e' k).2
    have hUnion : (⋃ k, P k) = ⋃ q : T × ℕ, F q.1 '' cK q.1 q.2 := by
      apply Subset.antisymm
      · exact iUnion_subset fun k => subset_iUnion_of_subset (e' k) Subset.rfl
      · refine iUnion_subset fun q => ?_
        obtain ⟨k, hk⟩ := he' q
        subst q
        exact subset_iUnion_of_subset k Subset.rfl
    refine ⟨P, G, M, Q, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      exact ((hcKc (e' k).1 (e' k).2).image (hF (e' k).1).continuous).measurableSet
    · intro k z hz
      obtain ⟨b, hb, rfl⟩ := hz
      exact (hcKS (e' k).1 (e' k).2 hb).2
    · intro k
      exact hcKc (e' k).1 (e' k).2
    · intro k
      exact hF (e' k).1
    · intro k
      rfl
    · rwa [hUnion]
  · have hTempty : T = ∅ := not_nonempty_iff_eq_empty.mp hT
    subst T
    simp only [sUnion_empty, diff_empty] at hAnull
    refine ⟨fun _ => ∅, fun _ _ => 0, fun _ => 0, fun _ => ∅,
      fun _ => MeasurableSet.empty, fun _ => empty_subset _, fun _ => isCompact_empty,
      ?_, fun _ => by simp, ?_⟩
    · intro k
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simp
    · simpa using hAnull

end
end CountingOMinimal.Federer

namespace CountingOMinimal.Federer

open MeasureTheory Set Function Filter Topology Module Bornology
open scoped ENNReal NNReal MeasureTheory BigOperators RealInnerProductSpace

noncomputable section

/-- `Space`-valued form of regular injective exhaustion of a Lipschitz image. -/
theorem exists_space_injective_regular_cover_null_residual
    {j n : ℕ} {F : Space j → Space n} {K : ℝ≥0} {s : Set (Space j)}
    (hs : MeasurableSet s) (hF : LipschitzWith K F) :
    ∃ Q : ℕ → Set (Space j),
      (∀ k, MeasurableSet (Q k)) ∧ (∀ k, InjOn F (Q k)) ∧ (∀ k, Q k ⊆ s) ∧
      (∀ k, ∀ x ∈ Q k,
        DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin j) =>
          WithLp.toLp 2 (F (WithLp.ofLp z))) (WithLp.toLp 2 x) ∧
        Injective (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin j) =>
          WithLp.toLp 2 (F (WithLp.ofLp z))) (WithLp.toLp 2 x))) ∧
      H n j (F '' (s \ ⋃ k, Q k)) = 0 := by
  classical
  let eDom := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin j => ℝ)
  let eCod := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  let f : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n) :=
    fun z => eCod.symm (F (eDom z))
  let M : ℝ≥0 := ‖(eCod.symm : Space n →L[ℝ] EuclideanSpace ℝ (Fin n))‖₊ *
    (K * ‖(eDom : EuclideanSpace ℝ (Fin j) →L[ℝ] Space j)‖₊)
  have hf : LipschitzWith M f := by
    have hc := eCod.symm.lipschitzWith.comp (hF.comp eDom.lipschitzWith)
    simpa only [f, M, Function.comp_def] using hc
  let sE : Set (EuclideanSpace ℝ (Fin j)) := WithLp.toLp 2 '' s
  have hsE : MeasurableSet sE :=
    (MeasurableEquiv.toLp 2 (Space j)).measurableSet_image.2 hs
  obtain ⟨Q, hQmeas, hQinj, hQs, hQreg, hQnull⟩ :=
    exists_injective_regular_cover_null_residual hsE hf
  let R : ℕ → Set (Space j) := fun k => eDom '' Q k
  have hRmeas : ∀ k, MeasurableSet (R k) := by
    intro k
    exact (MeasurableEquiv.toLp 2 (Space j)).symm.measurableSet_image.2 (hQmeas k)
  have hRinj : ∀ k, InjOn F (R k) := by
    intro k
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    have hxy' : f x = f y := by
      change eCod.symm (F (eDom x)) = eCod.symm (F (eDom y))
      exact congrArg eCod.symm hxy
    exact congrArg WithLp.ofLp (hQinj k hx hy hxy')
  have hRsE : eDom '' sE = s := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      have heq : eDom (WithLp.toLp 2 z) = z := by
        change WithLp.ofLp (WithLp.toLp 2 z) = z
        simp
      rwa [heq]
    · intro hx
      refine ⟨WithLp.toLp 2 x, ⟨x, hx, rfl⟩, ?_⟩
      change WithLp.ofLp (WithLp.toLp 2 x) = x
      simp
  have hRs : ∀ k, R k ⊆ s := by
    intro k
    rw [← hRsE]
    exact image_mono (hQs k)
  have hRreg : ∀ k, ∀ x ∈ R k,
      DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin j) =>
        WithLp.toLp 2 (F (WithLp.ofLp z))) (WithLp.toLp 2 x) ∧
      Injective (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin j) =>
        WithLp.toLp 2 (F (WithLp.ofLp z))) (WithLp.toLp 2 x)) := by
    intro k x hx
    obtain ⟨y, hy, rfl⟩ := hx
    have heq : (fun z : EuclideanSpace ℝ (Fin j) =>
        WithLp.toLp 2 (F (WithLp.ofLp z))) = f := by
      funext z
      rfl
    rw [heq]
    have hy' : WithLp.toLp 2 (eDom y) = y := by
      change WithLp.toLp 2 (WithLp.ofLp y) = y
      simp
    rw [hy']
    exact hQreg k y hy
  have hRunion : (⋃ k, R k) = eDom '' ⋃ k, Q k := by
    rw [image_iUnion]
  have hdomain : s \ ⋃ k, R k = eDom '' (sE \ ⋃ k, Q k) := by
    calc
      s \ ⋃ k, R k = eDom '' sE \ eDom '' (⋃ k, Q k) := by rw [hRsE, ← hRunion]
      _ = eDom '' (sE \ ⋃ k, Q k) := (Set.image_sdiff eDom.injective _ _).symm
  refine ⟨R, hRmeas, hRinj, hRs, hRreg, ?_⟩
  rw [hdomain]
  have himage : F '' (eDom '' (sE \ ⋃ k, Q k)) =
      WithLp.ofLp '' (f '' (sE \ ⋃ k, Q k)) := by
    simp only [f, image_image]
    apply Set.image_congr
    intro x hx
    change F (eDom x) = eCod (eCod.symm (F (eDom x)))
    exact (eCod.apply_symm_apply _).symm
  rw [himage, H_ofLp_image, hQnull]

end
end CountingOMinimal.Federer

namespace CountingOMinimal.Federer

open MeasureTheory Set Function Filter Topology Module Bornology
open scoped ENNReal NNReal MeasureTheory BigOperators RealInnerProductSpace

noncomputable section

/-- A measurable rectifiable set has a countable measurable pairwise-disjoint
cover by regular injective Lipschitz charts, up to an `H^j`-null remainder.
The index `q : ℕ × ℕ` records an initial compact chart and then a regular
linearisation subchart. -/
theorem exists_disjoint_regular_chart_cover_of_isHJRctifiable
    {j n : ℕ} {A : Set (Space n)}
    (hA : MeasurableSet A) (hrect : IsHJRctifiable A j) :
    ∃ (D : ℕ → Set (Space n)) (F : ℕ → Space j → Space n)
      (K : ℕ → ℝ≥0) (Q : ℕ → Set (Space j)),
      (∀ q, MeasurableSet (D q)) ∧ Pairwise (Disjoint on D) ∧
      (∀ q, MeasurableSet (Q q)) ∧ (∀ q, F q '' Q q = D q) ∧
      (∀ q, InjOn (F q) (Q q)) ∧ (∀ q, D q ⊆ A) ∧
      (∀ q, LipschitzWith (K q) (F q)) ∧
      (∀ q, ∀ x ∈ Q q,
        DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin j) =>
          WithLp.toLp 2 (F q (WithLp.ofLp z))) (WithLp.toLp 2 x) ∧
        Injective (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin j) =>
          WithLp.toLp 2 (F q (WithLp.ofLp z))) (WithLp.toLp 2 x))) ∧
      H n j (A \ ⋃ q, D q) = 0 := by
  classical
  obtain ⟨P, F, K, s, hPmeas, hPA, hscompact, hF, hFs, hPnull⟩ :=
    exists_compact_lipschitz_image_cover_null_residual hA hrect
  have hex : ∀ k, ∃ Q : ℕ → Set (Space j),
      (∀ l, MeasurableSet (Q l)) ∧ (∀ l, InjOn (F k) (Q l)) ∧ (∀ l, Q l ⊆ s k) ∧
      (∀ l, ∀ x ∈ Q l,
        DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin j) =>
          WithLp.toLp 2 (F k (WithLp.ofLp z))) (WithLp.toLp 2 x) ∧
        Injective (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin j) =>
          WithLp.toLp 2 (F k (WithLp.ofLp z))) (WithLp.toLp 2 x))) ∧
      H n j (F k '' (s k \ ⋃ l, Q l)) = 0 :=
    fun k => exists_space_injective_regular_cover_null_residual
      (hscompact k).measurableSet (hF k)
  choose Q hQmeas hQinj hQs hQreg hQnull using hex
  let Q' : ℕ × ℕ → Set (Space j) := fun q => Q q.1 q.2
  let P' : ℕ × ℕ → Set (Space n) := fun q => F q.1 '' Q' q
  have hP'meas : ∀ q, MeasurableSet (P' q) := by
    intro q
    exact (hQmeas q.1 q.2).image_of_continuousOn_injOn
      (hF q.1).continuous.continuousOn (hQinj q.1 q.2)
  let P'' : ℕ → Set (Space n) := fun k => P' (Nat.unpair k)
  let D : ℕ → Set (Space n) := disjointed P''
  let R : ℕ → Set (Space j) := fun k =>
    Q' (Nat.unpair k) ∩ F (Nat.unpair k).1 ⁻¹' D k
  let G : ℕ → Space j → Space n := fun k => F (Nat.unpair k).1
  let M : ℕ → ℝ≥0 := fun k => K (Nat.unpair k).1
  have hP''meas : ∀ k, MeasurableSet (P'' k) := fun k => hP'meas (Nat.unpair k)
  have hDmeas : ∀ k, MeasurableSet (D k) := MeasurableSet.disjointed hP''meas
  have hRmeas : ∀ k, MeasurableSet (R k) := by
    intro k
    exact (hQmeas (Nat.unpair k).1 (Nat.unpair k).2).inter
      ((hF (Nat.unpair k).1).continuous.measurable (hDmeas k))
  have hRQ : ∀ k, R k ⊆ Q' (Nat.unpair k) := fun _ => inter_subset_left
  have hDR : ∀ k, F (Nat.unpair k).1 '' R k = D k := by
    intro k
    apply Subset.antisymm
    · rintro _ ⟨x, ⟨hxQ, hxD⟩, rfl⟩
      exact hxD
    · intro z hz
      have hzP : z ∈ P' (Nat.unpair k) := disjointed_subset P'' k hz
      obtain ⟨x, hxQ, hFx⟩ := hzP
      refine ⟨x, ⟨hxQ, ?_⟩, hFx⟩
      change F (Nat.unpair k).1 x ∈ D k
      rw [hFx]
      exact hz
  have hRinj : ∀ k, InjOn (F (Nat.unpair k).1) (R k) :=
    fun k => (hQinj (Nat.unpair k).1 (Nat.unpair k).2).mono (hRQ k)
  have hDA : ∀ k, D k ⊆ A := by
    intro k z hz
    have hzP : z ∈ P' (Nat.unpair k) := disjointed_subset P'' k hz
    obtain ⟨x, hxQ, rfl⟩ := hzP
    apply hPA (Nat.unpair k).1
    rw [← hFs (Nat.unpair k).1]
    exact ⟨x, hQs (Nat.unpair k).1 (Nat.unpair k).2 hxQ, rfl⟩
  have hRreg : ∀ k, ∀ x ∈ R k,
      DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin j) =>
        WithLp.toLp 2 (F (Nat.unpair k).1 (WithLp.ofLp z))) (WithLp.toLp 2 x) ∧
      Injective (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin j) =>
        WithLp.toLp 2 (F (Nat.unpair k).1 (WithLp.ofLp z))) (WithLp.toLp 2 x)) := by
    intro k x hx
    exact hQreg (Nat.unpair k).1 (Nat.unpair k).2 x (hRQ k hx)
  have hcover : A \ (⋃ q, P' q) ⊆
      (A \ ⋃ k, P k) ∪ ⋃ k, F k '' (s k \ ⋃ l, Q k l) := by
    rintro x ⟨hxA, hxnot⟩
    by_cases hxP : x ∈ ⋃ k, P k
    · obtain ⟨k, hxPk⟩ := mem_iUnion.1 hxP
      rw [← hFs k] at hxPk
      obtain ⟨y, hys, hyx⟩ := hxPk
      apply Or.inr
      apply mem_iUnion.2
      refine ⟨k, ⟨y, ⟨hys, ?_⟩, hyx⟩⟩
      intro hyQ
      obtain ⟨l, hyQ⟩ := mem_iUnion.1 hyQ
      apply hxnot
      apply mem_iUnion.2
      exact ⟨(k, l), ⟨y, hyQ, hyx⟩⟩
    · exact Or.inl ⟨hxA, hxP⟩
  have hPcover : (⋃ k, P'' k) = ⋃ q, P' q := by
    apply Subset.antisymm
    · exact iUnion_subset fun k => subset_iUnion_of_subset (Nat.unpair k) Subset.rfl
    · refine iUnion_subset fun q => ?_
      obtain ⟨k, hk⟩ := Nat.surjective_unpair q
      subst q
      exact subset_iUnion_of_subset k Subset.rfl
  have hfinalnull : H n j (A \ ⋃ k, D k) = 0 := by
    rw [iUnion_disjointed, hPcover]
    apply measure_mono_null hcover
    apply measure_union_null hPnull
    exact measure_iUnion_null hQnull
  refine ⟨D, G, M, R, hDmeas, disjoint_disjointed P'', hRmeas, ?_, hRinj, hDA,
    fun k => hF (Nat.unpair k).1, hRreg, hfinalnull⟩
  intro k
  exact hDR k

end
end CountingOMinimal.Federer

-- Additional source: RectifiablePreprocessing.lean null-exhaustion wrappers
namespace CountingOMinimal.Federer

open MeasureTheory Set Function Filter Topology Module Bornology
open scoped ENNReal NNReal MeasureTheory BigOperators RealInnerProductSpace

noncomputable section

/-- Hausdorff measure is exactly additive along a measurable pairwise-disjoint
exhaustion having a null relative remainder. -/
theorem measure_eq_tsum_of_countable_disjoint_exhaustion
    {n j : ℕ} {A : Set (Space n)} (hA : MeasurableSet A) (D : ℕ → Set (Space n))
    (hdisj : Pairwise (Disjoint on D)) (hDmeas : ∀ k, MeasurableSet (D k))
    (hDA : ∀ k, D k ⊆ A) (hnull : H n j (A \ ⋃ k, D k) = 0) :
    H n j A = ∑' k, H n j (D k) := by
  have hUmeas : MeasurableSet (⋃ k, D k) := MeasurableSet.iUnion hDmeas
  have hdisjU : Disjoint (⋃ k, D k) (A \ ⋃ k, D k) := by
    rw [Set.disjoint_left]
    intro x hxU hx
    exact hx.2 hxU
  have hunion : (⋃ k, D k) ∪ (A \ ⋃ k, D k) = A :=
    union_diff_cancel (iUnion_subset hDA)
  calc
    H n j A = H n j ((⋃ k, D k) ∪ (A \ ⋃ k, D k)) := by rw [hunion]
    _ = H n j (⋃ k, D k) + H n j (A \ ⋃ k, D k) :=
      measure_union hdisjU (hA.diff hUmeas)
    _ = H n j (⋃ k, D k) := by rw [hnull, add_zero]
    _ = ∑' k, H n j (D k) := measure_iUnion hdisj hDmeas

end
end CountingOMinimal.Federer

#print axioms CountingOMinimal.Federer.volume_restrict_image_eq_zero_of_hausdorffMeasure_eq_zero
#print axioms CountingOMinimal.Federer.lintegral_fiberCount_eq_zero_of_hausdorffMeasure_eq_zero
#print axioms CountingOMinimal.Federer.fiberIntegral_eq_zero_of_hausdorffMeasure_eq_zero
#print axioms CountingOMinimal.Federer.lintegral_fiberCount_eq_of_sdiff_hausdorffMeasure_eq_zero
#print axioms CountingOMinimal.Federer.lintegral_fiberCount_iUnion_of_aemeasurable
#print axioms CountingOMinimal.Federer.lintegral_fiberCount_eq_tsum_of_countable_disjoint_exhaustion
#print axioms CountingOMinimal.Federer.exists_injective_regular_cover_null_residual
#print axioms CountingOMinimal.Federer.exists_compact_lipschitz_image_cover_null_residual
#print axioms CountingOMinimal.Federer.exists_space_injective_regular_cover_null_residual
#print axioms CountingOMinimal.Federer.exists_disjoint_regular_chart_cover_of_isHJRctifiable
#print axioms CountingOMinimal.Federer.measure_eq_tsum_of_countable_disjoint_exhaustion

namespace CountingOMinimal.Federer

open MeasureTheory Set Function Filter Topology Module Bornology
open scoped ENNReal NNReal MeasureTheory BigOperators RealInnerProductSpace

noncomputable section

/-- Pass the real-valued lower Federer bound from a countable disjoint union to
any set it exhausts up to an `H^j`-null relative remainder. -/
theorem sqrt_sum_sq_fiberIntegral_le_real_of_disjoint_exhaustion
    {n j : ℕ} {A : Set (Space n)} (hA : MeasurableSet A) (D : ℕ → Set (Space n))
    (hdisj : Pairwise (Disjoint on D)) (hDmeas : ∀ k, MeasurableSet (D k))
    (hDA : ∀ k, D k ⊆ A) (hnull : H n j (A \ ⋃ k, D k) = 0)
    (hmeas : ∀ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), ∀ k,
      AEMeasurable (fun y : I → ℝ => (fiberCount I (D k) y : ℝ≥0∞)))
    (hU : Real.sqrt (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        (fiberIntegral I (⋃ k, D k)) ^ 2) ≤ (H n j).real (⋃ k, D k)) :
    Real.sqrt (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        (fiberIntegral I A) ^ 2) ≤ (H n j).real A := by
  classical
  have hH : H n j A = H n j (⋃ k, D k) :=
    (measure_eq_tsum_of_countable_disjoint_exhaustion hA D hdisj hDmeas hDA hnull).trans
      (measure_iUnion hdisj hDmeas).symm
  have hfiber : ∀ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
      fiberIntegral I A = fiberIntegral I (⋃ k, D k) := by
    intro I hI
    have hIcard : I.card = j := (Finset.mem_powersetCard.mp hI).2
    have hmeasU : AEMeasurable
        (fun y : I → ℝ => (fiberCount I (⋃ k, D k) y : ℝ≥0∞)) := by
      have heq : (fun y : I → ℝ => (fiberCount I (⋃ k, D k) y : ℝ≥0∞)) =
          fun y => ∑' k, (fiberCount I (D k) y : ℝ≥0∞) := by
        funext y
        exact CroftonFiniteness.fiberCount_iUnion hdisj I y
      rw [heq]
      exact AEMeasurable.tsum (hmeas I hI)
    exact fiberIntegral_eq_of_sdiff_hausdorffMeasure_eq_zero
      (iUnion_subset hDA) hnull I hIcard hmeasU
  have hsum : (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
      (fiberIntegral I A) ^ 2) =
      ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        (fiberIntegral I (⋃ k, D k)) ^ 2 := by
    apply Finset.sum_congr rfl
    intro I hI
    rw [hfiber I hI]
  have hHreal : (H n j).real A = (H n j).real (⋃ k, D k) := by
    simp only [Measure.real_def, hH]
  rw [hHreal, hsum]
  exact hU

end
end CountingOMinimal.Federer

#print axioms CountingOMinimal.Federer.sqrt_sum_sq_fiberIntegral_le_real_of_disjoint_exhaustion


-- Source: ActualFiberMeasurability.lean

namespace CountingOMinimal.Federer

open MeasureTheory Measure Set Function Filter Topology Module
open scoped ENNReal NNReal MeasureTheory BigOperators RealInnerProductSpace

noncomputable section

/-- Transport a.e.-measurability from ordered Euclidean fibres to the ordinary
subtype-indexed fibre count. -/
theorem aemeasurable_fiberCount_ofLp_image_of_ordered
    {j n : ℕ} (I : Set.powersetCard (Fin n) j)
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (hmeas : AEMeasurable (fun y : EuclideanSpace ℝ (Fin j) =>
      ((E ∩ {z | orderedCoordProj I z = y}).encard : ℝ≥0∞))) :
    AEMeasurable (fun y : ↥(I : Finset (Fin n)) → ℝ =>
      (fiberCount (I : Finset (Fin n)) (WithLp.ofLp '' E) y : ℝ≥0∞)) := by
  let q₀ : Space j ≃ᵐ (↥(I : Finset (Fin n)) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : ↥(I : Finset (Fin n)) => ℝ) (orderedCoordEquiv I)
  let q : Space (I : Finset (Fin n)).card ≃ᵐ EuclideanSpace ℝ (Fin j) :=
    ((restrictReindexEquiv (I : Finset (Fin n))).trans q₀.symm).trans
      (MeasurableEquiv.toLp 2 (Space j))
  have hq₀ : MeasurePreserving q₀ := by
    exact volume_measurePreserving_piCongrLeft
      (fun _ : ↥(I : Finset (Fin n)) => ℝ) (orderedCoordEquiv I)
  have hq : MeasurePreserving q := by
    exact (PiLp.volume_preserving_toLp (Fin j)).comp
      (hq₀.symm.comp (CroftonFiniteness.measurePreserving_restrictReindexEquiv
        (I : Finset (Fin n))))
  have hq_apply (y : Space (I : Finset (Fin n)).card) :
      q₀ (WithLp.ofLp (q y)) = restrictReindexEquiv (I : Finset (Fin n)) y := by
    simp [q]
  have hq_ordered (z : EuclideanSpace ℝ (Fin n)) :
      (I : Finset (Fin n)).restrict (WithLp.ofLp z) =
        q₀ (WithLp.ofLp (orderedCoordProj I z)) := by
    rw [restrict_ofLp_eq_reindex_orderedCoordProj]
    funext i
    simp [q₀, LinearIsometryEquiv.piLpCongrLeft_apply, MeasurableEquiv.piCongrLeft,
      Equiv.piCongrLeft', Equiv.piCongrLeft]
  have hfiber (y : Space (I : Finset (Fin n)).card) :
      WithLp.toLp 2 '' ((WithLp.ofLp '' E) ∩
          {x | (I : Finset (Fin n)).restrict x =
            restrictReindexEquiv (I : Finset (Fin n)) y}) =
        E ∩ {z | orderedCoordProj I z = q y} := by
    ext z
    constructor
    · rintro ⟨x, ⟨hxE, hxI⟩, rfl⟩
      obtain ⟨w, hw, rfl⟩ := hxE
      refine ⟨hw, ?_⟩
      change orderedCoordProj I w = q y
      apply (MeasurableEquiv.toLp 2 (Space j)).symm.injective
      apply q₀.injective
      change q₀ (WithLp.ofLp (orderedCoordProj I w)) = q₀ (WithLp.ofLp (q y))
      rw [← hq_ordered, hxI, hq_apply]
    · intro hz
      refine ⟨WithLp.ofLp z, ⟨?_, ?_⟩, by simp⟩
      · exact ⟨z, hz.1, rfl⟩
      · change (I : Finset (Fin n)).restrict (WithLp.ofLp z) =
          restrictReindexEquiv (I : Finset (Fin n)) y
        rw [hq_ordered, ← hq_apply, hz.2]
  have hreindex : AEMeasurable (fun y : Space (I : Finset (Fin n)).card =>
      (fiberCount (I : Finset (Fin n)) (WithLp.ofLp '' E)
        (restrictReindexEquiv (I : Finset (Fin n)) y) : ℝ≥0∞)) := by
    have hcomp := hmeas.comp_quasiMeasurePreserving hq.quasiMeasurePreserving
    apply hcomp.congr
    filter_upwards [] with y
    change ((E ∩ {z | orderedCoordProj I z = q y}).encard : ℝ≥0∞) =
      (fiberCount (I : Finset (Fin n)) (WithLp.ofLp '' E)
        (restrictReindexEquiv (I : Finset (Fin n)) y) : ℝ≥0∞)
    unfold fiberCount
    have hc := (MeasurableEquiv.toLp 2 (Space n)).injective.encard_image
      ((WithLp.ofLp '' E) ∩ {x | (I : Finset (Fin n)).restrict x =
        restrictReindexEquiv (I : Finset (Fin n)) y})
    change (WithLp.toLp 2 '' ((WithLp.ofLp '' E) ∩
      {x | (I : Finset (Fin n)).restrict x =
        restrictReindexEquiv (I : Finset (Fin n)) y})).encard =
      ((WithLp.ofLp '' E) ∩ {x | (I : Finset (Fin n)).restrict x =
        restrictReindexEquiv (I : Finset (Fin n)) y}).encard at hc
    exact congrArg (fun N : ℕ∞ => (N : ℝ≥0∞))
      ((congrArg (fun X : Set (EuclideanSpace ℝ (Fin n)) => X.encard)
        (hfiber y)).symm.trans hc)
  have hr := CroftonFiniteness.measurePreserving_restrictReindexEquiv
    (I : Finset (Fin n))
  have hback := hreindex.comp_quasiMeasurePreserving hr.symm.quasiMeasurePreserving
  convert hback using 1
  funext y
  simp [Function.comp_def]

#print axioms aemeasurable_fiberCount_ofLp_image_of_ordered

end
end CountingOMinimal.Federer

namespace CountingOMinimal.Federer

open MeasureTheory Measure Set Function Filter Topology Module Bornology
open scoped ENNReal NNReal MeasureTheory BigOperators RealInnerProductSpace

noncomputable section

/-- The ordered and ordinary raw fibre integrals agree after `toLp`. -/
theorem orderedFiberIntegral_eq_fiberIntegralENNReal
    {j n : ℕ} (I : Set.powersetCard (Fin n) j) (B : Set (Space n)) :
    orderedFiberIntegral I (WithLp.toLp 2 '' B) =
      Lower.fiberIntegralENNReal (I : Finset (Fin n)) B := by
  have hB : WithLp.ofLp '' (WithLp.toLp 2 '' B) = B := by
    rw [Set.image_image]
    simp
  unfold orderedFiberIntegral Lower.fiberIntegralENNReal
  rw [CroftonFiniteness.lintegral_fiberCount_eq_reindex]
  have h := lintegral_fiberCount_ofLp_image_eq_orderedCoordProj I
    (WithLp.toLp 2 '' B)
  rw [hB] at h
  exact h.symm

/-- A measurable subset of an image has a measurable parameter-domain model. -/
theorem exists_measurable_domain_model_ofLp
    {j n : ℕ} (f : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n))
    (Q : Set (EuclideanSpace ℝ (Fin j))) (D : Set (Space n))
    (hf : Continuous f) (hQ : MeasurableSet Q) (hD : MeasurableSet D)
    (hsub : D ⊆ WithLp.ofLp '' (f '' Q)) :
    ∃ S : Set (EuclideanSpace ℝ (Fin j)), MeasurableSet S ∧ S ⊆ Q ∧
      f '' S = WithLp.toLp 2 '' D ∧ WithLp.ofLp '' (f '' S) = D := by
  let S : Set (EuclideanSpace ℝ (Fin j)) := Q ∩ f ⁻¹' (WithLp.toLp 2 '' D)
  have hDm : MeasurableSet (WithLp.toLp 2 '' D) :=
    (MeasurableEquiv.toLp 2 (Space n)).measurableSet_image.2 hD
  have hS : MeasurableSet S := hQ.inter (hf.measurable hDm)
  have hSQ : S ⊆ Q := inter_subset_left
  have himage : f '' S = WithLp.toLp 2 '' D := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, ⟨hxQ, hxD⟩, rfl⟩
      exact hxD
    · rintro _ ⟨z, hzD, rfl⟩
      obtain ⟨_, ⟨x, hxQ, rfl⟩, hz⟩ := hsub hzD
      refine ⟨x, ⟨hxQ, ?_⟩, ?_⟩
      · exact ⟨z, hzD, by rw [← hz]⟩
      · rw [← hz]
  refine ⟨S, hS, hSQ, himage, ?_⟩
  rw [himage, Set.image_image]
  simp

/-- Countable disjoint assembly with fibre measurability expressed in ordered
Euclidean coordinates. -/
theorem sqrt_sum_sq_fiberIntegral_iUnion_le_ordered
    {κ : Type*} [Countable κ] {n j : ℕ} (D : κ → Set (Space n))
    (hDdisj : Pairwise (Disjoint on D)) (hDmeas : ∀ k, MeasurableSet (D k))
    (hHfin : H n j (⋃ k, D k) ≠ ⊤)
    (hfiber_fin : ∀ (I : Set.powersetCard (Fin n) j) k,
      orderedFiberIntegral I (WithLp.toLp 2 '' D k) ≠ ⊤)
    (hmeas : ∀ (I : Set.powersetCard (Fin n) j) k,
      AEMeasurable (fun y : EuclideanSpace ℝ (Fin j) =>
        (((WithLp.toLp 2 '' D k) ∩ {z | orderedCoordProj I z = y}).encard : ℝ≥0∞)))
    (hpiece : ∀ k, Real.sqrt (∑ I ∈ Finset.powersetCard j
        (Finset.univ : Finset (Fin n)), (fiberIntegral I (D k)) ^ 2) ≤
      (H n j).real (D k)) :
    Real.sqrt (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        (fiberIntegral I (⋃ k, D k)) ^ 2) ≤ (H n j).real (⋃ k, D k) := by
  classical
  have hmeasure : H n j (⋃ k, D k) = ∑' k, H n j (D k) :=
    measure_iUnion hDdisj hDmeas
  have hsum : (∑' k, H n j (D k)) ≠ ⊤ := by rwa [← hmeasure]
  have hh : Summable (fun k => (H n j).real (D k)) := by
    simpa only [Measure.real_def] using ENNReal.summable_toReal hsum
  have hHreal : (H n j).real (⋃ k, D k) = ∑' k, (H n j).real (D k) := by
    simp only [Measure.real_def]
    rw [hmeasure, ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hsum)]
  have hreal (I : Set.powersetCard (Fin n) j) :
      fiberIntegral (I : Finset (Fin n)) (⋃ k, D k) =
        ∑' k, fiberIntegral (I : Finset (Fin n)) (D k) :=
    fiberIntegral_iUnion_eq_tsum_of_ordered_aemeasurable D hDdisj
      hfiber_fin hmeas I
  have hmink := sqrt_sum_sq_tsum_le_tsum_sqrt_sum_sq_on
    (Finset.powersetCard j (Finset.univ : Finset (Fin n)))
    (fun k I => fiberIntegral I (D k)) (fun k => (H n j).real (D k)) hpiece hh
  have hsum_eq : (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        (∑' k, fiberIntegral I (D k)) ^ 2) =
      ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        (fiberIntegral I (⋃ k, D k)) ^ 2 := by
    apply Finset.sum_congr rfl
    intro I hI
    let J : Set.powersetCard (Fin n) j :=
      ⟨I, (Finset.mem_powersetCard.mp hI).2⟩
    rw [hreal J]
  rw [hHreal, ← hsum_eq]
  exact hmink

#print axioms sqrt_sum_sq_fiberIntegral_iUnion_le_ordered

/-- Federer 3.2.27, lower half, on a measurable rectifiable set. -/
theorem measurable_rectifiable_sqrt_sum_sq_fiberIntegral_le
    {n j : ℕ} (hj : 1 ≤ j) {A : Set (Space n)}
    (hA : MeasurableSet A) (hrect : IsHJRctifiable A j) :
    Real.sqrt (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
      (fiberIntegral I A) ^ 2) ≤ (H n j).real A := by
  classical
  have hHfinA : H n j A ≠ ⊤ := by
    rcases hrect with ⟨T, hTc, hTrect, hAnull, hUnull, hfin⟩
    exact hfin
  obtain ⟨D, F, K, Q, hDmeas, hDdisj, hQmeas, hFQ, hFinj, hDA,
    hF, hQreg, hnull⟩ := exists_disjoint_regular_chart_cover_of_isHJRctifiable hA hrect
  let g : ℕ → EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n) :=
    fun q z => WithLp.toLp 2 (F q (WithLp.ofLp z))
  let B : ℕ → Set (EuclideanSpace ℝ (Fin j)) :=
    fun q => WithLp.toLp 2 '' Q q
  have hBmeas : ∀ q, MeasurableSet (B q) := fun q =>
    (MeasurableEquiv.toLp 2 (Space j)).measurableSet_image.2 (hQmeas q)
  have hsrcimage (q : ℕ) : g q '' B q = WithLp.toLp 2 '' D q := by
    rw [← hFQ q]
    simp [g, B, Set.image_image]
  have himage (q : ℕ) : WithLp.ofLp '' (g q '' B q) = D q := by
    rw [hsrcimage q, Set.image_image]
    simp
  have hgreg (q : ℕ) : ∀ x ∈ B q, DifferentiableAt ℝ (g q) x ∧
      Injective (fderiv ℝ (g q) x) := by
    rintro _ ⟨x, hx, rfl⟩
    exact hQreg q x hx
  have hginj (q : ℕ) : InjOn (g q) (B q) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    have hxy' : F q x = F q y := by
      have h := congrArg (fun z : EuclideanSpace ℝ (Fin n) => WithLp.ofLp z) hxy
      simpa only [g, WithLp.ofLp_toLp] using h
    exact congrArg (fun z => WithLp.toLp 2 z) (hFinj q hx hy hxy')
  have hHfinD (q : ℕ) : H n j (D q) ≠ ⊤ :=
    ne_top_of_le_ne_top hHfinA (measure_mono (hDA q))
  have hHfinChart (q : ℕ) : H n j (WithLp.ofLp '' (g q '' B q)) ≠ ⊤ := by
    rw [himage q]
    exact hHfinD q
  have hHfinSrc (q : ℕ) : μHE[j] (g q '' B q) ≠ ⊤ := by
    simpa only [H_ofLp_image] using hHfinChart q
  have hfiber_fin : ∀ (I : Set.powersetCard (Fin n) j) q,
      orderedFiberIntegral I (WithLp.toLp 2 '' D q) ≠ ⊤ := by
    intro I q
    rw [orderedFiberIntegral_eq_fiberIntegralENNReal]
    have hraw := rpow_sum_sq_fiberIntegralENNReal_ofLp_image_le hj
      (hBmeas q) (fun x hx => (hgreg q x hx).1) (fun x hx => (hgreg q x hx).2)
      (hginj q) (hHfinSrc q)
    rw [himage q] at hraw
    have hsum := Lower.sum_sq_ne_top_of_rpow_half_le Finset.univ
      (fun J : Set.powersetCard (Fin n) j =>
        Lower.fiberIntegralENNReal (J : Finset (Fin n)) (D q)) (hHfinSrc q) hraw
    exact Lower.summand_ne_top_of_sum_sq_ne_top hsum (Finset.mem_univ I)
  have hmeas : ∀ (I : Set.powersetCard (Fin n) j) q,
      AEMeasurable (fun y : EuclideanSpace ℝ (Fin j) =>
        (((WithLp.toLp 2 '' D q) ∩ {z | orderedCoordProj I z = y}).encard : ℝ≥0∞)) := by
    intro I q
    have hm := aemeasurable_orderedCoordProj_image_fiber hj
      (hBmeas q) (fun x hx => (hgreg q x hx).1) (hginj q) I
    rwa [hsrcimage q] at hm
  have hactual : ∀ (I : Set.powersetCard (Fin n) j) q,
      AEMeasurable (fun y : ↥(I : Finset (Fin n)) → ℝ =>
        (fiberCount (I : Finset (Fin n)) (D q) y : ℝ≥0∞)) := by
    intro I q
    have hm₀ := aemeasurable_orderedCoordProj_image_fiber hj
      (hBmeas q) (fun x hx => (hgreg q x hx).1) (hginj q) I
    have hm := aemeasurable_fiberCount_ofLp_image_of_ordered I (g q '' B q) hm₀
    rwa [himage q] at hm
  have hpiece : ∀ q, Real.sqrt (∑ I ∈ Finset.powersetCard j
      (Finset.univ : Finset (Fin n)), (fiberIntegral I (D q)) ^ 2) ≤
      (H n j).real (D q) := by
    intro q
    have h := sqrt_sum_sq_fiberIntegral_ofLp_image_le hj
      (hBmeas q) (fun x hx => (hgreg q x hx).1) (fun x hx => (hgreg q x hx).2)
      (hginj q) (hHfinChart q)
    rwa [himage q] at h
  have hU := sqrt_sum_sq_fiberIntegral_iUnion_le_ordered D hDdisj hDmeas
    (ne_top_of_le_ne_top hHfinA (measure_mono (iUnion_subset hDA)))
    hfiber_fin hmeas hpiece
  apply sqrt_sum_sq_fiberIntegral_le_real_of_disjoint_exhaustion
    hA D hDdisj hDmeas hDA hnull ?_ hU
  intro I hI q
  let J : Set.powersetCard (Fin n) j := ⟨I, (Finset.mem_powersetCard.mp hI).2⟩
  exact hactual J q

#print axioms measurable_rectifiable_sqrt_sum_sq_fiberIntegral_le

/-- The fibre count of an `H^j`-null set is a.e.-measurable (indeed, zero a.e.). -/
theorem aemeasurable_fiberCount_of_hausdorffMeasure_eq_zero
    {n j : ℕ} {N : Set (Space n)} (hN : H n j N = 0)
    (I : Finset (Fin n)) (hI : I.card = j) :
    AEMeasurable (fun y : I → ℝ => (fiberCount I N y : ℝ≥0∞)) := by
  have hsupport : {y : I → ℝ | fiberCount I N y ≠ 0} ⊆ I.restrict '' N := by
    intro y hy
    simp only [mem_setOf_eq] at hy
    by_contra hyn
    apply hy
    have hempty : N ∩ {x | I.restrict x = y} = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro x ⟨hxN, hxy⟩
      exact hyn ⟨x, hxN, hxy⟩
    simp [fiberCount, hempty]
  have hzero : volume {y : I → ℝ | fiberCount I N y ≠ 0} = 0 :=
    measure_mono_null hsupport
      (volume_restrict_image_eq_zero_of_hausdorffMeasure_eq_zero hN I hI)
  rw [← ae_iff] at hzero
  have hz : AEMeasurable (fun _ : I → ℝ => (0 : ℝ≥0∞)) := aemeasurable_const
  apply hz.congr
  filter_upwards [hzero] with y hy
  simp [hy]

/-- Adding an `H^j`-null set on the right does not change fibre integrals.
No measurability of the retained set or its multiplicity is needed. -/
theorem fiberIntegral_eq_of_add_hausdorffMeasure_eq_zero
    {n j : ℕ} {A B : Set (Space n)} (hAB : A ⊆ B)
    (hnull : H n j (B \ A) = 0) (I : Finset (Fin n)) (hI : I.card = j) :
    fiberIntegral I A = fiberIntegral I B := by
  have hmeas := aemeasurable_fiberCount_of_hausdorffMeasure_eq_zero hnull I hI
  have hdisj : Disjoint A (B \ A) := by
    rw [Set.disjoint_left]
    intro x hxA hx
    exact hx.2 hxA
  have hunion : A ∪ (B \ A) = B := union_diff_cancel hAB
  apply congrArg ENNReal.toReal
  calc
    (∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞)) =
        (∫⁻ y : I → ℝ, (fiberCount I (B \ A) y : ℝ≥0∞)) +
        ∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞) := by
      rw [lintegral_fiberCount_eq_zero_of_hausdorffMeasure_eq_zero hnull I hI, zero_add]
    _ = ∫⁻ y : I → ℝ, ((fiberCount I (B \ A) y : ℝ≥0∞) +
        (fiberCount I A y : ℝ≥0∞)) := (lintegral_add_left' hmeas _).symm
    _ = ∫⁻ y : I → ℝ, (fiberCount I (A ∪ (B \ A)) y : ℝ≥0∞) := by
      apply lintegral_congr
      intro y
      rw [CroftonFiniteness.fiberCount_union hdisj, add_comm]
    _ = ∫⁻ y : I → ℝ, (fiberCount I B y : ℝ≥0∞) := by rw [hunion]

#print axioms aemeasurable_fiberCount_of_hausdorffMeasure_eq_zero
#print axioms fiberIntegral_eq_of_add_hausdorffMeasure_eq_zero

/-- **Federer 3.2.27, lower half**, with the corrected measurable
rectifiability hypothesis. -/
theorem lower_half_of_isHJRctifiableMeas
    {n j : ℕ} (hj : 1 ≤ j) (_hjn : j ≤ n) {A : Set (Space n)}
    (hA : IsHJRctifiableMeas A j) :
    Real.sqrt (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
      (fiberIntegral I A) ^ 2) ≤ (H n j).real A := by
  classical
  obtain ⟨B, hAB, hBmeas, hBA⟩ := exists_measurable_superset (H n j) A
  have hfinA : H n j A ≠ ⊤ := by
    rcases hA.2 with ⟨T, hTc, hTr, hAs, hUs, hfin⟩
    exact hfin
  have hcar := hA.1 B
  rw [Set.inter_eq_right.mpr hAB, hBA] at hcar
  have hadd : H n j A + H n j (B \ A) = H n j A + 0 := by
    rw [add_zero]
    exact hcar
  have hN : H n j (B \ A) = 0 := (WithTop.add_left_inj hfinA).1 hadd
  have hBrect : IsHJRctifiable B j := by
    rcases hA.2 with ⟨T, hTc, hTr, hAs, hUs, hfin⟩
    refine ⟨T, hTc, hTr, ?_, ?_, ?_⟩
    · apply measure_mono_null ?_ (measure_union_null hN hAs)
      intro x hx
      by_cases hxA : x ∈ A
      · exact Or.inr ⟨hxA, hx.2⟩
      · exact Or.inl ⟨hx.1, hxA⟩
    · exact measure_mono_null (sdiff_subset_sdiff Subset.rfl hAB) hUs
    · rwa [hBA]
  have hlower := measurable_rectifiable_sqrt_sum_sq_fiberIntegral_le hj hBmeas hBrect
  have hsum : (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
      (fiberIntegral I A) ^ 2) =
      ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        (fiberIntegral I B) ^ 2 := by
    apply Finset.sum_congr rfl
    intro I hI
    rw [fiberIntegral_eq_of_add_hausdorffMeasure_eq_zero hAB hN I
      (Finset.mem_powersetCard.mp hI).2]
  rw [hsum]
  simpa only [Measure.real_def, hBA] using hlower

#print axioms lower_half_of_isHJRctifiableMeas

end
end CountingOMinimal.Federer
