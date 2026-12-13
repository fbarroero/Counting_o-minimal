/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import Extras.Supplements.Section5.FedererLowerDecomposition
import CountingOMinimal.Section5.FedererLowerArea
import CountingOMinimal.Section5.FedererLowerCoordinate
import CountingOMinimal.Section5.FedererLowerMultiplicity
import CountingOMinimal.Section5.FedererLowerEllTwo
import CountingOMinimal.Section5.FedererLowerNormalization
import Mathlib.Analysis.MeanInequalities

/-!
# The lower half of Federer 3.2.27: vertical integration

This file combines the sharp area, multiplicity, Cauchy–Binet, mixed-norm,
countable assembly, fiber-measurability, normalization and rectifiable
preprocessing components in one compiling artifact.
-/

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

/-!
# A.e. measurability of coordinate multiplicities on Lipschitz charts
-/



namespace CountingOMinimal.Federer

open MeasureTheory Measure Set Function Filter Topology Module Bornology
open scoped ENNReal NNReal MeasureTheory BigOperators RealInnerProductSpace

noncomputable section

/-- Any extended-nonnegative function supported in a null set is a.e.-measurable. -/
lemma aemeasurable_of_support_subset_null {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u : α → ℝ≥0∞} {N : Set α}
    (hN : μ N = 0) (hsupp : Function.support u ⊆ N) : AEMeasurable u μ := by
  have houtside : ∀ᵐ x ∂μ, x ∉ N := by
    rw [ae_iff]
    simpa only [not_not, Set.setOf_mem_eq] using hN
  refine ⟨0, measurable_const, ?_⟩
  filter_upwards [houtside] with x hx
  simp only [Pi.zero_apply]
  by_contra hux
  exact hx (hsupp hux)

/-- On an injective projected piece, the projected fiber multiplicity is the
indicator of the projected image. -/
lemma encard_ordered_fiber_image_eq_indicator
    {j n : ℕ} {f : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n)}
    (I : Set.powersetCard (Fin n) j) {R : Set (EuclideanSpace ℝ (Fin j))}
    (hinj : InjOn (orderedCoordProj I ∘ f) R) :
    (fun y : EuclideanSpace ℝ (Fin j) =>
      (((f '' R) ∩ {z | orderedCoordProj I z = y}).encard : ℝ≥0∞)) =
      ((orderedCoordProj I ∘ f) '' R).indicator (fun _ => 1) := by
  funext y
  by_cases hy : y ∈ (orderedCoordProj I ∘ f) '' R
  · obtain ⟨x, hxR, rfl⟩ := hy
    have hset : f '' R ∩ {z | orderedCoordProj I z = (orderedCoordProj I ∘ f) x} =
        {f x} := by
      ext z
      constructor
      · rintro ⟨⟨w, hwR, rfl⟩, hw⟩
        have hwx : w = x := hinj hwR hxR hw
        simpa [hwx]
      · intro hz
        rw [Set.mem_singleton_iff] at hz
        subst z
        exact ⟨⟨x, hxR, rfl⟩, rfl⟩
    rw [hset]
    simp only [Set.encard_singleton, ENat.toENNReal_one]
    have hmem : (orderedCoordProj I ∘ f) x ∈ (orderedCoordProj I ∘ f) '' R :=
      ⟨x, hxR, rfl⟩
    exact (Set.indicator_of_mem hmem (fun _ => (1 : ℝ≥0∞))).symm
  · have hset : f '' R ∩ {z | orderedCoordProj I z = y} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro z ⟨⟨x, hxR, rfl⟩, hxy⟩
      exact hy ⟨x, hxR, hxy⟩
    rw [hset]
    simp only [Set.encard_empty, ENat.toENNReal_zero]
    exact (Set.indicator_of_notMem hy (fun _ => (1 : ℝ≥0∞))).symm

/-- Fiber cardinality is exactly additive over a pairwise-disjoint indexed
union, for an arbitrary ordered coordinate projection. -/
lemma encard_ordered_fiber_iUnion {ι : Type*} {j n : ℕ}
    (I : Set.powersetCard (Fin n) j) (D : ι → Set (EuclideanSpace ℝ (Fin n)))
    (hD : Pairwise (Disjoint on D)) (y : EuclideanSpace ℝ (Fin j)) :
    ((((⋃ i, D i) ∩ {z | orderedCoordProj I z = y}).encard : ℕ∞) : ℝ≥0∞) =
      ∑' i, (((D i ∩ {z | orderedCoordProj I z = y}).encard : ℕ∞) : ℝ≥0∞) := by
  let F : ι → Set (EuclideanSpace ℝ (Fin n)) :=
    fun i => D i ∩ {z | orderedCoordProj I z = y}
  have hF : Set.univ.PairwiseDisjoint F := by
    intro i _ j _ hij
    exact (hD hij).mono inter_subset_left inter_subset_left
  have hunion : (⋃ i, D i) ∩ {z | orderedCoordProj I z = y} = ⋃ i, F i := by
    ext z
    constructor
    · rintro ⟨hz, hzy⟩
      obtain ⟨i, hzi⟩ := mem_iUnion.1 hz
      exact mem_iUnion.2 ⟨i, hzi, hzy⟩
    · intro hz
      obtain ⟨i, hzi, hz⟩ := mem_iUnion.1 hz
      exact ⟨mem_iUnion.2 ⟨i, hzi⟩, hz⟩
  rw [hunion, ← ENNReal.tsum_set_one, tsum_iUnion (f := fun _ : EuclideanSpace ℝ (Fin n) => 1) hF]
  simp only [ENNReal.tsum_set_one, F]

/-- The ordered-coordinate multiplicity of a Lipschitz parametrization which is
injective on its measurable domain is a.e.-measurable. -/
theorem aemeasurable_encard_ordered_fiber_of_lipschitz_injOn
    {j n : ℕ} {K : ℝ≥0} {f : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n)}
    {s : Set (EuclideanSpace ℝ (Fin j))}
    (hs : MeasurableSet s) (hf : LipschitzWith K f) (hfi : InjOn f s)
    (I : Set.powersetCard (Fin n) j) :
    AEMeasurable (fun y : EuclideanSpace ℝ (Fin j) =>
      (((f '' s) ∩ {z | orderedCoordProj I z = y}).encard : ℝ≥0∞)) := by
  classical
  let h : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin j) := orderedCoordProj I ∘ f
  have hh : LipschitzWith (‖(LinearMap.toContinuousLinearMap (orderedCoordProj I))‖₊ * K) h :=
    (LinearMap.toContinuousLinearMap (orderedCoordProj I)).lipschitzWith.comp hf
  obtain ⟨Q, hQm, hQi, hQs, _hQr, hQnull⟩ :=
    exists_injective_regular_cover_null_residual hs hh
  let R : ℕ → Set (EuclideanSpace ℝ (Fin j)) := disjointed Q
  have hRQ (k : ℕ) : R k ⊆ Q k := disjointed_subset Q k
  have hRm (k : ℕ) : MeasurableSet (R k) := MeasurableSet.disjointed hQm k
  have hRi (k : ℕ) : InjOn h (R k) := (hQi k).mono (hRQ k)
  have hRs (k : ℕ) : R k ⊆ s := (hRQ k).trans (hQs k)
  have hRfi (k : ℕ) : InjOn f (R k) := hfi.mono (hRs k)
  have hunionQR : (⋃ k, R k) = ⋃ k, Q k := iUnion_disjointed
  let Z : Set (EuclideanSpace ℝ (Fin j)) := s \ ⋃ k, Q k
  have hZs : Z ⊆ s := sdiff_subset
  let E : Option ℕ → Set (EuclideanSpace ℝ (Fin n))
    | none => f '' Z
    | some k => f '' R k
  have hEdisj : Pairwise (Disjoint on E) := by
    rintro (_ | k) (_ | l) hkl
    · exact (hkl rfl).elim
    · change Disjoint (f '' Z) (f '' R l)
      rw [Set.disjoint_left]
      rintro z ⟨x, hxZ, rfl⟩ ⟨y, hyR, hy⟩
      have hxy : x = y := hfi (hZs hxZ) (hRs l hyR) hy.symm
      subst y
      exact hxZ.2 (mem_iUnion.2 ⟨l, hRQ l hyR⟩)
    · change Disjoint (f '' R k) (f '' Z)
      rw [Set.disjoint_left]
      rintro z ⟨x, hxR, rfl⟩ ⟨y, hyZ, hy⟩
      have hxy : x = y := hfi (hRs k hxR) (hZs hyZ) hy.symm
      subst y
      exact hyZ.2 (mem_iUnion.2 ⟨k, hRQ k hxR⟩)
    · by_cases hkl' : k = l
      · subst l
        exact (hkl rfl).elim
      · change Disjoint (f '' R k) (f '' R l)
        rw [Set.disjoint_left]
        rintro z ⟨x, hxR, rfl⟩ ⟨y, hyR, hy⟩
        have hxy : x = y := hfi (hRs k hxR) (hRs l hyR) hy.symm
        subst y
        exact Set.disjoint_left.1 (disjoint_disjointed Q hkl') hxR hyR
  have hdomain : Z ∪ (⋃ k, R k) = s := by
    apply Set.Subset.antisymm
    · exact union_subset hZs (iUnion_subset hRs)
    · intro x hxs
      by_cases hxQ : x ∈ ⋃ k, Q k
      · exact Or.inr (hunionQR.symm ▸ hxQ)
      · exact Or.inl ⟨hxs, hxQ⟩
  have hEunion : (⋃ i, E i) = f '' s := by
    rw [iUnion_option]
    change f '' Z ∪ (⋃ k, f '' R k) = f '' s
    calc
      f '' Z ∪ (⋃ k, f '' R k) = f '' Z ∪ f '' (⋃ k, R k) := by rw [image_iUnion]
      _ = f '' (Z ∪ ⋃ k, R k) := (image_union _ _ _).symm
      _ = f '' s := congrArg (Set.image f) hdomain
  have hZvol : volume (h '' Z) = 0 := by
    simpa only [h, finrank_euclideanSpace, Fintype.card_fin,
      EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using hQnull
  have hEMeas : ∀ i, AEMeasurable (fun y : EuclideanSpace ℝ (Fin j) =>
      (((E i) ∩ {z | orderedCoordProj I z = y}).encard : ℝ≥0∞)) := by
    rintro (_ | k)
    · apply aemeasurable_of_support_subset_null hZvol
      intro y hy
      change (((f '' Z) ∩ {z | orderedCoordProj I z = y}).encard : ℝ≥0∞) ≠ 0 at hy
      by_contra hyn
      apply hy
      have hempty : f '' Z ∩ {z | orderedCoordProj I z = y} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro z ⟨⟨x, hxZ, rfl⟩, hxy⟩
        exact hyn ⟨x, hxZ, hxy⟩
      simp [hempty]
    · have hIm : MeasurableSet (h '' R k) :=
        (hRm k).image_of_continuousOn_injOn hh.continuous.continuousOn (hRi k)
      change AEMeasurable (fun y : EuclideanSpace ℝ (Fin j) =>
        (((f '' R k) ∩ {z | orderedCoordProj I z = y}).encard : ℝ≥0∞))
      rw [encard_ordered_fiber_image_eq_indicator I (hRi k)]
      exact (measurable_const.indicator hIm).aemeasurable
  have hmain : (fun y : EuclideanSpace ℝ (Fin j) =>
      (((f '' s) ∩ {z | orderedCoordProj I z = y}).encard : ℝ≥0∞)) =
      fun y => ∑' i, (((E i) ∩ {z | orderedCoordProj I z = y}).encard : ℝ≥0∞) := by
    rw [← hEunion]
    funext y
    exact encard_ordered_fiber_iUnion I E hEdisj y
  rw [hmain]
  exact AEMeasurable.tsum hEMeas

#print axioms aemeasurable_encard_ordered_fiber_of_lipschitz_injOn

set_option maxHeartbeats 1000000 in
/-- The same a.e.-measurability in the paper's subtype-indexed `fiberCount`
notation. -/
theorem aemeasurable_fiberCount_ofLp_image_of_lipschitz_injOn
    {j n : ℕ} {K : ℝ≥0} {f : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n)}
    {s : Set (EuclideanSpace ℝ (Fin j))}
    (hs : MeasurableSet s) (hf : LipschitzWith K f) (hfi : InjOn f s)
    (I : Set.powersetCard (Fin n) j) :
    AEMeasurable (fun y : ↥(I : Finset (Fin n)) → ℝ =>
      (fiberCount (I : Finset (Fin n)) (WithLp.ofLp '' (f '' s)) y : ℝ≥0∞)) := by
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
      WithLp.toLp 2 '' ((WithLp.ofLp '' (f '' s)) ∩
          {x | (I : Finset (Fin n)).restrict x =
            restrictReindexEquiv (I : Finset (Fin n)) y}) =
        (f '' s) ∩ {z | orderedCoordProj I z = q y} := by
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
  have hpoint (y : Space (I : Finset (Fin n)).card) :
      (fiberCount (I : Finset (Fin n)) (WithLp.ofLp '' (f '' s))
        (restrictReindexEquiv (I : Finset (Fin n)) y) : ℝ≥0∞) =
        (((f '' s) ∩ {z | orderedCoordProj I z = q y}).encard : ℝ≥0∞) := by
    unfold fiberCount
    have hc := (MeasurableEquiv.toLp 2 (Space n)).injective.encard_image
      ((WithLp.ofLp '' (f '' s)) ∩ {x | (I : Finset (Fin n)).restrict x =
        restrictReindexEquiv (I : Finset (Fin n)) y})
    change (WithLp.toLp 2 '' ((WithLp.ofLp '' (f '' s)) ∩
      {x | (I : Finset (Fin n)).restrict x =
        restrictReindexEquiv (I : Finset (Fin n)) y})).encard =
      ((WithLp.ofLp '' (f '' s)) ∩ {x | (I : Finset (Fin n)).restrict x =
        restrictReindexEquiv (I : Finset (Fin n)) y}).encard at hc
    exact congrArg (fun N : ℕ∞ => (N : ℝ≥0∞))
      (hc.symm.trans (congrArg (fun X : Set (EuclideanSpace ℝ (Fin n)) => X.encard)
        (hfiber y)))
  have ho := aemeasurable_encard_ordered_fiber_of_lipschitz_injOn hs hf hfi I
  have hoq₀ : AEMeasurable
      ((fun y : EuclideanSpace ℝ (Fin j) =>
        (((f '' s) ∩ {z | orderedCoordProj I z = y}).encard : ℝ≥0∞)) ∘ q) := by
    apply (aemeasurable_map_equiv_iff (e := q)
      (f := fun y : EuclideanSpace ℝ (Fin j) =>
        (((f '' s) ∩ {z | orderedCoordProj I z = y}).encard : ℝ≥0∞))).1
    simpa only [hq.map_eq] using ho
  have hoq : AEMeasurable (fun y : Space (I : Finset (Fin n)).card =>
      (((f '' s) ∩ {z | orderedCoordProj I z = q y}).encard : ℝ≥0∞)) := by
    simpa only [Function.comp_def] using hoq₀
  have hreindex : AEMeasurable (fun y : Space (I : Finset (Fin n)).card =>
      (fiberCount (I : Finset (Fin n)) (WithLp.ofLp '' (f '' s))
        (restrictReindexEquiv (I : Finset (Fin n)) y) : ℝ≥0∞)) := by
    apply hoq.congr
    exact Filter.Eventually.of_forall (fun y => (hpoint y).symm)
  have hout : AEMeasurable (fun y : ↥(I : Finset (Fin n)) → ℝ =>
      (fiberCount (I : Finset (Fin n)) (WithLp.ofLp '' (f '' s)) y : ℝ≥0∞))
      ((volume : Measure (Space (I : Finset (Fin n)).card)).map
        (restrictReindexEquiv (I : Finset (Fin n)))) := by
    apply (aemeasurable_map_equiv_iff
      (e := restrictReindexEquiv (I : Finset (Fin n)))
      (f := fun y : ↥(I : Finset (Fin n)) → ℝ =>
        (fiberCount (I : Finset (Fin n)) (WithLp.ofLp '' (f '' s)) y : ℝ≥0∞))).2
    simpa only [Function.comp_def] using hreindex
  have hr : MeasurePreserving (restrictReindexEquiv (I : Finset (Fin n)))
      (volume : Measure (Space (I : Finset (Fin n)).card))
      (volume : Measure (↥(I : Finset (Fin n)) → ℝ)) :=
    CroftonFiniteness.measurePreserving_restrictReindexEquiv _
  simpa only [hr.map_eq] using hout

#print axioms aemeasurable_fiberCount_ofLp_image_of_lipschitz_injOn

end
end CountingOMinimal.Federer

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
    (hfiber_meas : ∀ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), ∀ k,
      AEMeasurable (fun y : I → ℝ => (fiberCount I (D k) y : ℝ≥0∞)))
    (hfiber_fin : ∀ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), ∀ k,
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
  have hENN (I : Finset (Fin n))
      (hI : I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n))) :
      (∫⁻ y : I → ℝ, (fiberCount I (⋃ k, D k) y : ℝ≥0∞)) =
        ∑' k, ∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞) := by
    calc
      (∫⁻ y : I → ℝ, (fiberCount I (⋃ k, D k) y : ℝ≥0∞)) =
          ∫⁻ y : I → ℝ, ∑' k, (fiberCount I (D k) y : ℝ≥0∞) := by
        apply lintegral_congr
        intro y
        exact CroftonFiniteness.fiberCount_iUnion hDdisj I y
      _ = ∑' k, ∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞) :=
        lintegral_tsum (hfiber_meas I hI)
  have hreal (I : Finset (Fin n))
      (hI : I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n))) :
      fiberIntegral I (⋃ k, D k) = ∑' k, fiberIntegral I (D k) := by
    unfold fiberIntegral
    rw [hENN I hI, ENNReal.tsum_toReal_eq (hfiber_fin I hI)]
  have hmink := sqrt_sum_sq_tsum_le_tsum_sqrt_sum_sq_on
    (Finset.powersetCard j (Finset.univ : Finset (Fin n)))
    (fun k I => fiberIntegral I (D k)) (fun k => (H n j).real (D k)) hpiece hh
  have hsum_eq : (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        (∑' k, fiberIntegral I (D k)) ^ 2) =
      ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        (fiberIntegral I (⋃ k, D k)) ^ 2 := by
    apply Finset.sum_congr rfl
    intro I hI
    rw [hreal I hI]
  rw [hHreal, ← hsum_eq]
  exact hmink

#print axioms sqrt_sum_sq_sum_le_sum_sqrt_sum_sq
#print axioms sqrt_sum_sq_tsum_le_tsum_sqrt_sum_sq
#print axioms sqrt_sum_sq_tsum_le_tsum_sqrt_sum_sq_on
#print axioms sqrt_sum_sq_fiberIntegral_iUnion_le

end
end CountingOMinimal.Federer

namespace CountingOMinimal.Federer

open MeasureTheory Measure Set Function Filter Topology Module Bornology
open scoped ENNReal NNReal MeasureTheory BigOperators RealInnerProductSpace

noncomputable section

/-- Lower half of Federer 3.2.27 for a Borel-measurable rectifiable set. -/
theorem sqrt_sum_sq_fiberIntegral_le_real_of_measurableSet
    {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) {A : Set (Space n)}
    (hA : MeasurableSet A) (hrect : IsHJRctifiable A j) :
    Real.sqrt (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
      (fiberIntegral I A) ^ 2) ≤ (H n j).real A := by
  classical
  obtain ⟨D, F, K, Q, hDm, hdisj, hQm, hFQ, hFi, hDA, hFLip, hreg, hnull⟩ :=
    exists_disjoint_regular_chart_cover_of_isHJRctifiable hA hrect
  let eDom := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin j => ℝ)
  let eCod := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  let f : ℕ → EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n) :=
    fun q z => eCod.symm (F q (eDom z))
  let s : ℕ → Set (EuclideanSpace ℝ (Fin j)) := fun q => eDom.symm '' Q q
  let M : ℕ → ℝ≥0 := fun q => ‖(eCod.symm : Space n →L[ℝ]
    EuclideanSpace ℝ (Fin n))‖₊ * (K q * ‖(eDom : EuclideanSpace ℝ (Fin j) →L[ℝ]
      Space j)‖₊)
  have hs (q : ℕ) : MeasurableSet (s q) := by
    change MeasurableSet (WithLp.toLp 2 '' Q q)
    exact (MeasurableEquiv.toLp 2 (Space j)).measurableSet_image.2 (hQm q)
  have hfLip (q : ℕ) : LipschitzWith (M q) (f q) := by
    have hc := eCod.symm.lipschitzWith.comp ((hFLip q).comp eDom.lipschitzWith)
    simpa only [f, M, Function.comp_def] using hc
  have himage (q : ℕ) : D q = WithLp.ofLp '' (f q '' s q) := by
    rw [← hFQ q]
    ext z
    constructor
    · rintro ⟨x, hxQ, rfl⟩
      refine ⟨f q (eDom.symm x), ⟨eDom.symm x, ⟨x, hxQ, rfl⟩, rfl⟩, ?_⟩
      change F q x = eCod (eCod.symm (F q (eDom (eDom.symm x))))
      simp
    · rintro ⟨y, ⟨x, ⟨w, hwQ, rfl⟩, rfl⟩, rfl⟩
      change eCod (eCod.symm (F q (eDom (eDom.symm w)))) ∈ F q '' Q q
      simpa using ⟨w, hwQ, rfl⟩
  have hfi (q : ℕ) : InjOn (f q) (s q) := by
    intro x hx y hy hxy
    obtain ⟨x', hxQ, rfl⟩ := hx
    obtain ⟨y', hyQ, rfl⟩ := hy
    have hFxy : F q x' = F q y' := by
      apply eCod.symm.injective
      simpa only [f, eDom.apply_symm_apply] using hxy
    exact congrArg eDom.symm (hFi q hxQ hyQ hFxy)
  have hregE (q : ℕ) : ∀ x ∈ s q,
      DifferentiableAt ℝ (f q) x ∧ Injective (fderiv ℝ (f q) x) := by
    rintro _ ⟨x, hxQ, rfl⟩
    change DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin j) =>
        WithLp.toLp 2 (F q (WithLp.ofLp z))) (WithLp.toLp 2 x) ∧
      Injective (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin j) =>
        WithLp.toLp 2 (F q (WithLp.ofLp z))) (WithLp.toLp 2 x))
    exact hreg q x hxQ
  have hfinA : H n j A ≠ ⊤ := by
    rcases hrect with ⟨T, hTc, hTr, hAn, hUn, hfin⟩
    exact hfin
  have hfinD (q : ℕ) : H n j (D q) ≠ ⊤ :=
    ne_top_of_le_ne_top hfinA (measure_mono (hDA q))
  have hfinE (q : ℕ) : μHE[j] (f q '' s q) ≠ ⊤ := by
    rw [← H_ofLp_image, ← himage q]
    exact hfinD q
  have hraw (q : ℕ) :
      (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        (Lower.fiberIntegralENNReal I (D q)) ^ 2) ^ (1 / (2 : ℝ)) ≤ H n j (D q) := by
    rw [← sum_setPowersetCard_eq_sum_finsetPowersetCard, himage q, H_ofLp_image]
    simpa only [Lower.fiberIntegralENNReal] using
      rpow_sum_sq_fiberIntegralENNReal_ofLp_image_le hj (hs q)
        (fun x hx => (hregE q x hx).1) (fun x hx => (hregE q x hx).2)
        (hfi q) (hfinE q)
  have hpiece (q : ℕ) : Real.sqrt (∑ I ∈ Finset.powersetCard j
      (Finset.univ : Finset (Fin n)), (fiberIntegral I (D q)) ^ 2) ≤
      (H n j).real (D q) := by
    rw [himage q]
    exact sqrt_sum_sq_fiberIntegral_ofLp_image_le hj (hs q)
      (fun x hx => (hregE q x hx).1) (fun x hx => (hregE q x hx).2)
      (hfi q) (by simpa only [← himage q] using hfinD q)
  have hfiber_meas : ∀ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), ∀ q,
      AEMeasurable (fun y : I → ℝ => (fiberCount I (D q) y : ℝ≥0∞)) := by
    intro I hI q
    have hIcard : I.card = j := (Finset.mem_powersetCard.mp hI).2
    let I' : Set.powersetCard (Fin n) j := ⟨I, hIcard⟩
    have hm := aemeasurable_fiberCount_ofLp_image_of_lipschitz_injOn
      (hs q) (hfLip q) (hfi q) I'
    simpa only [← himage q] using hm
  have hfiber_fin : ∀ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), ∀ q,
      (∫⁻ y : I → ℝ, (fiberCount I (D q) y : ℝ≥0∞)) ≠ ⊤ := by
    intro I hI q
    have hsq := Lower.sum_sq_ne_top_of_rpow_half_le
      (Finset.powersetCard j (Finset.univ : Finset (Fin n)))
      (fun I => Lower.fiberIntegralENNReal I (D q)) (hfinD q) (hraw q)
    exact Lower.summand_ne_top_of_sum_sq_ne_top hsq hI
  have hfinU : H n j (⋃ q, D q) ≠ ⊤ :=
    ne_top_of_le_ne_top hfinA (measure_mono (iUnion_subset hDA))
  have hU := sqrt_sum_sq_fiberIntegral_iUnion_le D hdisj hDm hfinU
    hfiber_meas hfiber_fin hpiece
  exact sqrt_sum_sq_fiberIntegral_le_real_of_disjoint_exhaustion
    hA D hdisj hDm hDA hnull hfiber_meas hU

#print axioms sqrt_sum_sq_fiberIntegral_le_real_of_measurableSet

end
end CountingOMinimal.Federer

namespace CountingOMinimal.Federer

open MeasureTheory Measure Set Function Filter Topology Module Bornology
open scoped ENNReal NNReal MeasureTheory BigOperators RealInnerProductSpace

noncomputable section

/-- A finite-measure Carathéodory-measurable set is null-measurable in the
usual Borel-completed sense. -/
lemma nullMeasurableSet_of_hausdorffMeasurable_of_ne_top {n j : ℕ}
    {A : Set (Space n)} (hA : HausdorffMeasurable j A) (hfin : H n j A ≠ ⊤) :
    NullMeasurableSet A (H n j) := by
  let C := toMeasurable (H n j) A
  have hAC : A ⊆ C := subset_toMeasurable _ _
  have hCm : MeasurableSet C := measurableSet_toMeasurable _ _
  have hsplit := hA C
  have hmeasure : H n j C = H n j A := by
    simpa only [C] using (measure_toMeasurable (μ := H n j) A)
  rw [inter_eq_right.mpr hAC, hmeasure] at hsplit
  have hCA : H n j (C \ A) = 0 := by
    apply (WithTop.add_left_inj (x := H n j A) (y := H n j (C \ A))
      (z := 0) hfin).1
    calc
      H n j A + H n j (C \ A) = H n j A := hsplit
      _ = H n j A + 0 := (add_zero _).symm
  refine ⟨C, hCm, ae_eq_set.2 ⟨?_, hCA⟩⟩
  have hAC' : A \ C = ∅ := Set.sdiff_eq_empty.2 hAC
  rw [hAC']
  exact measure_empty

/-- Null-residual adapter with the paper's Carathéodory measurability clause,
rather than the stronger Borel-measurability assumption. -/
theorem sqrt_sum_sq_fiberIntegral_le_real_of_disjoint_exhaustion_meas
    {n j : ℕ} {A : Set (Space n)} (hA : HausdorffMeasurable j A) (D : ℕ → Set (Space n))
    (hdisj : Pairwise (Disjoint on D)) (hDmeas : ∀ k, MeasurableSet (D k))
    (hDA : ∀ k, D k ⊆ A) (hnull : H n j (A \ ⋃ k, D k) = 0)
    (hmeas : ∀ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), ∀ k,
      AEMeasurable (fun y : I → ℝ => (fiberCount I (D k) y : ℝ≥0∞)))
    (hU : Real.sqrt (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        (fiberIntegral I (⋃ k, D k)) ^ 2) ≤ (H n j).real (⋃ k, D k)) :
    Real.sqrt (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        (fiberIntegral I A) ^ 2) ≤ (H n j).real A := by
  classical
  have hUmeas : MeasurableSet (⋃ k, D k) := MeasurableSet.iUnion hDmeas
  have hsplit := measure_inter_add_sdiff (μ := H n j) A hUmeas
  rw [inter_eq_right.mpr (iUnion_subset hDA), hnull, add_zero] at hsplit
  have hH : H n j A = H n j (⋃ k, D k) := hsplit.symm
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

#print axioms nullMeasurableSet_of_hausdorffMeasurable_of_ne_top
#print axioms sqrt_sum_sq_fiberIntegral_le_real_of_disjoint_exhaustion_meas

end
end CountingOMinimal.Federer

namespace CountingOMinimal.Federer

open MeasureTheory Measure Set Function Filter Topology Module Bornology
open scoped ENNReal NNReal MeasureTheory BigOperators RealInnerProductSpace

noncomputable section

theorem sqrt_sum_sq_fiberIntegral_le_real_of_isHJRctifiableMeas
    {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) {A : Set (Space n)}
    (hA : IsHJRctifiableMeas A j) :
    Real.sqrt (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
      (fiberIntegral I A) ^ 2) ≤ (H n j).real A := by
  classical
  have hfinA : H n j A ≠ ⊤ := by
    rcases hA.2 with ⟨T, hTc, hTr, hAn, hUn, hfin⟩
    exact hfin
  have hnullA := nullMeasurableSet_of_hausdorffMeasurable_of_ne_top hA.1 hfinA
  obtain ⟨B, hBA, hBm, hBae⟩ := hnullA.exists_measurable_subset_ae_eq
  have hABnull : H n j (A \ B) = 0 := (ae_eq_set.1 hBae).2
  have hrectB : IsHJRctifiable B j := by
    rcases hA.2 with ⟨T, hTc, hTr, hAnull, hUnull, hfin⟩
    refine ⟨T, hTc, hTr, ?_, ?_, ?_⟩
    · apply measure_mono_null (show B \ ⋃₀ T ⊆ A \ ⋃₀ T from
        fun x hx => ⟨hBA hx.1, hx.2⟩) hAnull
    · apply measure_mono_null (show (⋃₀ T) \ B ⊆ (A \ B) ∪ ((⋃₀ T) \ A) from ?_) 
        (measure_union_null hABnull hUnull)
      intro x hx
      by_cases hxA : x ∈ A
      · exact Or.inl ⟨hxA, hx.2⟩
      · exact Or.inr ⟨hx.1, hxA⟩
    · exact ne_top_of_le_ne_top hfin (measure_mono hBA)
  obtain ⟨D, F, K, Q, hDm, hdisj, hQm, hFQ, hFi, hDA, hFLip, hreg, hnull⟩ :=
    exists_disjoint_regular_chart_cover_of_isHJRctifiable hBm hrectB
  have hDA' (q : ℕ) : D q ⊆ A := (hDA q).trans hBA
  have hnull' : H n j (A \ ⋃ q, D q) = 0 := by
    apply measure_mono_null (show A \ (⋃ q, D q) ⊆ (A \ B) ∪ (B \ ⋃ q, D q) from ?_)
      (measure_union_null hABnull hnull)
    intro x hx
    by_cases hxB : x ∈ B
    · exact Or.inr ⟨hxB, hx.2⟩
    · exact Or.inl ⟨hx.1, hxB⟩
  let eDom := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin j => ℝ)
  let eCod := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  let f : ℕ → EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n) :=
    fun q z => eCod.symm (F q (eDom z))
  let s : ℕ → Set (EuclideanSpace ℝ (Fin j)) := fun q => eDom.symm '' Q q
  let M : ℕ → ℝ≥0 := fun q => ‖(eCod.symm : Space n →L[ℝ]
    EuclideanSpace ℝ (Fin n))‖₊ * (K q * ‖(eDom : EuclideanSpace ℝ (Fin j) →L[ℝ]
      Space j)‖₊)
  have hs (q : ℕ) : MeasurableSet (s q) := by
    change MeasurableSet (WithLp.toLp 2 '' Q q)
    exact (MeasurableEquiv.toLp 2 (Space j)).measurableSet_image.2 (hQm q)
  have hfLip (q : ℕ) : LipschitzWith (M q) (f q) := by
    have hc := eCod.symm.lipschitzWith.comp ((hFLip q).comp eDom.lipschitzWith)
    simpa only [f, M, Function.comp_def] using hc
  have himage (q : ℕ) : D q = WithLp.ofLp '' (f q '' s q) := by
    rw [← hFQ q]
    ext z
    constructor
    · rintro ⟨x, hxQ, rfl⟩
      refine ⟨f q (eDom.symm x), ⟨eDom.symm x, ⟨x, hxQ, rfl⟩, rfl⟩, ?_⟩
      change F q x = eCod (eCod.symm (F q (eDom (eDom.symm x))))
      simp
    · rintro ⟨y, ⟨x, ⟨w, hwQ, rfl⟩, rfl⟩, rfl⟩
      change eCod (eCod.symm (F q (eDom (eDom.symm w)))) ∈ F q '' Q q
      simpa using ⟨w, hwQ, rfl⟩
  have hfi (q : ℕ) : InjOn (f q) (s q) := by
    intro x hx y hy hxy
    obtain ⟨x', hxQ, rfl⟩ := hx
    obtain ⟨y', hyQ, rfl⟩ := hy
    have hFxy : F q x' = F q y' := by
      apply eCod.symm.injective
      simpa only [f, eDom.apply_symm_apply] using hxy
    exact congrArg eDom.symm (hFi q hxQ hyQ hFxy)
  have hregE (q : ℕ) : ∀ x ∈ s q,
      DifferentiableAt ℝ (f q) x ∧ Injective (fderiv ℝ (f q) x) := by
    rintro _ ⟨x, hxQ, rfl⟩
    change DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin j) =>
        WithLp.toLp 2 (F q (WithLp.ofLp z))) (WithLp.toLp 2 x) ∧
      Injective (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin j) =>
        WithLp.toLp 2 (F q (WithLp.ofLp z))) (WithLp.toLp 2 x))
    exact hreg q x hxQ
  have hfinD (q : ℕ) : H n j (D q) ≠ ⊤ :=
    ne_top_of_le_ne_top hfinA (measure_mono (hDA' q))
  have hfinE (q : ℕ) : μHE[j] (f q '' s q) ≠ ⊤ := by
    rw [← H_ofLp_image, ← himage q]
    exact hfinD q
  have hraw (q : ℕ) :
      (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        (Lower.fiberIntegralENNReal I (D q)) ^ 2) ^ (1 / (2 : ℝ)) ≤ H n j (D q) := by
    rw [← sum_setPowersetCard_eq_sum_finsetPowersetCard, himage q, H_ofLp_image]
    simpa only [Lower.fiberIntegralENNReal] using
      rpow_sum_sq_fiberIntegralENNReal_ofLp_image_le hj (hs q)
        (fun x hx => (hregE q x hx).1) (fun x hx => (hregE q x hx).2)
        (hfi q) (hfinE q)
  have hpiece (q : ℕ) : Real.sqrt (∑ I ∈ Finset.powersetCard j
      (Finset.univ : Finset (Fin n)), (fiberIntegral I (D q)) ^ 2) ≤
      (H n j).real (D q) := by
    rw [himage q]
    exact sqrt_sum_sq_fiberIntegral_ofLp_image_le hj (hs q)
      (fun x hx => (hregE q x hx).1) (fun x hx => (hregE q x hx).2)
      (hfi q) (by simpa only [← himage q] using hfinD q)
  have hfiber_meas : ∀ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), ∀ q,
      AEMeasurable (fun y : I → ℝ => (fiberCount I (D q) y : ℝ≥0∞)) := by
    intro I hI q
    have hIcard : I.card = j := (Finset.mem_powersetCard.mp hI).2
    let I' : Set.powersetCard (Fin n) j := ⟨I, hIcard⟩
    have hm := aemeasurable_fiberCount_ofLp_image_of_lipschitz_injOn
      (hs q) (hfLip q) (hfi q) I'
    simpa only [← himage q] using hm
  have hfiber_fin : ∀ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), ∀ q,
      (∫⁻ y : I → ℝ, (fiberCount I (D q) y : ℝ≥0∞)) ≠ ⊤ := by
    intro I hI q
    have hsq := Lower.sum_sq_ne_top_of_rpow_half_le
      (Finset.powersetCard j (Finset.univ : Finset (Fin n)))
      (fun I => Lower.fiberIntegralENNReal I (D q)) (hfinD q) (hraw q)
    exact Lower.summand_ne_top_of_sum_sq_ne_top hsq hI
  have hfinU : H n j (⋃ q, D q) ≠ ⊤ :=
    ne_top_of_le_ne_top hfinA (measure_mono (iUnion_subset hDA'))
  have hU := sqrt_sum_sq_fiberIntegral_iUnion_le D hdisj hDm hfinU
    hfiber_meas hfiber_fin hpiece
  exact sqrt_sum_sq_fiberIntegral_le_real_of_disjoint_exhaustion_meas
    hA.1 D hdisj hDm hDA' hnull' hfiber_meas hU

#print axioms sqrt_sum_sq_fiberIntegral_le_real_of_isHJRctifiableMeas

end
end CountingOMinimal.Federer
