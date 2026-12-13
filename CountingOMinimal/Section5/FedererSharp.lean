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
-- §5: Federer 3.2.27, upper half, for measurable rectifiable sets — the sharp constant.
--
-- `measurable_rectifiable_pointCroftonUpperENN_one`: for every measurable `(H^j,j)`-rectifiable
-- `A ⊆ Space n`, `H n j A ≤ 1 * ∑_I ∫⁻ N(π_I | A)`, uniformly in `1 ≤ j ≤ n`.  The measurability
-- hypothesis is necessary (`Section5/FedererCrofton.lean`).
--
-- Sharpness is possible because the argument never uses the `(1 ± δK)` factors of the antilipschitz
-- area estimates: on a piece of the regular locus the derivative is injective everywhere, so the
-- upper area inequality `H^j (f '' s) ≤ ∫⁻ normDet (Df)` holds with no factor, Cauchy–Binet bounds
-- `normDet` by the sum of the coordinate minors, and the Banach-indicatrix formula
-- (`Section5/FedererMultiplicity.lean`) turns each minor integral into a fibre integral with
-- equality because `f` is injective there.  The images of the pieces are disjointified, the
-- singular locus is null by the lifting argument (`Section5/FedererSingularNullity.lean`), and the
-- rectifiable assembly exhausts each chart by compact sets and discards the null residual.
--
-- `Section5/FedererMain.lean` keeps an independent proof of the same statement with constant 9;
-- `Extras/Alternatives/Section5/FedererLemma58.lean` uses this sharp form to reprove Lemma 5.8 of the paper.
--
-- Provenance: swarm `smxg6gcoz`, member m5; recompiled and axiom-audited by the coordinator.  Every
-- declaration prints only [propext, Classical.choice, Quot.sound].
import CountingOMinimal.Section5.FedererSheetAssembly
import CountingOMinimal.Section5.FedererSingularNullity
import CountingOMinimal.Section5.FedererMultiplicity
import CountingOMinimal.Section5.LinearCrofton
import CountingOMinimal.Section5.Equation52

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
        ‖A x - A y‖ = ‖(f x - f y) - (f x - f y - A (x - y))‖ := by rw [map_sub]; abel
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
  rw [fullRankAccuracy, dif_pos hA]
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

/-- The sharp (constant one) Euclidean upper Crofton estimate on an injective chart on which
the full derivative exists and is injective. -/
theorem euclideanHausdorffMeasure_image_le_sum_encard_fibers
    {j n : ℕ} (hj : 1 ≤ j) {f : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n)}
    {s : Set (EuclideanSpace ℝ (Fin j))} (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hdi : ∀ x ∈ s, Injective (fderiv ℝ f x)) (hfi : InjOn f s) :
    μHE[j] (f '' s) ≤ ∑ I : Set.powersetCard (Fin n) j,
      ∫⁻ y : EuclideanSpace ℝ (Fin j),
        ((f '' s ∩ {z | orderedCoordProj I z = y}).encard : ℝ≥0∞) := by
  letI : Nonempty (Fin j) := ⟨⟨0, hj⟩⟩
  letI : Nontrivial (EuclideanSpace ℝ (Fin j)) := inferInstance
  let p : Set.powersetCard (Fin n) j →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin j) :=
    fun I => LinearMap.toContinuousLinearMap (orderedCoordProj I)
  have harea : μHE[finrank ℝ (EuclideanSpace ℝ (Fin j))] (f '' s) ≤
      ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).normDet :=
    euclideanHausdorffMeasure_image_le_lintegral_normDet_fderiv_aux
      (f := f) (s := s) hs hd hdi
  have hminor : ∀ x ∈ s, (fderiv ℝ f x).normDet ≤
      ∑ I, |((p I).comp (fderiv ℝ f x)).det| := by
    intro x hx
    calc
      (fderiv ℝ f x).normDet ≤ ∑ I : Set.powersetCard (Fin n) j,
          |(linearCoordinateMinor (fderiv ℝ f x).toLinearMap I).det| :=
        normDet_le_sum_abs_det_linearCoordinateMinor _
      _ = ∑ I, |((p I).comp (fderiv ℝ f x)).det| := by
        apply Finset.sum_congr rfl
        intro I hI
        have h := normDet_orderedCoordProj_comp (fderiv ℝ f x).toLinearMap I
        have habs := (orderedCoordProj I ∘ₗ (fderiv ℝ f x).toLinearMap).normDet_eq_abs_det
        rw [h] at habs
        change |(linearCoordinateMinor (fderiv ℝ f x).toLinearMap I).det| =
          |(orderedCoordProj I ∘ₗ (fderiv ℝ f x).toLinearMap).det|
        exact habs
  have hproj : ∀ I, ∀ x ∈ s,
      HasFDerivWithinAt (p I ∘ f) ((p I).comp (fderiv ℝ f x)) s x := by
    intro I x hx
    exact ((p I).hasFDerivAt.comp x (hd x hx).hasFDerivAt).hasFDerivWithinAt
  have hmain := euclideanHausdorffMeasure_image_le_sum_encard_fibers_of_injective
    (f := f) (f' := fun x => fderiv ℝ f x)
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin j)))) p hs hfi harea hminor hproj
  simp only [finrank_euclideanSpace, Fintype.card_fin] at hmain
  change μHE[j] (f '' s) ≤ ∑ I : Set.powersetCard (Fin n) j,
    ∫⁻ y : EuclideanSpace ℝ (Fin j),
      ((f '' s ∩ {z | orderedCoordProj I z = y}).encard : ℝ≥0∞) at hmain
  exact hmain

/-- Reindex the actual point multiplicity into the ordered Euclidean coordinate projection. -/
lemma lintegral_fiberCount_ofLp_image_eq_orderedCoordProj
    {j n : ℕ} (I : Set.powersetCard (Fin n) j)
    (E : Set (EuclideanSpace ℝ (Fin n))) :
    (∫⁻ y : Space (I : Finset (Fin n)).card,
        (fiberCount (I : Finset (Fin n)) (WithLp.ofLp '' E)
          (restrictReindexEquiv (I : Finset (Fin n)) y) : ℝ≥0∞)) =
      ∫⁻ y : EuclideanSpace ℝ (Fin j),
        ((E ∩ {z | orderedCoordProj I z = y}).encard : ℝ≥0∞) := by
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
  calc
    (∫⁻ y : Space (I : Finset (Fin n)).card,
        (fiberCount (I : Finset (Fin n)) (WithLp.ofLp '' E)
          (restrictReindexEquiv (I : Finset (Fin n)) y) : ℝ≥0∞)) =
      ∫⁻ y : Space (I : Finset (Fin n)).card,
        ((E ∩ {z | orderedCoordProj I z = q y}).encard : ℝ≥0∞) := by
      apply lintegral_congr
      intro y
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
        (hc.symm.trans (congrArg (fun X : Set (EuclideanSpace ℝ (Fin n)) => X.encard)
          (hfiber y)))
    _ = ∫⁻ y : EuclideanSpace ℝ (Fin j),
        ((E ∩ {z | orderedCoordProj I z = y}).encard : ℝ≥0∞) := by
      exact MeasurePreserving.lintegral_map_equiv
        (fun y : EuclideanSpace ℝ (Fin j) =>
          ((E ∩ {z | orderedCoordProj I z = y}).encard : ℝ≥0∞)) q hq |>.symm

/-- Constant-one upper Crofton on an injective measurable chart, for an arbitrary
Euclidean representative `f` of the parametrisation. -/
theorem pointCroftonUpperENNConst_one_of_injective_image
    {j n : ℕ} (hj : 1 ≤ j) {F : Space j → Space n} {s : Set (Space j)}
    (hs : MeasurableSet s) (f : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n))
    (himage : F '' s = WithLp.ofLp '' (f '' (WithLp.toLp 2 '' s)))
    (hd : ∀ x ∈ WithLp.toLp 2 '' s, DifferentiableAt ℝ f x)
    (hdi : ∀ x ∈ WithLp.toLp 2 '' s, Injective (fderiv ℝ f x))
    (hfiE : InjOn f (WithLp.toLp 2 '' s)) :
    CroftonFiniteness.PointCroftonUpperENNConst 1 j (F '' s) := by
  have hsE : MeasurableSet (WithLp.toLp 2 '' s : Set (EuclideanSpace ℝ (Fin j))) :=
    (MeasurableEquiv.toLp 2 (Space j)).measurableSet_image.2 hs
  have heuc := euclideanHausdorffMeasure_image_le_sum_encard_fibers hj hsE hd hdi hfiE
  unfold CroftonFiniteness.PointCroftonUpperENNConst
  rw [one_mul]
  calc
    H n j (F '' s) = μHE[j] (f '' (WithLp.toLp 2 '' s)) := by
      rw [himage, H_ofLp_image]
    _ ≤ ∑ I : Set.powersetCard (Fin n) j,
        ∫⁻ y : EuclideanSpace ℝ (Fin j),
          ((f '' (WithLp.toLp 2 '' s) ∩ {z | orderedCoordProj I z = y}).encard : ℝ≥0∞) := heuc
    _ = ∑ I : Set.powersetCard (Fin n) j,
        ∫⁻ y : Space (I : Finset (Fin n)).card,
          (fiberCount (I : Finset (Fin n)) (WithLp.ofLp '' (f '' (WithLp.toLp 2 '' s)))
            (restrictReindexEquiv (I : Finset (Fin n)) y) : ℝ≥0∞) := by
      apply Finset.sum_congr rfl
      intro I hI
      exact (lintegral_fiberCount_ofLp_image_eq_orderedCoordProj I _).symm
    _ = ∑ I : Set.powersetCard (Fin n) j,
        ∫⁻ y : Space (I : Finset (Fin n)).card,
          (fiberCount (I : Finset (Fin n)) (F '' s)
            (restrictReindexEquiv (I : Finset (Fin n)) y) : ℝ≥0∞) := by rw [← himage]
    _ = ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ∫⁻ y : I → ℝ, (fiberCount I (F '' s) y : ℝ≥0∞) := by
      rw [← sum_setPowersetCard_eq_sum_finsetPowersetCard
        (fun I => ∫⁻ y : I → ℝ, (fiberCount I (F '' s) y : ℝ≥0∞))]
      apply Finset.sum_congr rfl
      intro I hI
      exact (CroftonFiniteness.lintegral_fiberCount_eq_reindex (F '' s) I).symm

lemma fiberCount_mono_full {n : ℕ} {A B : Set (Space n)} (hAB : A ⊆ B)
    (I : Finset (Fin n)) (y : I → ℝ) :
    (fiberCount I A y : ℝ≥0∞) ≤ fiberCount I B y := by
  unfold fiberCount
  gcongr

/-- **Constant-one upper Crofton inequality for a measurable Lipschitz image.** -/
theorem pointCroftonUpperENNConst_one_of_lipschitzWith
    {j n : ℕ} (hj : 1 ≤ j) {F : Space j → Space n} {K : ℝ≥0} {s : Set (Space j)}
    (hs : MeasurableSet s) (hF : LipschitzWith K F) :
    CroftonFiniteness.PointCroftonUpperENNConst 1 j (F '' s) := by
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
  let G : Set (EuclideanSpace ℝ (Fin j)) :=
    {x | DifferentiableAt ℝ f x ∧ (fderiv ℝ f x).normDet ≠ 0}
  let R : Set (EuclideanSpace ℝ (Fin j)) := (WithLp.toLp 2 '' s) ∩ G
  have hsE : MeasurableSet (WithLp.toLp 2 '' s : Set (EuclideanSpace ℝ (Fin j))) :=
    (MeasurableEquiv.toLp 2 (Space j)).measurableSet_image.2 hs
  have hGmeas : MeasurableSet G :=
    measurableSet_setOf_differentiableAt_normDet_ne_zero_aux f
  have hRmeas : MeasurableSet R := hsE.inter hGmeas
  have hRdiff : ∀ x ∈ R, DifferentiableAt ℝ f x := fun x hx => hx.2.1
  have hRdinj : ∀ x ∈ R, Injective (fderiv ℝ f x) := by
    intro x hx
    apply (LinearMap.ker_eq_bot).1
    by_contra hk
    exact hx.2.2 (LinearMap.normDet_eq_zero_iff_ker_ne_bot.2 hk)
  obtain ⟨Q, hQmeas, hQinj, hQR, hQU⟩ :=
    exists_injective_linearization_cover hRmeas hRdiff hRdinj
  let Qs : ℕ → Set (Space j) := fun k => WithLp.ofLp '' Q k
  have hQsmeas : ∀ k, MeasurableSet (Qs k) := by
    intro k
    exact (MeasurableEquiv.toLp 2 (Space j)).symm.measurableSet_image.2 (hQmeas k)
  have hQsinj : ∀ k, InjOn F (Qs k) := by
    intro k
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    apply congrArg WithLp.ofLp
    apply hQinj k hx hy
    change eCod.symm (F (eDom x)) = eCod.symm (F (eDom y))
    rw [show eDom x = WithLp.ofLp x by rfl,
      show eDom y = WithLp.ofLp y by rfl, hxy]
  have hQsun : (⋃ k, Qs k) = WithLp.ofLp '' R := by
    rw [← image_iUnion, hQU]
  have hloc : ∀ k {T : Set (Space j)}, MeasurableSet T → T ⊆ Qs k →
      CroftonFiniteness.PointCroftonUpperENNConst 1 j (F '' T) := by
    intro k T hTmeas hTQ
    have himageT : F '' T = WithLp.ofLp '' (f '' (WithLp.toLp 2 '' T)) := by
      simp [f, eDom, eCod, image_image, PiLp.coe_continuousLinearEquiv,
        WithLp.ofLp_toLp]
    apply pointCroftonUpperENNConst_one_of_injective_image hj hTmeas f himageT
    · rintro _ ⟨u, huT, rfl⟩
      obtain ⟨v, hvQ, hv⟩ := hTQ huT
      subst u
      simpa only [WithLp.toLp_ofLp] using hRdiff v (hQR k hvQ)
    · rintro _ ⟨u, huT, rfl⟩
      obtain ⟨v, hvQ, hv⟩ := hTQ huT
      subst u
      simpa only [WithLp.toLp_ofLp] using hRdinj v (hQR k hvQ)
    · rintro _ ⟨u, huT, rfl⟩ _ ⟨v, hvT, rfl⟩ huv
      obtain ⟨a, haQ, ha⟩ := hTQ huT
      obtain ⟨b, hbQ, hb⟩ := hTQ hvT
      subst u
      subst v
      have hab : a = b := hQinj k haQ hbQ (by
        simpa only [WithLp.toLp_ofLp] using huv)
      exact congrArg (fun z => WithLp.toLp 2 (WithLp.ofLp z)) hab
  have hreg := CroftonFiniteness.pointCroftonUpperENNConst_of_hereditary_injective_image_pieces
    (C := 1) (f := F) hF.continuous Qs hQsmeas hQsinj hloc
  rw [hQsun] at hreg
  have hbadsub : (WithLp.toLp 2 '' s) \ R ⊆ Gᶜ := by
    intro x hx hG
    exact hx.2 ⟨hx.1, hG⟩
  have hbadzero : μHE[j] (f '' ((WithLp.toLp 2 '' s) \ R)) = 0 := by
    apply le_antisymm ?_ bot_le
    calc
      μHE[j] (f '' ((WithLp.toLp 2 '' s) \ R)) ≤ μHE[j] (f '' Gᶜ) :=
        measure_mono (image_mono hbadsub)
      _ = 0 := by
        simpa only [G, finrank_euclideanSpace, Fintype.card_fin] using
          lipschitzWith_euclideanHausdorffMeasure_image_compl_regular_aux hf
  let Bad : Set (Space n) := WithLp.ofLp '' (f '' ((WithLp.toLp 2 '' s) \ R))
  have hBadzero : H n j Bad = 0 := by
    dsimp only [Bad]
    rw [H_ofLp_image, hbadzero]
  have himage : F '' s = WithLp.ofLp '' (f '' (WithLp.toLp 2 '' s)) := by
    simp [f, eDom, eCod, image_image, PiLp.coe_continuousLinearEquiv,
      WithLp.ofLp_toLp]
  have hcover : F '' s ⊆ (F '' (WithLp.ofLp '' R)) ∪ Bad := by
    intro z hz
    have hz' : z ∈ WithLp.ofLp '' (f '' (WithLp.toLp 2 '' s)) := himage ▸ hz
    obtain ⟨w, ⟨x, hxs, rfl⟩, rfl⟩ := hz'
    by_cases hxR : x ∈ R
    · exact Or.inl ⟨WithLp.ofLp x, ⟨x, hxR, rfl⟩, rfl⟩
    · refine Or.inr ?_
      change WithLp.ofLp (f x) ∈ WithLp.ofLp '' (f '' ((WithLp.toLp 2 '' s) \ R))
      exact ⟨f x, ⟨x, ⟨hxs, hxR⟩, rfl⟩, rfl⟩
  have hregsub : F '' (WithLp.ofLp '' R) ⊆ F '' s := by
    rintro z ⟨x, hxR, rfl⟩
    obtain ⟨y, hyR, rfl⟩ := hxR
    obtain ⟨u, hu, rfl⟩ := hyR.1
    exact ⟨u, hu, rfl⟩
  unfold CroftonFiniteness.PointCroftonUpperENNConst at hreg ⊢
  rw [one_mul] at hreg ⊢
  calc
    H n j (F '' s) ≤ H n j (F '' (WithLp.ofLp '' R)) + H n j Bad := by
      exact (measure_mono hcover).trans (measure_union_le _ _)
    _ = H n j (F '' (WithLp.ofLp '' R)) := by rw [hBadzero, add_zero]
    _ ≤ ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ∫⁻ y : I → ℝ, (fiberCount I (F '' (WithLp.ofLp '' R)) y : ℝ≥0∞) := hreg
    _ ≤ ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ∫⁻ y : I → ℝ, (fiberCount I (F '' s) y : ℝ≥0∞) := by
      apply Finset.sum_le_sum
      intro I hI
      apply lintegral_mono
      intro y
      exact fiberCount_mono_full hregsub I y

#print axioms exists_injective_linearization_cover
#print axioms euclideanHausdorffMeasure_image_le_sum_encard_fibers
#print axioms lintegral_fiberCount_ofLp_image_eq_orderedCoordProj
#print axioms pointCroftonUpperENNConst_one_of_injective_image
#print axioms pointCroftonUpperENNConst_one_of_lipschitzWith

end
end CountingOMinimal.Federer


namespace CountingOMinimal
namespace CroftonFiniteness

open MeasureTheory Set Function Bornology Filter
open scoped ENNReal NNReal MeasureTheory BigOperators Topology

noncomputable section

lemma fiberCount_mono {n : ℕ} {A B : Set (Space n)} (hAB : A ⊆ B)
    (I : Finset (Fin n)) (y : I → ℝ) :
    (fiberCount I A y : ℝ≥0∞) ≤ fiberCount I B y := by
  unfold fiberCount
  gcongr

/-- Finite sums of multiplicity integrals over pairwise-disjoint sets are bounded by
the multiplicity integral of their union. No measurability is needed. -/
lemma sum_lintegral_fiberCount_le {n : ℕ} (I : Finset (Fin n))
    (D : ℕ → Set (Space n)) (E : Finset ℕ)
    (hdisj : Set.PairwiseDisjoint (E : Set ℕ) D) :
    ∑ k ∈ E, ∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞) ≤
      ∫⁻ y : I → ℝ, (fiberCount I (⋃ k ∈ E, D k) y : ℝ≥0∞) := by
  classical
  induction E using Finset.induction_on with
  | empty => simp [fiberCount]
  | @insert k E hk ih =>
      have hdisjE : Set.PairwiseDisjoint (E : Set ℕ) D := by
        intro a ha b hb hab
        exact hdisj (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) hab
      have hdisjk : Disjoint (D k) (⋃ l ∈ E, D l) := by
        rw [Set.disjoint_left]
        intro x hxk hx
        obtain ⟨l, hlE, hxl⟩ := mem_iUnion₂.1 hx
        exact Set.disjoint_left.1 (hdisj (Finset.mem_insert_self k E)
          (Finset.mem_insert_of_mem hlE) (by rintro rfl; exact hk hlE)) hxk hxl
      rw [Finset.sum_insert hk]
      calc
        (∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞)) +
            ∑ l ∈ E, ∫⁻ y : I → ℝ, (fiberCount I (D l) y : ℝ≥0∞)
          ≤ (∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞)) +
            ∫⁻ y : I → ℝ, (fiberCount I (⋃ l ∈ E, D l) y : ℝ≥0∞) :=
          add_le_add_right (ih hdisjE) _
        _ ≤ ∫⁻ y : I → ℝ, ((fiberCount I (D k) y : ℝ≥0∞) +
            (fiberCount I (⋃ l ∈ E, D l) y : ℝ≥0∞)) := le_lintegral_add _ _
        _ = ∫⁻ y : I → ℝ, (fiberCount I (D k ∪ ⋃ l ∈ E, D l) y : ℝ≥0∞) := by
          apply lintegral_congr
          intro y
          rw [fiberCount_union hdisjk]
        _ = ∫⁻ y : I → ℝ, (fiberCount I (⋃ l ∈ insert k E, D l) y : ℝ≥0∞) := by
          simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]

/-- The countable form of `sum_lintegral_fiberCount_le`, with the union majorized by `A`. -/
lemma tsum_lintegral_fiberCount_le {n : ℕ} (I : Finset (Fin n))
    (D : ℕ → Set (Space n)) (A : Set (Space n))
    (hdisj : Pairwise (Disjoint on D)) (hDA : ∀ k, D k ⊆ A) :
    ∑' k, ∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞) ≤
      ∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun E => ?_
  calc
    ∑ k ∈ E, ∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞)
      ≤ ∫⁻ y : I → ℝ, (fiberCount I (⋃ k ∈ E, D k) y : ℝ≥0∞) :=
        sum_lintegral_fiberCount_le I D E (hdisj.set_pairwise _)
    _ ≤ ∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞) := by
      apply lintegral_mono
      intro y
      exact fiberCount_mono (iUnion₂_subset fun k _ => hDA k) I y

/-- Assemble the constant upper Crofton bound from measurable images of bounded measurable
sets under globally Lipschitz maps. The exceptional part of `A` outside the images is null. -/
lemma pointCroftonUpperENNConst_of_lipschitz_image_cover
    (C : ℝ≥0∞)
    (hsingle : ∀ {j n : ℕ}, 1 ≤ j → j ≤ n →
      ∀ {F : Space j → Space n} {K : NNReal} {s : Set (Space j)},
        MeasurableSet s → IsBounded s → LipschitzWith K F →
          PointCroftonUpperENNConst C j (F '' s))
    {j n : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) {A : Set (Space n)}
    (P : ℕ → Set (Space n)) (hPmeas : ∀ k, MeasurableSet (P k)) (hPA : ∀ k, P k ⊆ A)
    (F : ℕ → Space j → Space n) (K : ℕ → NNReal) (s : ℕ → Set (Space j))
    (hsmeas : ∀ k, MeasurableSet (s k)) (hsbdd : ∀ k, IsBounded (s k))
    (hF : ∀ k, LipschitzWith (K k) (F k)) (hP : ∀ k, F k '' s k = P k)
    (hnull : H n j (A \ ⋃ k, P k) = 0) : PointCroftonUpperENNConst C j A := by
  let D := disjointed P
  have hDmeas : ∀ k, MeasurableSet (D k) := MeasurableSet.disjointed hPmeas
  have hDP : ∀ k, D k ⊆ P k := fun k => disjointed_subset P k
  have hDA : ∀ k, D k ⊆ A := fun k => (hDP k).trans (hPA k)
  let Q : ℕ → Set (Space j) := fun k => s k ∩ F k ⁻¹' D k
  have hQmeas : ∀ k, MeasurableSet (Q k) := fun k =>
    (hsmeas k).inter ((hF k).continuous.measurable (hDmeas k))
  have hQbdd : ∀ k, IsBounded (Q k) := fun k => (hsbdd k).subset inter_subset_left
  have hDQ : ∀ k, F k '' Q k = D k := by
    intro k
    apply Subset.antisymm
    · rintro _ ⟨x, ⟨hxs, hxD⟩, rfl⟩
      exact hxD
    · intro z hz
      obtain ⟨x, hxs, rfl⟩ := hP k ▸ hDP k hz
      exact ⟨x, ⟨hxs, hz⟩, rfl⟩
  have hpiece : ∀ k, PointCroftonUpperENNConst C j (D k) := by
    intro k
    rw [← hDQ k]
    exact hsingle hj hjn (hQmeas k) (hQbdd k) (hF k)
  have hmeasure : H n j (⋃ k, D k) = ∑' k, H n j (D k) := by
    apply measure_iUnion
    · exact disjoint_disjointed P
    · exact hDmeas
  have hHA : H n j A ≤ ∑' k, H n j (D k) := by
    calc
      H n j A ≤ H n j (A \ ⋃ k, P k) + H n j (⋃ k, P k) := by
        apply (measure_mono (show A ⊆ (A \ ⋃ k, P k) ∪ ⋃ k, P k by
          intro x hx
          by_cases hxP : x ∈ ⋃ k, P k
          · exact Or.inr hxP
          · exact Or.inl ⟨hx, hxP⟩)).trans
        exact measure_union_le _ _
      _ = H n j (⋃ k, D k) := by rw [hnull, zero_add, iUnion_disjointed]
      _ = ∑' k, H n j (D k) := hmeasure
  unfold PointCroftonUpperENNConst at hpiece ⊢
  calc
    H n j A ≤ ∑' k, H n j (D k) := hHA
    _ ≤ ∑' k, C * ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞) :=
      ENNReal.tsum_le_tsum hpiece
    _ = C * ∑' k, ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞) := ENNReal.tsum_mul_left
    _ = C * ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ∑' k, ∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞) := by
      rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    _ ≤ C * ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞) := by
      gcongr with I hI
      exact tsum_lintegral_fiberCount_le I D A (disjoint_disjointed P) hDA

/-- A bounded measurable subset of `Space j` is exhausted, up to volume zero, by
compact subsets. -/
lemma exists_compact_exhaustion {j : ℕ} {s : Set (Space j)}
    (hs : MeasurableSet s) (hsbdd : IsBounded s) :
    ∃ K : ℕ → Set (Space j), (∀ k, K k ⊆ s) ∧ (∀ k, IsCompact (K k)) ∧
      volume (s \ ⋃ k, K k) = 0 := by
  have hvol : volume s ≠ ⊤ := hsbdd.measure_lt_top.ne
  have hex : ∀ k : ℕ, ∃ K, K ⊆ s ∧ IsCompact K ∧
      volume (s \ K) < (1 / 2 : ℝ≥0∞) ^ k := by
    intro k
    exact hs.exists_isCompact_sdiff_lt hvol (pow_ne_zero _ (by norm_num))
  choose K hKs hKc hKsmall using hex
  refine ⟨K, hKs, hKc, ?_⟩
  apply ENNReal.eq_zero_of_le_mul_pow (ε := 1) (by norm_num : (1 / 2 : ℝ≥0∞) < 1)
  intro k
  rw [ENNReal.coe_one, one_mul]
  exact (measure_mono (sdiff_subset_sdiff (Subset.rfl) (subset_iUnion K k))).trans
    (hKsmall k).le

/-- Reduce the corrected measurable rectifiable upper bound to the same bound for one
bounded measurable Lipschitz image. The apparently nonmeasurable parameter sets in the
definition of rectifiability are replaced by compact subsets of extended charts. -/
theorem pointCroftonUpperENNConst_of_isHJRctifiable
    (C : ℝ≥0∞)
    (hsingle : ∀ {j n : ℕ}, 1 ≤ j → j ≤ n →
      ∀ {F : Space j → Space n} {K : NNReal} {s : Set (Space j)},
        MeasurableSet s → IsBounded s → LipschitzWith K F →
          PointCroftonUpperENNConst C j (F '' s))
    {j n : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) {A : Set (Space n)}
    (hA : MeasurableSet A) (hrect : IsHJRctifiable A j) :
    PointCroftonUpperENNConst C j A := by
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
    have hex : ∀ c : T, ∃ K : ℕ → Set (Space j), (∀ k, K k ⊆ S c) ∧
        (∀ k, IsCompact (K k)) ∧ volume (S c \ ⋃ k, K k) = 0 :=
      fun c => exists_compact_exhaustion (hSmeas c) (hSbdd c)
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
    have hcover_null : H n j (A \ ⋃ q : T × ℕ, F q.1 '' cK q.1 q.2) = 0 := by
      exact measure_mono_null hcover (measure_union_null hAnull hUnion_res_null)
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
    let M : ℕ → NNReal := fun k => L (e' k).1
    let Q : ℕ → Set (Space j) := fun k => cK (e' k).1 (e' k).2
    have hUnion : (⋃ k, P k) = ⋃ q : T × ℕ, F q.1 '' cK q.1 q.2 := by
      apply Subset.antisymm
      · exact iUnion_subset fun k => subset_iUnion_of_subset (e' k) Subset.rfl
      · refine iUnion_subset fun q => ?_
        obtain ⟨k, hk⟩ := he' q
        subst q
        exact subset_iUnion_of_subset k Subset.rfl
    refine pointCroftonUpperENNConst_of_lipschitz_image_cover C hsingle hj hjn
      P ?_ ?_ G M Q ?_ ?_ ?_ ?_ ?_
    · intro k
      exact ((hcKc (e' k).1 (e' k).2).image (hF (e' k).1).continuous).measurableSet
    · intro k z hz
      obtain ⟨b, hb, rfl⟩ := hz
      exact (hcKS (e' k).1 (e' k).2 hb).2
    · intro k
      exact (hcKc (e' k).1 (e' k).2).measurableSet
    · intro k
      exact (hcKc (e' k).1 (e' k).2).isBounded
    · intro k
      exact hF (e' k).1
    · intro k
      rfl
    · rwa [hUnion]
  · have hTempty : T = ∅ := not_nonempty_iff_eq_empty.mp hT
    subst T
    simp only [sUnion_empty, diff_empty] at hAnull
    unfold PointCroftonUpperENNConst
    rw [hAnull]
    exact zero_le

#print axioms pointCroftonUpperENNConst_of_lipschitz_image_cover
#print axioms exists_compact_exhaustion
#print axioms pointCroftonUpperENNConst_of_isHJRctifiable

end
end CroftonFiniteness
end CountingOMinimal


namespace CountingOMinimal.Federer

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory BigOperators

/-- Federer 3.2.27, upper half, for measurable rectifiable sets, with the universal constant one. -/
theorem measurable_rectifiable_pointCroftonUpperENN_one :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧ ∀ {j n : ℕ}, 1 ≤ j → j ≤ n →
      ∀ {A : Set (Space n)}, MeasurableSet A → IsHJRctifiable A j →
        H n j A ≤ C * ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          ∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞) := by
  refine ⟨1, one_ne_zero, ENNReal.one_ne_top, ?_⟩
  intro j n hj hjn A hA hrect
  change CroftonFiniteness.PointCroftonUpperENNConst 1 j A
  apply CroftonFiniteness.pointCroftonUpperENNConst_of_isHJRctifiable
    (C := 1) (hsingle := ?_) hj hjn hA hrect
  intro j' n' hj' hjn' F K s hs hsbdd hF
  exact pointCroftonUpperENNConst_one_of_lipschitzWith hj' hs hF

#print axioms measurable_rectifiable_pointCroftonUpperENN_one

end CountingOMinimal.Federer
