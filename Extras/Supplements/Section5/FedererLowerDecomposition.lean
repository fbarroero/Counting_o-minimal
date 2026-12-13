/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section5.FedererSharp
import CountingOMinimal.Section5.FedererAssembly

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
