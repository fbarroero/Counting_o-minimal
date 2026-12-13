/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import Extras.Supplements.Section5.FedererArea
import CountingOMinimal.Section5.FedererMultiplicity
import CountingOMinimal.Section5.FedererSingularNullity
import CountingOMinimal.Section5.FedererCrofton
import CountingOMinimal.Section5.LinearCrofton

/-!
# §5: sharp measurable point-Crofton for cells — `CellPointCroftonUpperENN` proved

`Section5/CellPointCrofton.lean` isolated the single analytic residual
`CellPointCroftonUpperENN S`: the untruncated `ℝ≥0∞` point-Crofton bound, **with constant one**, for
a cell of exactly positive proper index.  This file proves it, unconditionally, and in the *unbounded*
form (no boundedness hypothesis on the cell).

* `euclideanHausdorffMeasure_image_le_sum_encard_fibers_of_hereditary_pieces`,
  `..._of_lipschitz` — the area upper bound by the sum of the fibre-cardinality integrals, for a
  countable disjoint family of pieces each carrying an injective coordinate projection
  (`exists_disjoint_injective_partition_regularAt` produces them from the regular set of the
  derivative), with **no `H^j`-finiteness hypothesis**;
* `pointCroftonUpperENNConst_one_of_measurable_isJRectifiableModuloNull` — the constant-one bound for
  a measurable `(H^j,j)`-rectifiable-modulo-null set;
* **`cellPointCroftonUpperENN_unconditional (S) : CellPointCroftonUpperENN S`** — the residual, proved.

With `Section5/CellPointCrofton.lean`'s `lemma_5_8_of_cellPointCroftonUpperENN` this is a fourth route
to Lemma 5.8, and it is the sharp (constant one) and unbounded one.  Note that the literal
`RectifiablePointCroftonUpper` without measurability is false (Vitali diagonal); measurability is used
here, and it is exactly what the singular-locus and rectification machinery supplies for a cell.
-/

namespace CountingOMinimal.Federer

open MeasureTheory Set Function Filter Topology Module
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

section DisjointMultiplicity

variable {W X ι : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Finite multiplicity bookkeeping for disjoint sets, for an arbitrary map `p`. -/
theorem sum_lintegral_encard_fiber_le_iUnion_aux [Countable ι]
    (p : W → X) (D : ι → Set W) (E : Finset ι)
    (hD : Set.PairwiseDisjoint (E : Set ι) D) (y : X) :
    (∑ k ∈ E, ((D k ∩ {z | p z = y}).encard : ℝ≥0∞)) ≤
      (((⋃ k ∈ E, D k) ∩ {z | p z = y}).encard : ℝ≥0∞) := by
  classical
  induction E using Finset.induction_on with
  | empty => simp
  | @insert k E hk ih =>
      have hDE : Set.PairwiseDisjoint (E : Set ι) D := by
        intro a ha b hb hab
        exact hD (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) hab
      have hdisj : Disjoint (D k ∩ {z | p z = y})
          ((⋃ l ∈ E, D l) ∩ {z | p z = y}) := by
        rw [Set.disjoint_left]
        intro z hz hzs
        obtain ⟨l, hlE, hzl⟩ := mem_iUnion₂.1 hzs.1
        exact Set.disjoint_left.1
          (hD (Finset.mem_insert_self k E) (Finset.mem_insert_of_mem hlE)
            (by rintro rfl; exact hk hlE)) hz.1 hzl
      rw [Finset.sum_insert hk]
      calc
        ((D k ∩ {z | p z = y}).encard : ℝ≥0∞) +
            ∑ l ∈ E, ((D l ∩ {z | p z = y}).encard : ℝ≥0∞)
          ≤ ((D k ∩ {z | p z = y}).encard : ℝ≥0∞) +
              (((⋃ l ∈ E, D l) ∩ {z | p z = y}).encard : ℝ≥0∞) :=
            add_le_add_right (ih hDE) _
        _ = (((D k ∪ ⋃ l ∈ E, D l) ∩ {z | p z = y}).encard : ℝ≥0∞) := by
          rw [union_inter_distrib_right, Set.encard_union_eq hdisj, ENat.toENNReal_add]
        _ = (((⋃ l ∈ insert k E, D l) ∩ {z | p z = y}).encard : ℝ≥0∞) := by
          simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]

/-- Countable sums of multiplicity integrals over disjoint pieces are bounded by the
multiplicity integral of any set containing their union. -/
theorem tsum_lintegral_encard_fiber_le_aux [Countable ι]
    (p : W → X) (D : ι → Set W) (A : Set W)
    (hD : Pairwise (Disjoint on D)) (hDA : ∀ k, D k ⊆ A) :
    ∑' k, ∫⁻ y, ((D k ∩ {z | p z = y}).encard : ℝ≥0∞) ∂μ ≤
      ∫⁻ y, ((A ∩ {z | p z = y}).encard : ℝ≥0∞) ∂μ := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun E => ?_
  calc
    ∑ k ∈ E, ∫⁻ y, ((D k ∩ {z | p z = y}).encard : ℝ≥0∞) ∂μ
      ≤ ∫⁻ y, ∑ k ∈ E, ((D k ∩ {z | p z = y}).encard : ℝ≥0∞) ∂μ := by
        induction E using Finset.induction_on with
        | empty => simp
        | @insert k E hk ih =>
            rw [Finset.sum_insert hk]
            calc
              (∫⁻ y, ((D k ∩ {z | p z = y}).encard : ℝ≥0∞) ∂μ) +
                  ∑ l ∈ E, ∫⁻ y, ((D l ∩ {z | p z = y}).encard : ℝ≥0∞) ∂μ
                ≤ (∫⁻ y, ((D k ∩ {z | p z = y}).encard : ℝ≥0∞) ∂μ) +
                    ∫⁻ y, ∑ l ∈ E, ((D l ∩ {z | p z = y}).encard : ℝ≥0∞) ∂μ :=
                  add_le_add_right ih _
              _ ≤ ∫⁻ y, (((D k ∩ {z | p z = y}).encard : ℝ≥0∞) +
                    ∑ l ∈ E, ((D l ∩ {z | p z = y}).encard : ℝ≥0∞)) ∂μ :=
                le_lintegral_add _ _
              _ = ∫⁻ y, ∑ l ∈ insert k E,
                    ((D l ∩ {z | p z = y}).encard : ℝ≥0∞) ∂μ := by
                  apply lintegral_congr
                  intro y
                  simp only [Finset.sum_insert hk]
    _ ≤ ∫⁻ y, (((⋃ k ∈ E, D k) ∩ {z | p z = y}).encard : ℝ≥0∞) ∂μ := by
      apply lintegral_mono
      intro y
      exact sum_lintegral_encard_fiber_le_iUnion_aux p D E (hD.set_pairwise _) y
    _ ≤ ∫⁻ y, ((A ∩ {z | p z = y}).encard : ℝ≥0∞) ∂μ := by
      apply lintegral_mono
      intro y
      apply ENat.toENNReal_mono
      apply Set.encard_mono
      exact inter_subset_inter_left _ (iUnion₂_subset fun k _ => hDA k)

end DisjointMultiplicity

section SheetAssembly

variable {U V ι : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [MeasurableSpace U] [BorelSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Fintype ι]

/-- Assemble coordinate Crofton over injective charts, with a hereditary bound on every
measurable source subchart. -/
theorem euclideanHausdorffMeasure_image_le_sum_encard_fibers_of_hereditary_pieces
    {f : U → V} (hf : Continuous f) (p : ι → V →L[ℝ] U)
    (Q : ℕ → Set U) (hQmeas : ∀ k, MeasurableSet (Q k))
    (hQinj : ∀ k, InjOn f (Q k))
    (hpiece : ∀ k {R : Set U}, MeasurableSet R → R ⊆ Q k →
      μHE[finrank ℝ U] (f '' R) ≤
        ∑ i, ∫⁻ y, ((f '' R ∩ {z | p i z = y}).encard : ℝ≥0∞)) :
    μHE[finrank ℝ U] (f '' ⋃ k, Q k) ≤
      ∑ i, ∫⁻ y, ((f '' (⋃ k, Q k) ∩ {z | p i z = y}).encard : ℝ≥0∞) := by
  let P : ℕ → Set V := fun k => f '' Q k
  have hPmeas : ∀ k, MeasurableSet (P k) := fun k =>
    (hQmeas k).image_of_continuousOn_injOn hf.continuousOn (hQinj k)
  let D : ℕ → Set V := disjointed P
  have hDmeas : ∀ k, MeasurableSet (D k) := MeasurableSet.disjointed hPmeas
  have hDP : ∀ k, D k ⊆ P k := fun k => disjointed_subset P k
  let R : ℕ → Set U := fun k => Q k ∩ f ⁻¹' D k
  have hRmeas : ∀ k, MeasurableSet (R k) := fun k =>
    (hQmeas k).inter (hf.measurable (hDmeas k))
  have hRQ : ∀ k, R k ⊆ Q k := fun k => inter_subset_left
  have hDR : ∀ k, f '' R k = D k := by
    intro k
    apply Subset.antisymm
    · rintro _ ⟨x, ⟨hxQ, hxD⟩, rfl⟩
      exact hxD
    · intro z hz
      obtain ⟨x, hxQ, rfl⟩ := hDP k hz
      exact ⟨x, ⟨hxQ, hz⟩, rfl⟩
  have himage : f '' (⋃ k, Q k) = ⋃ k, D k := by
    rw [image_iUnion, ← iUnion_disjointed]
  calc
    μHE[finrank ℝ U] (f '' ⋃ k, Q k) = μHE[finrank ℝ U] (⋃ k, D k) :=
      congrArg (μHE[finrank ℝ U]) himage
    _ = ∑' k, μHE[finrank ℝ U] (D k) :=
      measure_iUnion (disjoint_disjointed P) hDmeas
    _ ≤ ∑' k, ∑ i, ∫⁻ y, ((D k ∩ {z | p i z = y}).encard : ℝ≥0∞) := by
      apply ENNReal.tsum_le_tsum
      intro k
      rw [← hDR k]
      exact hpiece k (hRmeas k) (hRQ k)
    _ = ∑ i, ∑' k, ∫⁻ y, ((D k ∩ {z | p i z = y}).encard : ℝ≥0∞) := by
      rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    _ ≤ ∑ i, ∫⁻ y, (((⋃ k, D k) ∩ {z | p i z = y}).encard : ℝ≥0∞) := by
      apply Finset.sum_le_sum
      intro i _
      exact tsum_lintegral_encard_fiber_le_aux (p i) D (⋃ k, D k)
        (disjoint_disjointed P) (fun k => subset_iUnion D k)
    _ = ∑ i, ∫⁻ y, ((f '' (⋃ k, Q k) ∩ {z | p i z = y}).encard : ℝ≥0∞) := by
      rw [← himage]

end SheetAssembly

section RegularPartition

variable {U V : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A chosen positive antilipschitz constant for an injective continuous linear map. -/
noncomputable def regularAntilipschitzConstant (A : U →L[ℝ] V) : ℝ≥0 := by
  classical
  exact if hA : Injective A then
    Classical.choose ((A : U →ₗ[ℝ] V).injective_iff_antilipschitz.mp hA)
  else 1

lemma regularAntilipschitzConstant_pos (A : U →L[ℝ] V) :
    0 < regularAntilipschitzConstant A := by
  rw [regularAntilipschitzConstant]
  split_ifs with hA
  · exact (Classical.choose_spec
      ((A : U →ₗ[ℝ] V).injective_iff_antilipschitz.mp hA)).1
  · exact zero_lt_one

lemma regularAntilipschitzConstant_spec (A : U →L[ℝ] V) (hA : Injective A) :
    AntilipschitzWith (regularAntilipschitzConstant A) A := by
  rw [regularAntilipschitzConstant, dif_pos hA]
  exact (Classical.choose_spec
    ((A : U →ₗ[ℝ] V).injective_iff_antilipschitz.mp hA)).2

/-- Accuracy forcing an approximately linear map to be injective. -/
noncomputable def regularChartAccuracy (A : U →L[ℝ] V) : ℝ≥0 :=
  (regularAntilipschitzConstant A)⁻¹ / 2

lemma regularChartAccuracy_ne_zero (A : U →L[ℝ] V) : regularChartAccuracy A ≠ 0 := by
  exact div_ne_zero (inv_ne_zero (regularAntilipschitzConstant_pos A).ne') (by norm_num)

lemma regularChartAccuracy_mul_lt (A : U →L[ℝ] V) :
    regularChartAccuracy A * regularAntilipschitzConstant A < 1 := by
  have hK := (regularAntilipschitzConstant_pos A).ne'
  rw [regularChartAccuracy, div_mul_eq_mul_div, inv_mul_cancel₀ hK]
  norm_num

/-- A regular differentiable map between possibly different finite-dimensional spaces has a
countable disjoint measurable source partition on which it is injective. -/
theorem exists_disjoint_injective_partition_regularAt
    [MeasurableSpace U] [BorelSpace U] [MeasurableSpace V] [BorelSpace V]
    {s : Set U} {f : U → V} (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hinj : ∀ x ∈ s, Injective (fderiv ℝ f x)) :
    ∃ r : ℕ → Set U,
      (∀ n, MeasurableSet (r n)) ∧ Pairwise (Disjoint on r) ∧
      (∀ n, InjOn f (r n)) ∧ (∀ n, r n ⊆ s) ∧ (⋃ n, r n) = s := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · refine ⟨fun _ => ∅, fun _ => MeasurableSet.empty, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      simp
    · exact fun n => by simp
    · exact fun n => by simp
    · simp
  have hwithin : ∀ x ∈ s, HasFDerivWithinAt f (fderiv ℝ f x) s x :=
    fun x hx => (hd x hx).hasFDerivAt.hasFDerivWithinAt
  obtain ⟨t, A, htdisj, htmeas, hscover, htapprox, hA⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f s (fderiv ℝ f)
      hwithin regularChartAccuracy regularChartAccuracy_ne_zero
  refine ⟨fun n => s ∩ t n, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun n => hs.inter (htmeas n)
  · exact pairwise_disjoint_mono htdisj fun _ => inter_subset_right
  · intro n
    obtain ⟨y, hy, hAy⟩ := hA hsne n
    have hAinj : Injective (A n) := hAy ▸ hinj y hy
    exact CountingOMinimal.Federer.ApproximatesLinearOn.injOn (htapprox n)
      (regularAntilipschitzConstant_spec (A n) hAinj) (regularChartAccuracy_mul_lt (A n))
  · exact fun n => inter_subset_left
  · rw [← inter_iUnion, inter_eq_left]
    exact hscover

end RegularPartition

section GeneralChart

variable {U V ι : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [Nontrivial U]
  [MeasurableSpace U] [BorelSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Fintype ι]

/-- General measurable-source, globally Lipschitz chart form of coordinate Crofton. -/
theorem euclideanHausdorffMeasure_image_le_sum_encard_fibers_of_lipschitz
    {K : ℝ≥0} {s : Set U} {f : U → V} (hf : LipschitzWith K f)
    (p : ι → V →L[ℝ] U) (hs : MeasurableSet s)
    (hminor : ∀ x, (fderiv ℝ f x).normDet ≤ ∑ i, |((p i).comp (fderiv ℝ f x)).det|) :
    μHE[finrank ℝ U] (f '' s) ≤
      ∑ i, ∫⁻ y, ((f '' s ∩ {z | p i z = y}).encard : ℝ≥0∞) := by
  classical
  let D : Set U := {x | DifferentiableAt ℝ f x ∧ (fderiv ℝ f x).normDet ≠ 0}
  let R : Set U := s ∩ D
  have hDmeas : MeasurableSet D := measurableSet_setOf_differentiableAt_normDet_ne_zero_aux f
  have hRmeas : MeasurableSet R := hs.inter hDmeas
  have hRs : R ⊆ s := inter_subset_left
  have hderiv (x : U) (hx : x ∈ R) : DifferentiableAt ℝ f x := hx.2.1
  have hinj (x : U) (hx : x ∈ R) : Injective (fderiv ℝ f x) :=
    ((fderiv ℝ f x : U →ₗ[ℝ] V).normDet_ne_zero_tfae.out 1 5).mp hx.2.2
  obtain ⟨Q, hQmeas, hQdisj, hQinj, hQR, hQunion⟩ :=
    exists_disjoint_injective_partition_regularAt hRmeas hderiv hinj
  have hbad : μHE[finrank ℝ U] (f '' (s \ R)) = 0 := by
    apply measure_mono_null (image_mono (f := f) (show s \ R ⊆ Dᶜ from ?_))
      (lipschitzWith_euclideanHausdorffMeasure_image_compl_regular_aux hf)
    intro x hx hxD
    exact hx.2 ⟨hx.1, hxD⟩
  have himage : f '' s = f '' R ∪ f '' (s \ R) := by
    rw [← image_union, union_sdiff_cancel hRs]
  have hpiece : ∀ k {T : Set U}, MeasurableSet T → T ⊆ Q k →
      μHE[finrank ℝ U] (f '' T) ≤
        ∑ i, ∫⁻ y, ((f '' T ∩ {z | p i z = y}).encard : ℝ≥0∞) := by
    intro k T hTmeas hTQ
    have hTR : T ⊆ R := hTQ.trans (hQR k)
    have hTfinj : InjOn f T := (hQinj k).mono hTQ
    have hTderiv : ∀ x ∈ T, DifferentiableAt ℝ f x := fun x hx => hderiv x (hTR hx)
    have hTinj : ∀ x ∈ T, Injective (fderiv ℝ f x) := fun x hx => hinj x (hTR hx)
    have harea : μHE[finrank ℝ U] (f '' T) ≤
        ∫⁻ x in T, ENNReal.ofReal (fderiv ℝ f x).normDet :=
      euclideanHausdorffMeasure_image_le_lintegral_normDet_fderiv_aux
        hTmeas hTderiv hTinj
    have hproj : ∀ i, ∀ x ∈ T,
        HasFDerivWithinAt (p i ∘ f) ((p i).comp (fderiv ℝ f x)) T x := by
      intro i x hx
      exact ((p i).hasFDerivAt.comp x (hTderiv x hx).hasFDerivAt).hasFDerivWithinAt
    exact euclideanHausdorffMeasure_image_le_sum_encard_fibers_of_injective
      volume p hTmeas hTfinj harea (fun x _ => hminor x) hproj
  have hregular : μHE[finrank ℝ U] (f '' R) ≤
      ∑ i, ∫⁻ y, ((f '' R ∩ {z | p i z = y}).encard : ℝ≥0∞) := by
    rw [← hQunion]
    exact euclideanHausdorffMeasure_image_le_sum_encard_fibers_of_hereditary_pieces
      hf.continuous p Q hQmeas hQinj hpiece
  calc
    μHE[finrank ℝ U] (f '' s) = μHE[finrank ℝ U] (f '' R ∪ f '' (s \ R)) :=
      congrArg (μHE[finrank ℝ U]) himage
    _ ≤ μHE[finrank ℝ U] (f '' R) + μHE[finrank ℝ U] (f '' (s \ R)) :=
      measure_union_le _ _
    _ = μHE[finrank ℝ U] (f '' R) := by rw [hbad, add_zero]
    _ ≤ _ := hregular
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      apply lintegral_mono
      intro y
      apply ENat.toENNReal_mono
      apply Set.encard_mono
      exact inter_subset_inter_left _ (image_mono hRs)

end GeneralChart

end
end CountingOMinimal.Federer


namespace CountingOMinimal

open MeasureTheory Set Function Filter Topology Module
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- Measure-preserving reindexing from ordered coordinates to a finite coordinate subtype. -/
def orderedCoordMeasureEquiv {j n : ℕ} (s : Set.powersetCard (Fin n) j) :
    EuclideanSpace ℝ (Fin j) ≃ᵐ (↥(s : Finset (Fin n)) → ℝ) :=
  (MeasurableEquiv.toLp 2 (Space j)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : (s : Finset (Fin n)) => ℝ)
      (orderedCoordEquiv s))

@[simp] theorem orderedCoordMeasureEquiv_orderedCoordProj {j n : ℕ}
    (s : Set.powersetCard (Fin n) j) (x : EuclideanSpace ℝ (Fin n)) :
    orderedCoordMeasureEquiv s (orderedCoordProj s x) =
      (s : Finset (Fin n)).restrict (WithLp.ofLp x) := by
  rw [restrict_ofLp_eq_reindex_orderedCoordProj]
  funext i
  obtain ⟨a, rfl⟩ := (orderedCoordEquiv s).surjective i
  simp [orderedCoordMeasureEquiv, LinearIsometryEquiv.piLpCongrLeft_apply,
    MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft', Equiv.piCongrLeft]

theorem measurePreserving_orderedCoordMeasureEquiv {j n : ℕ}
    (s : Set.powersetCard (Fin n) j) :
    MeasurePreserving (orderedCoordMeasureEquiv s) volume volume := by
  exact (volume_measurePreserving_piCongrLeft
    (fun _ : (s : Finset (Fin n)) => ℝ) (orderedCoordEquiv s)).comp
      (PiLp.volume_preserving_ofLp (Fin j))

/-- Actual subtype-coordinate multiplicity on a `WithLp` image is the ordered-coordinate
fibre cardinality, after canonical reindexing. -/
theorem fiberCount_ofLp_image_orderedCoordMeasureEquiv {j n : ℕ}
    (s : Set.powersetCard (Fin n) j) (D : Set (EuclideanSpace ℝ (Fin n)))
    (z : EuclideanSpace ℝ (Fin j)) :
    (fiberCount (s : Finset (Fin n)) (WithLp.ofLp '' D)
      (orderedCoordMeasureEquiv s z) : ℝ≥0∞) =
      ((D ∩ {x | orderedCoordProj s x = z}).encard : ℝ≥0∞) := by
  have hset : (WithLp.ofLp '' D) ∩
      {w | (s : Finset (Fin n)).restrict w = orderedCoordMeasureEquiv s z} =
      WithLp.ofLp '' (D ∩ {x | orderedCoordProj s x = z}) := by
    ext w
    constructor
    · rintro ⟨⟨x, hxD, rfl⟩, hx⟩
      refine ⟨x, ⟨hxD, ?_⟩, rfl⟩
      apply (orderedCoordMeasureEquiv s).injective
      rw [orderedCoordMeasureEquiv_orderedCoordProj]
      exact hx
    · rintro ⟨x, ⟨hxD, hxz⟩, rfl⟩
      refine ⟨⟨x, hxD, rfl⟩, ?_⟩
      change (s : Finset (Fin n)).restrict (WithLp.ofLp x) = orderedCoordMeasureEquiv s z
      rw [← orderedCoordMeasureEquiv_orderedCoordProj]
      exact congrArg (orderedCoordMeasureEquiv s) hxz
  have hinj : Injective (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Space n) :=
    (MeasurableEquiv.toLp 2 (Space n)).symm.injective
  rw [fiberCount, hset, hinj.encard_image]

/-- Multiplicity-integral form of ordered-coordinate reindexing. -/
theorem lintegral_fiberCount_ofLp_image_eq_orderedCoord {j n : ℕ}
    (s : Set.powersetCard (Fin n) j) (D : Set (EuclideanSpace ℝ (Fin n))) :
    (∫⁻ y : ↥(s : Finset (Fin n)) → ℝ,
      (fiberCount (s : Finset (Fin n)) (WithLp.ofLp '' D) y : ℝ≥0∞)) =
    ∫⁻ z : EuclideanSpace ℝ (Fin j),
      ((D ∩ {x | orderedCoordProj s x = z}).encard : ℝ≥0∞) := by
  calc
    (∫⁻ y : ↥(s : Finset (Fin n)) → ℝ,
      (fiberCount (s : Finset (Fin n)) (WithLp.ofLp '' D) y : ℝ≥0∞)) =
        ∫⁻ z : EuclideanSpace ℝ (Fin j),
          (fiberCount (s : Finset (Fin n)) (WithLp.ofLp '' D)
            (orderedCoordMeasureEquiv s z) : ℝ≥0∞) :=
      MeasurePreserving.lintegral_map_equiv _ (orderedCoordMeasureEquiv s)
        (measurePreserving_orderedCoordMeasureEquiv s)
    _ = _ := lintegral_congr fun z => fiberCount_ofLp_image_orderedCoordMeasureEquiv s D z

end
end CountingOMinimal

namespace CountingOMinimal.Federer

open MeasureTheory Set Function Filter Topology Module
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- Euclidean coordinate form of the general Lipschitz-chart bound. -/
theorem euclideanHausdorffMeasure_image_le_sum_orderedCoord_fibers_of_lipschitz
    {j n : ℕ} (hj : 1 ≤ j) {K : ℝ≥0}
    {B : Set (EuclideanSpace ℝ (Fin j))}
    {f : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n)}
    (hf : LipschitzWith K f) (hB : MeasurableSet B) :
    μHE[j] (f '' B) ≤ ∑ s : Set.powersetCard (Fin n) j,
      ∫⁻ y : EuclideanSpace ℝ (Fin j),
        ((f '' B ∩ {z | orderedCoordProj s z = y}).encard : ℝ≥0∞) := by
  letI : Nonempty (Fin j) := Fin.pos_iff_nonempty.mp hj
  let p : Set.powersetCard (Fin n) j →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin j) :=
    fun s => LinearMap.toContinuousLinearMap (orderedCoordProj s)
  have hminor (x : EuclideanSpace ℝ (Fin j)) :
      (fderiv ℝ f x).normDet ≤ ∑ s : Set.powersetCard (Fin n) j,
        |((p s).comp (fderiv ℝ f x)).det| := by
    calc
      (fderiv ℝ f x).normDet ≤ ∑ s : Set.powersetCard (Fin n) j,
          |(linearCoordinateMinor (fderiv ℝ f x : EuclideanSpace ℝ (Fin j) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin n)) s).det| :=
        normDet_le_sum_abs_det_linearCoordinateMinor _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro s _
        rw [← normDet_orderedCoordProj_comp, LinearMap.normDet_eq_abs_det]
        rfl
  have h := euclideanHausdorffMeasure_image_le_sum_encard_fibers_of_lipschitz
    hf p hB hminor
  simpa [p] using h

end
end CountingOMinimal.Federer


namespace CountingOMinimal.CroftonFiniteness

open MeasureTheory Set Function Filter Topology Module Bornology
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- The exact `Space`/`fiberCount` form of the general globally Lipschitz chart bound,
with sharp constant one. -/
theorem pointCroftonUpperENNConst_one_of_lipschitz {j n : ℕ} (hj : 1 ≤ j)
    {K : ℝ≥0} {B : Set (Space j)} {f : Space j → Space n}
    (hf : LipschitzWith K f) (hB : MeasurableSet B) :
    PointCroftonUpperENNConst 1 j (f '' B) := by
  let eDom := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin j => ℝ)
  let eCod := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  let BE : Set (EuclideanSpace ℝ (Fin j)) := eDom.symm '' B
  let fE : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n) :=
    fun x => eCod.symm (f (eDom x))
  have hfcomp : LipschitzWith
      (K * ‖(eDom : EuclideanSpace ℝ (Fin j) →L[ℝ] Space j)‖₊) (f ∘ eDom) :=
    hf.comp eDom.lipschitzWith
  have hfE : LipschitzWith
      (‖(eCod.symm : Space n →L[ℝ] EuclideanSpace ℝ (Fin n))‖₊ *
        (K * ‖(eDom : EuclideanSpace ℝ (Fin j) →L[ℝ] Space j)‖₊)) fE :=
    eCod.symm.lipschitzWith.comp hfcomp
  have hBE : MeasurableSet BE := by
    exact eDom.symm.toHomeomorph.toMeasurableEquiv.measurableSet_image.2 hB
  have hupper := Federer.euclideanHausdorffMeasure_image_le_sum_orderedCoord_fibers_of_lipschitz
    hj hfE hBE
  have himage : WithLp.ofLp '' (fE '' BE) = f '' B := by
    ext y
    constructor
    · rintro ⟨z, ⟨x, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
      refine ⟨b, hb, ?_⟩
      change f b = f b
      rfl
    · rintro ⟨b, hb, rfl⟩
      refine ⟨eCod.symm (f b), ⟨eDom.symm b, ⟨b, hb, rfl⟩, ?_⟩, ?_⟩
      · change eCod.symm (f (eDom (eDom.symm b))) = eCod.symm (f b)
        rw [eDom.apply_symm_apply]
      · change f b = f b
        rfl
  unfold PointCroftonUpperENNConst
  rw [one_mul]
  calc
    H n j (f '' B) = μHE[j] (fE '' BE) := by rw [← himage, H_ofLp_image]
    _ ≤ ∑ s : Set.powersetCard (Fin n) j,
        ∫⁻ z : EuclideanSpace ℝ (Fin j),
          ((fE '' BE ∩ {x | orderedCoordProj s x = z}).encard : ℝ≥0∞) := hupper
    _ = ∑ s : Set.powersetCard (Fin n) j,
        ∫⁻ y : ↥(s : Finset (Fin n)) → ℝ,
          (fiberCount (s : Finset (Fin n)) (WithLp.ofLp '' (fE '' BE)) y : ℝ≥0∞) := by
      apply Finset.sum_congr rfl
      intro s _
      exact (lintegral_fiberCount_ofLp_image_eq_orderedCoord s (fE '' BE)).symm
    _ = ∑ s : Set.powersetCard (Fin n) j,
        ∫⁻ y : ↥(s : Finset (Fin n)) → ℝ,
          (fiberCount (s : Finset (Fin n)) (f '' B) y : ℝ≥0∞) := by rw [himage]
    _ = ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ∫⁻ y : I → ℝ, (fiberCount I (f '' B) y : ℝ≥0∞) := by
      exact sum_setPowersetCard_eq_sum_finsetPowersetCard
        (fun I => ∫⁻ y : I → ℝ, (fiberCount I (f '' B) y : ℝ≥0∞))

end
end CountingOMinimal.CroftonFiniteness


namespace CountingOMinimal.CroftonFiniteness

open MeasureTheory Set Function Filter Topology Module Bornology
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- A globally Lipschitz map on a measurable source has measurable injective source pieces
whose omitted image is Hausdorff-null. -/
theorem exists_measurable_injective_partition_of_lipschitz {j n : ℕ} (hj : 1 ≤ j)
    {K : ℝ≥0} {B : Set (Space j)} {f : Space j → Space n}
    (hf : LipschitzWith K f) (hB : MeasurableSet B) :
    ∃ Q : ℕ → Set (Space j),
      (∀ k, MeasurableSet (Q k)) ∧ (∀ k, InjOn f (Q k)) ∧
      (∀ k, Q k ⊆ B) ∧ H n j (f '' (B \ ⋃ k, Q k)) = 0 := by
  let eDom := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin j => ℝ)
  let eCod := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  let BE : Set (EuclideanSpace ℝ (Fin j)) := eDom.symm '' B
  let fE : EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n) :=
    fun x => eCod.symm (f (eDom x))
  have hfcomp : LipschitzWith
      (K * ‖(eDom : EuclideanSpace ℝ (Fin j) →L[ℝ] Space j)‖₊) (f ∘ eDom) :=
    hf.comp eDom.lipschitzWith
  have hfE : LipschitzWith
      (‖(eCod.symm : Space n →L[ℝ] EuclideanSpace ℝ (Fin n))‖₊ *
        (K * ‖(eDom : EuclideanSpace ℝ (Fin j) →L[ℝ] Space j)‖₊)) fE :=
    eCod.symm.lipschitzWith.comp hfcomp
  have hBE : MeasurableSet BE := eDom.symm.toHomeomorph.toMeasurableEquiv.measurableSet_image.2 hB
  let D : Set (EuclideanSpace ℝ (Fin j)) :=
    {x | DifferentiableAt ℝ fE x ∧ (fderiv ℝ fE x).normDet ≠ 0}
  let R : Set (EuclideanSpace ℝ (Fin j)) := BE ∩ D
  have hDmeas : MeasurableSet D := Federer.measurableSet_setOf_differentiableAt_normDet_ne_zero_aux fE
  have hRmeas : MeasurableSet R := hBE.inter hDmeas
  have hderiv (x : EuclideanSpace ℝ (Fin j)) (hx : x ∈ R) : DifferentiableAt ℝ fE x := hx.2.1
  have hinj (x : EuclideanSpace ℝ (Fin j)) (hx : x ∈ R) : Injective (fderiv ℝ fE x) :=
    ((fderiv ℝ fE x : EuclideanSpace ℝ (Fin j) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)).normDet_ne_zero_tfae.out 1 5).mp hx.2.2
  obtain ⟨QE, hQEmeas, hQEdisj, hQEinj, hQER, hQEunion⟩ :=
    Federer.exists_disjoint_injective_partition_regularAt hRmeas hderiv hinj
  let Q : ℕ → Set (Space j) := fun k => eDom '' QE k
  have hQunion : (⋃ k, Q k) = eDom '' R := by
    rw [← image_iUnion, hQEunion]
  have hmap (X : Set (EuclideanSpace ℝ (Fin j))) :
      WithLp.ofLp '' (fE '' X) = f '' (eDom '' X) := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨eDom x, ⟨x, hx, rfl⟩, by change f (eDom x) = f (eDom x); rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨fE x, ⟨x, hx, rfl⟩, by change f (eDom x) = f (eDom x); rfl⟩
  have hsource : eDom '' BE = B := by simp [BE]
  have hdiff : eDom '' (BE \ R) = B \ ⋃ k, Q k := by
    rw [Set.image_diff eDom.injective, hsource, hQunion]
  have hzeroE : μHE[j] (fE '' (BE \ R)) = 0 := by
    have hsub : BE \ R ⊆ Dᶜ := by
      intro x hx hxD
      exact hx.2 ⟨hx.1, hxD⟩
    have hnull := measure_mono_null (image_mono hsub)
      (Federer.lipschitzWith_euclideanHausdorffMeasure_image_compl_regular_aux hfE)
    simpa using hnull
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · intro k
    exact eDom.toHomeomorph.toMeasurableEquiv.measurableSet_image.2 (hQEmeas k)
  · intro k x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    have hfab : fE a = fE b := by
      exact congrArg eCod.symm hxy
    exact congrArg eDom (hQEinj k ha hb hfab)
  · intro k x hx
    obtain ⟨q, hq, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := (hQER k hq).1
    simpa using hb
  · rw [← hdiff, ← hmap, H_ofLp_image]
    exact hzeroE

end
end CountingOMinimal.CroftonFiniteness


namespace CountingOMinimal.CroftonFiniteness

open MeasureTheory Set Function Filter Topology Module Bornology
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- Disjointified-image assembly for a countable family of continuous maps. -/
theorem pointCroftonUpperENNConst_one_of_hereditary_injective_image_pieces_nat
    {j n : ℕ}
    (F : ℕ → Space j → Space n) (Q : ℕ → Set (Space j))
    (hFcont : ∀ k, Continuous (F k)) (hQmeas : ∀ k, MeasurableSet (Q k))
    (hQinj : ∀ k, InjOn (F k) (Q k))
    (hpiece : ∀ k {R : Set (Space j)}, MeasurableSet R → R ⊆ Q k →
      PointCroftonUpperENNConst 1 j (F k '' R)) :
    PointCroftonUpperENNConst 1 j (⋃ k, F k '' Q k) := by
  let P : ℕ → Set (Space n) := fun k => F k '' Q k
  have hPmeas : ∀ k, MeasurableSet (P k) := fun k =>
    (hQmeas k).image_of_continuousOn_injOn (hFcont k).continuousOn (hQinj k)
  let D : ℕ → Set (Space n) := disjointed P
  have hDmeas : ∀ k, MeasurableSet (D k) := MeasurableSet.disjointed hPmeas
  have hDP : ∀ k, D k ⊆ P k := fun k => disjointed_subset P k
  let R : ℕ → Set (Space j) := fun k => Q k ∩ F k ⁻¹' D k
  have hRmeas : ∀ k, MeasurableSet (R k) := fun k =>
    (hQmeas k).inter ((hFcont k).measurable (hDmeas k))
  have hRQ : ∀ k, R k ⊆ Q k := fun k => inter_subset_left
  have hDR : ∀ k, F k '' R k = D k := by
    intro k
    apply Subset.antisymm
    · rintro _ ⟨x, ⟨hxQ, hxD⟩, rfl⟩
      exact hxD
    · intro z hz
      obtain ⟨x, hxQ, rfl⟩ := hDP k hz
      exact ⟨x, ⟨hxQ, hz⟩, rfl⟩
  have himage : (⋃ k, F k '' Q k) = ⋃ k, D k := by
    change (⋃ k, P k) = ⋃ k, D k
    exact (iUnion_disjointed).symm
  unfold PointCroftonUpperENNConst
  calc
    H n j (⋃ k, F k '' Q k) = H n j (⋃ k, D k) := congrArg (H n j) himage
    _ = ∑' k, H n j (D k) := measure_iUnion (disjoint_disjointed P) hDmeas
    _ ≤ ∑' k, 1 * ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞) := by
      apply ENNReal.tsum_le_tsum
      intro k
      rw [← hDR k]
      exact hpiece k (hRmeas k) (hRQ k)
    _ = 1 * ∑' k, ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞) := ENNReal.tsum_mul_left
    _ = 1 * ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ∑' k, ∫⁻ y : I → ℝ, (fiberCount I (D k) y : ℝ≥0∞) := by
      rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    _ ≤ 1 * ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ∫⁻ y : I → ℝ, (fiberCount I (⋃ k, D k) y : ℝ≥0∞) := by
      gcongr with I hI
      exact Federer.tsum_lintegral_encard_fiber_le_aux I.restrict D (⋃ k, D k)
        (disjoint_disjointed P) (fun k => subset_iUnion D k)
    _ = 1 * ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ∫⁻ y : I → ℝ, (fiberCount I (⋃ k, F k '' Q k) y : ℝ≥0∞) := by
      rw [← himage]

end
end CountingOMinimal.CroftonFiniteness


namespace CountingOMinimal.CroftonFiniteness

open MeasureTheory Set Function Filter Topology Module Bornology
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- The countable-index form follows from the natural-number form by reindexing. -/
theorem pointCroftonUpperENNConst_one_of_hereditary_injective_image_pieces
    {j n : ℕ} {κ : Type*} [Countable κ]
    (F : κ → Space j → Space n) (Q : κ → Set (Space j))
    (hFcont : ∀ k, Continuous (F k)) (hQmeas : ∀ k, MeasurableSet (Q k))
    (hQinj : ∀ k, InjOn (F k) (Q k))
    (hpiece : ∀ k {R : Set (Space j)}, MeasurableSet R → R ⊆ Q k →
      PointCroftonUpperENNConst 1 j (F k '' R)) :
    PointCroftonUpperENNConst 1 j (⋃ k, F k '' Q k) := by
  classical
  cases isEmpty_or_nonempty κ with
  | inl hempty => simp [PointCroftonUpperENNConst]
  | inr hnonempty =>
      obtain ⟨e, he⟩ := exists_surjective_nat κ
      have hbound :=
        pointCroftonUpperENNConst_one_of_hereditary_injective_image_pieces_nat
          (fun n => F (e n)) (fun n => Q (e n))
          (fun n => hFcont (e n)) (fun n => hQmeas (e n)) (fun n => hQinj (e n))
          (fun n _ hR hsub => hpiece (e n) hR hsub)
      have hunion : (⋃ n, F (e n) '' Q (e n)) = ⋃ k, F k '' Q k := by
        apply Subset.antisymm
        · exact iUnion_subset fun n => subset_iUnion (fun k => F k '' Q k) (e n)
        · intro x hx
          obtain ⟨k, hk⟩ := mem_iUnion.1 hx
          obtain ⟨n, rfl⟩ := he k
          exact mem_iUnion.2 ⟨n, hk⟩
      rwa [hunion] at hbound

end
end CountingOMinimal.CroftonFiniteness


namespace CountingOMinimal.CroftonFiniteness

open MeasureTheory Set Function Filter Topology Module Bornology
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- Sharp point Crofton from a countable measurable-source Lipschitz cover up to an
`H^j`-null residual. -/
theorem pointCroftonUpperENNConst_one_of_lipschitz_cover
    {j n : ℕ} (hj : 1 ≤ j) {κ : Type*} [Countable κ] {A : Set (Space n)}
    (B : κ → Set (Space j)) (F : κ → Space j → Space n) (K : κ → ℝ≥0)
    (hB : ∀ k, MeasurableSet (B k)) (hF : ∀ k, LipschitzWith (K k) (F k))
    (hsub : ∀ k, F k '' B k ⊆ A) (hcover : H n j (A \ ⋃ k, F k '' B k) = 0) :
    PointCroftonUpperENNConst 1 j A := by
  classical
  have hpartition : ∀ k, ∃ Q : ℕ → Set (Space j),
      (∀ l, MeasurableSet (Q l)) ∧ (∀ l, InjOn (F k) (Q l)) ∧
      (∀ l, Q l ⊆ B k) ∧ H n j (F k '' (B k \ ⋃ l, Q l)) = 0 := by
    intro k
    exact exists_measurable_injective_partition_of_lipschitz hj (hF k) (hB k)
  choose Q hQmeas hQinj hQB hQnull using hpartition
  let G : (Σ k, ℕ) → Space j → Space n := fun q => F q.1
  let R : (Σ k, ℕ) → Set (Space j) := fun q => Q q.1 q.2
  have hU := pointCroftonUpperENNConst_one_of_hereditary_injective_image_pieces
    G R (fun q => (hF q.1).continuous) (fun q => hQmeas q.1 q.2)
    (fun q => hQinj q.1 q.2)
    (fun q _ hR _ => pointCroftonUpperENNConst_one_of_lipschitz hj (hF q.1) hR)
  let U : Set (Space n) := ⋃ q : (Σ k, ℕ), F q.1 '' Q q.1 q.2
  change PointCroftonUpperENNConst 1 j U at hU
  have hUsub : U ⊆ A := by
    intro x hx
    obtain ⟨q, hq⟩ := mem_iUnion.1 hx
    exact hsub q.1 (image_mono (hQB q.1 q.2) hq)
  have hU_of_mem {k : κ} {x : Space n} (hx : x ∈ F k '' (⋃ l, Q k l)) : x ∈ U := by
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨l, hl⟩ := mem_iUnion.1 hz
    apply mem_iUnion.2
    refine ⟨⟨k, l⟩, ?_⟩
    exact ⟨z, hl, rfl⟩
  have hbad : H n j (A \ U) = 0 := by
    have hsubbad : A \ U ⊆ (A \ ⋃ k, F k '' B k) ∪
        ⋃ k, F k '' (B k \ ⋃ l, Q k l) := by
      intro x hx
      by_cases hxV : x ∈ ⋃ k, F k '' B k
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hxV
        obtain ⟨b, hb, rfl⟩ := hk
        by_cases hxQ : F k b ∈ F k '' (⋃ l, Q k l)
        · exact (hx.2 (hU_of_mem hxQ)).elim
        · apply mem_union_right
          apply mem_iUnion.2
          refine ⟨k, b, ⟨hb, ?_⟩, rfl⟩
          intro hbQ
          exact hxQ ⟨b, hbQ, rfl⟩
      · exact mem_union_left _ ⟨hx.1, hxV⟩
    apply measure_mono_null hsubbad
    exact measure_union_null hcover (measure_iUnion_null hQnull)
  have hmeasure : H n j A ≤ H n j U := by
    have hAU : A ⊆ U ∪ (A \ U) := by
      intro x hx
      by_cases hxU : x ∈ U
      · exact mem_union_left _ hxU
      · exact mem_union_right _ ⟨hx, hxU⟩
    calc
      H n j A ≤ H n j (U ∪ (A \ U)) := measure_mono hAU
      _ ≤ H n j U + H n j (A \ U) := measure_union_le _ _
      _ = H n j U := by rw [hbad, add_zero]
  have hmultiplicity :
      (1 : ℝ≥0∞) * ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          ∫⁻ y : I → ℝ, (fiberCount I U y : ℝ≥0∞) ≤
        1 * ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          ∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞) := by
    gcongr with I hI
    exact Set.encard_mono (inter_subset_inter_left _ hUsub)
  exact hmeasure.trans (hU.trans hmultiplicity)

end
end CountingOMinimal.CroftonFiniteness


namespace CountingOMinimal.CroftonFiniteness

open MeasureTheory Set Function Filter Topology Module Bornology
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- Sharp upper point Crofton for a measurable set that is rectifiable modulo null sets.
No finiteness of its Hausdorff measure is needed in this untruncated formulation. -/
theorem pointCroftonUpperENNConst_one_of_measurable_isJRectifiableModuloNull
    {j n : ℕ} (hj : 1 ≤ j) {A : Set (Space n)}
    (hA : MeasurableSet A) (hrect : IsJRectifiableModuloNull A j) :
    PointCroftonUpperENNConst 1 j A := by
  classical
  obtain ⟨T, hTc, hTrect, hAT, hTA⟩ := hrect
  letI : Encodable T := hTc.toEncodable
  have hchart : ∀ a : T, ∃ (B : Set (Space j)) (L : ℝ≥0) (f : Space j → Space n),
      Bornology.IsBounded B ∧ LipschitzOnWith L f B ∧ f '' B = (a : Set (Space n)) := by
    intro a
    exact hTrect a.1 a.2
  choose B L f hBbdd hfL himage using hchart
  have hext : ∀ a : T, ∃ g : Space j → Space n,
      LipschitzWith (L a) g ∧ EqOn (f a) g (B a) := by
    intro a
    exact (hfL a).extend_pi
  choose g hg hfg using hext
  let S : T → Set (Space j) := fun a => closure (B a) ∩ g a ⁻¹' A
  have hSmeas : ∀ a, MeasurableSet (S a) := by
    intro a
    exact isClosed_closure.measurableSet.inter ((hg a).continuous.measurable hA)
  have hSsub : ∀ a, g a '' S a ⊆ A := by
    intro a x hx
    obtain ⟨b, hb, rfl⟩ := hx
    exact hb.2
  have hcover : H n j (A \ ⋃ a : T, g a '' S a) = 0 := by
    apply measure_mono_null (show A \ (⋃ a : T, g a '' S a) ⊆ A \ ⋃₀ T from ?_) hAT
    intro x hx
    refine ⟨hx.1, ?_⟩
    intro hxT
    obtain ⟨C, hCT, hxC⟩ := hxT
    let a : T := ⟨C, hCT⟩
    have hxC' : x ∈ f a '' B a := by rwa [himage a]
    obtain ⟨b, hb, hbx⟩ := hxC'
    apply hx.2
    apply mem_iUnion.2
    refine ⟨a, b, ⟨subset_closure hb, ?_⟩, ?_⟩
    · change g a b ∈ A
      rw [← hfg a hb, hbx]
      exact hx.1
    · exact (hfg a hb).symm.trans hbx
  exact pointCroftonUpperENNConst_one_of_lipschitz_cover hj S g L hSmeas hg hSsub hcover

end
end CountingOMinimal.CroftonFiniteness


namespace CountingOMinimal.CroftonFiniteness

open MeasureTheory Set Function Filter Topology Module Bornology
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- The sharp corrected measurable rectifiable point-Crofton upper bound, in every dimension. -/
theorem measurableRectifiablePointCroftonUpperENNConst_one :
    MeasurableRectifiablePointCroftonUpperENNConst 1 := by
  intro n j hj hjn A hA hrect
  exact pointCroftonUpperENNConst_one_of_measurable_isJRectifiableModuloNull
    hj hA hrect.isJRectifiableModuloNull

/-- Every positive proper-dimensional cell satisfies upper point Crofton. -/
theorem cellPointCroftonUpperENN_unconditional (S : OMinStructure) :
    CellPointCroftonUpperENN S := by
  intro n j C hC hj hjn
  have h := pointCroftonUpperENNConst_one_of_measurable_isJRectifiableModuloNull
    hj hC.measurableSet (isJRectifiableModuloNull_cell_all S hC)
  simpa only [PointCroftonUpperENNConst, one_mul, PointCroftonUpperENN] using h

#print axioms pointCroftonUpperENNConst_one_of_lipschitz
#print axioms pointCroftonUpperENNConst_one_of_measurable_isJRectifiableModuloNull
#print axioms measurableRectifiablePointCroftonUpperENNConst_one
#print axioms cellPointCroftonUpperENN_unconditional

end
end CountingOMinimal.CroftonFiniteness

