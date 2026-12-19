/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section5.LipschitzTransport
import CountingOMinimal.Section5.FiberNotation
import toMathlib.CoordinateMinors.NormDet

/-!
# Linear Crofton estimate in the coordinates of §5

`toMathlib.CoordinateMinors.NormDet` gives the Euclidean projection estimate.
Here we reindex the projections by finite coordinate sets and express their
volumes using the paper's multiplicity integrals.
-/

namespace CountingOMinimal
open MeasureTheory Set Function Module
open scoped ENNReal NNReal MeasureTheory BigOperators
noncomputable section

/-- The subtype restriction of an image in `Space n` has the same Lebesgue
outer measure as the corresponding ordered projection of its Euclidean
representative. -/
theorem volume_restrict_ofLp_image_eq_orderedCoordProj {j n : ℕ}
    (s : Set.powersetCard (Fin n) j) (D : Set (EuclideanSpace ℝ (Fin n))) :
    volume ((s : Finset (Fin n)).restrict '' (WithLp.ofLp '' D)) =
      volume (orderedCoordProj s '' D) := by
  let q := MeasurableEquiv.piCongrLeft (fun _ : ↥(s : Finset (Fin n)) => ℝ)
    (orderedCoordEquiv s)
  let O : Set (Space j) := WithLp.ofLp '' (orderedCoordProj s '' D)
  have hq (x : EuclideanSpace ℝ (Fin n)) :
      (s : Finset (Fin n)).restrict (WithLp.ofLp x) = q (WithLp.ofLp (orderedCoordProj s x)) := by
    rw [restrict_ofLp_eq_reindex_orderedCoordProj]
    funext i
    simp [q, LinearIsometryEquiv.piLpCongrLeft_apply, MeasurableEquiv.piCongrLeft,
      Equiv.piCongrLeft', Equiv.piCongrLeft]
  have hset : (s : Finset (Fin n)).restrict '' (WithLp.ofLp '' D) = q '' O := by
    ext y
    constructor
    · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨WithLp.ofLp (orderedCoordProj s x), ⟨orderedCoordProj s x, ⟨x, hx, rfl⟩, rfl⟩, (hq x).symm⟩
    · rintro ⟨z, ⟨w, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      exact ⟨WithLp.ofLp x, ⟨x, hx, rfl⟩, hq x⟩
  have hmp : MeasurePreserving q :=
    MeasureTheory.volume_measurePreserving_piCongrLeft
      (fun _ : ↥(s : Finset (Fin n)) => ℝ) (orderedCoordEquiv s)
  calc
    volume ((s : Finset (Fin n)).restrict '' (WithLp.ofLp '' D)) = volume (q '' O) := by rw [hset]
    _ = (Measure.map q volume) (q '' O) := by rw [hmp.map_eq]
    _ = volume (q ⁻¹' (q '' O)) := q.map_apply _
    _ = volume O := by rw [Set.preimage_image_eq _ q.injective]
    _ = volume (WithLp.toLp 2 '' O : Set (EuclideanSpace ℝ (Fin j))) :=
      (volume_toLp_image O).symm
    _ = volume (orderedCoordProj s '' D) := by
      congr 1
      ext y
      constructor
      · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
        simpa using hw
      · intro hy
        exact ⟨WithLp.ofLp y, ⟨y, hy, rfl⟩, by simp⟩

#print axioms volume_restrict_ofLp_image_eq_orderedCoordProj
end
end CountingOMinimal

namespace CountingOMinimal
open MeasureTheory Set Function Module
open scoped ENNReal NNReal MeasureTheory BigOperators
noncomputable section

/-- A Euclidean linear map viewed as a map on the project's `WithLp`-free
coordinate spaces. -/
def toSpaceLinear {j n : ℕ}
    (f : EuclideanSpace ℝ (Fin j) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) : Space j → Space n :=
  fun x => WithLp.ofLp (f (WithLp.toLp 2 x))

theorem toSpaceLinear_image {j n : ℕ}
    (f : EuclideanSpace ℝ (Fin j) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (C : Set (Space j)) :
    toSpaceLinear f '' C = WithLp.ofLp '' (f '' (WithLp.toLp 2 '' C)) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨f (WithLp.toLp 2 x), ⟨WithLp.toLp 2 x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨w, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩

/-- Linear-chart Crofton with the exact `H`, `Space`, and `Finset.restrict`
conventions of Lemma 5.8.  The sum is over unordered `j`-element coordinate
sets.  No measurability assumption is needed. -/
theorem H_toSpaceLinear_image_le_sum_restrict_volume {j n : ℕ}
    (f : EuclideanSpace ℝ (Fin j) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (C : Set (Space j)) :
    H n j (toSpaceLinear f '' C) ≤ ∑ s : Set.powersetCard (Fin n) j,
      volume ((s : Finset (Fin n)).restrict '' (toSpaceLinear f '' C)) := by
  rw [toSpaceLinear_image, H_ofLp_image]
  calc
    μHE[j] (f '' (WithLp.toLp 2 '' C)) ≤ ∑ s : Set.powersetCard (Fin n) j,
        volume (orderedCoordProj s '' (f '' (WithLp.toLp 2 '' C))) :=
      euclideanH_linear_image_le_sum_coordProj_volume f _
    _ = ∑ s : Set.powersetCard (Fin n) j,
        volume ((s : Finset (Fin n)).restrict ''
          (WithLp.ofLp '' (f '' (WithLp.toLp 2 '' C)))) := by
      apply Finset.sum_congr rfl
      intro s _
      exact (volume_restrict_ofLp_image_eq_orderedCoordProj s _).symm

#print axioms H_toSpaceLinear_image_le_sum_restrict_volume
end
end CountingOMinimal

namespace CountingOMinimal
open MeasureTheory Set Function Module
open scoped ENNReal NNReal MeasureTheory BigOperators
noncomputable section

theorem sum_setPowersetCard_eq_sum_finsetPowersetCard {j n : ℕ} {M : Type*}
    [AddCommMonoid M] (g : Finset (Fin n) → M) :
    (∑ s : Set.powersetCard (Fin n) j, g s) =
      ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), g I := by
  classical
  symm
  apply Finset.sum_subtype
  intro I
  simp

/-- The linear-chart bound in the precise nested-sum notation of Lemma 5.8. -/
theorem H_toSpaceLinear_image_le_sum_finset_restrict_volume {j n : ℕ}
    (f : EuclideanSpace ℝ (Fin j) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (C : Set (Space j)) :
    H n j (toSpaceLinear f '' C) ≤
      ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        volume (I.restrict '' (toSpaceLinear f '' C)) := by
  rw [← sum_setPowersetCard_eq_sum_finsetPowersetCard]
  exact H_toSpaceLinear_image_le_sum_restrict_volume f C

#print axioms sum_setPowersetCard_eq_sum_finsetPowersetCard
#print axioms H_toSpaceLinear_image_le_sum_finset_restrict_volume
end
end CountingOMinimal

namespace CountingOMinimal
open MeasureTheory Set Function Module
open scoped ENNReal NNReal MeasureTheory BigOperators
noncomputable section

/-- The same linear map as a continuous linear map between the project's
supremum-normed coordinate spaces. -/
def toSpaceLinearCLM {j n : ℕ}
    (f : EuclideanSpace ℝ (Fin j) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) : Space j →L[ℝ] Space n :=
  let eDom := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin j => ℝ)
  let eCod := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  eCod.toContinuousLinearMap.comp
    ((LinearMap.toContinuousLinearMap f).comp eDom.symm.toContinuousLinearMap)

@[simp] theorem toSpaceLinearCLM_apply {j n : ℕ}
    (f : EuclideanSpace ℝ (Fin j) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (x : Space j) :
    toSpaceLinearCLM f x = toSpaceLinear f x := rfl

/-- Coordinate restriction is one-Lipschitz in the product supremum metrics. -/
theorem lipschitzWith_finsetRestrict {n : ℕ} (I : Finset (Fin n)) :
    LipschitzWith 1 (I.restrict : Space n → (I → ℝ)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [NNReal.coe_one, one_mul]
  rw [dist_pi_le_iff dist_nonneg]
  intro i
  exact dist_le_pi_dist x y i

/-- **Bounded affine-chart case of Lemma 5.8**, with constant one.  This is
also the exact linearization estimate needed at each piece of the analytic
area argument.  It applies to arbitrary bounded source sets, without any
measurability assumption. -/
theorem H_real_toSpaceLinear_image_le_sum_volume_real {j n : ℕ}
    (f : EuclideanSpace ℝ (Fin j) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {C : Set (Space j)} (hC : Bornology.IsBounded C) :
    (H n j).real (toSpaceLinear f '' C) ≤
      ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        volume.real (I.restrict '' (toSpaceLinear f '' C)) := by
  have hA : Bornology.IsBounded (toSpaceLinear f '' C) := by
    rw [show toSpaceLinear f = toSpaceLinearCLM f from
      funext fun x => (toSpaceLinearCLM_apply f x).symm]
    exact (toSpaceLinearCLM f).lipschitz.isBounded_image hC
  have hvol (I : Finset (Fin n)) : volume (I.restrict '' (toSpaceLinear f '' C)) ≠ ⊤ :=
    ((lipschitzWith_finsetRestrict I).isBounded_image hA).measure_lt_top.ne
  have hle := H_toSpaceLinear_image_le_sum_finset_restrict_volume f C
  have htop : (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
      volume (I.restrict '' (toSpaceLinear f '' C))) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun I _ => hvol I
  rw [Measure.real_def]
  calc
    (H n j (toSpaceLinear f '' C)).toReal ≤
        (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          volume (I.restrict '' (toSpaceLinear f '' C))).toReal :=
      ENNReal.toReal_mono htop hle
    _ = ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        (volume (I.restrict '' (toSpaceLinear f '' C))).toReal :=
      ENNReal.toReal_sum fun I _ => hvol I
    _ = ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        volume.real (I.restrict '' (toSpaceLinear f '' C)) := by
      rfl

#print axioms toSpaceLinearCLM_apply
#print axioms lipschitzWith_finsetRestrict
#print axioms H_real_toSpaceLinear_image_le_sum_volume_real
end
end CountingOMinimal

namespace CountingOMinimal
open MeasureTheory Set Function Module
open scoped ENNReal NNReal MeasureTheory BigOperators
noncomputable section

/-- Coordinate restriction as a linear map on ordinary function spaces. -/
def plainRestrictLM {n : ℕ} (I : Finset (Fin n)) : Space n →ₗ[ℝ] (I → ℝ) :=
  LinearMap.pi fun i => LinearMap.proj i.1

@[simp] theorem plainRestrictLM_apply {n : ℕ} (I : Finset (Fin n)) (x : Space n) :
    plainRestrictLM I x = I.restrict x := rfl

/-- If a chart's selected coordinate projection agrees on its base with a
globally injective continuous linear map between equal finite dimensions,
then the projected volume is exactly its actual point-fibre integral. -/
theorem fiberIntegral_eq_volume_real_of_linear_injective_chart {j n : ℕ}
    (I : Finset (Fin n)) {B : Set (Space j)} {F : Space j → Space n}
    (P : Space j →L[ℝ] (I → ℝ)) (hfinrank : finrank ℝ (Space j) = finrank ℝ (I → ℝ))
    (hPinj : Injective P) (hP : ∀ x ∈ B, I.restrict (F x) = P x)
    (hBmeas : MeasurableSet B) :
    fiberIntegral I (F '' B) = volume.real (I.restrict '' (F '' B)) := by
  have hker : P.toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot.mpr hPinj
  have hrange : P.toLinearMap.range = ⊤ := LinearMap.range_eq_top.mpr
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp hPinj)
  let e : Space j ≃L[ℝ] (I → ℝ) := ContinuousLinearEquiv.ofBijective P hker hrange
  have he : (e : Space j → (I → ℝ)) = P := by
    exact ContinuousLinearEquiv.coeFn_ofBijective P hker hrange
  have himage : I.restrict '' (F '' B) = P '' B := by
    ext y
    constructor
    · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, (hP x hx).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨F x, ⟨x, hx, rfl⟩, hP x hx⟩
  have hPmeas : MeasurableSet (P '' B) := by
    rw [← he]
    exact e.toHomeomorph.toMeasurableEquiv.measurableSet_image.2 hBmeas
  have hsub (y : I → ℝ) : (F '' B ∩ {x | I.restrict x = y}).Subsingleton := by
    intro u hu v hv
    obtain ⟨⟨a, ha, rfl⟩, hay⟩ := hu
    obtain ⟨⟨b, hb, rfl⟩, hby⟩ := hv
    have hab : a = b := by
      apply hPinj
      rw [← hP a ha, ← hP b hb]
      exact hay.trans hby.symm
    rw [hab]
  have hcount (y : I → ℝ) : (fiberCount I (F '' B) y : ℝ≥0∞) =
      (P '' B).indicator (fun _ => 1) y := by
    change (((F '' B ∩ {x | I.restrict x = y}).encard : ENat) : ℝ≥0∞) = _
    by_cases hy : y ∈ P '' B
    · obtain ⟨x, hx, hxy⟩ := hy
      have hxF : F x ∈ F '' B ∩ {z | I.restrict z = y} := by
        refine ⟨⟨x, hx, rfl⟩, ?_⟩
        change I.restrict (F x) = y
        rw [hP x hx]
        exact hxy
      have hset := (hsub y).eq_singleton_of_mem hxF
      have hy' : y ∈ P '' B := ⟨x, hx, hxy⟩
      rw [hset]
      simp [Set.indicator_of_mem hy']
    · have hempty : F '' B ∩ {z | I.restrict z = y} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro z hz
        obtain ⟨⟨x, hx, rfl⟩, hxy⟩ := hz
        apply hy
        refine ⟨x, hx, ?_⟩
        rw [← hP x hx]
        exact hxy
      rw [hempty]
      simp [Set.indicator_of_notMem hy]
  rw [fiberIntegral]
  change (∫⁻ y : I → ℝ, (fiberCount I (F '' B) y : ℝ≥0∞)).toReal = _
  simp_rw [hcount]
  have hint : (∫⁻ y : I → ℝ, (P '' B).indicator (fun _ => (1 : ℝ≥0∞)) y) =
      volume (P '' B) := by
    exact lintegral_indicator_one (μ := (volume : Measure (I → ℝ))) hPmeas
  rw [hint, himage, Measure.real_def]

#print axioms fiberIntegral_eq_volume_real_of_linear_injective_chart
end
end CountingOMinimal

namespace CountingOMinimal
open MeasureTheory Set Function Module
open scoped ENNReal NNReal MeasureTheory BigOperators RealInnerProductSpace
noncomputable section

/-- Exact projected-volume formula for a linear image. -/
theorem volume_orderedCoordProj_image_eq {j n : ℕ}
    (f : EuclideanSpace ℝ (Fin j) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (B : Set (EuclideanSpace ℝ (Fin j))) (s : Set.powersetCard (Fin n) j) :
    volume (orderedCoordProj s '' (f '' B)) =
      ENNReal.ofReal (orderedCoordProj s ∘ₗ f).normDet * volume B := by
  have himage : orderedCoordProj s '' (f '' B) = (orderedCoordProj s ∘ₗ f) '' B := by
    rw [Set.image_image]
    rfl
  rw [himage]
  conv_lhs => rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume
    (V := EuclideanSpace ℝ (Fin j))]
  simpa using (orderedCoordProj s ∘ₗ f).euclideanHausdorffMeasure_image_eq_normDet_mul_volume B

/-- On a bounded measurable affine chart, every projected volume is at most
its actual point-fibre integral. -/
theorem volume_real_le_fiberIntegral_linear_image {j n : ℕ}
    (f : EuclideanSpace ℝ (Fin j) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {C : Set (Space j)} (hCmeas : MeasurableSet C)
    (I : Finset (Fin n)) (hIcard : I.card = j) :
    volume.real (I.restrict '' (toSpaceLinear f '' C)) ≤ fiberIntegral I (toSpaceLinear f '' C) := by
  let s : Set.powersetCard (Fin n) j := ⟨I, hIcard⟩
  by_cases hminor : (linearCoordinateMinor f s).det = 0
  · have hnorm : (orderedCoordProj s ∘ₗ f).normDet = 0 := by
      rw [normDet_orderedCoordProj_comp, hminor, abs_zero]
    have hvol : volume (I.restrict '' (toSpaceLinear f '' C)) = 0 := by
      rw [toSpaceLinear_image]
      change volume ((s : Finset (Fin n)).restrict ''
        (WithLp.ofLp '' (f '' (WithLp.toLp 2 '' C)))) = 0
      rw [volume_restrict_ofLp_image_eq_orderedCoordProj,
        volume_orderedCoordProj_image_eq, hnorm]
      simp
    rw [Measure.real_def, hvol]
    simp only [ENNReal.toReal_zero]
    exact ENNReal.toReal_nonneg
  · let P : Space j →L[ℝ] (I → ℝ) := LinearMap.toContinuousLinearMap
      ((plainRestrictLM I).comp (toSpaceLinearCLM f).toLinearMap)
    have hnorm : (orderedCoordProj s ∘ₗ f).normDet ≠ 0 := by
      rw [normDet_orderedCoordProj_comp, abs_ne_zero]
      exact hminor
    have hg : Injective (orderedCoordProj s ∘ₗ f) :=
      ((orderedCoordProj s ∘ₗ f).normDet_ne_zero_tfae.out 1 5).mp hnorm
    have hPapply (x : Space j) : P x = I.restrict (toSpaceLinear f x) := rfl
    have hPinj : Injective P := by
      intro x y hxy
      have hxy' : I.restrict (toSpaceLinear f x) = I.restrict (toSpaceLinear f y) := by
        rw [← hPapply x, ← hPapply y]
        exact hxy
      unfold toSpaceLinear at hxy'
      change I.restrict (WithLp.ofLp (f (WithLp.toLp 2 x))) =
        I.restrict (WithLp.ofLp (f (WithLp.toLp 2 y))) at hxy'
      change (s : Finset (Fin n)).restrict (WithLp.ofLp (f (WithLp.toLp 2 x))) =
        (s : Finset (Fin n)).restrict (WithLp.ofLp (f (WithLp.toLp 2 y))) at hxy'
      rw [restrict_ofLp_eq_reindex_orderedCoordProj,
        restrict_ofLp_eq_reindex_orderedCoordProj] at hxy'
      have heq : orderedCoordProj s (f (WithLp.toLp 2 x)) =
          orderedCoordProj s (f (WithLp.toLp 2 y)) := by
        apply (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (orderedCoordEquiv s)).injective
        apply WithLp.ofLp_injective 2
        exact hxy'
      have ht : WithLp.toLp 2 x = WithLp.toLp 2 y := hg heq
      exact WithLp.toLp_injective 2 ht
    have hfinrank : finrank ℝ (Space j) = finrank ℝ (I → ℝ) := by
      simp [hIcard]
    have heq := fiberIntegral_eq_volume_real_of_linear_injective_chart I P hfinrank hPinj
      (fun x _ => (hPapply x).symm) hCmeas
    exact heq.ge

/-- **Upper point-Crofton inequality for a bounded measurable affine chart.**
This is the corresponding case of the upper half of Theorem 5.7, with actual
(not component-regularized) projection multiplicities. -/
theorem H_real_linear_image_le_sum_fiberIntegral {j n : ℕ}
    (f : EuclideanSpace ℝ (Fin j) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {C : Set (Space j)} (hCmeas : MeasurableSet C) (hCbdd : Bornology.IsBounded C) :
    (H n j).real (toSpaceLinear f '' C) ≤
      ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        fiberIntegral I (toSpaceLinear f '' C) := by
  calc
    (H n j).real (toSpaceLinear f '' C) ≤
        ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          volume.real (I.restrict '' (toSpaceLinear f '' C)) :=
      H_real_toSpaceLinear_image_le_sum_volume_real f hCbdd
    _ ≤ ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        fiberIntegral I (toSpaceLinear f '' C) := by
      apply Finset.sum_le_sum
      intro I hI
      exact volume_real_le_fiberIntegral_linear_image f hCmeas I
        (Finset.mem_powersetCard.mp hI).2

#print axioms volume_orderedCoordProj_image_eq
#print axioms volume_real_le_fiberIntegral_linear_image
#print axioms H_real_linear_image_le_sum_fiberIntegral
end
end CountingOMinimal
