/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: the first proved instance of coordinate Crofton, and why exhaustion fails

Paper context: §5, Proposition 5.6; `Section5/DefinableCrofton.lean`.

**A proved instance.** `coordinateComponentProjectionBound_fin_two_of_measurable`: for
`A ⊆ Space 2` **measurable**, `H 2 2 A ≤ Σ_{I : Fin 2 ↪ Fin 2} ∫⁻ y, componentMultiplicity A I y` —
unconditional, in codimension zero, via `lintegral_componentMultiplicity_fin_two_of_measurable`
(each integral equals `volume A`) and the proved `H 2 2 = volume`.

**Two obstructions to assembling the general case.**

* `componentMultiplicity_not_monotone_witness` — component multiplicity is **not monotone under
  subsets**: a two-point subset of a fibre has 2 components while the convex fibre containing it has
  1.  So a monotone exhaustion cannot be dominated by its approximants, and
  `coordinateComponentProjectionBound_iUnion_of_monotone` makes the additional domination hypothesis
  explicit rather than automatic.
* `measurable_subsets_null_coordinateProjection_fin_two`,
  `measurePreserving_coordinateProjection_fin_two` — the machinery behind the Vitali obstruction, kept
  as reusable lemmas (a set all of whose measurable subsets are null has projections with the same
  property).

So the countable/limit step of the Crofton programme requires a genuine domination or non-overlap
argument; it does not follow from inclusion, from the uniform component bound, or from monotone
convergence alone.

Provenance: swarm `smxfw6llt`, member m2; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.CroftonFiniteness
import CountingOMinimal.Section5.MeasureNormalization

namespace CountingOMinimal.CroftonFiniteness

open MeasureTheory Set Function Bornology Filter
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- An ordered pair of distinct indices in a two-element type is bijective. -/
def finTwoEmbeddingEquiv (I : Fin 2 ↪ Fin 2) : Fin 2 ≃ Fin 2 :=
  Equiv.ofBijective I (Finite.injective_iff_bijective.mp I.injective)

@[simp] lemma finTwoEmbeddingEquiv_apply (I : Fin 2 ↪ Fin 2) (i : Fin 2) :
    finTwoEmbeddingEquiv I i = I i := rfl

/-- The measurable coordinate-permutation equivalence associated to an ordered
pair of indices in ambient dimension two. -/
def coordinateProjectionMeasurableEquiv (I : Fin 2 ↪ Fin 2) : Space 2 ≃ᵐ Space 2 :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => ℝ) (finTwoEmbeddingEquiv I).symm

@[simp] lemma coordinateProjectionMeasurableEquiv_apply
    (I : Fin 2 ↪ Fin 2) (x : Space 2) :
    coordinateProjectionMeasurableEquiv I x = coordinateProjection I x := by
  funext i
  simp [coordinateProjectionMeasurableEquiv, coordinateProjection,
    MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, finTwoEmbeddingEquiv]

lemma coe_coordinateProjectionMeasurableEquiv (I : Fin 2 ↪ Fin 2) :
    (coordinateProjectionMeasurableEquiv I : Space 2 → Space 2) = coordinateProjection I :=
  funext (coordinateProjectionMeasurableEquiv_apply I)

lemma measurable_coordinateProjection_fin_two (I : Fin 2 ↪ Fin 2) :
    Measurable (coordinateProjection I) := by
  rw [← coe_coordinateProjectionMeasurableEquiv]
  exact (coordinateProjectionMeasurableEquiv I).measurable

lemma measurePreserving_coordinateProjection_fin_two (I : Fin 2 ↪ Fin 2) :
    MeasurePreserving (coordinateProjection I) := by
  have h := MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : Fin 2 => (volume : Measure ℝ)) (finTwoEmbeddingEquiv I).symm
  rw [← volume_pi] at h
  rw [← coe_coordinateProjectionMeasurableEquiv]
  exact h

lemma injective_coordinateProjection_fin_two' (I : Fin 2 ↪ Fin 2) :
    Injective (coordinateProjection I) := by
  rw [← coe_coordinateProjectionMeasurableEquiv]
  exact (coordinateProjectionMeasurableEquiv I).injective

/-- A fibre of a projection injective on `A`, over a point in its image, is a
singleton. -/
lemma coordinateSlice_eq_singleton_of_injOn {n : ℕ} {A : Set (Space n)}
    {I : Fin 2 ↪ Fin n} (hI : InjOn (coordinateProjection I) A)
    {x : Space n} (hx : x ∈ A) {y : Space 2} (hy : coordinateProjection I x = y) :
    coordinateSlice A I y = {x} := by
  ext z
  constructor
  · intro hz
    have hzx : z = x := hI hz.1 hx (hz.2.trans hy.symm)
    simpa [hzx]
  · intro hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    exact ⟨hx, hy⟩

/-- For an injective coordinate projection, component multiplicity is the
indicator of its image. -/
lemma componentMultiplicity_eq_indicator_of_injOn {n : ℕ} {A : Set (Space n)}
    {I : Fin 2 ↪ Fin n} (hI : InjOn (coordinateProjection I) A) (y : Space 2) :
    componentMultiplicity A I y = (coordinateProjection I '' A).indicator 1 y := by
  by_cases hy : y ∈ coordinateProjection I '' A
  · obtain ⟨x, hx, hxy⟩ := hy
    have hy' : y ∈ coordinateProjection I '' A := ⟨x, hx, hxy⟩
    have hs := coordinateSlice_eq_singleton_of_injOn hI hx hxy
    rw [componentMultiplicity_eq_encard_of_finite I (hs ▸ Set.finite_singleton x),
      hs, Set.encard_singleton, Set.indicator_of_mem hy']
    rfl
  · rw [componentMultiplicity_eq_zero_of_notMem I hy, Set.indicator_of_notMem hy]

/-- If every measurable subset of `A` is volume-null, the same is true of any
ambient-two coordinate projection of `A`. -/
lemma measurable_subsets_null_coordinateProjection_fin_two
    {A : Set (Space 2)}
    (hA : ∀ C : Set (Space 2), MeasurableSet C → C ⊆ A → volume C = 0)
    (I : Fin 2 ↪ Fin 2) :
    ∀ C : Set (Space 2), MeasurableSet C →
      C ⊆ coordinateProjection I '' A → volume C = 0 := by
  intro C hC hCA
  have hpre_subset : coordinateProjection I ⁻¹' C ⊆ A := by
    intro x hx
    obtain ⟨a, haA, hax⟩ := hCA hx
    exact (injective_coordinateProjection_fin_two' I hax).symm ▸ haA
  have hpre_zero : volume (coordinateProjection I ⁻¹' C) = 0 :=
    hA _ ((measurable_coordinateProjection_fin_two I) hC) hpre_subset
  exact (measurePreserving_coordinateProjection_fin_two I).measure_preimage
    hC.nullMeasurableSet |>.symm.trans hpre_zero

lemma measurableSet_coordinateProjection_image_fin_two {A : Set (Space 2)}
    (hA : MeasurableSet A) (I : Fin 2 ↪ Fin 2) :
    MeasurableSet (coordinateProjection I '' A) := by
  rw [← coe_coordinateProjectionMeasurableEquiv]
  exact (coordinateProjectionMeasurableEquiv I).measurableSet_image.2 hA

lemma volume_coordinateProjection_image_fin_two {A : Set (Space 2)}
    (hA : MeasurableSet A) (I : Fin 2 ↪ Fin 2) :
    volume (coordinateProjection I '' A) = volume A := by
  have h := (measurePreserving_coordinateProjection_fin_two I).measure_preimage
    (s := coordinateProjection I '' A)
    (measurableSet_coordinateProjection_image_fin_two hA I).nullMeasurableSet
  rw [Set.preimage_image_eq _ (injective_coordinateProjection_fin_two' I)] at h
  exact h.symm

lemma lintegral_componentMultiplicity_fin_two_of_measurable {A : Set (Space 2)}
    (hA : MeasurableSet A) (I : Fin 2 ↪ Fin 2) :
    (∫⁻ y, componentMultiplicity A I y) = volume A := by
  have hfun : (fun y => componentMultiplicity A I y) =
      (coordinateProjection I '' A).indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext y
    exact componentMultiplicity_eq_indicator_of_injOn
      (injective_coordinateProjection_fin_two' I).injOn y
  rw [hfun]
  calc
    (∫⁻ y, (coordinateProjection I '' A).indicator (fun _ => (1 : ℝ≥0∞)) y) =
        volume (coordinateProjection I '' A) := by
      convert (lintegral_indicator_one (μ := (volume : Measure (Space 2)))
        (measurableSet_coordinateProjection_image_fin_two hA I)) using 1
    _ = volume A := volume_coordinateProjection_image_fin_two hA I

/-- The coordinate Crofton inequality in ambient dimension two holds for every
measurable set, with no rectifiability or boundedness assumption. -/
theorem coordinateComponentProjectionBound_fin_two_of_measurable
    {A : Set (Space 2)} (hA : MeasurableSet A) :
    H 2 2 A ≤ ∑ I : Fin 2 ↪ Fin 2, ∫⁻ y, componentMultiplicity A I y := by
  rw [H_card_eq_volume_proved]
  let I₀ : Fin 2 ↪ Fin 2 := Function.Embedding.refl (Fin 2)
  calc
    volume A = ∫⁻ y, componentMultiplicity A I₀ y :=
      (lintegral_componentMultiplicity_fin_two_of_measurable hA I₀).symm
    _ ≤ ∑ I : Fin 2 ↪ Fin 2, ∫⁻ y, componentMultiplicity A I y := by
      exact Finset.single_le_sum
        (f := fun I : Fin 2 ↪ Fin 2 => ∫⁻ y, componentMultiplicity A I y)
        (fun _ _ => bot_le) (Finset.mem_univ I₀)

/-! ### A concrete failure of multiplicity monotonicity -/

/-- The embedding selecting the first two of three coordinates. -/
def firstTwoCoordinates : Fin 2 ↪ Fin 3 := Fin.castAddEmb 1

/-- The point at height one on the third coordinate axis. -/
def lastCoordinatePoint : Space 3 := fun i => if i.1 = 2 then 1 else 0

/-- Two points in one fibre of `firstTwoCoordinates`. -/
def twoPointInFirstTwoFibre : Set (Space 3) := {0, lastCoordinatePoint}

/-- The entire fibre of `firstTwoCoordinates` over zero. -/
def firstTwoFibre : Set (Space 3) :=
  {x | coordinateProjection firstTwoCoordinates x = 0}

@[simp] lemma coordinateProjection_zero {n : ℕ} (I : Fin 2 ↪ Fin n) :
    coordinateProjection I 0 = 0 := rfl

@[simp] lemma coordinateProjection_lastCoordinatePoint :
    coordinateProjection firstTwoCoordinates lastCoordinatePoint = 0 := by
  funext k
  change (if (Fin.castAdd 1 k).1 = 2 then (1 : ℝ) else 0) = 0
  rw [if_neg]
  simp only [Fin.coe_castAdd]
  omega

lemma lastCoordinatePoint_ne_zero : lastCoordinatePoint ≠ (0 : Space 3) := by
  intro h
  have h2 := congrFun h ⟨2, by omega⟩
  norm_num [lastCoordinatePoint] at h2

lemma zero_mem_firstTwoFibre : (0 : Space 3) ∈ firstTwoFibre :=
  coordinateProjection_zero firstTwoCoordinates

lemma lastCoordinatePoint_mem_firstTwoFibre : lastCoordinatePoint ∈ firstTwoFibre :=
  coordinateProjection_lastCoordinatePoint

lemma twoPoint_subset_firstTwoFibre : twoPointInFirstTwoFibre ⊆ firstTwoFibre := by
  intro x hx
  simp only [twoPointInFirstTwoFibre, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact zero_mem_firstTwoFibre
  · exact lastCoordinatePoint_mem_firstTwoFibre

lemma convex_firstTwoFibre : Convex ℝ firstTwoFibre := by
  intro x hx z hz a b ha hb hab
  change coordinateProjection firstTwoCoordinates (a • x + b • z) = 0
  have hlin : coordinateProjection firstTwoCoordinates (a • x + b • z) =
      a • coordinateProjection firstTwoCoordinates x +
        b • coordinateProjection firstTwoCoordinates z := by
    funext k
    simp [coordinateProjection]
  rw [hlin]
  change coordinateProjection firstTwoCoordinates x = 0 at hx
  change coordinateProjection firstTwoCoordinates z = 0 at hz
  rw [hx, hz]
  simp

lemma isConnected_firstTwoFibre : IsConnected firstTwoFibre :=
  ⟨⟨0, zero_mem_firstTwoFibre⟩, convex_firstTwoFibre.isPreconnected⟩

lemma coordinateSlice_twoPointInFirstTwoFibre :
    coordinateSlice twoPointInFirstTwoFibre firstTwoCoordinates 0 =
      twoPointInFirstTwoFibre := by
  ext x
  constructor
  · exact fun hx => hx.1
  · intro hx
    exact ⟨hx, twoPoint_subset_firstTwoFibre hx⟩

lemma coordinateSlice_firstTwoFibre :
    coordinateSlice firstTwoFibre firstTwoCoordinates 0 = firstTwoFibre := by
  ext x
  exact ⟨fun hx => hx.1, fun hx => ⟨hx, hx⟩⟩

lemma componentMultiplicity_twoPointInFirstTwoFibre :
    componentMultiplicity twoPointInFirstTwoFibre firstTwoCoordinates 0 = 2 := by
  have hfin : (coordinateSlice twoPointInFirstTwoFibre firstTwoCoordinates 0).Finite := by
    rw [coordinateSlice_twoPointInFirstTwoFibre]
    exact (Set.finite_singleton lastCoordinatePoint).insert 0
  rw [componentMultiplicity_eq_encard_of_finite firstTwoCoordinates hfin,
    coordinateSlice_twoPointInFirstTwoFibre]
  unfold twoPointInFirstTwoFibre
  rw [Set.encard_pair (Ne.symm lastCoordinatePoint_ne_zero)]
  rfl

lemma componentMultiplicity_firstTwoFibre :
    componentMultiplicity firstTwoFibre firstTwoCoordinates 0 = 1 := by
  unfold componentMultiplicity
  rw [coordinateSlice_firstTwoFibre]
  letI : ConnectedSpace ↥firstTwoFibre := isConnected_iff_connectedSpace.mp
    isConnected_firstTwoFibre
  rw [ENat.card_eq_one_iff_unique.2 ⟨(nonempty_unique _).some⟩]
  rfl

/-- Component multiplicity is strictly nonmonotone under set inclusion.  This
is only a counterexample to the proposed monotone-exhaustion proof, not to the
Crofton inequality itself. -/
theorem componentMultiplicity_not_monotone_witness :
    twoPointInFirstTwoFibre ⊆ firstTwoFibre ∧
      componentMultiplicity firstTwoFibre firstTwoCoordinates 0 <
        componentMultiplicity twoPointInFirstTwoFibre firstTwoCoordinates 0 := by
  refine ⟨twoPoint_subset_firstTwoFibre, ?_⟩
  rw [componentMultiplicity_firstTwoFibre, componentMultiplicity_twoPointInFirstTwoFibre]
  norm_num

/-- Total coordinate component-multiplicity integral: the right-hand side of the
coordinate Crofton inequality. -/
def coordinateComponentMultiplicityTotal {n : ℕ} (A : Set (Space n)) : ℝ≥0∞ :=
  ∑ I : Fin 2 ↪ Fin n, ∫⁻ y, componentMultiplicity A I y

/-- Continuity from below for Hausdorff measure, stated at dimension two.  No
measurability of the sets is needed. -/
theorem H_iUnion_le_of_monotone {n : ℕ} {A : ℕ → Set (Space n)}
    (hA : Monotone A) {C : ℝ≥0∞} (hC : ∀ k, H n 2 (A k) ≤ C) :
    H n 2 (⋃ k, A k) ≤ C := by
  rw [hA.measure_iUnion]
  exact iSup_le hC

/-- Exact countable-increasing-union reduction for coordinate Crofton.  The
final hypothesis is the missing geometric comparison: component multiplicities
need not increase under set inclusion, since adding points can merge connected
components. -/
theorem coordinateComponentProjectionBound_iUnion_of_monotone {n : ℕ}
    {A : ℕ → Set (Space n)} (hA : Monotone A)
    (hpiece : ∀ k, H n 2 (A k) ≤ coordinateComponentMultiplicityTotal (A k))
    (hdom : ∀ k, coordinateComponentMultiplicityTotal (A k) ≤
      coordinateComponentMultiplicityTotal (⋃ k, A k)) :
    H n 2 (⋃ k, A k) ≤ coordinateComponentMultiplicityTotal (⋃ k, A k) := by
  apply H_iUnion_le_of_monotone hA
  exact fun k => (hpiece k).trans (hdom k)

#print axioms measurePreserving_coordinateProjection_fin_two
#print axioms measurable_subsets_null_coordinateProjection_fin_two
#print axioms lintegral_componentMultiplicity_fin_two_of_measurable
#print axioms coordinateComponentProjectionBound_fin_two_of_measurable
#print axioms componentMultiplicity_not_monotone_witness
#print axioms H_iUnion_le_of_monotone
#print axioms coordinateComponentProjectionBound_iUnion_of_monotone

end
end CountingOMinimal.CroftonFiniteness
