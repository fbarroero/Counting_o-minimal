/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: the unrestricted coordinate Crofton bound is FALSE — a Vitali-set obstruction

Paper context: §5, Proposition 5.6 and the reduction in `Section5/CroftonFiniteness.lean`.

`CroftonFiniteness.CoordinateComponentProjectionBound` was stated for every set that is
`IsJRectifiableModuloNull` at dimension 2.  **That proposition is false**, and this file proves it:

* `vitaliSquare` — a `ℚ²`-orbit selector in the unit square (a Vitali set);
* `vitaliSquare_isJRectifiableModuloNull` — it is rectifiable modulo null sets at 2.  Note *why* this
  is trivial: `IsJRectifiable A j` asks only for a **bounded** `B : Set (Space j)` and a Lipschitz
  `f` with `f '' B = A`, with no measurability of `B` — so *every* bounded set is `IsJRectifiable`
  in its own dimension (`isJRectifiable_of_isBounded`).  Definition 5.5 has the same weakness in the
  paper; `IsHJRctifiable` (which adds `H^j A ≠ ⊤`) is the meaningful notion;
* `H_vitaliSquare_ne_zero` — `H 2 2 vitaliSquare ≠ 0`, since `H 2 2 = volume` in the plane;
* `componentMultiplicity_vitaliSquare`, `lintegral_componentMultiplicity_vitaliSquare`,
  `coordinateMultiplicitySum_vitaliSquare` — yet each coordinate fibre is a singleton or empty, and
  every measurable subset of each projection is null, so **both** multiplicity integrals vanish;
* `not_coordinateComponentProjectionBound` — hence the unrestricted inequality fails.

Consequence: the inequality must be restricted to **definable** sets, which is not a convenience but
an essential hypothesis (definable sets are measurable, so a null set cannot hide in them).  The
repaired forms are in `Extras/Supplements/Section5/MinimalCrofton.lean`: the bounded-definable form and the
graph-cell-only form, both of which do imply Proposition 5.6 at `d = 2`.

Provenance: swarm `smxfw6llt`, member m5; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.CroftonFiniteness

namespace CountingOMinimal.CroftonCounterexample

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory Pointwise Topology

noncomputable section

/-- A point of the rational vector subspace `ℚ² ⊆ Space 2`. -/
def rationalPoint (q : Fin 2 → ℚ) : Space 2 := fun i => q i

/-- Equality modulo rational vectors, restricted to the closed unit square. -/
def squareRationalSetoid : Setoid (Icc (0 : Space 2) 1) where
  r x y := ∃ q : Fin 2 → ℚ, (x : Space 2) - y = rationalPoint q
  iseqv := by
    constructor
    · intro x
      exact ⟨0, by ext i; simp [rationalPoint]⟩
    · rintro x y ⟨q, hq⟩
      refine ⟨-q, funext fun i => ?_⟩
      have hi := congrFun hq i
      change (x : Space 2) i - (y : Space 2) i = (q i : ℝ) at hi
      change (y : Space 2) i - (x : Space 2) i = -(q i : ℝ)
      linarith
    · rintro x y z ⟨q, hq⟩ ⟨r, hr⟩
      refine ⟨q + r, funext fun i => ?_⟩
      have hqi := congrFun hq i
      have hri := congrFun hr i
      change (x : Space 2) i - (y : Space 2) i = (q i : ℝ) at hqi
      change (y : Space 2) i - (z : Space 2) i = (r i : ℝ) at hri
      change (x : Space 2) i - (z : Space 2) i = ((q i : ℝ) + (r i : ℝ))
      linarith

/-- One representative from every rational-vector orbit in the unit square. -/
def vitaliSquare : Set (Space 2) :=
  range (fun c : Quotient squareRationalSetoid => (c.out : Space 2))

lemma vitaliSquare_subset_unitSquare : vitaliSquare ⊆ Icc (0 : Space 2) 1 := by
  rintro x ⟨c, rfl⟩
  exact c.out.property

lemma eq_of_mem_vitaliSquare {x y : Space 2} (hx : x ∈ vitaliSquare)
    (hy : y ∈ vitaliSquare) {q : Fin 2 → ℚ} (h : x - y = rationalPoint q) : x = y := by
  rcases hx with ⟨c, rfl⟩
  rcases hy with ⟨d, rfl⟩
  have hrel : squareRationalSetoid.r c.out d.out := ⟨q, h⟩
  have hcd : c = d := calc
    c = ⟦c.out⟧ := c.out_eq.symm
    _ = ⟦d.out⟧ := Quotient.sound hrel
    _ = d := d.out_eq
  exact congrArg (fun e : Quotient squareRationalSetoid => (e.out : Space 2)) hcd

lemma unitSquare_subset_rationalTranslates :
    Icc (0 : Space 2) 1 ⊆
      ⋃ q : Fin 2 → ℚ, (fun x : Space 2 => x + rationalPoint q) ⁻¹' vitaliSquare := by
  intro x hx
  let xi : Icc (0 : Space 2) 1 := ⟨x, hx⟩
  let c : Quotient squareRationalSetoid := ⟦xi⟧
  have hrel : squareRationalSetoid.r c.out xi := Quotient.exact c.out_eq
  rcases hrel with ⟨q, hq⟩
  refine mem_iUnion.2 ⟨q, ?_⟩
  change x + rationalPoint q ∈ vitaliSquare
  refine ⟨c, ?_⟩
  change (c.out : Space 2) = x + rationalPoint q
  rw [← hq]
  abel

lemma vitaliSquare_volume_ne_zero : volume vitaliSquare ≠ 0 := by
  intro hzero
  have htrans : ∀ q : Fin 2 → ℚ,
      volume ((fun x : Space 2 => x + rationalPoint q) ⁻¹' vitaliSquare) = 0 := by
    intro q
    exact (measure_add_right_null volume (rationalPoint q)).2 hzero
  have hunion : volume
      (⋃ q : Fin 2 → ℚ, (fun x : Space 2 => x + rationalPoint q) ⁻¹' vitaliSquare) = 0 :=
    measure_iUnion_null htrans
  have hcube : volume (Icc (0 : Space 2) 1) = 0 :=
    measure_mono_null unitSquare_subset_rationalTranslates hunion
  rw [Real.volume_Icc_pi] at hcube
  simp at hcube

/-- Every measurable subset of the selector is null (Steinhaus' theorem). -/
lemma volume_eq_zero_of_measurable_subset_vitaliSquare {B : Set (Space 2)}
    (hB : MeasurableSet B) (hsub : B ⊆ vitaliSquare) : volume B = 0 := by
  by_contra hne
  have hpos : 0 < volume B := pos_iff_ne_zero.2 hne
  have hnhds : B - B ∈ 𝓝 (0 : Space 2) :=
    Measure.sub_mem_nhds_zero_of_addHaar_pos volume B hB hpos
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  obtain ⟨r, hr0, hrε⟩ := exists_rat_btwn hε
  have hmem : rationalPoint (fun _ => r) ∈ B - B := by
    apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    change dist (r : ℝ) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_pos hr0]
    exact hrε
  obtain ⟨x, hx, y, hy, hxy⟩ := Set.mem_sub.1 hmem
  have heq : x = y := eq_of_mem_vitaliSquare (hsub hx) (hsub hy) hxy
  rw [heq, sub_self] at hxy
  have hr : (r : ℝ) = 0 := by
    have hi := congrFun hxy 0
    simpa [rationalPoint] using hi.symm
  exact hr0.ne' hr

/-- A set all of whose measurable subsets are null has zero lower indicator integral,
although its outer measure can be positive. -/
lemma lintegral_indicator_one_eq_zero_of_measurable_subset_null {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {A : Set α}
    (hA : ∀ B : Set α, MeasurableSet B → B ⊆ A → μ B = 0) :
    (∫⁻ x, A.indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ) = 0 := by
  obtain ⟨g, hgm, hgle, hintegral⟩ := exists_measurable_le_lintegral_eq μ
    (A.indicator (fun _ => (1 : ℝ≥0∞)))
  have hgsub : Function.support g ⊆ A := by
    intro x hx
    by_contra hxA
    have hle := hgle x
    rw [Set.indicator_of_notMem hxA] at hle
    exact hx (bot_unique hle)
  have hgsupport : μ (Function.support g) = 0 :=
    hA _ (measurableSet_support hgm) hgsub
  rw [hintegral, (lintegral_eq_zero_iff hgm).2]
  simpa only [Filter.EventuallyEq, Pi.zero_apply, ae_iff, Function.support] using hgsupport

lemma lintegral_vitaliSquare_indicator :
    (∫⁻ x, vitaliSquare.indicator (fun _ => (1 : ℝ≥0∞)) x ∂volume) = 0 :=
  lintegral_indicator_one_eq_zero_of_measurable_subset_null
    (fun _ hB hsub => volume_eq_zero_of_measurable_subset_vitaliSquare hB hsub)

#print axioms vitaliSquare_volume_ne_zero
#print axioms volume_eq_zero_of_measurable_subset_vitaliSquare
#print axioms lintegral_vitaliSquare_indicator

end

end CountingOMinimal.CroftonCounterexample

namespace CountingOMinimal.CroftonCounterexample

open CroftonFiniteness
open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory Pointwise Topology

noncomputable section

/-- A self-embedding of `Fin 2` is a coordinate permutation. -/
def coordinateIndexEquiv (I : Fin 2 ↪ Fin 2) : Fin 2 ≃ Fin 2 :=
  Equiv.ofBijective I (Finite.injective_iff_bijective.1 I.injective)

/-- The measurable coordinate permutation associated to an ordered pair of coordinates. -/
def coordinatePermutation (I : Fin 2 ↪ Fin 2) : Space 2 ≃ᵐ Space 2 :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => ℝ) (coordinateIndexEquiv I)).symm

lemma coe_coordinatePermutation (I : Fin 2 ↪ Fin 2) :
    ⇑(coordinatePermutation I) = coordinateProjection I := by
  funext x i
  change x (coordinateIndexEquiv I i) = x (I i)
  rfl

lemma coordinatePermutation_measurePreserving (I : Fin 2 ↪ Fin 2) :
    MeasurePreserving (coordinatePermutation I) volume volume := by
  exact (volume_measurePreserving_piCongrLeft (fun _ : Fin 2 => ℝ)
    (coordinateIndexEquiv I)).symm

lemma coordinateProjection_injective (I : Fin 2 ↪ Fin 2) :
    Injective (coordinateProjection I) := by
  intro x z hxz
  funext i
  obtain ⟨k, rfl⟩ := Finite.surjective_of_injective I.injective i
  exact congrFun hxz k

lemma coordinateProjection_surjective (I : Fin 2 ↪ Fin 2) :
    Surjective (coordinateProjection I) := by
  rw [← coe_coordinatePermutation]
  exact (coordinatePermutation I).surjective

/-- The exact `H²` normalization on `Space 2`, proved from the landed definitions. -/
lemma H_two_two_eq_volume (A : Set (Space 2)) : H 2 2 A = volume A := by
  rw [H_apply]
  have hvol : (Measure.euclideanHausdorffMeasure 2 :
      Measure (EuclideanSpace ℝ (Fin 2))) = volume := by
    simpa using (InnerProductSpace.euclideanHausdorffMeasure_eq_volume
      (V := EuclideanSpace ℝ (Fin 2)))
  rw [hvol]
  let e := MeasurableEquiv.toLp 2 (Space 2)
  change volume (e '' A) = volume A
  have himage : e '' A = e.symm ⁻¹' A := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      change e.symm (e x) ∈ A
      simpa using hx
    · intro hz
      exact ⟨e.symm z, hz, e.apply_symm_apply z⟩
  rw [himage, ← MeasurableEquiv.map_apply]
  exact congrArg (fun μ : Measure (Space 2) => μ A)
    (PiLp.volume_preserving_ofLp (Fin 2)).map_eq

lemma isBounded_vitaliSquare : IsBounded vitaliSquare :=
  (Metric.isBounded_Icc (0 : Space 2) 1).subset vitaliSquare_subset_unitSquare

lemma vitaliSquare_isJRectifiableModuloNull : IsJRectifiableModuloNull vitaliSquare 2 :=
  (isJRectifiable_of_isBounded isBounded_vitaliSquare).isHJRctifiable.isJRectifiableModuloNull

lemma H_vitaliSquare_ne_zero : H 2 2 vitaliSquare ≠ 0 := by
  rw [H_two_two_eq_volume]
  exact vitaliSquare_volume_ne_zero

/-- For `n = 2`, every coordinate fibre is a singleton or empty. -/
lemma componentMultiplicity_vitaliSquare (I : Fin 2 ↪ Fin 2) (y : Space 2) :
    componentMultiplicity vitaliSquare I y =
      (coordinateProjection I '' vitaliSquare).indicator (fun _ => (1 : ℝ≥0∞)) y := by
  classical
  by_cases hy : y ∈ coordinateProjection I '' vitaliSquare
  · obtain ⟨x, hx, rfl⟩ := hy
    have hslice : coordinateSlice vitaliSquare I (coordinateProjection I x) = {x} := by
      ext z
      constructor
      · rintro ⟨hzV, hzx⟩
        have hz : z = x := coordinateProjection_injective I hzx
        simpa [hz]
      · intro hz
        rw [mem_singleton_iff] at hz
        subst z
        exact ⟨hx, rfl⟩
    have hfin : (coordinateSlice vitaliSquare I (coordinateProjection I x)).Finite := by
      rw [hslice]
      exact finite_singleton x
    have hmem : coordinateProjection I x ∈ coordinateProjection I '' vitaliSquare :=
      ⟨x, hx, rfl⟩
    rw [Set.indicator_of_mem hmem]
    rw [componentMultiplicity_eq_encard_of_finite I hfin, hslice]
    simp
  · rw [componentMultiplicity_eq_zero_of_notMem I hy, Set.indicator_of_notMem hy]

/-- Every measurable subset of a coordinate image of the selector is null. -/
lemma volume_eq_zero_of_measurable_subset_coordinateImage (I : Fin 2 ↪ Fin 2)
    {C : Set (Space 2)} (hC : MeasurableSet C)
    (hsub : C ⊆ coordinateProjection I '' vitaliSquare) : volume C = 0 := by
  rw [← coe_coordinatePermutation] at hsub
  let e := coordinatePermutation I
  have hpre : e ⁻¹' C ⊆ vitaliSquare := by
    intro x hx
    obtain ⟨a, ha, hax⟩ := hsub hx
    have hax' : e a = e x := hax
    have ha' : a = x := e.injective hax'
    rwa [← ha']
  have hz : volume (e ⁻¹' C) = 0 :=
    volume_eq_zero_of_measurable_subset_vitaliSquare (e.measurable hC) hpre
  have hm := (coordinatePermutation_measurePreserving I).measure_preimage
    hC.nullMeasurableSet
  change volume (e ⁻¹' C) = volume C at hm
  rw [hm] at hz
  exact hz

lemma lintegral_componentMultiplicity_vitaliSquare (I : Fin 2 ↪ Fin 2) :
    (∫⁻ y, componentMultiplicity vitaliSquare I y ∂volume) = 0 := by
  simp_rw [componentMultiplicity_vitaliSquare I]
  exact lintegral_indicator_one_eq_zero_of_measurable_subset_null
    (fun _ hC hsub => volume_eq_zero_of_measurable_subset_coordinateImage I hC hsub)

lemma coordinateMultiplicitySum_vitaliSquare :
    (∑ I : Fin 2 ↪ Fin 2, ∫⁻ y, componentMultiplicity vitaliSquare I y) = 0 := by
  simp [lintegral_componentMultiplicity_vitaliSquare]

/-- **The stated coordinate Crofton bound is false.**  The counterexample is a single
bounded `IsJRectifiable` planar set (hence also rectifiable modulo null and of finite `H²`). -/
theorem not_coordinateComponentProjectionBound : ¬ CoordinateComponentProjectionBound := by
  intro hcrofton
  have hle := hcrofton vitaliSquare vitaliSquare_isJRectifiableModuloNull
  rw [coordinateMultiplicitySum_vitaliSquare] at hle
  exact H_vitaliSquare_ne_zero (nonpos_iff_eq_zero.1 hle)

#print axioms coe_coordinatePermutation
#print axioms coordinatePermutation_measurePreserving
#print axioms H_two_two_eq_volume
#print axioms vitaliSquare_isJRectifiableModuloNull
#print axioms H_vitaliSquare_ne_zero
#print axioms componentMultiplicity_vitaliSquare
#print axioms lintegral_componentMultiplicity_vitaliSquare
#print axioms coordinateMultiplicitySum_vitaliSquare
#print axioms not_coordinateComponentProjectionBound

end

end CountingOMinimal.CroftonCounterexample

namespace CountingOMinimal.CroftonCounterexample

open CroftonFiniteness
open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory Pointwise Topology

noncomputable section

lemma vitaliSquare_isJRectifiable : IsJRectifiable vitaliSquare 2 :=
  isJRectifiable_of_isBounded isBounded_vitaliSquare

/-- The counterexample satisfies the full, finite-measure rectifiability hypothesis too. -/
lemma vitaliSquare_isHJRctifiable : IsHJRctifiable vitaliSquare 2 :=
  vitaliSquare_isJRectifiable.isHJRctifiable

/-- In ambient dimension two all coordinate projections are permutations, hence all
nonempty coordinate fibres are singletons. -/
lemma componentMultiplicity_eq_projection_indicator (A : Set (Space 2))
    (I : Fin 2 ↪ Fin 2) (y : Space 2) :
    componentMultiplicity A I y =
      (coordinateProjection I '' A).indicator (fun _ => (1 : ℝ≥0∞)) y := by
  classical
  by_cases hy : y ∈ coordinateProjection I '' A
  · obtain ⟨x, hx, rfl⟩ := hy
    have hslice : coordinateSlice A I (coordinateProjection I x) = {x} := by
      ext z
      constructor
      · rintro ⟨hzA, hzx⟩
        have hz : z = x := coordinateProjection_injective I hzx
        simpa [hz]
      · intro hz
        rw [mem_singleton_iff] at hz
        subst z
        exact ⟨hx, rfl⟩
    have hfin : (coordinateSlice A I (coordinateProjection I x)).Finite := by
      rw [hslice]
      exact finite_singleton x
    have hmem : coordinateProjection I x ∈ coordinateProjection I '' A := ⟨x, hx, rfl⟩
    rw [Set.indicator_of_mem hmem]
    rw [componentMultiplicity_eq_encard_of_finite I hfin, hslice]
    simp
  · rw [componentMultiplicity_eq_zero_of_notMem I hy, Set.indicator_of_notMem hy]

/-- The measurability defect is exactly visible on the multiplicity maps in dimension two. -/
lemma aemeasurable_componentMultiplicity_iff (A : Set (Space 2)) (I : Fin 2 ↪ Fin 2) :
    AEMeasurable (componentMultiplicity A I) volume ↔
      NullMeasurableSet (coordinateProjection I '' A) volume := by
  have hfun : componentMultiplicity A I =
      (coordinateProjection I '' A).indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext y
    exact componentMultiplicity_eq_projection_indicator A I y
  rw [hfun]
  exact aemeasurable_indicator_const_iff 1

lemma coordinateProjection_image_eq_symm_preimage (I : Fin 2 ↪ Fin 2)
    (A : Set (Space 2)) :
    coordinateProjection I '' A = (coordinatePermutation I).symm ⁻¹' A := by
  rw [← coe_coordinatePermutation]
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    change (coordinatePermutation I).symm (coordinatePermutation I x) ∈ A
    simpa using hx
  · intro hz
    exact ⟨(coordinatePermutation I).symm z, hz,
      (coordinatePermutation I).apply_symm_apply z⟩

lemma nullMeasurableSet_coordinateProjection_image {A : Set (Space 2)}
    (hA : NullMeasurableSet A volume) (I : Fin 2 ↪ Fin 2) :
    NullMeasurableSet (coordinateProjection I '' A) volume := by
  rw [coordinateProjection_image_eq_symm_preimage]
  exact hA.preimage (coordinatePermutation_measurePreserving I).symm.quasiMeasurePreserving

lemma volume_coordinateProjection_image {A : Set (Space 2)}
    (hA : NullMeasurableSet A volume) (I : Fin 2 ↪ Fin 2) :
    volume (coordinateProjection I '' A) = volume A := by
  rw [coordinateProjection_image_eq_symm_preimage]
  exact (coordinatePermutation_measurePreserving I).symm.measure_preimage hA

lemma lintegral_componentMultiplicity_of_nullMeasurableSet {A : Set (Space 2)}
    (hA : NullMeasurableSet A volume) (I : Fin 2 ↪ Fin 2) :
    (∫⁻ y, componentMultiplicity A I y ∂volume) = volume A := by
  simp_rw [componentMultiplicity_eq_projection_indicator A I]
  rw [lintegral_indicator_const₀ (nullMeasurableSet_coordinateProjection_image hA I) 1, one_mul]
  exact volume_coordinateProjection_image hA I

/-- **Repaired planar form.**  Null-measurability repairs the lower-integral defect.
No rectifiability or finiteness hypothesis is needed in this codimension-zero case. -/
theorem coordinateComponentProjectionBound_dimension_two_of_nullMeasurableSet
    {A : Set (Space 2)} (hA : NullMeasurableSet A volume) :
    H 2 2 A ≤ ∑ I : Fin 2 ↪ Fin 2, ∫⁻ y, componentMultiplicity A I y := by
  have heach : ∀ I : Fin 2 ↪ Fin 2,
      (∫⁻ y, componentMultiplicity A I y ∂volume) = volume A :=
    lintegral_componentMultiplicity_of_nullMeasurableSet hA
  rw [H_two_two_eq_volume]
  calc
    volume A ≤ 2 * volume A := by rw [two_mul]; exact le_add_self
    _ = ∑ I : Fin 2 ↪ Fin 2, ∫⁻ y, componentMultiplicity A I y := by
      simp_rw [heach]
      simp [Fintype.card_embedding_eq, two_mul]

#print axioms vitaliSquare_isJRectifiable
#print axioms vitaliSquare_isHJRctifiable
#print axioms aemeasurable_componentMultiplicity_iff
#print axioms lintegral_componentMultiplicity_of_nullMeasurableSet
#print axioms coordinateComponentProjectionBound_dimension_two_of_nullMeasurableSet

end

end CountingOMinimal.CroftonCounterexample

namespace CountingOMinimal.CroftonCounterexample

open CroftonFiniteness
open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory Pointwise Topology

/-- Uniformly bounded multiplicities do not prevent the counterexample: in fact every
coordinate multiplicity of the bad square is at most one, and all the integrals vanish. -/
lemma componentMultiplicity_vitaliSquare_le_one (I : Fin 2 ↪ Fin 2) (y : Space 2) :
    componentMultiplicity vitaliSquare I y ≤ 1 := by
  rw [componentMultiplicity_vitaliSquare]
  by_cases hy : y ∈ coordinateProjection I '' vitaliSquare <;> simp [hy]

#print axioms componentMultiplicity_vitaliSquare_le_one

end CountingOMinimal.CroftonCounterexample
