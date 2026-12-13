/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: the Banach-indicatrix (change-of-variables with multiplicity) formula, and its use

Paper context: §5, Proposition 5.6; Theorem 5.7 (Federer 3.2.27); the coordinate Crofton route of
`Section5/DefinableCrofton.lean` and `Extras/Supplements/Section5/CroftonCodimZero.lean`.

**The analytic heart.**  `lintegral_abs_det_fderiv_eq_lintegral_card_fiber`: for any finite-dimensional
real normed space `E` with an additive Haar measure `μ`, an open set `s` and a `C¹` self-map `f`,

`∫⁻ x in s, |det (fderiv f x)| = ∫⁻ y, ENat.card {x ∈ s | f x = y}`

— the integral of the absolute Jacobian equals the integral of the *ordinary cardinality* of the
fibres (the Banach indicatrix), with no boundedness or finiteness hypothesis (both sides are `ℝ≥0∞`).
The proof partitions the regular locus into countably many measurable disjoint pieces on which `f` is
injective, uses the injective change-of-variables formula on each, and sums.

Consequences proved here:

* `lintegral_pointMultiplicity_image_le_jacobian` — for a `C¹` map `F : Space 2 → Space n` on an open
  `B` and a coordinate projection `I`: `∫ pointMultiplicity (F '' B) I ≤ ∫_B |det (proj_I ∘ F)|`;
* `H_le_pointMultiplicitySum_of_contDiffOn_of_injOn_of_jacobian_bound` — from the **sum-of-minors
  majorant** `H n 2 (F '' B) ≤ Σ_I ∫_B |det (proj_I ∘ F)|` and injectivity of `F` on `B`, one gets the
  ordinary point-multiplicity Crofton inequality for `F '' B`;
* `pointMultiplicity_iUnion`, `H_le_pointMultiplicitySum_iUnion` — point multiplicity is *additive*
  over pairwise-disjoint unions (unlike the component multiplicity, which is not monotone — see
  `Extras/Supplements/Section5/CroftonCodimZero.lean`), so disjoint assembly is legitimate.

So the Crofton route is now reduced to the sum-of-minors majorant for `C¹` maps out of a planar
domain — the standard form of the upper area inequality — plus disjointness in the assembly.

Provenance: swarm `smxg1v05h`, member m6; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.DefinableCrofton
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

namespace CountingOMinimal.CroftonFiniteness

open MeasureTheory Set Function Filter Topology
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- For pairwise-disjoint pieces on each of which `f` is injective, counting the
images with multiplicity is exactly counting points in the fibre of their union. -/
lemma tsum_indicator_image_eq_card_fiber {ι α β : Type*} [Countable ι]
    (r : ι → Set α) (f : α → β) (hdisj : Pairwise (Disjoint on r))
    (hinj : ∀ i, InjOn f (r i)) (y : β) :
    ∑' i, (f '' r i).indicator 1 y =
      (ENat.card {x : α | x ∈ (⋃ i, r i) ∧ f x = y} : ℝ≥0∞) := by
  classical
  let active : Set ι := {i | y ∈ f '' r i}
  let Fiber : Set α := {x | x ∈ (⋃ i, r i) ∧ f x = y}
  have hex (i : active) : ∃ x, x ∈ r i.1 ∧ f x = y := i.2
  let xOf : active → α := fun i => Classical.choose (hex i)
  have hxOf (i : active) : xOf i ∈ r i.1 ∧ f (xOf i) = y :=
    Classical.choose_spec (hex i)
  let F : active → Fiber := fun i =>
    ⟨xOf i, mem_iUnion.2 ⟨i.1, (hxOf i).1⟩, (hxOf i).2⟩
  have hFinj : Injective F := by
    intro i j hij
    have heq : xOf i = xOf j := congrArg Subtype.val hij
    apply Subtype.ext
    by_contra hne
    have hd : Disjoint (r i.1) (r j.1) := hdisj hne
    exact Set.disjoint_left.1 hd (hxOf i).1 (heq ▸ (hxOf j).1)
  have hFsurj : Surjective F := by
    rintro ⟨x, hxU, hxy⟩
    obtain ⟨i, hxi⟩ := mem_iUnion.1 hxU
    have hi : i ∈ active := ⟨x, hxi, hxy⟩
    let i' : active := ⟨i, hi⟩
    refine ⟨i', ?_⟩
    apply Subtype.ext
    exact hinj i (hxOf i').1 hxi ((hxOf i').2.trans hxy.symm)
  let e : active ≃ Fiber := Equiv.ofBijective F ⟨hFinj, hFsurj⟩
  have hind : (fun i => (f '' r i).indicator (fun _ => (1 : ℝ≥0∞)) y) =
      active.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext i
    by_cases hi : y ∈ f '' r i
    · have hi' : i ∈ active := hi
      simp [Set.indicator_of_mem hi, Set.indicator_of_mem hi']
    · have hi' : i ∉ active := hi
      simp [Set.indicator_of_notMem hi, Set.indicator_of_notMem hi']
  change ∑' i, (fun i => (f '' r i).indicator (fun _ => (1 : ℝ≥0∞)) y) i = _
  rw [hind, ← tsum_subtype, ENNReal.tsum_one]
  exact congrArg (fun N : ENat => (N : ℝ≥0∞)) (ENat.card_congr e)

/-- The regular locus of a `C¹` self-map has a countable measurable partition
on whose pieces the map is injective. -/
lemma exists_disjoint_injective_partition_regular {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {s : Set E} {f : E → E} (hs : IsOpen s) (hf : ContDiffOn ℝ 1 f s) :
    ∃ r : ℕ → Set E,
      (∀ n, MeasurableSet (r n)) ∧ Pairwise (Disjoint on r) ∧
      (∀ n, InjOn f (r n)) ∧ (∀ n, r n ⊆ {x | x ∈ s ∧ (fderiv ℝ f x).det ≠ 0}) ∧
      (⋃ n, r n) = {x | x ∈ s ∧ (fderiv ℝ f x).det ≠ 0} := by
  classical
  let R : Set E := {x | x ∈ s ∧ (fderiv ℝ f x).det ≠ 0}
  have hderiv : ContinuousOn (fderiv ℝ f) s :=
    hf.continuousOn_fderiv_of_isOpen hs le_rfl
  have hdet : ContinuousOn (fun x => (fderiv ℝ f x).det) s :=
    ContinuousLinearMap.continuous_det.comp_continuousOn hderiv
  have hRopen : IsOpen R := hdet.isOpen_inter_preimage hs isOpen_ne
  rcases R.eq_empty_or_nonempty with hR | hRne
  · refine ⟨fun _ => ∅, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun n => MeasurableSet.empty
    · intro i j hij
      simp
    · exact fun n => by simp
    · exact fun n => by simp
    · change (⋃ _ : ℕ, (∅ : Set E)) = R
      rw [hR]
      simp
  have hlocal : ∀ x : R, ∃ U : Set E,
      IsOpen U ∧ x.1 ∈ U ∧ U ⊆ R ∧ InjOn f U := by
    intro x
    have hfx : ContDiffAt ℝ 1 f x.1 := hf.contDiffAt (hs.mem_nhds x.2.1)
    let e : E ≃L[ℝ] E := (fderiv ℝ f x.1).toContinuousLinearEquivOfDetNeZero x.2.2
    have hder : HasFDerivAt f (e : E →L[ℝ] E) x.1 := by
      simpa [e] using (hfx.differentiableAt one_ne_zero).hasFDerivAt
    let u : OpenPartialHomeomorph E E := hfx.toOpenPartialHomeomorph f hder one_ne_zero
    refine ⟨u.source ∩ R, u.open_source.inter hRopen,
      ⟨hfx.mem_toOpenPartialHomeomorph_source hder one_ne_zero, x.2⟩,
      inter_subset_right, ?_⟩
    intro a ha b hb hab
    exact u.injOn ha.1 hb.1 hab
  choose U hUopen hxU hUR hUinj using hlocal
  have hUunion : (⋃ x, U x) = R := by
    apply Subset.antisymm
    · exact iUnion_subset hUR
    · intro x hx
      exact mem_iUnion.2 ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  obtain ⟨T, hTc, hTunion⟩ := TopologicalSpace.isOpen_iUnion_countable U hUopen
  have hTne : T.Nonempty := by
    obtain ⟨x, hxR⟩ := hRne
    have hx : x ∈ ⋃ i ∈ T, U i := by rw [hTunion, hUunion]; exact hxR
    obtain ⟨i, hiT, hxi⟩ := mem_iUnion₂.1 hx
    exact ⟨i, hiT⟩
  obtain ⟨g, hg⟩ := hTc.exists_eq_range hTne
  let V : ℕ → Set E := fun n => U (g n)
  have hVunion : (⋃ n, V n) = R := by
    rw [← hUunion, ← hTunion]
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.1 hx
      exact mem_iUnion₂.2 ⟨g n, hg.symm ▸ mem_range_self n, hn⟩
    · intro hx
      obtain ⟨i, hiT, hxi⟩ := mem_iUnion₂.1 hx
      obtain ⟨n, rfl⟩ := hg ▸ hiT
      exact mem_iUnion.2 ⟨n, hxi⟩
  refine ⟨disjointed V,
    MeasurableSet.disjointed (fun n => (hUopen (g n)).measurableSet),
    disjoint_disjointed V, ?_, ?_, ?_⟩
  · intro n
    exact (hUinj (g n)).mono (disjointed_subset V n)
  · intro n
    exact (disjointed_subset V n).trans (hUR (g n))
  · exact iUnion_disjointed.trans hVunion

/-- On the regular locus, the Jacobian integral is the integral of ordinary
point multiplicity.  No boundedness or finite-measure hypothesis is needed. -/
theorem lintegral_abs_det_fderiv_regular_eq_lintegral_card_fiber {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {s : Set E} {f : E → E} (hs : IsOpen s) (hf : ContDiffOn ℝ 1 f s) :
    (∫⁻ x in {x | x ∈ s ∧ (fderiv ℝ f x).det ≠ 0},
        ENNReal.ofReal |(fderiv ℝ f x).det| ∂μ) =
      ∫⁻ y, (ENat.card {x : E |
        x ∈ {x | x ∈ s ∧ (fderiv ℝ f x).det ≠ 0} ∧ f x = y} : ℝ≥0∞) ∂μ := by
  classical
  let R : Set E := {x | x ∈ s ∧ (fderiv ℝ f x).det ≠ 0}
  let J : E → ℝ≥0∞ := fun x => ENNReal.ofReal |(fderiv ℝ f x).det|
  obtain ⟨r, hrmeas, hrdisj, hrinj, hrsub, hrunion⟩ :=
    exists_disjoint_injective_partition_regular hs hf
  have hrunion' : (⋃ n, r n) = R := hrunion
  have hdiff (x : E) (hx : x ∈ R) : HasFDerivAt f (fderiv ℝ f x) x :=
    ((hf.contDiffAt (hs.mem_nhds hx.1)).differentiableAt one_ne_zero).hasFDerivAt
  have hwithin (n : ℕ) (x : E) (hx : x ∈ r n) :
      HasFDerivWithinAt f (fderiv ℝ f x) (r n) x :=
    (hdiff x (hrsub n hx)).hasFDerivWithinAt
  have himage (n : ℕ) : MeasurableSet (f '' r n) :=
    measurable_image_of_fderivWithin (hrmeas n) (hwithin n) (hrinj n)
  change (∫⁻ x in R, J x ∂μ) = _
  calc
    (∫⁻ x in R, J x ∂μ) = ∑' n, ∫⁻ x in r n, J x ∂μ := by
      rw [← hrunion']
      exact lintegral_iUnion hrmeas hrdisj J
    _ = ∑' n, μ (f '' r n) := by
      apply tsum_congr
      intro n
      exact lintegral_abs_det_fderiv_eq_addHaar_image μ (hrmeas n) (hwithin n) (hrinj n)
    _ = ∑' n, ∫⁻ y, (f '' r n).indicator 1 y ∂μ := by
      apply tsum_congr
      intro n
      exact (lintegral_indicator_one (himage n)).symm
    _ = ∫⁻ y, ∑' n, (f '' r n).indicator 1 y ∂μ := by
      rw [lintegral_tsum]
      exact fun n => (measurable_const.indicator (himage n)).aemeasurable
    _ = ∫⁻ y, (ENat.card {x : E | x ∈ R ∧ f x = y} : ℝ≥0∞) ∂μ := by
      apply lintegral_congr
      intro y
      rw [← hrunion']
      exact tsum_indicator_image_eq_card_fiber r f hrdisj hrinj y

/-- **Banach-indicatrix Jacobian formula.**  For a `C¹` self-map on an open set,
the integral of the absolute Jacobian determinant equals the integral of the
ordinary (not component-regularized) cardinality of its fibres. -/
theorem lintegral_abs_det_fderiv_eq_lintegral_card_fiber {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {s : Set E} {f : E → E} (hs : IsOpen s) (hf : ContDiffOn ℝ 1 f s) :
    (∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ f x).det| ∂μ) =
      ∫⁻ y, (ENat.card {x : E | x ∈ s ∧ f x = y} : ℝ≥0∞) ∂μ := by
  classical
  let R : Set E := {x | x ∈ s ∧ (fderiv ℝ f x).det ≠ 0}
  let Z : Set E := s \ R
  let J : E → ℝ≥0∞ := fun x => ENNReal.ofReal |(fderiv ℝ f x).det|
  have hRs : R ⊆ s := fun x hx => hx.1
  have hRmeas : MeasurableSet R := by
    have hderiv : ContinuousOn (fderiv ℝ f) s :=
      hf.continuousOn_fderiv_of_isOpen hs le_rfl
    exact ((ContinuousLinearMap.continuous_det.comp_continuousOn
      hderiv).isOpen_inter_preimage hs isOpen_ne).measurableSet
  have hZmeas : MeasurableSet Z := hs.measurableSet.diff hRmeas
  have hZdet (x : E) (hx : x ∈ Z) : (fderiv ℝ f x).det = 0 := by
    by_contra hne
    exact hx.2 ⟨hx.1, hne⟩
  have hZint : (∫⁻ x in Z, J x ∂μ) = 0 := by
    have hzero : (∫⁻ x in Z, J x ∂μ) = ∫⁻ _x in Z, (0 : ℝ≥0∞) ∂μ := by
      apply setLIntegral_congr_fun hZmeas
      intro x hx
      simp [J, hZdet x hx]
    simpa using hzero
  have hZimage : μ (f '' Z) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
    · intro x hx
      exact (((hf.contDiffAt (hs.mem_nhds hx.1)).differentiableAt
        one_ne_zero).hasFDerivAt.hasFDerivWithinAt).mono sdiff_subset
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
      exact lintegral_union hZmeas disjoint_sdiff_right
    _ = ∫⁻ x in R, J x ∂μ := by rw [hZint, add_zero]
    _ = ∫⁻ y, (ENat.card {x : E | x ∈ R ∧ f x = y} : ℝ≥0∞) ∂μ := by
      exact lintegral_abs_det_fderiv_regular_eq_lintegral_card_fiber μ hs hf
    _ = ∫⁻ y, (ENat.card {x : E | x ∈ s ∧ f x = y} : ℝ≥0∞) ∂μ :=
      lintegral_congr_ae hfibres_ae

/-- Output multiplicity under a coordinate projection is bounded by parameter
multiplicity (which can be larger when the parametrization identifies points). -/
lemma pointMultiplicity_image_le_parameterMultiplicity {n : ℕ}
    {B : Set (Space 2)} (F : Space 2 → Space n) (I : Fin 2 ↪ Fin n) (y : Space 2) :
    pointMultiplicity (F '' B) I y ≤
      (ENat.card {x : Space 2 | x ∈ B ∧ coordinateProjection I (F x) = y} : ℝ≥0∞) := by
  let P : Set (Space 2) := {x | x ∈ B ∧ coordinateProjection I (F x) = y}
  have himage : F '' P = coordinateSlice (F '' B) I y := by
    ext z
    constructor
    · rintro ⟨x, ⟨hxB, hxy⟩, rfl⟩
      exact ⟨⟨x, hxB, rfl⟩, hxy⟩
    · rintro ⟨⟨x, hxB, rfl⟩, hxy⟩
      exact ⟨x, ⟨hxB, hxy⟩, rfl⟩
  calc
    pointMultiplicity (F '' B) I y = (coordinateSlice (F '' B) I y).encard := by
      simp only [pointMultiplicity, ENat.card_coe_set_eq]
    _ = (F '' P).encard := congrArg (fun t : Set (Space n) => (t.encard : ℝ≥0∞)) himage.symm
    _ ≤ P.encard := ENat.toENNReal_mono (Set.encard_image_le F P)
    _ = (ENat.card {x : Space 2 | x ∈ B ∧ coordinateProjection I (F x) = y} : ℝ≥0∞) := by
      simp only [P, ENat.card_coe_set_eq]

/-- On an injective parametrization, output and parameter multiplicities agree. -/
lemma pointMultiplicity_image_eq_parameterMultiplicity_of_injOn {n : ℕ}
    {B : Set (Space 2)} {F : Space 2 → Space n} (hF : InjOn F B)
    (I : Fin 2 ↪ Fin n) (y : Space 2) :
    pointMultiplicity (F '' B) I y =
      (ENat.card {x : Space 2 | x ∈ B ∧ coordinateProjection I (F x) = y} : ℝ≥0∞) := by
  let P : Set (Space 2) := {x | x ∈ B ∧ coordinateProjection I (F x) = y}
  have himage : F '' P = coordinateSlice (F '' B) I y := by
    ext z
    constructor
    · rintro ⟨x, ⟨hxB, hxy⟩, rfl⟩
      exact ⟨⟨x, hxB, rfl⟩, hxy⟩
    · rintro ⟨⟨x, hxB, rfl⟩, hxy⟩
      exact ⟨x, ⟨hxB, hxy⟩, rfl⟩
  have hPF : InjOn F P := hF.mono (fun x hx => hx.1)
  calc
    pointMultiplicity (F '' B) I y = (coordinateSlice (F '' B) I y).encard := by
      simp only [pointMultiplicity, ENat.card_coe_set_eq]
    _ = (F '' P).encard := congrArg (fun t : Set (Space n) => (t.encard : ℝ≥0∞)) himage.symm
    _ = P.encard := congrArg (fun N : ENat => (N : ℝ≥0∞)) hPF.encard_image
    _ = (ENat.card {x : Space 2 | x ∈ B ∧ coordinateProjection I (F x) = y} : ℝ≥0∞) := by
      simp only [P, ENat.card_coe_set_eq]

/-- For a `C¹` parametrization of a surface, every coordinate point-multiplicity
integral is bounded by the corresponding parameter-space Jacobian integral. -/
theorem lintegral_pointMultiplicity_image_le_jacobian {n : ℕ}
    {B : Set (Space 2)} (hB : IsOpen B) {F : Space 2 → Space n}
    (hF : ContDiffOn ℝ 1 F B) (I : Fin 2 ↪ Fin n) :
    (∫⁻ y, pointMultiplicity (F '' B) I y) ≤
      ∫⁻ x in B, ENNReal.ofReal
        |(fderiv ℝ (coordinateProjection I ∘ F) x).det| := by
  have hproj : ContDiff ℝ 1 (coordinateProjection I) := by
    apply contDiff_pi.mpr
    intro k
    exact contDiff_apply ℝ (fun _ : Fin n => ℝ) (I k)
  rw [lintegral_abs_det_fderiv_eq_lintegral_card_fiber
    (volume : Measure (Space 2)) hB (hproj.comp_contDiffOn hF)]
  apply lintegral_mono
  intro y
  exact pointMultiplicity_image_le_parameterMultiplicity F I y

/-- The injective-chart rectangular-area reduction.  A sum-of-minors Jacobian
majorant gives ordinary point Crofton; injectivity is essential for this direction. -/
theorem H_le_pointMultiplicitySum_of_contDiffOn_of_injOn_of_jacobian_bound {n : ℕ}
    {B : Set (Space 2)} (hB : IsOpen B) {F : Space 2 → Space n}
    (hF : ContDiffOn ℝ 1 F B) (hinj : InjOn F B)
    (harea : H n 2 (F '' B) ≤ ∑ I : Fin 2 ↪ Fin n,
      ∫⁻ x in B, ENNReal.ofReal |(fderiv ℝ (coordinateProjection I ∘ F) x).det|) :
    H n 2 (F '' B) ≤ ∑ I : Fin 2 ↪ Fin n, ∫⁻ y, pointMultiplicity (F '' B) I y := by
  apply harea.trans
  apply Finset.sum_le_sum
  intro I _
  rw [lintegral_abs_det_fderiv_eq_lintegral_card_fiber
    (volume : Measure (Space 2)) hB]
  · apply lintegral_mono
    intro y
    exact (pointMultiplicity_image_eq_parameterMultiplicity_of_injOn hinj I y).ge
  · have hproj : ContDiff ℝ 1 (coordinateProjection I) := by
      apply contDiff_pi.mpr
      intro k
      exact contDiff_apply ℝ (fun _ : Fin n => ℝ) (I k)
    exact hproj.comp_contDiffOn hF

/-- Ordinary point multiplicity is additive over every pairwise-disjoint union.
This is the substitute for the false component-multiplicity union assembly. -/
lemma pointMultiplicity_iUnion {ι : Type*} {n : ℕ} {A : ι → Set (Space n)}
    (hA : Pairwise (Disjoint on A)) (I : Fin 2 ↪ Fin n) (y : Space 2) :
    pointMultiplicity (⋃ i, A i) I y = ∑' i, pointMultiplicity (A i) I y := by
  let F : ι → Set (Space n) := fun i => coordinateSlice (A i) I y
  have hF : Set.univ.PairwiseDisjoint F := by
    intro i _ j _ hij
    exact (hA hij).mono (fun x hx => hx.1) (fun x hx => hx.1)
  have hunion : coordinateSlice (⋃ i, A i) I y = ⋃ i, F i := by
    ext x
    simp only [coordinateSlice, mem_iUnion, mem_ofPred_eq, F]
    constructor
    · rintro ⟨⟨i, hxi⟩, hxy⟩
      exact ⟨i, hxi, hxy⟩
    · rintro ⟨i, hxi, hxy⟩
      exact ⟨⟨i, hxi⟩, hxy⟩
  simp only [pointMultiplicity, ENat.card_coe_set_eq]
  change ((coordinateSlice (⋃ i, A i) I y).encard : ℝ≥0∞) =
    ∑' i, ((coordinateSlice (A i) I y).encard : ℝ≥0∞)
  rw [hunion, ← ENNReal.tsum_set_one,
    tsum_iUnion (f := fun _ : Space n => (1 : ℝ≥0∞)) hF]
  simp only [ENNReal.tsum_set_one, F]

/-- Point Crofton assembles over a countable pairwise-disjoint family.
AEMeasurability is needed only to interchange the sum and the integral. -/
theorem H_le_pointMultiplicitySum_iUnion {ι : Type*} [Countable ι] {n : ℕ}
    {A : ι → Set (Space n)} (hA : Pairwise (Disjoint on A))
    (hmeas : ∀ i (I : Fin 2 ↪ Fin n), AEMeasurable (pointMultiplicity (A i) I))
    (hbound : ∀ i, H n 2 (A i) ≤
      ∑ I : Fin 2 ↪ Fin n, ∫⁻ y, pointMultiplicity (A i) I y) :
    H n 2 (⋃ i, A i) ≤ ∑ I : Fin 2 ↪ Fin n, ∫⁻ y, pointMultiplicity (⋃ i, A i) I y := by
  calc
    H n 2 (⋃ i, A i) ≤ ∑' i, H n 2 (A i) := measure_iUnion_le _
    _ ≤ ∑' i, ∑ I : Fin 2 ↪ Fin n, ∫⁻ y, pointMultiplicity (A i) I y :=
      tsum_le_tsum hbound
    _ = ∑' i, ∑' I : Fin 2 ↪ Fin n, ∫⁻ y, pointMultiplicity (A i) I y := by
      congr 1
      funext i
      rw [tsum_fintype]
    _ = ∑' I : Fin 2 ↪ Fin n, ∑' i, ∫⁻ y, pointMultiplicity (A i) I y := tsum_comm
    _ = ∑' I : Fin 2 ↪ Fin n, ∑' i, ∫⁻ y, pointMultiplicity (A i) I y := rfl
    _ = ∑' I : Fin 2 ↪ Fin n, ∫⁻ y, ∑' i, pointMultiplicity (A i) I y := by
      apply tsum_congr
      intro I
      rw [lintegral_tsum (fun i => hmeas i I)]
    _ = ∑' I : Fin 2 ↪ Fin n, ∫⁻ y, pointMultiplicity (⋃ i, A i) I y := by
      apply tsum_congr
      intro I
      apply lintegral_congr
      intro y
      rw [pointMultiplicity_iUnion hA I y]
    _ = ∑ I : Fin 2 ↪ Fin n, ∫⁻ y, pointMultiplicity (⋃ i, A i) I y := by
      rw [tsum_fintype]

#print axioms tsum_indicator_image_eq_card_fiber
#print axioms exists_disjoint_injective_partition_regular
#print axioms lintegral_abs_det_fderiv_regular_eq_lintegral_card_fiber
#print axioms lintegral_abs_det_fderiv_eq_lintegral_card_fiber
#print axioms pointMultiplicity_image_le_parameterMultiplicity
#print axioms pointMultiplicity_image_eq_parameterMultiplicity_of_injOn
#print axioms lintegral_pointMultiplicity_image_le_jacobian
#print axioms H_le_pointMultiplicitySum_of_contDiffOn_of_injOn_of_jacobian_bound
#print axioms pointMultiplicity_iUnion
#print axioms H_le_pointMultiplicitySum_iUnion

end

end CountingOMinimal.CroftonFiniteness
