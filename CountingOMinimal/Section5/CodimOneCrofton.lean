/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: the codimension-one graph case of Lemma 5.8, quantitatively

For a C¹ scalar graph over an open domain `B ⊆ Space d`, the paper's inequality at `j = d` in
ambient dimension `d + 1` reads `H^d(graph) ≤ ∑_{|I| = d} E_I · Vol_d(π_I(graph))`, the sum running
over the `d + 1` coordinate sets obtained by dropping one coordinate.

* `selectionEquiv`, `volume_selection_restrict_image` — reindexing a coordinate selection as a
  measurable equivalence (used to identify `I.restrict '' ·` with a coordinate projection);
* `H_image_le_of_bounded_fderivWithin`, `graphAreaConst` — a quantitative Lipschitz/bounded-derivative
  image bound with explicit constant;
* `H_surfaceParam_smallRegion_le`, `H_surfaceParam_dominant_le`,
  `H_surfaceParam_le_of_large_injective` — the two regimes of the estimate: where the partial
  derivative is small the graph is a Lipschitz piece, and where it is large one uses the
  height-first coordinate map, whose **injectivity is an explicit hypothesis** (never inferred from
  the size of a minor — see `Extras/Counterexamples/Section5/MinorObstruction.lean`);
* `volume_base_projection`, `volume_height_projection`,
  `H_surfaceParam_le_base_height_projections`, `H_surfaceParam_le_sum_coordinate_projections` — the
  sum over the `d + 1` coordinate projections, with the explicit constant `graphAreaConst`;
* `H_real_surfaceParam_le_sum_of_oneSign` — the same in the paper's `real` form, with the injectivity
  hypothesis **discharged** from coordinate-connectedness plus one-sign partials, which is what the
  tree's monotone cell decomposition supplies;
* `exists_uniform_coordinate_bound_codimOne_graph_family` — the family form: one constant, uniform
  in `T`, for a family of C¹ graphs.

So the codimension-one (*`j = n - 1`*) case of Lemma 5.8 is proved for **graph** cells, unconditionally
under the one-sign/coordinate-connectedness hypotheses that the monotone decomposition provides.
Bands in codimension one, and `1 < j < n - 1`, are not covered here.
-/import CountingOMinimal.Section5.GeneralGraphFiniteness
import CountingOMinimal.Section5.Lemma54Projections

namespace CountingOMinimal.CodimOne

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- An injective coordinate selection enumerates its image. -/
def selectionEquiv {d n : ℕ} (e : Fin d → Fin n) (he : Injective e) :
    Fin d ≃ ↥(Finset.univ.image e : Finset (Fin n)) := by
  let F : Fin d → ↥(Finset.univ.image e : Finset (Fin n)) := fun k =>
    ⟨e k, Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩
  apply Equiv.ofBijective F
  constructor
  · intro k l hkl
    apply he
    exact congrArg Subtype.val hkl
  · intro y
    obtain ⟨k, -, hky⟩ := Finset.mem_image.mp y.property
    exact ⟨k, Subtype.ext hky⟩

/-- The measure-preserving reindexing attached to a coordinate selection. -/
def selectionMeasurableEquiv {d n : ℕ} (e : Fin d → Fin n) (he : Injective e) :
    Space d ≃ᵐ (↥(Finset.univ.image e : Finset (Fin n)) → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : ↥(Finset.univ.image e : Finset (Fin n)) => ℝ)
    (selectionEquiv e he)

@[simp] theorem selectionMeasurableEquiv_coordMap {d n : ℕ}
    (e : Fin d → Fin n) (he : Injective e) (x : Space n) :
    selectionMeasurableEquiv e he (coordMap e x) =
      (Finset.univ.image e : Finset (Fin n)).restrict x := by
  funext ⟨y, hy⟩
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hy
  have hk : (selectionEquiv e he).symm ⟨e k, hy⟩ = k := by
    apply (selectionEquiv e he).injective
    rw [Equiv.apply_symm_apply]
    rfl
  simp [selectionMeasurableEquiv, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft,
    Equiv.piCongrLeft', coordMap, Finset.restrict, hk]

/-- Coordinate restriction preserves volume after reindexing by any injective
selection, not just the increasing enumeration. -/
theorem volume_selection_restrict_image {d n : ℕ} (e : Fin d → Fin n)
    (he : Injective e) (A : Set (Space n)) :
    volume ((Finset.univ.image e : Finset (Fin n)).restrict '' A) =
      volume (coordMap e '' A) := by
  let s : Finset (Fin n) := Finset.univ.image e
  let B : Set (Space d) := coordMap e '' A
  let equiv := selectionMeasurableEquiv e he
  have hpres : MeasurePreserving equiv volume volume :=
    volume_measurePreserving_piCongrLeft
      (fun _ : ↥(Finset.univ.image e : Finset (Fin n)) => ℝ) (selectionEquiv e he)
  have h := hpres.measure_preimage_equiv (equiv '' B)
  rw [Set.preimage_image_eq _ equiv.injective] at h
  have himage : equiv '' B = s.restrict '' A := by
    rw [show equiv '' B = equiv '' (coordMap e '' A) from rfl, Set.image_image]
    congr 1
    funext x
    exact selectionMeasurableEquiv_coordMap e he x
  rw [← himage]
  exact h.symm

/-- The transport constant in the quantitative Lipschitz image estimate. -/
def imageAreaConst (d n : ℕ) (K : NNReal) : NNReal :=
  let eDom := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  let eCod := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  ‖(eCod.symm : Space n →L[ℝ] EuclideanSpace ℝ (Fin n))‖₊ *
    (K * ‖(eDom : EuclideanSpace ℝ (Fin d) →L[ℝ] Space d)‖₊)

/-- Quantitative form of `H_image_ne_top_of_bounded_fderivWithin`.
No boundedness of the source is needed for the inequality itself. -/
theorem H_image_le_of_bounded_fderivWithin {d n : ℕ} {B : Set (Space d)}
    {f : Space d → Space n} {K : NNReal} (hBmeas : MeasurableSet B)
    (hf : DifferentiableOn ℝ f B)
    (hK : ∀ x ∈ B, ‖fderivWithin ℝ f B x‖₊ ≤ K) :
    H n d (f '' B) ≤ (imageAreaConst d n (K + 1) : ℝ≥0∞) ^ (d : ℝ) * volume B := by
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · simp
  obtain ⟨t, A, htdisj, htmeas, hBcover, htapprox, hA⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f B
      (fderivWithin ℝ f B) (fun x hx => (hf x hx).hasFDerivWithinAt)
      (fun _ => 1) (fun _ => one_ne_zero)
  have hA_bound (m : ℕ) : ‖A m‖₊ ≤ K := by
    obtain ⟨y, hy, hAy⟩ := hA hBne m
    rw [hAy]
    exact hK y hy
  have hlip (m : ℕ) : LipschitzOnWith (K + 1) f (B ∩ t m) := by
    have h : LipschitzOnWith (‖A m‖₊ + 1) f (B ∩ t m) :=
      lipschitzOnWith_iff_restrict.mpr (by simpa using (htapprox m).lipschitzWith)
    exact h.weaken (add_le_add (hA_bound m) le_rfl)
  have hmeas (m : ℕ) : MeasurableSet (B ∩ t m) := hBmeas.inter (htmeas m)
  have hdisj : Pairwise (Disjoint on fun m => B ∩ t m) :=
    pairwise_disjoint_mono htdisj fun _ => inter_subset_right
  have hcover : (⋃ m, B ∩ t m) = B := by
    rw [← inter_iUnion, inter_eq_left]
    exact hBcover
  let C : NNReal := imageAreaConst d n (K + 1)
  calc
    H n d (f '' B) = H n d (⋃ m, f '' (B ∩ t m)) := by
      rw [← image_iUnion, hcover]
    _ ≤ ∑' m, H n d (f '' (B ∩ t m)) := measure_iUnion_le _
    _ ≤ ∑' m, (C : ℝ≥0∞) ^ (d : ℝ) * volume (B ∩ t m) := by
      exact tsum_le_tsum fun m => H_image_le_of_lipschitzOnWith (hlip m)
    _ = (C : ℝ≥0∞) ^ (d : ℝ) * ∑' m, volume (B ∩ t m) := ENNReal.tsum_mul_left
    _ = (C : ℝ≥0∞) ^ (d : ℝ) * volume (⋃ m, B ∩ t m) := by
      rw [measure_iUnion hdisj hmeas]
    _ = (C : ℝ≥0∞) ^ (d : ℝ) * volume B := by rw [hcover]

/-- Common constant for the small-partial and dominant-partial graph estimates. -/
def graphAreaConst (d : ℕ) : NNReal :=
  imageAreaConst d (d + 1) ((1 + 2 * (d : NNReal)) + 1)

open CountingOMinimal.MCellGeneral

/-- On the small-partial locus, graph area is controlled by base volume. -/
theorem H_surfaceParam_smallRegion_le {d : ℕ} {f : Space d → ℝ} {B : Set (Space d)}
    (hB : IsOpen B) (hf : ContDiffOn ℝ 1 f B) :
    H (d + 1) d (surfaceParam f '' smallRegion f B) ≤
      (graphAreaConst d : ℝ≥0∞) ^ (d : ℝ) * volume (smallRegion f B) := by
  have hopen := isOpen_smallRegion hB hf
  have hsub : smallRegion f B ⊆ B := inter_subset_left
  apply H_image_le_of_bounded_fderivWithin hopen.measurableSet
  · intro p hp
    have hfd : DifferentiableAt ℝ f p :=
      ((hf.mono hsub).contDiffAt (hopen.mem_nhds hp)).differentiableAt one_ne_zero
    exact (hasFDerivAt_surfaceParam hfd).differentiableAt.differentiableWithinAt
  · intro p hp
    have hfd : DifferentiableAt ℝ f p :=
      ((hf.mono hsub).contDiffAt (hopen.mem_nhds hp)).differentiableAt one_ne_zero
    have hd := hasFDerivAt_surfaceParam hfd
    rw [hd.differentiableAt.fderivWithin (hopen.uniqueDiffWithinAt hp), hd.fderiv]
    apply snocDeriv_nnnorm_le (K := 1 + 2 * (d : NNReal))
    · rw [← NNReal.coe_le_coe]
      push_cast
      have hK1 : (1 : NNReal) ≤ 1 + 2 * (d : NNReal) :=
        le_add_of_nonneg_right (by positivity)
      exact ContinuousLinearMap.norm_id_le.trans (by exact_mod_cast hK1)
    · rw [← NNReal.coe_le_coe]
      push_cast
      exact (norm_fderiv_le_two_mul_dim_of_mem_small hp).trans (by
        have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        nlinarith)

/-- On a dominant region, inverse height coordinates control graph area by the
volume of the height-coordinate image. -/
theorem H_surfaceParam_dominant_le {d : ℕ} {f : Space d → ℝ} {U : Set (Space d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (i : Fin d) (hF : InjOn (heightCoord f i) U)
    (ha1 : ∀ p ∈ U, 1 ≤ ‖coordPartial f p i‖)
    (hdom : ∀ p ∈ U, ∀ j, ‖coordPartial f p j‖ ≤ 2 * ‖coordPartial f p i‖) :
    H (d + 1) d (surfaceParam f '' U) ≤
      (graphAreaConst d : ℝ≥0∞) ^ (d : ℝ) * volume (heightCoord f i '' U) := by
  have ha : ∀ p ∈ U, fderiv ℝ f p (coordDir i) ≠ 0 := by
    intro p hp hzero
    change coordPartial f p i = 0 at hzero
    have h := ha1 p hp
    rw [hzero, norm_zero] at h
    norm_num at h
  have hVopen : IsOpen (heightCoord f i '' U) := isOpen_image_heightCoord hU hf i ha
  rw [← inverseSurfaceParam_image hF]
  apply H_image_le_of_bounded_fderivWithin hVopen.measurableSet
  · rintro q ⟨p, hp, rfl⟩
    exact (hasFDerivAt_inverseSurfaceParam (i := i)
      (hasFDerivAt_invFunOn_heightCoord hU hf i hF hp (ha p hp))).differentiableAt.differentiableWithinAt
  · rintro q ⟨p, hp, rfl⟩
    have hd := hasFDerivAt_inverseSurfaceParam (i := i)
      (hasFDerivAt_invFunOn_heightCoord hU hf i hF hp (ha p hp))
    rw [hd.differentiableAt.fderivWithin (hVopen.uniqueDiffWithinAt ⟨p, hp, rfl⟩), hd.fderiv]
    apply snocDeriv_nnnorm_le (K := 1 + 2 * (d : NNReal))
    · exact heightCoordEquiv_symm_nnnorm_le i (fderiv ℝ f p) (ha p hp)
        (ha1 p hp) (hdom p hp)
    · exact (nnnorm_proj_le_one i).trans (show (1 : NNReal) ≤ 1 + 2 * (d : NNReal) from
        le_add_of_nonneg_right (by positivity))

/-- Quantitative codimension-one graph estimate.  The right side consists of
the base volume and the `d` height-coordinate image volumes. -/
theorem H_surfaceParam_le_of_large_injective {d : ℕ} [NeZero d]
    {f : Space d → ℝ} {B : Set (Space d)}
    (hB : IsOpen B) (hf : ContDiffOn ℝ 1 f B)
    (hinj : ∀ i : Fin d, InjOn (heightCoord f i)
      (B ∩ {p | 1 < ‖coordPartial f p i‖})) :
    H (d + 1) d (surfaceParam f '' B) ≤
      (graphAreaConst d : ℝ≥0∞) ^ (d : ℝ) *
        (volume B + ∑ i : Fin d, volume (heightCoord f i '' B)) := by
  let C : ℝ≥0∞ := (graphAreaConst d : ℝ≥0∞) ^ (d : ℝ)
  have hsmall : H (d + 1) d (surfaceParam f '' smallRegion f B) ≤ C * volume B :=
    (H_surfaceParam_smallRegion_le hB hf).trans
      (mul_le_mul_right (measure_mono (μ := (volume : Measure (Space d)))
        (inter_subset_left : smallRegion f B ⊆ B)) C)
  have hdom (i : Fin d) : H (d + 1) d (surfaceParam f '' dominantRegion f B i) ≤
      C * volume (heightCoord f i '' B) := by
    have hsub : dominantRegion f B i ⊆ B := fun p hp => hp.1.1
    apply (H_surfaceParam_dominant_le (isOpen_dominantRegion hB hf i)
      (hf.mono hsub) i ?_ (fun p hp => hp.1.2.le) (fun p hp j => (hp.2 j).le)).trans
    · exact mul_le_mul_right (measure_mono (μ := (volume : Measure (Space d)))
        (image_mono hsub)) C
    · intro p hp q hq heq
      exact hinj i ⟨hp.1.1, hp.1.2⟩ ⟨hq.1.1, hq.1.2⟩ heq
  have hdomsum : H (d + 1) d (⋃ i, surfaceParam f '' dominantRegion f B i) ≤
      ∑ i : Fin d, C * volume (heightCoord f i '' B) := by
    calc
      H (d + 1) d (⋃ i, surfaceParam f '' dominantRegion f B i) ≤
          ∑ i : Fin d, H (d + 1) d (surfaceParam f '' dominantRegion f B i) := by
        simpa using (measure_biUnion_finset_le (μ := H (d + 1) d) Finset.univ
          (fun i => surfaceParam f '' dominantRegion f B i))
      _ ≤ _ := Finset.sum_le_sum fun i _ => hdom i
  have hcover : surfaceParam f '' B = surfaceParam f '' smallRegion f B ∪
      ⋃ i, surfaceParam f '' dominantRegion f B i := by
    ext r
    constructor
    · rintro ⟨p, hp, rfl⟩
      rcases mem_small_or_dominant f hp with hs | ⟨i, hi⟩
      · exact Or.inl ⟨p, hs, rfl⟩
      · exact Or.inr (mem_iUnion.mpr ⟨i, p, hi, rfl⟩)
    · rintro (⟨p, hp, rfl⟩ | hr)
      · exact ⟨p, hp.1, rfl⟩
      · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.mp hr
        exact ⟨p, hp.1.1, rfl⟩
  calc
    H (d + 1) d (surfaceParam f '' B) =
        H (d + 1) d (surfaceParam f '' smallRegion f B ∪
          ⋃ i, surfaceParam f '' dominantRegion f B i) := by rw [hcover]
    _ ≤ H (d + 1) d (surfaceParam f '' smallRegion f B) +
        H (d + 1) d (⋃ i, surfaceParam f '' dominantRegion f B i) := measure_union_le _ _
    _ ≤ C * volume B + ∑ i : Fin d, C * volume (heightCoord f i '' B) :=
      add_le_add hsmall hdomsum
    _ = C * (volume B + ∑ i : Fin d, volume (heightCoord f i '' B)) := by
      rw [mul_add, Finset.mul_sum]

/-- Coordinates of a scalar graph appearing in the base projection. -/
def baseSelection (d : ℕ) : Fin d → Fin (d + 1) := Fin.castAdd 1

/-- Coordinates of a scalar graph appearing in the `i`-th height projection. -/
def heightSelection {d : ℕ} (i : Fin d) : Fin d → Fin (d + 1) :=
  fun k => if k = i then Fin.last d else Fin.castAdd 1 k

lemma heightSelection_injective {d : ℕ} (i : Fin d) :
    Injective (heightSelection i) := by
  intro k l hkl
  by_cases hk : k = i <;> by_cases hl : l = i
  · exact hk.trans hl.symm
  · subst k
    simp only [heightSelection, if_pos, if_neg hl] at hkl
    have hv := congrArg Fin.val hkl
    simp at hv
    omega
  · subst l
    simp only [heightSelection, if_pos, if_neg hk] at hkl
    have hv := congrArg Fin.val hkl
    simp at hv
    omega
  · apply Fin.castAdd_injective d 1
    simpa [heightSelection, hk, hl] using hkl

/-- The base projection as a `d`-element coordinate set. -/
def baseIndices (d : ℕ) : Finset (Fin (d + 1)) := Finset.univ.image (baseSelection d)

/-- The `i`-th height projection as a `d`-element coordinate set. -/
def heightIndices {d : ℕ} (i : Fin d) : Finset (Fin (d + 1)) :=
  Finset.univ.image (heightSelection i)

lemma baseIndices_card (d : ℕ) : (baseIndices d).card = d := by
  simp [baseIndices, Finset.card_image_of_injective, baseSelection,
    Fin.castAdd_injective]

lemma heightIndices_card {d : ℕ} (i : Fin d) : (heightIndices i).card = d := by
  simp [heightIndices, Finset.card_image_of_injective, heightSelection_injective]

@[simp] lemma coordMap_baseSelection_surfaceParam {d : ℕ} (f : Space d → ℝ)
    (p : Space d) : coordMap (baseSelection d) (surfaceParam f p) = p := by
  funext k
  simp [coordMap, baseSelection, surfaceParam, snocChart]

@[simp] lemma coordMap_heightSelection_surfaceParam {d : ℕ} (f : Space d → ℝ)
    (i : Fin d) (p : Space d) :
    coordMap (heightSelection i) (surfaceParam f p) = heightCoord f i p := by
  funext k
  by_cases hk : k = i
  · subst k
    simp [coordMap, heightSelection, heightCoord, surfaceParam, snocChart]
  · simp [coordMap, heightSelection, hk, heightCoord, surfaceParam, snocChart,
      Function.update_of_ne hk]

lemma volume_base_projection {d : ℕ} (f : Space d → ℝ) (U : Set (Space d)) :
    volume ((baseIndices d).restrict '' (surfaceParam f '' U)) = volume U := by
  calc
    volume ((baseIndices d).restrict '' (surfaceParam f '' U)) =
        volume (coordMap (baseSelection d) '' (surfaceParam f '' U)) :=
      volume_selection_restrict_image _ (Fin.castAdd_injective _ _) _
    _ = volume U := by simp [image_image]

lemma volume_height_projection {d : ℕ} (f : Space d → ℝ) (i : Fin d)
    (U : Set (Space d)) :
    volume ((heightIndices i).restrict '' (surfaceParam f '' U)) =
      volume (heightCoord f i '' U) := by
  calc
    volume ((heightIndices i).restrict '' (surfaceParam f '' U)) =
        volume (coordMap (heightSelection i) '' (surfaceParam f '' U)) :=
      volume_selection_restrict_image _ (heightSelection_injective i) _
    _ = volume (heightCoord f i '' U) := by simp [image_image]

/-- The same graph estimate, expressed using genuine coordinate projections. -/
theorem H_surfaceParam_le_base_height_projections {d : ℕ} [NeZero d]
    {f : Space d → ℝ} {B : Set (Space d)}
    (hB : IsOpen B) (hf : ContDiffOn ℝ 1 f B)
    (hinj : ∀ i : Fin d, InjOn (heightCoord f i)
      (B ∩ {p | 1 < ‖coordPartial f p i‖})) :
    H (d + 1) d (surfaceParam f '' B) ≤
      (graphAreaConst d : ℝ≥0∞) ^ (d : ℝ) *
        (volume ((baseIndices d).restrict '' (surfaceParam f '' B)) +
          ∑ i : Fin d, volume ((heightIndices i).restrict '' (surfaceParam f '' B))) := by
  simpa only [volume_base_projection, volume_height_projection] using
    H_surfaceParam_le_of_large_injective hB hf hinj

/-- Full coordinate-projection form of the codimension-one graph estimate.
The extra factor `d+1` is deliberately crude. -/
theorem H_surfaceParam_le_sum_coordinate_projections {d : ℕ} [NeZero d]
    {f : Space d → ℝ} {B : Set (Space d)}
    (hB : IsOpen B) (hf : ContDiffOn ℝ 1 f B)
    (hinj : ∀ i : Fin d, InjOn (heightCoord f i)
      (B ∩ {p | 1 < ‖coordPartial f p i‖})) :
    H (d + 1) d (surfaceParam f '' B) ≤
      ((d + 1 : ℕ) : ℝ≥0∞) * (graphAreaConst d : ℝ≥0∞) ^ (d : ℝ) *
        ∑ I ∈ Finset.powersetCard d (Finset.univ : Finset (Fin (d + 1))),
          volume (I.restrict '' (surfaceParam f '' B)) := by
  let G : Set (Space (d + 1)) := surfaceParam f '' B
  let C : ℝ≥0∞ := (graphAreaConst d : ℝ≥0∞) ^ (d : ℝ)
  let P : ℝ≥0∞ := ∑ I ∈ Finset.powersetCard d (Finset.univ : Finset (Fin (d + 1))),
    volume (I.restrict '' G)
  have hbase_mem : baseIndices d ∈
      Finset.powersetCard d (Finset.univ : Finset (Fin (d + 1))) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, baseIndices_card d⟩
  have hheight_mem (i : Fin d) : heightIndices i ∈
      Finset.powersetCard d (Finset.univ : Finset (Fin (d + 1))) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, heightIndices_card i⟩
  have hbase : volume ((baseIndices d).restrict '' G) ≤ P :=
    Finset.single_le_sum
      (f := fun I : Finset (Fin (d + 1)) => volume (I.restrict '' G))
      (fun _ _ => by exact bot_le) hbase_mem
  have hheight (i : Fin d) : volume ((heightIndices i).restrict '' G) ≤ P :=
    Finset.single_le_sum
      (f := fun I : Finset (Fin (d + 1)) => volume (I.restrict '' G))
      (fun _ _ => by exact bot_le) (hheight_mem i)
  have hsum : volume ((baseIndices d).restrict '' G) +
      ∑ i : Fin d, volume ((heightIndices i).restrict '' G) ≤
        ((d + 1 : ℕ) : ℝ≥0∞) * P := by
    calc
      volume ((baseIndices d).restrict '' G) +
          ∑ i : Fin d, volume ((heightIndices i).restrict '' G) ≤
        P + ∑ _i : Fin d, P := add_le_add hbase (Finset.sum_le_sum fun i _ => hheight i)
      _ = ((d + 1 : ℕ) : ℝ≥0∞) * P := by
        simp [Finset.sum_const, nsmul_eq_mul, add_mul]
        ac_rfl
  apply (H_surfaceParam_le_base_height_projections hB hf hinj).trans
  change C * (_ + _) ≤ ((d + 1 : ℕ) : ℝ≥0∞) * C * P
  calc
    C * (volume ((baseIndices d).restrict '' G) +
        ∑ i : Fin d, volume ((heightIndices i).restrict '' G)) ≤
      C * (((d + 1 : ℕ) : ℝ≥0∞) * P) := mul_le_mul_right hsum C
    _ = ((d + 1 : ℕ) : ℝ≥0∞) * C * P := by ac_rfl

/-- Explicit real constant in the codimension-one graph bound. -/
def graphCroftonRealConst (d : ℕ) : ℝ :=
  (((d + 1 : ℕ) : ℝ≥0∞) * (graphAreaConst d : ℝ≥0∞) ^ (d : ℝ)).toReal

/-- Target-shaped real-valued conclusion for one bounded graph, with an
explicit constant depending only on the ambient dimension. -/
theorem H_real_surfaceParam_le_sum_coordinate_projections {d : ℕ} [NeZero d]
    {f : Space d → ℝ} {B : Set (Space d)}
    (hB : IsOpen B) (hf : ContDiffOn ℝ 1 f B)
    (hinj : ∀ i : Fin d, InjOn (heightCoord f i)
      (B ∩ {p | 1 < ‖coordPartial f p i‖}))
    (hG : Bornology.IsBounded (surfaceParam f '' B)) :
    (H (d + 1) d).real (surfaceParam f '' B) ≤
      ∑ I ∈ Finset.powersetCard d (Finset.univ : Finset (Fin (d + 1))),
        graphCroftonRealConst d * volume.real (I.restrict '' (surfaceParam f '' B)) := by
  let G : Set (Space (d + 1)) := surfaceParam f '' B
  let C : ℝ≥0∞ := (graphAreaConst d : ℝ≥0∞) ^ (d : ℝ)
  let K : ℝ≥0∞ := ((d + 1 : ℕ) : ℝ≥0∞) * C
  let P : ℝ≥0∞ := ∑ I ∈ Finset.powersetCard d (Finset.univ : Finset (Fin (d + 1))),
    volume (I.restrict '' G)
  have hgraph : H (d + 1) d G ≤ K * P :=
    H_surfaceParam_le_sum_coordinate_projections hB hf hinj
  have hC : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (by exact ENNReal.coe_ne_top)
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top (by simp [K]) hC
  have hvol (I : Finset (Fin (d + 1))) : volume (I.restrict '' G) ≠ ⊤ :=
    (volume_restrict_image_lt_top hG I).ne
  have hP : P ≠ ⊤ := ENNReal.sum_ne_top.mpr fun I _ => hvol I
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hK hP) hgraph
  change (H (d + 1) d).real G ≤
    ∑ I ∈ Finset.powersetCard d (Finset.univ : Finset (Fin (d + 1))),
      K.toReal * volume.real (I.restrict '' G)
  rw [Measure.real_def]
  calc
    (H (d + 1) d G).toReal ≤ (K * P).toReal := hreal
    _ = K.toReal * P.toReal := ENNReal.toReal_mul
    _ = K.toReal * ∑ I ∈ Finset.powersetCard d (Finset.univ : Finset (Fin (d + 1))),
        (volume (I.restrict '' G)).toReal := by
      rw [show P = ∑ I ∈ Finset.powersetCard d (Finset.univ : Finset (Fin (d + 1))),
        volume (I.restrict '' G) from rfl, ENNReal.toReal_sum (fun I _ => hvol I)]
    _ = ∑ I ∈ Finset.powersetCard d (Finset.univ : Finset (Fin (d + 1))),
        K.toReal * volume.real (I.restrict '' G) := by
      rw [Finset.mul_sum]
      rfl

/-- Sign-adapted cell form: order-connected coordinate slices and one-sign
partials imply the required large-partial injectivity. -/
theorem H_real_surfaceParam_le_sum_of_oneSign {d : ℕ} [NeZero d]
    {f : Space d → ℝ} {B : Set (Space d)}
    (hB : IsOpen B) (hf : ContDiffOn ℝ 1 f B)
    (hconn : ∀ i, OrdConnectedUpdate B i)
    (hsign : ∀ i, PlanarGraphAssembly.OneSignOn (coordPartial f · i) B)
    (hG : Bornology.IsBounded (surfaceParam f '' B)) :
    (H (d + 1) d).real (surfaceParam f '' B) ≤
      ∑ I ∈ Finset.powersetCard d (Finset.univ : Finset (Fin (d + 1))),
        graphCroftonRealConst d * volume.real (I.restrict '' (surfaceParam f '' B)) := by
  apply H_real_surfaceParam_le_sum_coordinate_projections hB hf _ hG
  intro i
  exact injOn_heightCoord_large_of_oneSign hB hf i (hconn i) (hsign i)

/-- Uniform family version of the codimension-one graph estimate.  The
geometric graph hypotheses are fibre-wise; the constant is independent of `T`. -/
theorem exists_uniform_coordinate_bound_codimOne_graph_family {m d : ℕ} [NeZero d]
    (B : Space m → Set (Space d)) (f : ∀ T : Space m, Space d → ℝ)
    (hB : ∀ T, IsOpen (B T))
    (hf : ∀ T, ContDiffOn ℝ 1 (f T) (B T))
    (hinj : ∀ T (i : Fin d), InjOn (heightCoord (f T) i)
      (B T ∩ {p | 1 < ‖coordPartial (f T) p i‖}))
    (hG : ∀ T, Bornology.IsBounded (surfaceParam (f T) '' B T)) :
    ∃ E : Finset (Fin (d + 1)) → ℝ, ∀ T : Space m,
      (H (d + 1) d).real (surfaceParam (f T) '' B T) ≤
        ∑ I ∈ Finset.powersetCard d (Finset.univ : Finset (Fin (d + 1))),
          E I * volume.real (I.restrict '' (surfaceParam (f T) '' B T)) := by
  refine ⟨fun _ => graphCroftonRealConst d, fun T => ?_⟩
  exact H_real_surfaceParam_le_sum_coordinate_projections (hB T) (hf T) (hinj T) (hG T)

end
end CountingOMinimal.CodimOne

#print axioms CountingOMinimal.CodimOne.volume_selection_restrict_image
#print axioms CountingOMinimal.CodimOne.H_image_le_of_bounded_fderivWithin
#print axioms CountingOMinimal.CodimOne.H_surfaceParam_smallRegion_le
#print axioms CountingOMinimal.CodimOne.H_surfaceParam_dominant_le
#print axioms CountingOMinimal.CodimOne.H_surfaceParam_le_of_large_injective
#print axioms CountingOMinimal.CodimOne.volume_base_projection
#print axioms CountingOMinimal.CodimOne.volume_height_projection
#print axioms CountingOMinimal.CodimOne.H_surfaceParam_le_base_height_projections
#print axioms CountingOMinimal.CodimOne.H_surfaceParam_le_sum_coordinate_projections
#print axioms CountingOMinimal.CodimOne.H_real_surfaceParam_le_sum_coordinate_projections
#print axioms CountingOMinimal.CodimOne.exists_uniform_coordinate_bound_codimOne_graph_family
#print axioms CountingOMinimal.CodimOne.H_real_surfaceParam_le_sum_of_oneSign
