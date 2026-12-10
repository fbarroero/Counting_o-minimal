/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section5.FrontierNull
import CountingOMinimal.Section5.AreaFiniteness

/-!
# §5: Lemma 5.8 from a uniform graph-chart cover

A graph chart is a bounded measurable domain carrying a C¹ map with a bounded within-derivative, so
`Section5/AreaFiniteness.lean` bounds its `H^j`; this file turns that into the coordinate form.

* `H_image_le_of_bounded_fderivWithin_chart`, `chartAreaConst` — the chart-level bound with an
  explicit constant; `baseCoordProjection`, `H_image_le_base_projection`,
  `H_real_image_le_base_projection`, `H_real_image_le_coordinate_sum` — its coordinate form;
* `UniformGraphChartCover Z j` — the covering hypothesis: one `N` (independent of the parameter) with
  each fibre covered by at most `N` graph charts of dimension `j`;
* `lemma_5_8_of_uniformGraphChartCover` — **Lemma 5.8 from it**, with an explicit constant.

Not proved here: the uniform graph-chart cover, which a definable cell decomposition of the family
should supply.
-/

namespace CountingOMinimal.GraphChart

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- Normalized projection to `Space I.card`. -/
def baseCoordProjection {n : ℕ} (I : Finset (Fin n)) : Space n → Space I.card :=
  coordMap fun i => ((I.equivFin.symm i : I) : Fin n)

@[simp] theorem restrictReindexEquiv_baseCoordProjection {n : ℕ}
    (I : Finset (Fin n)) (x : Space n) :
    restrictReindexEquiv I (baseCoordProjection I x) = I.restrict x :=
  restrictReindexEquiv_coordMap I x

/-- Transport constant in the quantitative Lipschitz image bound. -/
def chartAreaConst (d n : ℕ) (K : NNReal) : NNReal :=
  let eDom := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  let eCod := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  ‖(eCod.symm : Space n →L[ℝ] EuclideanSpace ℝ (Fin n))‖₊ *
    (K * ‖(eDom : EuclideanSpace ℝ (Fin d) →L[ℝ] Space d)‖₊)

/-- Quantitative derivative-image estimate; no source boundedness is needed for
this `ENNReal` inequality. -/
theorem H_image_le_of_bounded_fderivWithin_chart {d n : ℕ} {B : Set (Space d)}
    {f : Space d → Space n} {K : NNReal} (hBmeas : MeasurableSet B)
    (hf : DifferentiableOn ℝ f B)
    (hK : ∀ x ∈ B, ‖fderivWithin ℝ f B x‖₊ ≤ K) :
    H n d (f '' B) ≤ (chartAreaConst d n (K + 1) : ℝ≥0∞) ^ (d : ℝ) * volume B := by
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
  let C : NNReal := chartAreaConst d n (K + 1)
  calc
    H n d (f '' B) = H n d (⋃ m, f '' (B ∩ t m)) := by
      rw [← image_iUnion, hcover]
    _ ≤ ∑' m, H n d (f '' (B ∩ t m)) := measure_iUnion_le _
    _ ≤ ∑' m, (C : ℝ≥0∞) ^ (d : ℝ) * volume (B ∩ t m) :=
      tsum_le_tsum fun m => H_image_le_of_lipschitzOnWith (hlip m)
    _ = (C : ℝ≥0∞) ^ (d : ℝ) * ∑' m, volume (B ∩ t m) := ENNReal.tsum_mul_left
    _ = (C : ℝ≥0∞) ^ (d : ℝ) * volume (⋃ m, B ∩ t m) := by
      rw [measure_iUnion hdisj hmeas]
    _ = (C : ℝ≥0∞) ^ (d : ℝ) * volume B := by rw [hcover]

/-- A graph parametrization whose selected coordinate projection is the
identity has normalized projected image exactly equal to its base. -/
theorem baseCoordProjection_image_eq_of_right_inverse {n : ℕ} (I : Finset (Fin n))
    {B : Set (Space I.card)} {f : Space I.card → Space n}
    (hf : ∀ x ∈ B, baseCoordProjection I (f x) = x) :
    baseCoordProjection I '' (f '' B) = B := by
  ext y
  constructor
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    rwa [hf x hx]
  · intro hy
    exact ⟨f y, ⟨y, hy, rfl⟩, hf y hy⟩

/-- Quantitative `ENNReal` graph-chart bound by one ordinary coordinate
projection, with no area formula and no injectivity assumption beyond the
recorded coordinate right-inverse identity. -/
theorem H_image_le_base_projection {n : ℕ} (I : Finset (Fin n))
    {B : Set (Space I.card)} {f : Space I.card → Space n} {K : NNReal}
    (hBmeas : MeasurableSet B) (hf : DifferentiableOn ℝ f B)
    (hK : ∀ x ∈ B, ‖fderivWithin ℝ f B x‖₊ ≤ K)
    (hproj : ∀ x ∈ B, baseCoordProjection I (f x) = x) :
    H n I.card (f '' B) ≤ (chartAreaConst I.card n (K + 1) : ℝ≥0∞) ^ (I.card : ℝ) *
      volume (I.restrict '' (f '' B)) := by
  have hbase := baseCoordProjection_image_eq_of_right_inverse I hproj
  have hreindex : volume (I.restrict '' (f '' B)) = volume B := by
    rw [← restrictReindexEquiv_image_coordMap I (f '' B),
      volume_restrictReindexEquiv_image]
    change volume (baseCoordProjection I '' (f '' B)) = volume B
    rw [hbase]
  rw [hreindex]
  exact H_image_le_of_bounded_fderivWithin_chart hBmeas hf hK

/-- Real version of the graph-chart estimate on a bounded base. -/
theorem H_real_image_le_base_projection {n : ℕ} (I : Finset (Fin n))
    {B : Set (Space I.card)} {f : Space I.card → Space n} {K : NNReal}
    (hBmeas : MeasurableSet B) (hBbdd : IsBounded B) (hf : DifferentiableOn ℝ f B)
    (hK : ∀ x ∈ B, ‖fderivWithin ℝ f B x‖₊ ≤ K)
    (hproj : ∀ x ∈ B, baseCoordProjection I (f x) = x) :
    (H n I.card).real (f '' B) ≤
      ((chartAreaConst I.card n (K + 1) : ℝ≥0∞) ^ (I.card : ℝ)).toReal *
        volume.real (I.restrict '' (f '' B)) := by
  have hbase := baseCoordProjection_image_eq_of_right_inverse I hproj
  have hreindex : volume (I.restrict '' (f '' B)) = volume B := by
    rw [← restrictReindexEquiv_image_coordMap I (f '' B),
      volume_restrictReindexEquiv_image]
    change volume (baseCoordProjection I '' (f '' B)) = volume B
    rw [hbase]
  have hle := H_image_le_base_projection I hBmeas hf hK hproj
  rw [hreindex] at hle
  have hCtop : ((chartAreaConst I.card n (K + 1) : ℝ≥0∞) ^ (I.card : ℝ)) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (by exact ENNReal.coe_ne_top)
  rw [Measure.real_def, Measure.real_def, hreindex]
  calc
    (H n I.card (f '' B)).toReal ≤
        (((chartAreaConst I.card n (K + 1) : ℝ≥0∞) ^ (I.card : ℝ)) * volume B).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top hCtop hBbdd.measure_lt_top.ne) hle
    _ = ((chartAreaConst I.card n (K + 1) : ℝ≥0∞) ^ (I.card : ℝ)).toReal *
        (volume B).toReal := ENNReal.toReal_mul

/-- A single bounded graph chart, expressed in the exact nested coordinate sum
of Lemma 5.8.  Only the coefficient of the parametrizing projection is
nonzero. -/
theorem H_real_image_le_coordinate_sum {n : ℕ} (I : Finset (Fin n))
    {B : Set (Space I.card)} {f : Space I.card → Space n} {K : NNReal}
    (hBmeas : MeasurableSet B) (hBbdd : IsBounded B) (hf : DifferentiableOn ℝ f B)
    (hK : ∀ x ∈ B, ‖fderivWithin ℝ f B x‖₊ ≤ K)
    (hproj : ∀ x ∈ B, baseCoordProjection I (f x) = x) :
    ∃ E : Finset (Fin n) → ℝ,
      (H n I.card).real (f '' B) ≤
        ∑ J ∈ Finset.powersetCard I.card (Finset.univ : Finset (Fin n)),
          E J * volume.real (J.restrict '' (f '' B)) := by
  let w : ℝ := ((chartAreaConst I.card n (K + 1) : ℝ≥0∞) ^ (I.card : ℝ)).toReal
  refine ⟨fun J => if J = I then w else 0, ?_⟩
  have hI : I ∈ Finset.powersetCard I.card (Finset.univ : Finset (Fin n)) := by simp
  rw [Finset.sum_eq_single I]
  · simpa [w] using H_real_image_le_base_projection I hBmeas hBbdd hf hK hproj
  · intro J _ hJI
    simp [hJI]
  · intro hnot
    exact (hnot hI).elim

#print axioms H_image_le_of_bounded_fderivWithin_chart
#print axioms baseCoordProjection_image_eq_of_right_inverse
#print axioms H_image_le_base_projection
#print axioms H_real_image_le_base_projection
#print axioms H_real_image_le_coordinate_sum

end
end CountingOMinimal.GraphChart

namespace CountingOMinimal.GraphChart

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- A uniform finite graph-chart cover of all fibres.  There is one common
chart count and one common within-derivative bound.  Each chart has a
coordinate right inverse onto its bounded measurable base. -/
def UniformGraphChartCover {m n : ℕ} (Z : Set (Space (m + n))) (j : ℕ) : Prop :=
  ∃ (N : ℕ) (K : NNReal), ∀ T : Space m,
    ∃ (I : Fin N → Finset (Fin n))
      (B : ∀ q, Set (Space (I q).card))
      (F : ∀ q, Space (I q).card → Space n),
      (∀ q, (I q).card = j) ∧
      (∀ q, MeasurableSet (B q)) ∧
      (∀ q, IsBounded (B q)) ∧
      (∀ q, DifferentiableOn ℝ (F q) (B q)) ∧
      (∀ q, ∀ x ∈ B q, ‖fderivWithin ℝ (F q) (B q) x‖₊ ≤ K) ∧
      (∀ q, ∀ x ∈ B q, baseCoordProjection (I q) (F q x) = x) ∧
      fiber Z T = ⋃ q, F q '' B q

/-- **Reduction of the full family statement to a uniform graph-chart cover.**
The conclusion is verbatim Lemma 5.8; the remaining input is only the
explicit chart-decomposition property above, not an area/Crofton estimate. -/
theorem lemma_5_8_of_uniformGraphChartCover {m n : ℕ} (S : OMinStructure)
    (Z : Set (Space (m + n))) (hZ : S.IsDefinableFamily Z) (j : ℕ) (hj : 1 ≤ j)
    (hbdd : ∀ T : Space m, IsBounded (fiber Z T))
    (hdim : ∀ T : Space m, dim S n (fiber Z T) ≤ (j : WithBot ℕ))
    (hcover : UniformGraphChartCover Z j) :
    ∃ E : Finset (Fin n) → ℝ, ∀ T : Space m,
      (H n j).real (fiber Z T) ≤
        ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          E I * volume.real (I.restrict '' fiber Z T) := by
  obtain ⟨N, K, hcover⟩ := hcover
  let w : Finset (Fin n) → ℝ≥0∞ := fun I =>
    (chartAreaConst I.card n (K + 1) : ℝ≥0∞) ^ (I.card : ℝ)
  refine ⟨fun I => (N : ℝ) * (w I).toReal, fun T => ?_⟩
  obtain ⟨I, B, F, hcard, hmeas, hBbdd, hdiff, hK, hproj, hA⟩ := hcover T
  let G : Fin N → Set (Space n) := fun q => F q '' B q
  let P : Finset (Fin n) → ℝ≥0∞ := fun J => volume (J.restrict '' fiber Z T)
  have hGsub (q : Fin N) : G q ⊆ fiber Z T := by
    intro x hx
    rw [hA]
    exact mem_iUnion.mpr ⟨q, hx⟩
  have hwtop (J : Finset (Fin n)) : w J ≠ ⊤ := by
    dsimp [w]
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (by exact ENNReal.coe_ne_top)
  have hPtop (J : Finset (Fin n)) : P J ≠ ⊤ := by
    exact (volume_restrict_image_lt_top (hbdd T) J).ne
  have hchart (q : Fin N) : H n j (G q) ≤ w (I q) * P (I q) := by
    have h := H_image_le_base_projection (I q) (hmeas q) (hdiff q) (hK q) (hproj q)
    have hmono : volume ((I q).restrict '' G q) ≤ volume ((I q).restrict '' fiber Z T) := by
      exact measure_mono (image_mono (hGsub q))
    calc
      H n j (G q) ≤ w (I q) * volume ((I q).restrict '' G q) := by
        simpa only [G, w, hcard q] using h
      _ ≤ w (I q) * P (I q) := by
        exact mul_le_mul_right hmono _
  have hfull (q : Fin N) : H n j (G q) ≤
      ∑ J ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), w J * P J := by
    apply (hchart q).trans
    have hI : I q ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard q⟩
    exact Finset.single_le_sum
      (fun J _ => (show (0 : ℝ≥0∞) ≤ w J * P J from zero_le)) hI
  have hsum : H n j (fiber Z T) ≤ (N : ℝ≥0∞) *
      ∑ J ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), w J * P J := by
    calc
      H n j (fiber Z T) ≤ ∑' q : Fin N, H n j (G q) := by
        rw [hA]
        exact measure_iUnion_le _
      _ = ∑ q : Fin N, H n j (G q) := by rw [tsum_fintype]
      _ ≤ ∑ _q : Fin N, (∑ J ∈ Finset.powersetCard j
          (Finset.univ : Finset (Fin n)), w J * P J) :=
        Finset.sum_le_sum fun q _ => hfull q
      _ = (N : ℝ≥0∞) * ∑ J ∈ Finset.powersetCard j
          (Finset.univ : Finset (Fin n)), w J * P J := by simp
  have htop : (N : ℝ≥0∞) * (∑ J ∈ Finset.powersetCard j
      (Finset.univ : Finset (Fin n)), w J * P J) ≠ ⊤ := by
    apply ENNReal.mul_ne_top (by simp)
    exact ENNReal.sum_ne_top.mpr fun J _ => ENNReal.mul_ne_top (hwtop J) (hPtop J)
  rw [Measure.real_def]
  calc
    (H n j (fiber Z T)).toReal ≤ ((N : ℝ≥0∞) *
        ∑ J ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), w J * P J).toReal :=
      ENNReal.toReal_mono htop hsum
    _ = (N : ℝ) * (∑ J ∈ Finset.powersetCard j
        (Finset.univ : Finset (Fin n)), w J * P J).toReal := by
      rw [ENNReal.toReal_mul]
      simp
    _ = (N : ℝ) * ∑ J ∈ Finset.powersetCard j
        (Finset.univ : Finset (Fin n)), (w J * P J).toReal := by
      rw [ENNReal.toReal_sum]
      exact fun J _ => ENNReal.mul_ne_top (hwtop J) (hPtop J)
    _ = ∑ J ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ((N : ℝ) * (w J).toReal) * volume.real (J.restrict '' fiber Z T) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro J _
      rw [ENNReal.toReal_mul]
      dsimp [P]
      rw [Measure.real_def, mul_assoc]

#print axioms lemma_5_8_of_uniformGraphChartCover

end
end CountingOMinimal.GraphChart
