/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section5.GeneralDimAssembly
import CountingOMinimal.Section5.DimensionOne
import CountingOMinimal.Section5.LipschitzTransport
import CountingOMinimal.Section5.Lemma54Projections
import CountingOMinimal.Section5.Lemma58Degenerate
import CountingOMinimal.Section5.DefinableCrofton
import CountingOMinimal.Section5.MinimalCrofton

/-!
# §5: Lemma 5.8 at `j = 1`, proved

**Lemma 5.8 in dimension one**: for a definable family with bounded fibres and `dim Z_T ≤ 1`, there are
constants `E_i` with

  `(H n 1).real (Z_T) ≤ ∑_{i : Fin n} E_i · Vol_1(π_i (Z_T))`   for every `T`,

with `E` independent of `T`.  `lemma_5_8_j_one_proper` is the case `1 < n`, `lemma_5_8_j_one` the
full statement (`n ≤ 1` falling back to `Section5/Lemma58Degenerate.lean`'s `lemma_5_8_of_le`).

The proof: a bounded definable 1-set is a finite union of cells of index `≤ 1`; each 1-cell is
carried by an injective definable chart from an interval, whose coordinate functions are split into
finitely many monotone pieces (`exists_breakpoints`); the point multiplicity of each coordinate
projection is counted exactly (`pointMultOne`, `volume_coordOne_image_le_lintegral_pointMultOne`,
`pointMultOne_sUnion_finset`), and the sharp one-chart bound of `Section5/OneChartCrofton.lean` is
applied piecewise with the signed-speed reparametrization, at cost `curveTransportConst n`.  The
constant is a natural-number multiple of the uniform fibre bound, hence independent of `T`.

So of Lemma 5.8 only the cases `1 < j < n` remain: the codimension-one band case and the middle
codimensions.
-/

namespace CountingOMinimal

open MeasureTheory MeasureTheory.Measure Set Function Bornology Filter Topology
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- Projection to one coordinate, encoded in `Space 1`. -/
def coordOne {n : ℕ} (i : Fin n) (x : Space n) : Space 1 := fun _ => x i

@[simp] theorem coordOne_apply {n : ℕ} (i : Fin n) (x : Space n) (j : Fin 1) :
    coordOne i x j = x i := rfl

lemma lipschitzWith_coordOne {n : ℕ} (i : Fin n) : LipschitzWith 1 (coordOne i) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).2
  intro j
  exact dist_le_pi_dist x y i

/-- A one-coordinate fibre. -/
def sliceOne {n : ℕ} (A : Set (Space n)) (i : Fin n) (y : Space 1) : Set (Space n) :=
  {x | x ∈ A ∧ coordOne i x = y}

/-- Ordinary cardinality of a one-coordinate fibre. -/
def pointMultOne {n : ℕ} (A : Set (Space n)) (i : Fin n) (y : Space 1) : ℝ≥0∞ :=
  ((sliceOne A i y).encard : ℝ≥0∞)

/-- Number of connected components of a one-coordinate fibre. -/
def compMultOne {n : ℕ} (A : Set (Space n)) (i : Fin n) (y : Space 1) : ℝ≥0∞ :=
  (ENat.card (ConnectedComponents ↥(sliceOne A i y)) : ℝ≥0∞)

lemma pointMultOne_union {n : ℕ} {A B : Set (Space n)} (hAB : Disjoint A B)
    (i : Fin n) (y : Space 1) :
    pointMultOne (A ∪ B) i y = pointMultOne A i y + pointMultOne B i y := by
  have hset : sliceOne (A ∪ B) i y = sliceOne A i y ∪ sliceOne B i y := by
    ext x
    simp only [sliceOne, mem_union, mem_setOf_eq]
    tauto
  have hdisj : Disjoint (sliceOne A i y) (sliceOne B i y) :=
    hAB.mono (fun _ hx => hx.1) (fun _ hx => hx.1)
  simp only [pointMultOne, hset, Set.encard_union_eq hdisj, ENat.toENNReal_add]

lemma volume_coordOne_image_le_lintegral_pointMultOne {n : ℕ} {A : Set (Space n)}
    (i : Fin n) (hmeas : MeasurableSet (coordOne i '' A)) :
    volume (coordOne i '' A) ≤ ∫⁻ y, pointMultOne A i y := by
  rw [← lintegral_indicator_one hmeas]
  apply lintegral_mono
  intro y
  by_cases hy : y ∈ coordOne i '' A
  · obtain ⟨x, hxA, hxy⟩ := hy
    rw [Set.indicator_of_mem (show y ∈ coordOne i '' A from ⟨x, hxA, hxy⟩)]
    change (1 : ℝ≥0∞) ≤ ((sliceOne A i y).encard : ℝ≥0∞)
    have hnon : (sliceOne A i y).Nonempty := ⟨x, hxA, hxy⟩
    have hle : 1 ≤ (sliceOne A i y).encard := Set.one_le_encard_iff_nonempty.mpr hnon
    exact ENat.toENNReal_mono hle
  · rw [Set.indicator_of_notMem hy]
    exact bot_le

lemma pointMultOne_sUnion_finset {n : ℕ} (D : Finset (Set (Space n)))
    (hdisj : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B) (i : Fin n) (y : Space 1) :
    pointMultOne (⋃₀ (D : Set (Set (Space n)))) i y =
      ∑ A ∈ D, pointMultOne A i y := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [pointMultOne, sliceOne]
  | @insert A D hAD ih =>
      have hA : Disjoint A (⋃₀ (D : Set (Set (Space n)))) := by
        rw [Set.disjoint_left]
        intro x hxA hx
        obtain ⟨B, hBD, hxB⟩ := hx
        have hBD' : B ∈ insert A D := Finset.mem_insert_of_mem hBD
        exact Set.disjoint_left.1 (hdisj A (Finset.mem_insert_self A D) B hBD'
          (by intro h; subst B; exact hAD hBD)) hxA hxB
      have hdisj' : ∀ B ∈ D, ∀ C ∈ D, B ≠ C → Disjoint B C := by
        intro B hB C hC hBC
        exact hdisj B (Finset.mem_insert_of_mem hB) C (Finset.mem_insert_of_mem hC) hBC
      have ih' := ih hdisj'
      rw [Finset.coe_insert, sUnion_insert, pointMultOne_union hA, ih']
      exact (Finset.sum_insert (f := fun B : Set (Space n) => pointMultOne B i y) hAD).symm

/-- Finite disjoint pieces have total projected length at most the fibre
multiplicity integral of their union. -/
lemma sum_volume_coordOne_le_lintegral_pointMultOne_sUnion {n : ℕ}
    (D : Finset (Set (Space n)))
    (hdisj : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B)
    (i : Fin n) (hmeas : ∀ A ∈ D, MeasurableSet (coordOne i '' A)) :
    (∑ A ∈ D, volume (coordOne i '' A)) ≤
      ∫⁻ y, pointMultOne (⋃₀ (D : Set (Set (Space n)))) i y := by
  classical
  calc
    (∑ A ∈ D, volume (coordOne i '' A)) =
        ∑ A ∈ D, ∫⁻ y, (coordOne i '' A).indicator (fun _ => (1 : ℝ≥0∞)) y := by
      apply Finset.sum_congr rfl
      intro A hA
      exact (lintegral_indicator_one (hmeas A hA)).symm
    _ = ∫⁻ y, ∑ A ∈ D, (coordOne i '' A).indicator (fun _ => (1 : ℝ≥0∞)) y := by
      rw [lintegral_finsetSum]
      intro A hA
      exact measurable_const.indicator (hmeas A hA)
    _ ≤ ∫⁻ y, pointMultOne (⋃₀ (D : Set (Set (Space n)))) i y := by
      apply lintegral_mono
      intro y
      rw [pointMultOne_sUnion_finset D hdisj i y]
      apply Finset.sum_le_sum
      intro A hA
      by_cases hy : y ∈ coordOne i '' A
      · obtain ⟨x, hxA, hxy⟩ := hy
        rw [Set.indicator_of_mem (show y ∈ coordOne i '' A from ⟨x, hxA, hxy⟩)]
        change (1 : ℝ≥0∞) ≤ ((sliceOne A i y).encard : ℝ≥0∞)
        have hnon : (sliceOne A i y).Nonempty := ⟨x, hxA, hxy⟩
        have hle : 1 ≤ (sliceOne A i y).encard := Set.one_le_encard_iff_nonempty.mpr hnon
        exact ENat.toENNReal_mono hle
      · rw [Set.indicator_of_notMem hy]
        exact bot_le

/-- Volume and diameter agree on bounded order-connected subsets of the line. -/
lemma volume_eq_ediam_of_ordConnected {A : Set ℝ} (hA : A.OrdConnected)
    (hbdd : Bornology.IsBounded A) : volume A = Metric.ediam A := by
  apply le_antisymm (Real.volume_le_diam A)
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  rw [Real.ediam_eq hbdd, ← Real.volume_Ioo]
  exact measure_mono (IsConnected.Ioo_csInf_csSup_subset
    ⟨hne, hA.isPreconnected⟩ hbdd.bddBelow hbdd.bddAbove)

lemma isBounded_real_image_of_bound {f : ℝ → ℝ} {I : Set ℝ} {C : ℝ}
    (hC : ∀ t ∈ I, |f t| ≤ C) : Bornology.IsBounded (f '' I) := by
  apply (Metric.isBounded_Icc (-C) C).subset
  rintro y ⟨t, ht, rfl⟩
  exact abs_le.mp (hC t ht)

lemma ediam_sum_image_le {n : ℕ} (f : Fin n → ℝ → ℝ) (I : Set ℝ) :
    Metric.ediam ((fun t => ∑ i, f i t) '' I) ≤ ∑ i, Metric.ediam (f i '' I) := by
  apply Metric.ediam_le_iff.2
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  have hdist : dist (∑ i, f i s) (∑ i, f i t) ≤ ∑ i, dist (f i s) (f i t) :=
    dist_sum_sum_le _ _ _
  calc
    edist (∑ i, f i s) (∑ i, f i t) = ENNReal.ofReal (dist (∑ i, f i s) (∑ i, f i t)) :=
      edist_dist _ _
    _ ≤ ENNReal.ofReal (∑ i, dist (f i s) (f i t)) := ENNReal.ofReal_le_ofReal hdist
    _ = ∑ i, ENNReal.ofReal (dist (f i s) (f i t)) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      exact fun _ _ => dist_nonneg
    _ = ∑ i, edist (f i s) (f i t) := by simp only [edist_dist]
    _ ≤ ∑ i, Metric.ediam (f i '' I) := by
      apply Finset.sum_le_sum
      intro i _
      exact Metric.edist_le_ediam_of_mem ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩

/-- Reduced signed speed: unlike `OneDim.signedSpeed`, no artificial parameter
is added, so its length is charged entirely to coordinate variations. -/
def reducedSpeed {n : ℕ} (σ : Fin n → ℝ) (γ : ℝ → Space n) (t : ℝ) : ℝ :=
  ∑ i, σ i * γ t i

def reducedCurveParam {n : ℕ} (σ : Fin n → ℝ) (γ : ℝ → Space n) (I : Set ℝ)
    (u : Space 1) : Space n := γ (Function.invFunOn (reducedSpeed σ γ) I (u 0))

lemma reducedSpeed_sub {n : ℕ} (σ : Fin n → ℝ) (γ : ℝ → Space n) (s t : ℝ) :
    reducedSpeed σ γ t - reducedSpeed σ γ s =
      ∑ i, (σ i * γ t i - σ i * γ s i) := by
  simp only [reducedSpeed, Finset.sum_sub_distrib]

lemma monotoneOn_reducedSpeed {n : ℕ} {σ : Fin n → ℝ} {γ : ℝ → Space n} {I : Set ℝ}
    (hmono : ∀ i, MonotoneOn (fun t => σ i * γ t i) I) :
    MonotoneOn (reducedSpeed σ γ) I := by
  intro s hs t ht hst
  apply Finset.sum_le_sum
  intro i _
  exact hmono i hs ht hst

lemma strictMonoOn_reducedSpeed_of_strict {n : ℕ} {σ : Fin n → ℝ} {γ : ℝ → Space n}
    {I : Set ℝ} (hmono : ∀ i, MonotoneOn (fun t => σ i * γ t i) I)
    (k : Fin n) (hk : StrictMonoOn (fun t => σ k * γ t k) I) :
    StrictMonoOn (reducedSpeed σ γ) I := by
  intro s hs t ht hst
  apply Finset.sum_lt_sum
  · intro i hi
    exact hmono i hs ht hst.le
  · exact ⟨k, Finset.mem_univ k, hk hs ht hst⟩

lemma coord_dist_le_reducedSpeed_sub {n : ℕ} {σ : Fin n → ℝ} {γ : ℝ → Space n}
    {I : Set ℝ} {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hmono : ∀ i, MonotoneOn (fun t => σ i * γ t i) I) (i : Fin n) :
    dist (γ t i) (γ s i) ≤ reducedSpeed σ γ t - reducedSpeed σ γ s := by
  have hdiff (j : Fin n) : 0 ≤ σ j * γ t j - σ j * γ s j :=
    sub_nonneg.mpr (hmono j hs ht hst)
  have heq : |γ t i - γ s i| = σ i * γ t i - σ i * γ s i := by
    have hd := hdiff i
    rcases hσ i with hi | hi
    · simp only [hi, one_mul] at hd ⊢
      exact abs_of_nonneg hd
    · simp only [hi, neg_mul, one_mul] at hd ⊢
      rw [abs_of_nonpos (by linarith : γ t i - γ s i ≤ 0)]
      ring
  rw [Real.dist_eq, heq, reducedSpeed_sub]
  exact Finset.single_le_sum (fun j _ => hdiff j) (Finset.mem_univ i)

lemma reducedCurveParam_oneReal {n : ℕ} {σ : Fin n → ℝ} {γ : ℝ → Space n}
    {I : Set ℝ} {s : ℝ} (hs : s ∈ I) (hg : StrictMonoOn (reducedSpeed σ γ) I) :
    reducedCurveParam σ γ I (OneDim.oneReal (reducedSpeed σ γ s)) = γ s := by
  have hmem : Function.invFunOn (reducedSpeed σ γ) I (reducedSpeed σ γ s) ∈ I :=
    Function.invFunOn_mem ⟨s, hs, rfl⟩
  have heq := Function.invFunOn_eq (f := reducedSpeed σ γ) ⟨s, hs, rfl⟩
  have hrs : Function.invFunOn (reducedSpeed σ γ) I (reducedSpeed σ γ s) = s :=
    hg.injOn hmem hs heq
  simp only [reducedCurveParam, OneDim.oneReal]
  rw [hrs]

lemma lipschitzOnWith_reducedCurveParam {n : ℕ} {σ : Fin n → ℝ} {γ : ℝ → Space n}
    {I : Set ℝ} (hg : StrictMonoOn (reducedSpeed σ γ) I)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hmono : ∀ i, MonotoneOn (fun t => σ i * γ t i) I) :
    LipschitzOnWith 1 (reducedCurveParam σ γ I)
      (OneDim.oneReal '' (reducedSpeed σ γ '' I)) := by
  apply LipschitzOnWith.of_dist_le_mul
  rintro u ⟨v, ⟨s, hs, rfl⟩, rfl⟩ w ⟨z, ⟨t, ht, rfl⟩, rfl⟩
  simp only [NNReal.coe_one, one_mul]
  rw [reducedCurveParam_oneReal hs hg, reducedCurveParam_oneReal ht hg]
  have hdist : dist (OneDim.oneReal (reducedSpeed σ γ s))
      (OneDim.oneReal (reducedSpeed σ γ t)) = dist (reducedSpeed σ γ s) (reducedSpeed σ γ t) := by
    change dist (fun _ : Fin 1 => reducedSpeed σ γ s)
      (fun _ : Fin 1 => reducedSpeed σ γ t) = dist _ _
    exact dist_pi_const _ _
  rw [hdist]
  apply (dist_pi_le_iff dist_nonneg).2
  intro i
  rcases le_total s t with hst | hts
  · have hc := coord_dist_le_reducedSpeed_sub hs ht hst hσ hmono i
    have hgs : reducedSpeed σ γ s ≤ reducedSpeed σ γ t := hg.monotoneOn hs ht hst
    rw [Real.dist_eq (reducedSpeed σ γ s) (reducedSpeed σ γ t),
      abs_of_nonpos (sub_nonpos.mpr hgs)]
    rw [dist_comm (γ s i) (γ t i)]
    simpa only [neg_sub] using hc
  · have hc := coord_dist_le_reducedSpeed_sub ht hs hts hσ hmono i
    have hgs : reducedSpeed σ γ t ≤ reducedSpeed σ γ s := hg.monotoneOn ht hs hts
    rw [Real.dist_eq (reducedSpeed σ γ s) (reducedSpeed σ γ t),
      abs_of_nonneg (sub_nonneg.mpr hgs)]
    exact hc

lemma reducedCurveParam_image {n : ℕ} {σ : Fin n → ℝ} {γ : ℝ → Space n}
    {I : Set ℝ} (hg : StrictMonoOn (reducedSpeed σ γ) I) :
    reducedCurveParam σ γ I '' (OneDim.oneReal '' (reducedSpeed σ γ '' I)) = γ '' I := by
  ext p
  constructor
  · rintro ⟨u, ⟨v, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩
    rw [reducedCurveParam_oneReal hs hg]
    exact ⟨s, hs, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨OneDim.oneReal (reducedSpeed σ γ s),
      ⟨reducedSpeed σ γ s, ⟨s, hs, rfl⟩, rfl⟩, reducedCurveParam_oneReal hs hg⟩

/-- The measurable equivalence `ℝ ≃ Space 1`, inverse to evaluation at zero. -/
def realToSpaceOneEquiv : ℝ ≃ᵐ Space 1 :=
  (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)).symm

@[simp] theorem realToSpaceOneEquiv_apply (t : ℝ) :
    realToSpaceOneEquiv t = OneDim.oneReal t := rfl

lemma volume_oneReal_image (A : Set ℝ) :
    volume (OneDim.oneReal '' A) = volume A := by
  let e := realToSpaceOneEquiv
  have hmp : MeasurePreserving e := MeasurePreserving.symm
    (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ))
    (MeasureTheory.volume_preserving_piUnique (fun _ : Fin 1 => ℝ))
  have he : (e : ℝ → Space 1) = OneDim.oneReal := rfl
  rw [← he]
  have h := hmp.measure_preimage_equiv (e '' A)
  rw [Set.preimage_image_eq _ e.injective] at h
  exact h.symm

lemma measurableSet_oneReal_image {A : Set ℝ} (hA : MeasurableSet A) :
    MeasurableSet (OneDim.oneReal '' A) := by
  exact realToSpaceOneEquiv.measurableSet_image.2 hA

/-- The explicit norm constant in the Lipschitz transport theorem from a real
parameter interval to `Space n`. -/
def curveTransportConst (n : ℕ) : NNReal :=
  let eDom := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)
  let eCod := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  ‖(eCod.symm : Space n →L[ℝ] EuclideanSpace ℝ (Fin n))‖₊ *
    (1 * ‖(eDom : EuclideanSpace ℝ (Fin 1) →L[ℝ] Space 1)‖₊)

lemma H_curve_le_reducedSpeed_volume {n : ℕ} {σ : Fin n → ℝ} {γ : ℝ → Space n}
    {I : Set ℝ} (hg : StrictMonoOn (reducedSpeed σ γ) I)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hmono : ∀ i, MonotoneOn (fun t => σ i * γ t i) I) :
    H n 1 (γ '' I) ≤ (curveTransportConst n : ℝ≥0∞) * volume (reducedSpeed σ γ '' I) := by
  have hle := H_image_le_of_lipschitzOnWith_general (j := 1)
    (B := OneDim.oneReal '' (reducedSpeed σ γ '' I))
    (lipschitzOnWith_reducedCurveParam hg hσ hmono)
  rw [reducedCurveParam_image hg] at hle
  simpa only [Nat.cast_one, ENNReal.rpow_one, H_card_eq_volume_proved,
    volume_oneReal_image, curveTransportConst] using hle

lemma ediam_neg_image (A : Set ℝ) : Metric.ediam ((fun x : ℝ => -x) '' A) = Metric.ediam A := by
  exact isometry_neg.ediam_image A

lemma coordOne_image_curve {n : ℕ} (γ : ℝ → Space n) (I : Set ℝ) (i : Fin n) :
    coordOne i '' (γ '' I) = OneDim.oneReal '' ((fun t => γ t i) '' I) := by
  rw [Set.image_image, Set.image_image]
  congr 1

/-- Quantitative length of a curve on an interval where every coordinate is
continuous and constant, strictly increasing, or strictly decreasing. -/
theorem H_curve_le_sum_volume_coordOne_of_regular {n : ℕ}
    {γ : ℝ → Space n} {I : Set ℝ} {C : ℝ} (hI : I.OrdConnected)
    (hcont : ∀ i, ContinuousOn (fun t => γ t i) I)
    (hreg : ∀ i, (∀ s ∈ I, ∀ t ∈ I, γ s i = γ t i) ∨
      StrictMonoOn (fun t => γ t i) I ∨ StrictAntiOn (fun t => γ t i) I)
    (hbound : ∀ t ∈ I, ∀ i, |γ t i| ≤ C) :
    H n 1 (γ '' I) ≤
      (curveTransportConst n : ℝ≥0∞) * ∑ i, volume (coordOne i '' (γ '' I)) := by
  classical
  have hex (i : Fin n) : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      MonotoneOn (fun t => σ * γ t i) I ∧
      ((∀ s ∈ I, ∀ t ∈ I, γ s i = γ t i) ∨
        StrictMonoOn (fun t => σ * γ t i) I) := by
    rcases hreg i with hconst | hmono | hanti
    · refine ⟨1, Or.inl rfl, ?_, Or.inl hconst⟩
      intro s hs t ht hst
      simp only [one_mul, hconst s hs t ht, le_refl]
    · exact ⟨1, Or.inl rfl, by simpa using hmono.monotoneOn,
        Or.inr (by simpa using hmono)⟩
    · refine ⟨-1, Or.inr rfl, ?_, Or.inr ?_⟩
      · intro s hs t ht hst
        simp only [neg_mul, one_mul]
        exact neg_le_neg (hanti.antitoneOn hs ht hst)
      · intro s hs t ht hst
        simp only [neg_mul, one_mul]
        exact neg_lt_neg (hanti hs ht hst)
  choose σ hσ hmono hstatus using hex
  by_cases hflat : ∀ i, ∀ s ∈ I, ∀ t ∈ I, γ s i = γ t i
  · have hsub : (γ '' I).Subsingleton := by
      rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
      funext i
      exact hflat i s hs t ht
    have hnull : H n 1 (γ '' I) = 0 := by
      rcases (γ '' I).eq_empty_or_nonempty with hempty | hne
      · rw [hempty]
        simp
      · obtain ⟨p, hp⟩ := hne
        have heq : γ '' I = {p} := by
          apply Subset.antisymm
          · intro x hx
            exact hsub hx hp
          · exact Set.singleton_subset_iff.mpr hp
        rw [heq]
        exact OneDim.IsJRectifiable.higher_measure_eq_zero
          (OneDim.isJRectifiable_singleton_zero p) zero_lt_one
    rw [hnull]
    exact bot_le
  · push_neg at hflat
    obtain ⟨k, s, hs, t, ht, hne⟩ := hflat
    have hk : StrictMonoOn (fun u => σ k * γ u k) I := by
      rcases hstatus k with hc | hk
      · exact False.elim (hne (hc s hs t ht))
      · exact hk
    have hg : StrictMonoOn (reducedSpeed σ γ) I :=
      strictMonoOn_reducedSpeed_of_strict hmono k hk
    apply (H_curve_le_reducedSpeed_volume hg hσ hmono).trans
    gcongr
    have hcontσ (i : Fin n) : ContinuousOn (fun u => σ i * γ u i) I :=
      continuousOn_const.mul (hcont i)
    have hord (i : Fin n) : ((fun u => σ i * γ u i) '' I).OrdConnected :=
      isPreconnected_iff_ordConnected.mp (hI.isPreconnected.image _ (hcontσ i))
    have hordγ (i : Fin n) : ((fun u => γ u i) '' I).OrdConnected :=
      isPreconnected_iff_ordConnected.mp (hI.isPreconnected.image _ (hcont i))
    have hboundσ (i : Fin n) : Bornology.IsBounded ((fun u => σ i * γ u i) '' I) := by
      apply isBounded_real_image_of_bound (C := C)
      intro u hu
      rcases hσ i with hi | hi <;> simp [hi, hbound u hu i]
    have hboundγ (i : Fin n) : Bornology.IsBounded ((fun u => γ u i) '' I) :=
      isBounded_real_image_of_bound (C := C) (fun u hu => hbound u hu i)
    have hboundSpeed : Bornology.IsBounded (reducedSpeed σ γ '' I) := by
      have hle : reducedSpeed σ γ '' I ⊆
          Set.Icc (-(n : ℝ) * C) ((n : ℝ) * C) := by
        rintro y ⟨u, hu, rfl⟩
        have hterm (i : Fin n) : |σ i * γ u i| ≤ C := by
          rcases hσ i with hi | hi <;> simp [hi, hbound u hu i]
        have habs : |∑ i, σ i * γ u i| ≤ (n : ℝ) * C := by
          calc
            |∑ i, σ i * γ u i| ≤ ∑ i, |σ i * γ u i| := by
              simpa using Finset.abs_sum_le_sum_abs (fun i : Fin n => σ i * γ u i) Finset.univ
            _ ≤ ∑ _i : Fin n, C := Finset.sum_le_sum (fun i _ => hterm i)
            _ = (n : ℝ) * C := by simp [nsmul_eq_mul]
        have hh := abs_le.mp habs
        dsimp [Set.mem_Icc, reducedSpeed] at hh ⊢
        constructor <;> linarith [hh.1, hh.2]
      exact (Metric.isBounded_Icc _ _).subset hle
    calc
      volume (reducedSpeed σ γ '' I) = Metric.ediam (reducedSpeed σ γ '' I) := by
        apply volume_eq_ediam_of_ordConnected _ hboundSpeed
        exact isPreconnected_iff_ordConnected.mp
          (hI.isPreconnected.image _ (continuousOn_finsetSum _ (fun i _ => hcontσ i)))
      _ ≤ ∑ i, Metric.ediam ((fun u => σ i * γ u i) '' I) := ediam_sum_image_le _ _
      _ = ∑ i, volume ((fun u => σ i * γ u i) '' I) := by
        apply Finset.sum_congr rfl
        intro i _
        exact (volume_eq_ediam_of_ordConnected (hord i) (hboundσ i)).symm
      _ = ∑ i, volume ((fun u => γ u i) '' I) := by
        apply Finset.sum_congr rfl
        intro i _
        rcases hσ i with hi | hi
        · simp [hi]
        · have himg : (fun u => σ i * γ u i) '' I =
              (fun x : ℝ => -x) '' ((fun u => γ u i) '' I) := by
            rw [hi]
            simp only [neg_mul, one_mul]
            rw [Set.image_image]
          rw [himg, volume_eq_ediam_of_ordConnected (himg ▸ hord i) (himg ▸ hboundσ i),
            ediam_neg_image, ← volume_eq_ediam_of_ordConnected (hordγ i) (hboundγ i)]
      _ = ∑ i, volume (coordOne i '' (γ '' I)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [coordOne_image_curve, volume_oneReal_image]
      _ = ∑ i, volume (coordOne i '' (γ '' I)) := rfl

/-- Integral multiplicity form of the regular-curve estimate. -/
theorem H_curve_le_lintegral_pointMultOne_of_regular {n : ℕ}
    {γ : ℝ → Space n} {I : Set ℝ} {C : ℝ} (hI : I.OrdConnected)
    (hcont : ∀ i, ContinuousOn (fun t => γ t i) I)
    (hreg : ∀ i, (∀ s ∈ I, ∀ t ∈ I, γ s i = γ t i) ∨
      StrictMonoOn (fun t => γ t i) I ∨ StrictAntiOn (fun t => γ t i) I)
    (hbound : ∀ t ∈ I, ∀ i, |γ t i| ≤ C) :
    H n 1 (γ '' I) ≤
      (curveTransportConst n : ℝ≥0∞) * ∑ i, ∫⁻ y, pointMultOne (γ '' I) i y := by
  apply (H_curve_le_sum_volume_coordOne_of_regular hI hcont hreg hbound).trans
  gcongr
  apply volume_coordOne_image_le_lintegral_pointMultOne
  rw [coordOne_image_curve]
  have hord : ((fun t => γ t i) '' I).OrdConnected :=
    isPreconnected_iff_ordConnected.mp (hI.isPreconnected.image _ (hcont i))
  exact measurableSet_oneReal_image hord.measurableSet

/-- A finite disjoint cover with a quantitative one-dimensional Crofton bound. -/
def OneDimCroftonData (n : ℕ) (C : ℝ≥0∞) (A : Set (Space n)) : Prop :=
  ∃ D : Finset (Set (Space n)),
    (∀ B ∈ D, ∀ i, MeasurableSet (coordOne i '' B)) ∧
    (∀ B ∈ D, ∀ B' ∈ D, B ≠ B' → Disjoint B B') ∧
    A = ⋃₀ (D : Set (Set (Space n))) ∧
    H n 1 A ≤ C * ∑ i, ∑ B ∈ D, volume (coordOne i '' B)

lemma oneDimCrofton_of_data {n : ℕ} {C : ℝ≥0∞} {A : Set (Space n)}
    (h : OneDimCroftonData n C A) :
    H n 1 A ≤ C * ∑ i, ∫⁻ y, pointMultOne A i y := by
  obtain ⟨D, hmeas, hdisj, hunion, hbound⟩ := h
  calc
    H n 1 A ≤ C * ∑ i, ∑ B ∈ D, volume (coordOne i '' B) := hbound
    _ ≤ C * ∑ i, ∫⁻ y, pointMultOne A i y := by
      gcongr
      rw [hunion]
      exact sum_volume_coordOne_le_lintegral_pointMultOne_sUnion D hdisj i
        (fun B hB => hmeas B hB i)

lemma oneDimCroftonData_regular {n : ℕ}
    {γ : ℝ → Space n} {I : Set ℝ} {C : ℝ} (hI : I.OrdConnected)
    (hcont : ∀ i, ContinuousOn (fun t => γ t i) I)
    (hreg : ∀ i, (∀ s ∈ I, ∀ t ∈ I, γ s i = γ t i) ∨
      StrictMonoOn (fun t => γ t i) I ∨ StrictAntiOn (fun t => γ t i) I)
    (hbound : ∀ t ∈ I, ∀ i, |γ t i| ≤ C) :
    OneDimCroftonData n (curveTransportConst n : ℝ≥0∞) (γ '' I) := by
  refine ⟨{γ '' I}, ?_, ?_, by simp, ?_⟩
  · intro A hA i
    rw [Finset.mem_singleton] at hA
    subst A
    rw [coordOne_image_curve]
    have hord : ((fun t => γ t i) '' I).OrdConnected :=
      isPreconnected_iff_ordConnected.mp (hI.isPreconnected.image _ (hcont i))
    exact measurableSet_oneReal_image hord.measurableSet
  · simp
  · simpa using H_curve_le_sum_volume_coordOne_of_regular hI hcont hreg hbound

lemma oneDimCroftonData_singleton {n : ℕ} (p : Space n) :
    OneDimCroftonData n (curveTransportConst n : ℝ≥0∞) ({p} : Set (Space n)) := by
  refine ⟨{{p}}, ?_, ?_, by simp, ?_⟩
  · intro A hA i
    rw [Finset.mem_singleton] at hA
    subst A
    simp
  · simp
  · have hnull : H n 1 ({p} : Set (Space n)) = 0 :=
      OneDim.IsJRectifiable.higher_measure_eq_zero
        (OneDim.isJRectifiable_singleton_zero p) zero_lt_one
    rw [hnull]
    exact bot_le

lemma oneDimCroftonData_union {n : ℕ} {C : ℝ≥0∞} {A B : Set (Space n)}
    (hAB : Disjoint A B) (hA : OneDimCroftonData n C A)
    (hB : OneDimCroftonData n C B) : OneDimCroftonData n C (A ∪ B) := by
  classical
  obtain ⟨DA, hAmeas, hAdisj, hAunion, hAbound⟩ := hA
  obtain ⟨DB, hBmeas, hBdisj, hBunion, hBbound⟩ := hB
  have hsubA {P : Set (Space n)} (hP : P ∈ DA) : P ⊆ A := by
    rw [hAunion]
    exact subset_sUnion_of_mem hP
  have hsubB {P : Set (Space n)} (hP : P ∈ DB) : P ⊆ B := by
    rw [hBunion]
    exact subset_sUnion_of_mem hP
  refine ⟨DA ∪ DB, ?_, ?_, ?_, ?_⟩
  · intro P hP i
    rcases Finset.mem_union.1 hP with hPA | hPB
    · exact hAmeas P hPA i
    · exact hBmeas P hPB i
  · intro P hP Q hQ hPQ
    rcases Finset.mem_union.1 hP with hPA | hPB
    · rcases Finset.mem_union.1 hQ with hQA | hQB
      · exact hAdisj P hPA Q hQA hPQ
      · exact hAB.mono (hsubA hPA) (hsubB hQB)
    · rcases Finset.mem_union.1 hQ with hQA | hQB
      · exact (hAB.symm).mono (hsubB hPB) (hsubA hQA)
      · exact hBdisj P hPB Q hQB hPQ
  · rw [hAunion, hBunion, Finset.coe_union, sUnion_union]
  · have hPempty {P : Set (Space n)} (hPA : P ∈ DA) (hPB : P ∈ DB) : P = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro x hx
      exact Set.disjoint_left.1 hAB (hsubA hPA hx) (hsubB hPB hx)
    have heq : (∑ i, ∑ P ∈ DA, volume (coordOne i '' P)) +
        (∑ i, ∑ P ∈ DB, volume (coordOne i '' P)) =
          ∑ i, ∑ P ∈ DA ∪ DB, volume (coordOne i '' P) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hinter : (∑ P ∈ DA ∩ DB, volume (coordOne i '' P)) = 0 := by
        apply Finset.sum_eq_zero
        intro P hP
        rw [Finset.mem_inter] at hP
        rw [hPempty hP.1 hP.2]
        simp
      rw [← Finset.sum_union_inter, hinter, add_zero]
    calc
      H n 1 (A ∪ B) ≤ H n 1 A + H n 1 B := measure_union_le _ _
      _ ≤ C * (∑ i, ∑ P ∈ DA, volume (coordOne i '' P)) +
          C * (∑ i, ∑ P ∈ DB, volume (coordOne i '' P)) := add_le_add hAbound hBbound
      _ = C * ∑ i, ∑ P ∈ DA ∪ DB, volume (coordOne i '' P) := by
        rw [← mul_add, heq]

/-- Breakpoint assembly for an injective curve. -/
theorem oneDimCroftonData_curve_of_breakpoint_pieces {n : ℕ}
    (F : Finset ℝ) {γ : ℝ → Space n} {a b : ℝ} (hab : a < b)
    (hF : ∀ z ∈ F, a < z ∧ z < b) (hinj : InjOn γ (Ioo a b))
    (hpieces : ∀ x y : ℝ, a ≤ x → x < y → y ≤ b →
      (∀ z ∈ F, ¬ (x < z ∧ z < y)) →
      OneDimCroftonData n (curveTransportConst n : ℝ≥0∞) (γ '' Ioo x y)) :
    OneDimCroftonData n (curveTransportConst n : ℝ≥0∞) (γ '' Ioo a b) := by
  classical
  induction F using Finset.strongInduction generalizing a b with
  | H F ih =>
      by_cases h0 : F.Nonempty
      · obtain ⟨z, hzF⟩ := h0
        have hzab := hF z hzF
        let FL := F.filter (fun w => w < z)
        let FR := F.filter (fun w => z < w)
        have hFLss : FL ⊂ F := by
          apply (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
          exact ⟨z, hzF, by simp [FL]⟩
        have hFRss : FR ⊂ F := by
          apply (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
          exact ⟨z, hzF, by simp [FR]⟩
        have hFL : ∀ w ∈ FL, a < w ∧ w < z := by
          intro w hw
          obtain ⟨hwF, hwz⟩ := Finset.mem_filter.mp hw
          exact ⟨(hF w hwF).1, hwz⟩
        have hFR : ∀ w ∈ FR, z < w ∧ w < b := by
          intro w hw
          obtain ⟨hwF, hzw⟩ := Finset.mem_filter.mp hw
          exact ⟨hzw, (hF w hwF).2⟩
        have hIooL : Ioo a z ⊆ Ioo a b := fun u hu => ⟨hu.1, hu.2.trans hzab.2⟩
        have hIooR : Ioo z b ⊆ Ioo a b := fun u hu => ⟨hzab.1.trans hu.1, hu.2⟩
        have hpL : ∀ x y : ℝ, a ≤ x → x < y → y ≤ z →
            (∀ w ∈ FL, ¬ (x < w ∧ w < y)) →
            OneDimCroftonData n (curveTransportConst n : ℝ≥0∞) (γ '' Ioo x y) := by
          intro x y hax hxy hyz havoid
          apply hpieces x y hax hxy (hyz.trans hzab.2.le)
          intro w hwF hwy
          exact havoid w (Finset.mem_filter.mpr ⟨hwF, hwy.2.trans_le hyz⟩) hwy
        have hpR : ∀ x y : ℝ, z ≤ x → x < y → y ≤ b →
            (∀ w ∈ FR, ¬ (x < w ∧ w < y)) →
            OneDimCroftonData n (curveTransportConst n : ℝ≥0∞) (γ '' Ioo x y) := by
          intro x y hzx hxy hyb havoid
          apply hpieces x y (hzab.1.le.trans hzx) hxy hyb
          intro w hwF hwy
          exact havoid w (Finset.mem_filter.mpr ⟨hwF, hzx.trans_lt hwy.1⟩) hwy
        have hL := ih FL hFLss hzab.1 hFL (hinj.mono hIooL) hpL
        have hR := ih FR hFRss hzab.2 hFR (hinj.mono hIooR) hpR
        have hpoint : OneDimCroftonData n (curveTransportConst n : ℝ≥0∞)
            ({γ z} : Set (Space n)) := oneDimCroftonData_singleton _
        have hdisjLP : Disjoint (γ '' Ioo a z) ({γ z} : Set (Space n)) := by
          rw [Set.disjoint_left]
          rintro p ⟨s, hs, rfl⟩ hp
          rw [Set.mem_singleton_iff] at hp
          have heq : s = z := hinj (hIooL hs) ⟨hzab.1, hzab.2⟩ hp
          subst s
          exact (lt_irrefl z hs.2)
        have hdisjRP : Disjoint (γ '' Ioo z b) ({γ z} : Set (Space n)) := by
          rw [Set.disjoint_left]
          rintro p ⟨s, hs, rfl⟩ hp
          rw [Set.mem_singleton_iff] at hp
          have heq : s = z := hinj (hIooR hs) ⟨hzab.1, hzab.2⟩ hp
          subst s
          exact (lt_irrefl z hs.1)
        have hdisjLR : Disjoint (γ '' Ioo a z ∪ {γ z}) (γ '' Ioo z b) := by
          rw [Set.disjoint_left]
          intro p hp hq
          rcases hp with hp | hp
          · obtain ⟨s, hs, rfl⟩ := hp
            obtain ⟨t, ht, hteq⟩ := hq
            have heq : s = t := hinj (hIooL hs) (hIooR ht) hteq.symm
            subst t
            exact lt_asymm ht.1 hs.2
          · rw [Set.mem_singleton_iff] at hp
            subst p
            exact Set.disjoint_left.1 hdisjRP hq rfl
        have hset : γ '' Ioo a b = (γ '' Ioo a z ∪ {γ z}) ∪ γ '' Ioo z b := by
          ext q
          constructor
          · rintro ⟨t, ht, rfl⟩
            rcases lt_trichotomy t z with htz | hteq | hzt
            · exact Or.inl (Or.inl ⟨t, ⟨ht.1, htz⟩, rfl⟩)
            · subst t
              exact Or.inl (Or.inr rfl)
            · exact Or.inr ⟨t, ⟨hzt, ht.2⟩, rfl⟩
          · rintro ((⟨t, ⟨hat, htz⟩, rfl⟩ | hp) | ⟨t, ⟨hzt, htb⟩, rfl⟩)
            · exact ⟨t, ⟨hat, htz.trans hzab.2⟩, rfl⟩
            · rw [Set.mem_singleton_iff] at hp
              subst q
              exact ⟨z, hzab, rfl⟩
            · exact ⟨t, ⟨hzab.1.trans hzt, htb⟩, rfl⟩
        rw [hset]
        exact oneDimCroftonData_union hdisjLR
          (oneDimCroftonData_union hdisjLP hL hpoint) hR
      · rw [Finset.not_nonempty_iff_eq_empty.mp h0] at hpieces
        exact hpieces a b le_rfl hab le_rfl (by simp)

/-- Full point-multiplicity inequality for an injective definable curve on a
bounded open parameter interval. -/
theorem oneDimCroftonData_curve_of_definable
    (S : OMinStructure) {n : ℕ} {γ : ℝ → Space n}
    (hγdef : ∀ i, S.Definable 2 (graphF (fun t => γ t i)))
    {a b : ℝ} (hab : a < b) (hinj : InjOn γ (Ioo a b))
    (hbdd : Bornology.IsBounded (γ '' Ioo a b)) :
    OneDimCroftonData n (curveTransportConst n : ℝ≥0∞) (γ '' Ioo a b) := by
  classical
  choose F hF hregular using fun i => exists_breakpoints S (hγdef i) hab
  let G : Finset ℝ := Finset.univ.biUnion F
  have hG : ∀ z ∈ G, a < z ∧ z < b := by
    intro z hz
    obtain ⟨i, hi, hzi⟩ := Finset.mem_biUnion.mp hz
    exact hF i z hzi
  obtain ⟨C, hC, hbound⟩ := OneDim.exists_abs_bound_of_curve_isBounded hbdd
  apply oneDimCroftonData_curve_of_breakpoint_pieces G hab hG hinj
  intro x y hax hxy hyb havoid
  apply oneDimCroftonData_regular ordConnected_Ioo
  · intro i
    exact (hregular i x y hax hxy hyb (fun z hz => by
      exact havoid z (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hz⟩))).1
  · intro i
    exact (hregular i x y hax hxy hyb (fun z hz => by
      exact havoid z (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hz⟩))).2
  · intro t ht i
    exact hbound t ⟨hax.trans_lt ht.1, ht.2.trans_le hyb⟩ i

/-- Point-multiplicity inequality for an injective definable curve. -/
theorem H_curve_le_lintegral_pointMultOne_of_definable
    (S : OMinStructure) {n : ℕ} {γ : ℝ → Space n}
    (hγdef : ∀ i, S.Definable 2 (graphF (fun t => γ t i)))
    {a b : ℝ} (hab : a < b) (hinj : InjOn γ (Ioo a b))
    (hbdd : Bornology.IsBounded (γ '' Ioo a b)) :
    H n 1 (γ '' Ioo a b) ≤
      (curveTransportConst n : ℝ≥0∞) * ∑ i, ∫⁻ y, pointMultOne (γ '' Ioo a b) i y :=
  oneDimCrofton_of_data (oneDimCroftonData_curve_of_definable S hγdef hab hinj hbdd)

/-- Every bounded index-zero cell has Crofton data. -/
theorem oneDimCroftonData_cell_index_zero (S : OMinStructure) {n : ℕ}
    {C : Set (Space n)} (hC : IsCell S n C 0) :
    OneDimCroftonData n (curveTransportConst n : ℝ≥0∞) C := by
  obtain ⟨p, hp⟩ := IsCell.nonempty hC
  have hCp : C = {p} := by
    apply Subset.antisymm
    · intro x hx
      exact hC.subsingleton_of_index_zero hx hp
    · exact Set.singleton_subset_iff.mpr hp
  rw [hCp]
  exact oneDimCroftonData_singleton p

/-- Every bounded index-one cell has Crofton data. -/
theorem oneDimCroftonData_cell_index_one (S : OMinStructure) {n : ℕ}
    {C : Set (Space n)} (hC : IsCell S n C 1) (hbdd : Bornology.IsBounded C) :
    OneDimCroftonData n (curveTransportConst n : ℝ≥0∞) C := by
  classical
  obtain ⟨c, hcdef⟩ := IsCell.exists_definableCellChart (S := S) hC
  let D : Set (Space 1) := {v : Space 1 | -1 < v 0 ∧ v 0 < 1}
  let κ : Space 1 → Space 1 := fun v _ => ccKinv (v 0)
  let Φ : Space 1 → Space n := fun v => c.φ (κ v)
  let f : Fin n → Space 1 → ℝ := fun i v => Φ v i
  let γ : ℝ → Space n := fun t i => OneDim.scalarExtension D (f i) t
  have hφ : DMapOn S Set.univ c.φ := dmapOn_univ_of_graphOf hcdef
  have hκ : DMapOn S D κ := dmapOn_ccKinv
  have hΦ : DMapOn S D Φ := definableMap_comp S hκ hφ (fun v hv => Set.mem_univ _)
  have hD : S.Definable 1 D := definable_of_DMapOn S hκ
  have hf (i : Fin n) : DMapOn S D (fun v : Space 1 => (fun _ : Fin 1 => f i v)) := by
    exact definableMap_comp S hΦ (dmapOn_coord S i) (fun v hv => Set.mem_univ _)
  have hγdef : ∀ i, S.Definable 2 (graphF (fun t => γ t i)) := by
    intro i
    change S.Definable 2 (graphF (OneDim.scalarExtension D (f i)))
    rw [OneDim.graphF_scalarExtension]
    exact definable_graphOn_extendReal hD (OneDim.dRealOn_of_dmapOn_spaceOne (hf i))
  have hγ_apply {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : γ t = Φ (OneDim.oneReal t) := by
    funext i
    exact extendReal_of_mem (show OneDim.oneReal t ∈ D from ht)
  have himage : γ '' Ioo (-1 : ℝ) 1 = C := by
    ext p
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [hγ_apply ht]
      exact c.mapsTo (Set.mem_univ _) 
    · intro hp
      obtain ⟨u, rfl⟩ := c.surjOn p hp
      let t : ℝ := ccK (u 0)
      have ht : t ∈ Ioo (-1 : ℝ) 1 := by simpa [t] using ccK_mem (u 0)
      refine ⟨t, ht, ?_⟩
      rw [hγ_apply ht]
      change c.φ (fun _ : Fin 1 => ccKinv (ccK (u 0))) = c.φ u
      rw [ccKinv_ccK]
      congr 1
      funext i
      rw [Subsingleton.elim i 0]
  have hinj : InjOn γ (Ioo (-1 : ℝ) 1) := by
    intro u hu v hv huv
    have hΦeq : Φ (OneDim.oneReal u) = Φ (OneDim.oneReal v) := by
      simpa only [hγ_apply hu, hγ_apply hv] using huv
    have hψ := congrArg c.ψ hΦeq
    change c.ψ (c.φ (κ (OneDim.oneReal u))) =
      c.ψ (c.φ (κ (OneDim.oneReal v))) at hψ
    rw [c.left, c.left] at hψ
    have hk := congrFun hψ 0
    apply ccKinv_strictMonoOn.injOn hu hv
    simpa [κ, OneDim.oneReal] using hk
  have hbddγ : Bornology.IsBounded (γ '' Ioo (-1 : ℝ) 1) := by
    rwa [himage]
  rw [← himage]
  exact oneDimCroftonData_curve_of_definable S hγdef (by norm_num) hinj hbddγ

/-- Crofton data for a bounded cell of index at most one. -/
theorem oneDimCroftonData_cell_of_index_le_one
    (S : OMinStructure) {n d : ℕ} {C : Set (Space n)} (hC : IsCell S n C d)
    (hd : d ≤ 1) (hbdd : Bornology.IsBounded C) :
    OneDimCroftonData n (curveTransportConst n : ℝ≥0∞) C := by
  interval_cases d
  · exact oneDimCroftonData_cell_index_zero S hC
  · exact oneDimCroftonData_cell_index_one S hC hbdd

/-- Point-multiplicity inequality for a bounded cell of index at most one. -/
theorem H_cell_le_lintegral_pointMultOne_of_index_le_one
    (S : OMinStructure) {n d : ℕ} {C : Set (Space n)} (hC : IsCell S n C d)
    (hd : d ≤ 1) (hbdd : Bornology.IsBounded C) :
    H n 1 C ≤ (curveTransportConst n : ℝ≥0∞) * ∑ i, ∫⁻ y, pointMultOne C i y := by
  exact oneDimCrofton_of_data (oneDimCroftonData_cell_of_index_le_one S hC hd hbdd)

/-- Crofton data assembles over a finite disjoint family of cells of index at most one. -/
theorem oneDimCroftonData_sUnion_cells (S : OMinStructure) {n : ℕ}
    (E : Finset (Set (Space n)))
    (hcell : ∀ C ∈ E, ∃ d : ℕ, IsCell S n C d ∧ d ≤ 1)
    (hdisj : ∀ C ∈ E, ∀ C' ∈ E, C ≠ C' → Disjoint C C')
    (hbdd : Bornology.IsBounded (⋃₀ (E : Set (Set (Space n))))) :
    OneDimCroftonData n (curveTransportConst n : ℝ≥0∞)
      (⋃₀ (E : Set (Set (Space n)))) := by
  classical
  induction E using Finset.induction_on with
  | empty =>
      refine ⟨∅, by simp, by simp, by simp, ?_⟩
      simp
  | @insert C E hCE ih =>
      obtain ⟨d, hC, hd⟩ := hcell C (Finset.mem_insert_self C E)
      have hCA : C ⊆ ⋃₀ ((insert C E : Finset (Set (Space n))) : Set (Set (Space n))) :=
        subset_sUnion_of_mem (Finset.mem_insert_self C E)
      have hEsub : ⋃₀ (E : Set (Set (Space n))) ⊆
          ⋃₀ ((insert C E : Finset (Set (Space n))) : Set (Set (Space n))) := by
        apply sUnion_mono
        intro A hA
        exact Finset.mem_insert_of_mem hA
      have hdataC : OneDimCroftonData n (curveTransportConst n : ℝ≥0∞) C :=
        oneDimCroftonData_cell_of_index_le_one S hC hd (hbdd.subset hCA)
      have hpair : ∀ B ∈ E, ∀ B' ∈ E, B ≠ B' → Disjoint B B' := by
        intro B hB B' hB' hne
        exact hdisj B (Finset.mem_insert_of_mem hB) B' (Finset.mem_insert_of_mem hB') hne
      have hdataE := ih (fun B hB => hcell B (Finset.mem_insert_of_mem hB)) hpair
        (hbdd.subset hEsub)
      have hCs : Disjoint C (⋃₀ (E : Set (Set (Space n)))) := by
        rw [Set.disjoint_left]
        intro x hxC hx
        obtain ⟨B, hBE, hxB⟩ := hx
        have hne : C ≠ B := by
          intro h
          subst B
          exact hCE hBE
        exact Set.disjoint_left.1 (hdisj C (Finset.mem_insert_self C E) B
          (Finset.mem_insert_of_mem hBE) hne) hxC hxB
      rw [Finset.coe_insert, sUnion_insert]
      exact oneDimCroftonData_union hCs hdataC hdataE

/-- Every bounded definable set of dimension at most one satisfies the ordinary
point-multiplicity Crofton inequality. -/
theorem H_le_lintegral_pointMultOne_of_definable_dim_le_one
    (S : OMinStructure) {n : ℕ} (hn : 0 < n) {A : Set (Space n)}
    (hdef : S.Definable n A) (hbdd : Bornology.IsBounded A)
    (hdim : dim S n A ≤ (1 : WithBot ℕ)) :
    H n 1 A ≤ (curveTransportConst n : ℝ≥0∞) * ∑ i, ∫⁻ y, pointMultOne A i y := by
  classical
  obtain ⟨D, hDcell, hDdisj, hDcover, hDadapted⟩ :=
    theorem36Hypothesis_unconditional (S := S) n hn A hdef
  let E : Finset (Set (Space n)) := D.filter (fun C => C ⊆ A)
  have hAE : A = ⋃₀ (E : Set (Set (Space n))) := by
    apply Subset.antisymm
    · intro x hxA
      obtain ⟨C, hCD, hxC⟩ := hDcover x
      have hCA : C ⊆ A := by
        rcases hDadapted C hCD with hCA | hdisj
        · exact hCA
        · exact False.elim (Set.disjoint_left.1 hdisj hxC hxA)
      exact ⟨C, by simp [E, hCD, hCA], hxC⟩
    · intro x hx
      obtain ⟨C, hCE, hxC⟩ := hx
      exact ((Finset.mem_filter.1 hCE).2) hxC
  rw [hAE]
  apply oneDimCrofton_of_data
  apply oneDimCroftonData_sUnion_cells S E
  · intro C hCE
    obtain ⟨d, hC⟩ := hDcell C (Finset.mem_filter.1 hCE).1
    refine ⟨d, hC, (dim_le_iff (S := S)).1 hdim C d hC (Finset.mem_filter.1 hCE).2⟩
  · intro C hCE C' hCE' hne
    exact hDdisj C (Finset.mem_filter.1 hCE).1 C' (Finset.mem_filter.1 hCE').1 hne
  · rw [← hAE]
    exact hbdd

/-- Data-level form of the bounded definable theorem. -/
theorem oneDimCroftonData_definable_dim_le_one
    (S : OMinStructure) {n : ℕ} (hn : 0 < n) {A : Set (Space n)}
    (hdef : S.Definable n A) (hbdd : Bornology.IsBounded A)
    (hdim : dim S n A ≤ (1 : WithBot ℕ)) :
    OneDimCroftonData n (curveTransportConst n : ℝ≥0∞) A := by
  classical
  obtain ⟨D, hDcell, hDdisj, hDcover, hDadapted⟩ :=
    theorem36Hypothesis_unconditional (S := S) n hn A hdef
  let E : Finset (Set (Space n)) := D.filter (fun C => C ⊆ A)
  have hAE : A = ⋃₀ (E : Set (Set (Space n))) := by
    apply Subset.antisymm
    · intro x hxA
      obtain ⟨C, hCD, hxC⟩ := hDcover x
      have hCA : C ⊆ A := by
        rcases hDadapted C hCD with hCA | hdisj
        · exact hCA
        · exact False.elim (Set.disjoint_left.1 hdisj hxC hxA)
      exact ⟨C, by simp [E, hCD, hCA], hxC⟩
    · intro x hx
      obtain ⟨C, hCE, hxC⟩ := hx
      exact ((Finset.mem_filter.1 hCE).2) hxC
  rw [hAE]
  apply oneDimCroftonData_sUnion_cells S E
  · intro C hCE
    obtain ⟨d, hC⟩ := hDcell C (Finset.mem_filter.1 hCE).1
    exact ⟨d, hC, (dim_le_iff (S := S)).1 hdim C d hC (Finset.mem_filter.1 hCE).2⟩
  · intro C hCE C' hCE' hne
    exact hDdisj C (Finset.mem_filter.1 hCE).1 C' (Finset.mem_filter.1 hCE').1 hne
  · rw [← hAE]
    exact hbdd

/-- Infinite fibres of a Lipschitz self-map of `Space 1` occur only on a null
set of output points. -/
lemma volume_infinite_fiber_eq_zero_of_lipschitzOnWith_spaceOne
    {K : NNReal} {B : Set (Space 1)} {f : Space 1 → Space 1}
    (hB : IsBounded B) (hf : LipschitzOnWith K f B) :
    volume {y | (B ∩ f ⁻¹' {y}).Infinite} = 0 := by
  obtain ⟨g, hg, hgf⟩ := hf.extend_finite_dimension
  have hfiber (y : Space 1) : B ∩ f ⁻¹' {y} = B ∩ g ⁻¹' {y} := by
    ext x
    by_cases hx : x ∈ B
    · simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
      rw [hgf hx]
    · simp [hx]
  simp_rw [hfiber]
  let N : Set (Space 1) := {x | ¬ DifferentiableAt ℝ g x}
  let Z : Set (Space 1) := {x | DifferentiableAt ℝ g x ∧ (fderiv ℝ g x).det = 0}
  have hN : volume N = 0 := by
    rw [show N = {x | ¬ DifferentiableAt ℝ g x} from rfl, ← ae_iff]
    exact hg.ae_differentiableAt
  have hNimg : volume (g '' N) = 0 := by
    have hle := H_image_le_of_lipschitzOnWith (d := 1) (n := 1) (B := N)
      hg.lipschitzOnWith
    simp only [hN, mul_zero] at hle
    rw [← H_card_eq_volume_proved]
    exact nonpos_iff_eq_zero.1 hle
  have hZimg : volume (g '' Z) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    · intro x hx
      exact hx.1.hasFDerivAt.hasFDerivWithinAt
    · intro x hx
      exact hx.2
  have hsubset : {y | (B ∩ g ⁻¹' {y}).Infinite} ⊆ g '' Z ∪ g '' N := by
    intro y hy
    let F : Set (Space 1) := B ∩ g ⁻¹' {y}
    have hFsub : F ⊆ closure B := inter_subset_left.trans subset_closure
    obtain ⟨x, -, hacc⟩ := hy.exists_accPt_of_subset_isCompact
      hB.isCompact_closure hFsub
    have hxcl : x ∈ closure B := closure_mono inter_subset_left
      (by
        rw [mem_closure_iff_frequently]
        exact (accPt_iff_frequently_nhdsNE.1 hacc).filter_mono nhdsWithin_le_nhds)
    have hxclF : x ∈ closure F := by
      rw [mem_closure_iff_frequently]
      exact (accPt_iff_frequently_nhdsNE.1 hacc).filter_mono nhdsWithin_le_nhds
    have hfximage : g x ∈ closure (g '' F) :=
      mem_closure_image hg.continuous.continuousAt hxclF
    have hFimage : g '' F ⊆ {y} := by
      rintro z ⟨w, hw, rfl⟩
      exact hw.2
    have hfx : g x = y := by
      have : g x ∈ {y} := closure_minimal hFimage isClosed_singleton hfximage
      exact this
    by_cases hxg : DifferentiableAt ℝ g x
    · have hxZ : x ∈ Z := by
        refine ⟨hxg, ?_⟩
        by_contra hdet
        have hker : (fderiv ℝ g x).toLinearMap.ker = ⊥ := by
          by_contra hk
          exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.2 hk)
        obtain ⟨C, -, hC⟩ := LinearMap.exists_antilipschitzWith
          (fderiv ℝ g x).toLinearMap hker
        have hev : ∀ᶠ z in 𝓝[≠] x, g z ≠ y :=
          hxg.hasFDerivAt.eventually_ne (c := y) ⟨C, hC⟩
        have hfreq : ∃ᶠ z in 𝓝[≠] x, z ∈ F :=
          accPt_iff_frequently_nhdsNE.1 hacc
        have hfalse : ∃ᶠ z in 𝓝[≠] x, False := by
          exact (hfreq.and_eventually hev).mono fun z hz => hz.2 hz.1.2
        simp at hfalse
      exact Or.inl ⟨x, hxZ, hfx⟩
    · exact Or.inr ⟨x, hxg, hfx⟩
  exact measure_mono_null hsubset (measure_union_null hZimg hNimg)

lemma sliceOne_image {n : ℕ} {B : Set (Space 1)} {f : Space 1 → Space n}
    (i : Fin n) (y : Space 1) :
    sliceOne (f '' B) i y = f '' (B ∩ (fun x => coordOne i (f x)) ⁻¹' {y}) := by
  ext z
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, ⟨hx, hy⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hy⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, hy⟩

lemma volume_infinite_sliceOne_eq_zero_of_isJRectifiable {n : ℕ}
    {A : Set (Space n)} (hA : IsJRectifiable A 1) (i : Fin n) :
    volume {y | (sliceOne A i y).Infinite} = 0 := by
  obtain ⟨B, K, f, hB, hf, rfl⟩ := hA
  have hplan := volume_infinite_fiber_eq_zero_of_lipschitzOnWith_spaceOne
    (B := B) (f := fun x => coordOne i (f x)) hB
    ((lipschitzWith_coordOne i).comp_lipschitzOnWith hf)
  apply measure_mono_null ?_ hplan
  intro y hy hfin
  apply hy
  rw [sliceOne_image]
  exact hfin.image _

/-- One-dimensional rectifiability modulo null sets plus uniformly bounded
component multiplicities forces infinite coordinate fibres to be null. -/
lemma volume_infinite_sliceOne_eq_zero_of_moduloNull {n : ℕ}
    {A : Set (Space n)} (hA : IsJRectifiableModuloNull A 1) (i : Fin n)
    (hcomp : ∃ M : ℕ, ∀ y, compMultOne A i y ≤ M) :
    volume {y | (sliceOne A i y).Infinite} = 0 := by
  obtain ⟨T, hTc, hTrect, hAT, hTA⟩ := hA
  let R : Set (Space n) := A \ ⋃₀ T
  let U : Set (Space 1) := ⋃ B ∈ T, {y | (sliceOne B i y).Infinite}
  have hTnull : volume U = 0 := by
    apply (measure_biUnion_null_iff hTc).2
    intro B hBT
    exact volume_infinite_sliceOne_eq_zero_of_isJRectifiable (hTrect B hBT) i
  have hRnull : volume (coordOne i '' R) = 0 := by
    have hle := H_image_le_of_lipschitzOnWith_general (m := n) (n := 1) (j := 1)
      (B := R) (lipschitzWith_coordOne i).lipschitzOnWith
    have hR : H n 1 R = 0 := hAT
    simp only [hR, mul_zero] at hle
    rw [← H_card_eq_volume_proved]
    exact nonpos_iff_eq_zero.1 hle
  apply measure_mono_null ?_ (measure_union_null hTnull hRnull)
  intro y hy
  by_contra hnot
  have hyU : y ∉ U := fun h => hnot (Or.inl h)
  have hyR : y ∉ coordOne i '' R := fun h => hnot (Or.inr h)
  have hBfin (B : Set (Space n)) (hBT : B ∈ T) :
      (sliceOne B i y).Finite := by
    by_contra hinf
    exact hyU (Set.mem_biUnion hBT hinf)
  have hsub : sliceOne A i y ⊆ ⋃ B ∈ T, sliceOne B i y := by
    intro x hx
    have hxT : x ∈ ⋃₀ T := by
      by_contra hxT
      apply hyR
      exact ⟨x, ⟨hx.1, hxT⟩, hx.2⟩
    obtain ⟨B, hBT, hxB⟩ := hxT
    exact Set.mem_biUnion hBT ⟨hxB, hx.2⟩
  have hcount : (sliceOne A i y).Countable := by
    apply (hTc.biUnion (fun B hBT => (hBfin B hBT).countable)).mono
    exact hsub
  obtain ⟨M, hM⟩ := hcomp
  have htop : compMultOne A i y = ⊤ := by
    unfold compMultOne
    rw [CroftonFiniteness.encard_connectedComponents_of_countable hcount,
      Set.encard_eq_top hy]
    rfl
  have hle := hM y
  rw [htop] at hle
  exact (not_le_of_gt (by exact ENNReal.coe_lt_top)) hle

lemma compMultOne_eq_pointMultOne_ae_of_moduloNull {n : ℕ}
    {A : Set (Space n)} (hA : IsJRectifiableModuloNull A 1) (i : Fin n)
    (hcomp : ∃ M : ℕ, ∀ y, compMultOne A i y ≤ M) :
    ∀ᵐ y, compMultOne A i y = pointMultOne A i y := by
  have hnull := volume_infinite_sliceOne_eq_zero_of_moduloNull hA i hcomp
  have hfin : ∀ᵐ y, (sliceOne A i y).Finite := by
    rw [ae_iff]
    exact hnull
  filter_upwards [hfin] with y hy
  unfold compMultOne pointMultOne
  rw [encard_connectedComponents_of_finite hy]

/-- Every bounded definable set of dimension at most one is one-rectifiable
modulo null sets. -/
lemma isJRectifiableModuloNull_definable_dim_le_one
    (S : OMinStructure) {n : ℕ} (hn : 0 < n) {A : Set (Space n)}
    (hdef : S.Definable n A) (hdim : dim S n A ≤ (1 : WithBot ℕ)) :
    IsJRectifiableModuloNull A 1 := by
  classical
  obtain ⟨D, hDcell, hDdisj, hDcover, hDadapted⟩ :=
    theorem36Hypothesis_unconditional (S := S) n hn A hdef
  let E : Finset (Set (Space n)) := D.filter (fun C => C ⊆ A)
  have hAE : A = ⋃₀ (E : Set (Set (Space n))) := by
    apply Subset.antisymm
    · intro x hxA
      obtain ⟨C, hCD, hxC⟩ := hDcover x
      have hCA : C ⊆ A := by
        rcases hDadapted C hCD with hCA | hdisj
        · exact hCA
        · exact False.elim (Set.disjoint_left.1 hdisj hxC hxA)
      exact ⟨C, by simp [E, hCD, hCA], hxC⟩
    · intro x hx
      obtain ⟨C, hCE, hxC⟩ := hx
      exact ((Finset.mem_filter.1 hCE).2) hxC
  rw [hAE]
  apply isJRectifiableModuloNull_sUnion_finset
  intro C hCE
  have hdata : C ∈ D ∧ C ⊆ A := Finset.mem_filter.1 hCE
  obtain ⟨e, hC⟩ := hDcell C hdata.1
  have he : e ≤ 1 := (dim_le_iff (S := S)).1 hdim C e hC hdata.2
  by_cases he1 : e = 1
  · subst e
    exact isJRectifiableModuloNull_cell_all S hC
  · apply isJRectifiableModuloNull_of_measure_eq_zero
    have he0 : e = 0 := by omega
    subst e
    exact OneDim.IsCell.measure_eq_zero_of_index_zero hC zero_lt_one

/-- Coordinate indices for the one-coordinate parameterized slice family. -/
def familySliceOneZIndices (m n : ℕ) : Fin (m + n) → Fin ((m + 1) + n) :=
  Fin.append
    (fun j : Fin m => Fin.castAdd n (Fin.castAdd 1 j))
    (fun j : Fin n => Fin.natAdd (m + 1) j)

@[simp] lemma coordMap_familySliceOneZIndices (m n : ℕ) (p : Space ((m + 1) + n)) :
    coordMap (familySliceOneZIndices m n) p =
      pair (fst (m := m) (n := 1) (fst (m := m + 1) (n := n) p)) (snd p) := by
  funext k
  refine Fin.addCases (motive := fun k => coordMap (familySliceOneZIndices m n) p k =
      pair (fst (m := m) (n := 1) (fst (m := m + 1) (n := n) p)) (snd p) k)
    (fun l => ?_) (fun r => ?_) k
  · simp [coordMap, pair, familySliceOneZIndices, fst]
  · simp [coordMap, pair, familySliceOneZIndices, snd]

/-- One definable family whose fibre at `(T,y)` is the `y`-th one-coordinate
slice of `Z_T`. -/
def parameterizedSliceOneFamily {m n : ℕ} (Z : Set (Space (m + n)))
    (i : Fin n) : Set (Space ((m + 1) + n)) :=
  {p : Space ((m + 1) + n) |
    pair (fst (m := m) (n := 1) (fst (m := m + 1) (n := n) p)) (snd p) ∈ Z ∧
      coordOne i (snd p) = snd (m := m) (n := 1) (fst (m := m + 1) (n := n) p)}

lemma definable_parameterizedSliceOneFamily (S : OMinStructure) {m n : ℕ}
    (Z : Set (Space (m + n))) (hZ : S.IsDefinableFamily Z) (i : Fin n) :
    S.Definable ((m + 1) + n) (parameterizedSliceOneFamily Z i) := by
  classical
  have hZ' : S.Definable ((m + 1) + n)
      {p : Space ((m + 1) + n) | coordMap (familySliceOneZIndices m n) p ∈ Z} :=
    definable_coordMap_preimage S (familySliceOneZIndices m n) hZ
  let E : Set (Space ((m + 1) + n)) :=
    {p | p (Fin.natAdd (m + 1) i) = p (Fin.castAdd n (Fin.natAdd m (0 : Fin 1)))}
  have hE : S.Definable ((m + 1) + n) E :=
    S.definable_eq ((m + 1) + n) (Fin.natAdd (m + 1) i)
      (Fin.castAdd n (Fin.natAdd m (0 : Fin 1)))
  have hE' : S.Definable ((m + 1) + n)
      {p : Space ((m + 1) + n) | coordOne i (snd p) =
        snd (m := m) (n := 1) (fst (m := m + 1) (n := n) p)} := by
    convert hE using 1
    ext p
    simp [E, coordOne, snd, fst, funext_iff]
  have h := S.definable_inter hZ' hE'
  convert h using 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  rw [coordMap_familySliceOneZIndices]
  simp only [parameterizedSliceOneFamily, Set.mem_ofPred_eq]

@[simp] lemma fiber_parameterizedSliceOneFamily {m n : ℕ}
    (Z : Set (Space (m + n))) (i : Fin n) (a : Space (m + 1)) :
    fiber (parameterizedSliceOneFamily Z i) a = sliceOne (fiber Z (fst a)) i (snd a) := by
  ext x
  simp [parameterizedSliceOneFamily, sliceOne, fiber, coordOne]

/-- Uniform component multiplicities for all one-coordinate fibres of a
definable family. -/
lemma exists_compMultOne_bound_parameterized (S : OMinStructure)
    {m n : ℕ} (hn : 0 < n) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (i : Fin n) :
    ∃ M : ℕ, ∀ (T : Space m) (y : Space 1), compMultOne (fiber Z T) i y ≤ M := by
  obtain ⟨M, hM⟩ := corollary_3_13_gen (S := S)
    theorem36Hypothesis_unconditional (m := m + 1) (n := n) hn
      (definable_parameterizedSliceOneFamily S Z hZ i)
  refine ⟨M, fun T y => ?_⟩
  have hbound := ENat.toENNReal_mono (hM (pair T y)).2
  rw [fiber_parameterizedSliceOneFamily] at hbound
  rw [fst_pair T y, snd_pair T y] at hbound
  simpa [compMultOne] using hbound

lemma measurableSet_coordOne_image_definable (S : OMinStructure) {m n : ℕ}
    {Z : Set (Space (m + n))} (hZ : S.IsDefinableFamily Z) (T : Space m) (i : Fin n) :
    MeasurableSet (coordOne i '' fiber Z T) := by
  have hdef : S.Definable n (fiber Z T) := lemma_3_1_vi_proof S hZ T
  have hd : S.Definable 1 (coordMap (fun _ : Fin 1 => i) '' fiber Z T) :=
    definable_coordMap_image S (fun _ : Fin 1 => i) hdef
  have hm := S.measurableSet_of_definable hd
  change MeasurableSet (coordMap (fun _ : Fin 1 => i) '' fiber Z T)
  exact hm

/-- Uniform projected-length estimate for ordinary point multiplicities. -/
lemma lintegral_pointMultOne_le_parameterized (S : OMinStructure)
    {m n : ℕ} (hn : 0 < n) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (i : Fin n)
    (hdim : ∀ T : Space m, dim S n (fiber Z T) ≤ (1 : WithBot ℕ)) :
    ∃ M : ℕ, ∀ T : Space m, (∫⁻ y, pointMultOne (fiber Z T) i y) ≤
      M * volume (coordOne i '' fiber Z T) := by
  obtain ⟨M, hM⟩ := exists_compMultOne_bound_parameterized S hn Z hZ i
  refine ⟨M, fun T => ?_⟩
  have hmeas : MeasurableSet (coordOne i '' fiber Z T) :=
    measurableSet_coordOne_image_definable S hZ T i
  have hrect : IsJRectifiableModuloNull (fiber Z T) 1 :=
    isJRectifiableModuloNull_definable_dim_le_one S hn
      (lemma_3_1_vi_proof S hZ T) (hdim T)
  have hae : ∀ᵐ y, pointMultOne (fiber Z T) i y ≤
      (coordOne i '' fiber Z T).indicator (fun _ => (M : ℝ≥0∞)) y := by
    filter_upwards [compMultOne_eq_pointMultOne_ae_of_moduloNull hrect i ⟨M, hM T⟩] with y hy
    by_cases hymem : y ∈ coordOne i '' fiber Z T
    · rw [← hy, Set.indicator_of_mem hymem]
      exact hM T y
    · have hzero : pointMultOne (fiber Z T) i y = 0 := by
        apply ENat.toENNReal_eq_zero.2
        rw [Set.encard_eq_zero]
        apply Set.eq_empty_iff_forall_notMem.2
        intro x hx
        exact hymem ⟨x, hx.1, hx.2⟩
      rw [hzero, Set.indicator_of_notMem hymem]
  calc
    (∫⁻ y, pointMultOne (fiber Z T) i y) ≤
        ∫⁻ y, (coordOne i '' fiber Z T).indicator (fun _ => (M : ℝ≥0∞)) y :=
      lintegral_mono_ae hae
    _ = M * volume (coordOne i '' fiber Z T) := lintegral_indicator_const hmeas M

/-- The one-dimensional point-Crofton estimate with constants independent of
all parameters of a definable family. -/
theorem H_le_sum_natMul_coordOne_volume_parameterized (S : OMinStructure)
    {m n : ℕ} (hn : 0 < n) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z)
    (hbdd : ∀ T : Space m, Bornology.IsBounded (fiber Z T))
    (hdim : ∀ T : Space m, dim S n (fiber Z T) ≤ (1 : WithBot ℕ)) :
    ∃ M : Fin n → ℕ, ∀ T : Space m,
      H n 1 (fiber Z T) ≤ (curveTransportConst n : ℝ≥0∞) *
        ∑ i, (M i : ℝ≥0∞) * volume (coordOne i '' fiber Z T) := by
  choose M hM using fun i => lintegral_pointMultOne_le_parameterized S hn Z hZ i hdim
  refine ⟨M, fun T => ?_⟩
  calc
    H n 1 (fiber Z T) ≤ (curveTransportConst n : ℝ≥0∞) *
        ∑ i, ∫⁻ y, pointMultOne (fiber Z T) i y :=
      H_le_lintegral_pointMultOne_of_definable_dim_le_one S hn
        (lemma_3_1_vi_proof S hZ T) (hbdd T) (hdim T)
    _ ≤ (curveTransportConst n : ℝ≥0∞) *
        ∑ i, (M i : ℝ≥0∞) * volume (coordOne i '' fiber Z T) := by
      gcongr
      exact hM i T

lemma volume_coordOne_image_ne_top {n : ℕ} {A : Set (Space n)}
    (hbdd : Bornology.IsBounded A) (i : Fin n) :
    volume (coordOne i '' A) ≠ ⊤ := by
  have hb : Bornology.IsBounded (coordOne i '' A) :=
    (lipschitzWith_coordOne i).isBounded_image hbdd
  exact (lt_of_le_of_lt (measure_mono subset_closure)
    hb.isCompact_closure.measure_lt_top).ne

/-- Real-valued uniform coordinate bound. -/
theorem H_real_le_sum_natMul_coordOne_volume_parameterized (S : OMinStructure)
    {m n : ℕ} (hn : 0 < n) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z)
    (hbdd : ∀ T : Space m, Bornology.IsBounded (fiber Z T))
    (hdim : ∀ T : Space m, dim S n (fiber Z T) ≤ (1 : WithBot ℕ)) :
    ∃ M : Fin n → ℕ, ∀ T : Space m,
      (H n 1).real (fiber Z T) ≤ (curveTransportConst n : ℝ) *
        ∑ i, (M i : ℝ) * volume.real (coordOne i '' fiber Z T) := by
  obtain ⟨M, hM⟩ := H_le_sum_natMul_coordOne_volume_parameterized S hn Z hZ hbdd hdim
  refine ⟨M, fun T => ?_⟩
  have hterm (i : Fin n) :
      (M i : ℝ≥0∞) * volume (coordOne i '' fiber Z T) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (volume_coordOne_image_ne_top (hbdd T) i)
  have hsum : (∑ i, (M i : ℝ≥0∞) * volume (coordOne i '' fiber Z T)) ≠ ⊤ := by
    apply WithTop.sum_ne_top.2
    intro i _
    exact hterm i
  have hfin : (curveTransportConst n : ℝ≥0∞) *
      (∑ i, (M i : ℝ≥0∞) * volume (coordOne i '' fiber Z T)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top hsum
  have hreal := ENNReal.toReal_mono hfin (hM T)
  rw [Measure.real_def]
  calc
    (H n 1 (fiber Z T)).toReal ≤
        ((curveTransportConst n : ℝ≥0∞) *
          ∑ i, (M i : ℝ≥0∞) * volume (coordOne i '' fiber Z T)).toReal := hreal
    _ = (curveTransportConst n : ℝ) *
        ∑ i, (M i : ℝ) * volume.real (coordOne i '' fiber Z T) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun i _ => hterm i)]
      apply congrArg (fun x : ℝ => (curveTransportConst n : ℝ) * x)
      apply Finset.sum_congr rfl
      intro i _
      rw [ENNReal.toReal_mul]
      rfl

/-- The measurable equivalence from `Space 1` to functions on a singleton
coordinate subset. -/
def singletonRestrictEquiv {n : ℕ} (i : Fin n) :
    Space 1 ≃ᵐ (↥({i} : Finset (Fin n)) → ℝ) :=
  realToSpaceOneEquiv.symm.trans
    (MeasurableEquiv.piUnique (fun _ : ↥({i} : Finset (Fin n)) => ℝ)).symm

@[simp] lemma singletonRestrictEquiv_apply {n : ℕ} (i : Fin n)
    (t : Space 1) (j : ↥({i} : Finset (Fin n))) :
    singletonRestrictEquiv i t j = t 0 := rfl

lemma measurePreserving_singletonRestrictEquiv {n : ℕ} (i : Fin n) :
    MeasurePreserving (singletonRestrictEquiv i) := by
  have h₀ : MeasurePreserving realToSpaceOneEquiv.symm :=
    MeasureTheory.volume_preserving_piUnique (fun _ : Fin 1 => ℝ)
  have h₁ : MeasurePreserving
      (MeasurableEquiv.piUnique (fun _ : ↥({i} : Finset (Fin n)) => ℝ)).symm :=
    MeasurePreserving.symm
      (MeasurableEquiv.piUnique (fun _ : ↥({i} : Finset (Fin n)) => ℝ))
      (MeasureTheory.volume_preserving_piUnique
        (fun _ : ↥({i} : Finset (Fin n)) => ℝ))
  exact h₀.trans h₁

/-- A singleton `Finset.restrict` projection is the corresponding `coordOne`
projection up to a volume-preserving reindexing. -/
lemma volume_singleton_restrict_image {n : ℕ} (i : Fin n) (A : Set (Space n)) :
    volume (({i} : Finset (Fin n)).restrict '' A) = volume (coordOne i '' A) := by
  have himage : singletonRestrictEquiv i '' (coordOne i '' A) =
      ({i} : Finset (Fin n)).restrict '' A := by
    rw [Set.image_image]
    congr 1
    funext x
    funext j
    change x i = x j.1
    have hj : j.1 = i := Finset.mem_singleton.mp j.2
    exact congrArg x hj.symm
  rw [← himage]
  have hmp := measurePreserving_singletonRestrictEquiv i
  have h := hmp.measure_preimage_equiv (singletonRestrictEquiv i '' (coordOne i '' A))
  rw [Set.preimage_image_eq _ (singletonRestrictEquiv i).injective] at h
  exact h.symm

lemma real_singleton_restrict_image {n : ℕ} (i : Fin n) (A : Set (Space n)) :
    volume.real (({i} : Finset (Fin n)).restrict '' A) =
      volume.real (coordOne i '' A) := by
  rw [Measure.real_def, Measure.real_def, volume_singleton_restrict_image]

/-- The full proper-codimension Lemma 5.8 case `j = 1`. -/
theorem lemma_5_8_j_one_proper {m n : ℕ} (S : OMinStructure)
    (Z : Set (Space (m + n))) (hZ : S.IsDefinableFamily Z) (hn : 1 < n)
    (hbdd : ∀ T : Space m, Bornology.IsBounded (fiber Z T))
    (hdim : ∀ T : Space m, dim S n (fiber Z T) ≤ (1 : WithBot ℕ)) :
    ∃ E : Finset (Fin n) → ℝ, ∀ T : Space m,
      (H n 1).real (fiber Z T) ≤
        ∑ I ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin n)),
          E I * volume.real (I.restrict '' fiber Z T) := by
  classical
  obtain ⟨M, hM⟩ := H_real_le_sum_natMul_coordOne_volume_parameterized S (by omega)
    Z hZ hbdd hdim
  let E : Finset (Fin n) → ℝ := fun I => (curveTransportConst n : ℝ) *
    ∑ i : Fin n, if I = {i} then (M i : ℝ) else 0
  have hE (i : Fin n) : E {i} = (curveTransportConst n : ℝ) * (M i : ℝ) := by
    dsimp [E]
    apply congrArg (fun x : ℝ => (curveTransportConst n : ℝ) * x)
    rw [Fintype.sum_eq_single i]
    · simp
    · intro j hji
      have hne : ({i} : Finset (Fin n)) ≠ {j} := by
        intro heq
        exact hji (Finset.singleton_inj.mp heq.symm)
      simp [hne]
  refine ⟨E, fun T => ?_⟩
  rw [Finset.powersetCard_one, Finset.sum_map]
  simp only [Embedding.coeFn_mk]
  simp_rw [hE, real_singleton_restrict_image]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  exact hM T

/-- Lemma 5.8 at index one, also covering the degenerate ambient dimensions. -/
theorem lemma_5_8_j_one {m n : ℕ} (S : OMinStructure)
    (Z : Set (Space (m + n))) (hZ : S.IsDefinableFamily Z)
    (hbdd : ∀ T : Space m, Bornology.IsBounded (fiber Z T))
    (hdim : ∀ T : Space m, dim S n (fiber Z T) ≤ (1 : WithBot ℕ)) :
    ∃ E : Finset (Fin n) → ℝ, ∀ T : Space m,
      (H n 1).real (fiber Z T) ≤
        ∑ I ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin n)),
          E I * volume.real (I.restrict '' fiber Z T) := by
  by_cases hn : 1 < n
  · exact lemma_5_8_j_one_proper S Z hZ hn hbdd hdim
  · exact lemma_5_8_of_le S Z hZ (j := 1) (by simp) hbdd hdim (by omega)

end
end CountingOMinimal

#print axioms CountingOMinimal.H_le_lintegral_pointMultOne_of_definable_dim_le_one
#print axioms CountingOMinimal.H_le_sum_natMul_coordOne_volume_parameterized
#print axioms CountingOMinimal.H_real_le_sum_natMul_coordOne_volume_parameterized
#print axioms CountingOMinimal.lemma_5_8_j_one_proper
#print axioms CountingOMinimal.lemma_5_8_j_one
