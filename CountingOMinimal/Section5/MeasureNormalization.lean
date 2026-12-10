/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: the normalisation of the Euclidean Hausdorff measure against Lebesgue measure

This file discharges two items of `CountingOMinimal/Section5Area.lean`:

* `H_coord_subspace` — on a coordinate `j`-plane, `H^j` *is* `j`-dimensional Lebesgue measure
  (`H_coord_subspace_proved`, and the measurability-free `H_coord_subspace_any`);
* `H_card_eq_volume` — on `ℝⁿ`, `Hⁿ = Vol` (`H_card_eq_volume_proved`).

It also settles `hconst = 1` and records the `EuclideanSpace ℝ (Fin n) ≃ Space n` transport lemmas
that both proofs use.  No correction constant appears anywhere: the zero-padding map
`LinearIsometry.piLpExtendByZero` is an isometry onto the coordinate plane, and Euclidean Hausdorff
measure is isometry-invariant.
-/
import CountingOMinimal.Basic

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory

namespace CountingOMinimal

noncomputable section

/-- Top-dimensional Euclidean Hausdorff measure on `Space n` is Lebesgue volume. -/
theorem H_card_eq_volume_proved {n : ℕ} :
    H n n = (volume : Measure (Space n)) := by
  rw [H, EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  exact (PiLp.volume_preserving_ofLp (Fin n)).map_eq

end
end CountingOMinimal

namespace CountingOMinimal
open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory
noncomputable section

/-- Evaluating transported Hausdorff measure on an image in `Space n`. -/
theorem H_ofLp_image {n j : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) :
    H n j (WithLp.ofLp '' A) = Measure.euclideanHausdorffMeasure j A := by
  rw [H]
  change (Measure.map (MeasurableEquiv.toLp 2 (Space n)).symm
      (Measure.euclideanHausdorffMeasure j))
    ((MeasurableEquiv.toLp 2 (Space n)).symm '' A) = _
  rw [(MeasurableEquiv.toLp 2 (Space n)).symm.measurableEmbedding.map_apply,
    Set.preimage_image_eq _ (MeasurableEquiv.toLp 2 (Space n)).symm.injective]

/-- Volume on a Euclidean `Pi` space evaluated on an image of the underlying function space. -/
theorem volume_toLp_image {ι : Type*} [Fintype ι] (s : Set (ι → ℝ)) :
    volume (WithLp.toLp 2 '' s : Set (EuclideanSpace ℝ ι)) = volume s := by
  have h := (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding.map_apply
    (volume : Measure (ι → ℝ)) (WithLp.toLp 2 '' s)
  change (Measure.map (WithLp.toLp 2) volume) (WithLp.toLp 2 '' s) =
    volume (WithLp.toLp 2 ⁻¹' WithLp.toLp 2 '' s) at h
  rw [(PiLp.volume_preserving_toLp ι).map_eq] at h
  have hinj : Function.Injective (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) :=
    (MeasurableEquiv.toLp 2 (ι → ℝ)).injective
  rw [Set.preimage_image_eq _ hinj] at h
  exact h

/-- Top-dimensional Hausdorff measure on any finite real Euclidean `Pi` space. -/
theorem euclideanHausdorffMeasure_eq_volume_pi {ι : Type*} [Fintype ι] :
    (Measure.euclideanHausdorffMeasure (Fintype.card ι) : Measure (EuclideanSpace ℝ ι)) =
      volume := by
  simpa using
    (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := EuclideanSpace ℝ ι))

end
end CountingOMinimal

namespace CountingOMinimal
open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory
noncomputable section

/-- Zero-padding a coordinate subset, as an isometry between Euclidean function spaces. -/
def coordEmbed {n : ℕ} (I : Finset (Fin n)) :
    EuclideanSpace ℝ I →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearIsometry.piLpExtendByZero 2 ℝ ℝ
    (Function.Embedding.subtype (fun i : Fin n => i ∈ I))

@[simp]
theorem coordEmbed_apply_of_mem {n : ℕ} (I : Finset (Fin n))
    (y : EuclideanSpace ℝ I) (i : Fin n) (hi : i ∈ I) :
    coordEmbed I y i = y ⟨i, hi⟩ := by
  classical
  simp [coordEmbed, LinearIsometry.piLpExtendByZero, Function.ExtendByZero.linearMap]
  exact Function.Injective.extend_apply (Function.Embedding.subtype _).injective
    (WithLp.ofLp y) 0 ⟨i, hi⟩

@[simp]
theorem coordEmbed_apply_of_not_mem {n : ℕ} (I : Finset (Fin n))
    (y : EuclideanSpace ℝ I) (i : Fin n) (hi : i ∉ I) :
    coordEmbed I y i = 0 := by
  classical
  apply LinearIsometry.piLpExtendByZero_apply_eq_zero
  simpa using hi

/-- The zero-padded image of `s` in the coordinate subspace. -/
def coordSet {n : ℕ} (I : Finset (Fin n)) (s : Set (I → ℝ)) : Set (Space n) :=
  WithLp.ofLp '' (coordEmbed I '' (WithLp.toLp 2 '' s))

theorem mem_coordSet_iff {n : ℕ} (I : Finset (Fin n)) (s : Set (I → ℝ)) (x : Space n) :
    x ∈ coordSet I s ↔ I.restrict x ∈ s ∧ ∀ i : Fin n, i ∉ I → x i = 0 := by
  classical
  constructor
  · rintro ⟨z, ⟨y, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
    constructor
    · have heq : I.restrict (coordEmbed I (WithLp.toLp 2 w)) = w := by
        funext i
        exact coordEmbed_apply_of_mem I _ i.1 i.2
      rw [heq]
      exact hw
    · intro i hi
      exact coordEmbed_apply_of_not_mem I _ i hi
  · rintro ⟨hx, hzero⟩
    let y : EuclideanSpace ℝ I := WithLp.toLp 2 (I.restrict x)
    refine ⟨coordEmbed I y, ⟨y, ⟨I.restrict x, hx, rfl⟩, rfl⟩, ?_⟩
    funext i
    by_cases hi : i ∈ I
    · rw [coordEmbed_apply_of_mem I y i hi]
      rfl
    · rw [coordEmbed_apply_of_not_mem I _ i hi]
      exact (hzero i hi).symm

/-- Hausdorff measure on a coordinate plane is exactly the usual Lebesgue volume. -/
theorem H_coordSet {n : ℕ} (I : Finset (Fin n)) (s : Set (I → ℝ)) :
    H n I.card (coordSet I s) = volume s := by
  rw [coordSet, H_ofLp_image, (coordEmbed I).isometry.euclideanHausdorffMeasure_image]
  have hcard : Fintype.card I = I.card := Fintype.card_coe I
  rw [← hcard, euclideanHausdorffMeasure_eq_volume_pi, volume_toLp_image]

/-- Stronger (measurability-free) form of the coordinate-plane normalisation theorem. -/
theorem H_coord_subspace_any {n : ℕ} (I : Finset (Fin n)) (s : Set (I → ℝ)) :
    H n I.card {x : Space n | I.restrict x ∈ s ∧ ∀ i : Fin n, i ∉ I → x i = 0} =
      volume s := by
  have hset : {x : Space n | I.restrict x ∈ s ∧ ∀ i : Fin n, i ∉ I → x i = 0} =
      coordSet I s := Set.ext fun x => (mem_coordSet_iff I s x).symm
  rw [hset]
  exact H_coordSet I s

/-- The `Section5Area` normalisation statement, proved without a correction constant. -/
theorem H_coord_subspace_proved {n : ℕ} (I : Finset (Fin n)) {s : Set (I → ℝ)}
    (_hs : MeasurableSet s) :
    H n I.card {x : Space n | I.restrict x ∈ s ∧ ∀ i : Fin n, i ∉ I → x i = 0} =
      volume s := H_coord_subspace_any I s

end
end CountingOMinimal

namespace CountingOMinimal
open MeasureTheory Set Function
noncomputable section

/-- Real-valued form of coordinate-plane normalisation. -/
theorem H_coord_subspace_real_any {n : ℕ} (I : Finset (Fin n)) (s : Set (I → ℝ)) :
    (H n I.card).real {x : Space n | I.restrict x ∈ s ∧ ∀ i : Fin n, i ∉ I → x i = 0} =
      volume.real s := by
  rw [Measure.real_def, Measure.real_def, H_coord_subspace_any]

/-- Real-valued form of top-dimension normalisation. -/
theorem H_card_real_any {n : ℕ} (s : Set (Space n)) :
    (H n n).real s = volume.real s := by
  rw [Measure.real_def, Measure.real_def, H_card_eq_volume_proved]

#print axioms H_card_eq_volume_proved
#print axioms H_coord_subspace_any
#print axioms H_coord_subspace_proved
#print axioms H_coord_subspace_real_any

end
end CountingOMinimal

namespace CountingOMinimal
open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory
noncomputable section

@[simp]
theorem eucNorm_eq_norm_toLp {n : ℕ} (x : Space n) :
    eucNorm x = ‖WithLp.toLp 2 x‖ := by
  simp [eucNorm, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]

/-- The normalization ratio carried in `Basic.lean` is provably one. -/
theorem hconst_eq_one (n : ℕ) : hconst n = 1 := by
  have hset : WithLp.toLp 2 '' {x : Space n | eucNorm x ≤ 1} =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖WithLp.toLp 2 x‖ ≤ 1
      rw [← eucNorm_eq_norm_toLp]
      exact hx
    · intro hy
      refine ⟨WithLp.ofLp y, ?_, rfl⟩
      change eucNorm (WithLp.ofLp y) ≤ 1
      rw [eucNorm_eq_norm_toLp]
      change ‖y‖ ≤ 1
      simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have hvol : volume {x : Space n | eucNorm x ≤ 1} =
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rw [← volume_toLp_image {x : Space n | eucNorm x ≤ 1}, hset]
  unfold hconst
  rw [H_card_eq_volume_proved, hvol]
  exact div_self (ENNReal.toReal_pos
    (Metric.measure_closedBall_pos volume 0 zero_lt_one).ne'
    measure_closedBall_lt_top.ne).ne'

#print axioms hconst_eq_one

end
end CountingOMinimal
