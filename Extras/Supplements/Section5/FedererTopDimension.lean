/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: Federer 3.2.27 upper half in the top dimension `j = n`

The `j = n` case of the corrected statement: for every **measurable** `A ⊆ Space n`,
`H n n A ≤ ∑_{I ∈ powersetCard n univ} ∫⁻ N(π_I | A)`.  There is only one index set and
`π_univ` is the identity, so the right-hand side is the volume of `A`, and the content is the
identification `H n n = volume` on measurable sets together with the multiplicity bookkeeping.

No rectifiability and no finiteness hypothesis is needed, and `IsHJRctifiable A n` follows from
measurability by the top-dimension form of the statement.

The file also carries the reusable `Space` ↔ coordinate-space transport for the multiplicities
(`measurePreserving_fullCoordEquiv`, `fiberCount_fullCoord`, `lintegral_fiberCount_fullCoord`).

Provenance: swarm `smxg6gcoz`, member m3; recompiled and axiom-audited by the coordinator.  Every
declaration prints only [propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.FedererCrofton
import CountingOMinimal.Section5.MeasureNormalization

namespace CountingOMinimal.CroftonFiniteness

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- The indices of the full coordinate set, as an equivalence with `Fin n`. -/
def fullCoordIndexEquiv {n : ℕ} : Fin n ≃ (Finset.univ : Finset (Fin n)) where
  toFun i := ⟨i, Finset.mem_univ i⟩
  invFun i := i.1
  left_inv _ := rfl
  right_inv _ := rfl

/-- Reindexing all coordinates is a measurable equivalence. -/
def fullCoordEquiv {n : ℕ} :
    Space n ≃ᵐ (↥(Finset.univ : Finset (Fin n)) → ℝ) :=
  MeasurableEquiv.piCongrLeft
    (fun _ : ↥(Finset.univ : Finset (Fin n)) => ℝ) fullCoordIndexEquiv

@[simp] theorem fullCoordEquiv_apply {n : ℕ} (x : Space n) :
    fullCoordEquiv x = (Finset.univ : Finset (Fin n)).restrict x := by
  funext i
  rcases i with ⟨i, hi⟩
  rfl

theorem fullCoordEquiv_image {n : ℕ} (A : Set (Space n)) :
    fullCoordEquiv '' A = (Finset.univ : Finset (Fin n)).restrict '' A := by
  rw [show (fullCoordEquiv : Space n → (↥(Finset.univ : Finset (Fin n)) → ℝ)) =
    (Finset.univ : Finset (Fin n)).restrict from funext fullCoordEquiv_apply]

theorem measurePreserving_fullCoordEquiv {n : ℕ} :
    MeasurePreserving (fullCoordEquiv : Space n → (↥(Finset.univ : Finset (Fin n)) → ℝ)) :=
  volume_measurePreserving_piCongrLeft
    (fun _ : ↥(Finset.univ : Finset (Fin n)) => ℝ) fullCoordIndexEquiv

/-- The point multiplicity of the full coordinate projection is the indicator of its image. -/
theorem fiberCount_fullCoord {n : ℕ} (A : Set (Space n))
    (y : ↥(Finset.univ : Finset (Fin n)) → ℝ) :
    (fiberCount (Finset.univ : Finset (Fin n)) A y : ℝ≥0∞) =
      ((Finset.univ : Finset (Fin n)).restrict '' A).indicator (fun _ => 1) y := by
  classical
  by_cases hy : y ∈ (Finset.univ : Finset (Fin n)).restrict '' A
  · obtain ⟨x, hxA, hxy⟩ := hy
    have hy' : y ∈ (Finset.univ : Finset (Fin n)).restrict '' A := ⟨x, hxA, hxy⟩
    have hsingleton : A ∩ {z | (Finset.univ : Finset (Fin n)).restrict z = y} = {x} := by
      ext z
      constructor
      · intro hz
        have hzx : z = x := by
          funext i
          exact congrFun (hz.2.trans hxy.symm) ⟨i, Finset.mem_univ i⟩
        simp [hzx]
      · intro hz
        rw [Set.mem_singleton_iff] at hz
        subst z
        exact ⟨hxA, hxy⟩
    unfold fiberCount
    rw [hsingleton]
    simp [Set.indicator_of_mem hy']
  · have hempty : A ∩ {z | (Finset.univ : Finset (Fin n)).restrict z = y} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro z hz
      exact hy ⟨z, hz.1, hz.2⟩
    unfold fiberCount
    rw [hempty]
    simp [Set.indicator_of_notMem hy]

/-- For a measurable set, its full-projection multiplicity integral is exactly its volume. -/
theorem lintegral_fiberCount_fullCoord {n : ℕ} {A : Set (Space n)}
    (hA : MeasurableSet A) :
    (∫⁻ y : ↥(Finset.univ : Finset (Fin n)) → ℝ,
      (fiberCount (Finset.univ : Finset (Fin n)) A y : ℝ≥0∞)) = volume A := by
  have hmeas : MeasurableSet ((Finset.univ : Finset (Fin n)).restrict '' A) := by
    rw [← fullCoordEquiv_image]
    exact fullCoordEquiv.measurableSet_image.2 hA
  have hvol : volume ((Finset.univ : Finset (Fin n)).restrict '' A) = volume A := by
    rw [← fullCoordEquiv_image]
    have h := measurePreserving_fullCoordEquiv.measure_preimage_equiv
      (fullCoordEquiv '' A)
    rw [Set.preimage_image_eq _ fullCoordEquiv.injective] at h
    exact h.symm
  simp_rw [fiberCount_fullCoord]
  calc
    (∫⁻ y : ↥(Finset.univ : Finset (Fin n)) → ℝ,
        ((Finset.univ : Finset (Fin n)).restrict '' A).indicator
          (fun _ => (1 : ℝ≥0∞)) y) =
        volume ((Finset.univ : Finset (Fin n)).restrict '' A) := by
      convert (lintegral_indicator_one
        (μ := (volume : Measure (↥(Finset.univ : Finset (Fin n)) → ℝ))) hmeas) using 1
    _ = volume A := hvol

/-- Corrected upper point-Crofton inequality in codimension zero, with sharp constant one.
No rectifiability or finiteness hypothesis is needed. -/
theorem pointCroftonUpperENNConst_topDimension {n : ℕ} {A : Set (Space n)}
    (hA : MeasurableSet A) : PointCroftonUpperENNConst 1 n A := by
  unfold PointCroftonUpperENNConst
  rw [H_card_eq_volume_proved, one_mul]
  have hpow : Finset.powersetCard n (Finset.univ : Finset (Fin n)) =
      {Finset.univ} := by
    ext I
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_singleton]
    constructor
    · intro hcard
      exact Finset.eq_univ_of_card I (by simpa using hcard)
    · rintro rfl
      simp
  rw [hpow, Finset.sum_singleton]
  exact (lintegral_fiberCount_fullCoord hA).ge

/-- The sharp (unscaled) form in codimension zero. -/
theorem pointCroftonUpperENN_topDimension {n : ℕ} {A : Set (Space n)}
    (hA : MeasurableSet A) : PointCroftonUpperENN n A := by
  have h := pointCroftonUpperENNConst_topDimension hA
  simpa only [PointCroftonUpperENNConst, one_mul, PointCroftonUpperENN] using h

/-- The exact target-shaped codimension-zero wrapper, with no rectifiability hypothesis. -/
theorem pointCroftonUpperENNConst_of_topDimension {j n : ℕ}
    (hjn : j = n) {A : Set (Space n)} (hA : MeasurableSet A) :
    PointCroftonUpperENNConst 1 j A := by
  subst j
  exact pointCroftonUpperENNConst_topDimension hA

/-- The corrected measurable rectifiable target, restricted to `j = n`, with constant one. -/
theorem measurableRectifiable_topDimension {n : ℕ} {A : Set (Space n)}
    (hA : MeasurableSet A) (_hrect : IsHJRctifiable A n) :
    PointCroftonUpperENNConst 1 n A :=
  pointCroftonUpperENNConst_topDimension hA

#print axioms fullCoordEquiv
#print axioms measurePreserving_fullCoordEquiv
#print axioms fiberCount_fullCoord
#print axioms lintegral_fiberCount_fullCoord
#print axioms pointCroftonUpperENNConst_topDimension
#print axioms pointCroftonUpperENN_topDimension
#print axioms pointCroftonUpperENNConst_of_topDimension
#print axioms measurableRectifiable_topDimension

end
end CountingOMinimal.CroftonFiniteness
