/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: the measurable linearisation partition for one Lipschitz image

Front end of the constant-form proof of Federer 3.2.27's upper half
(`Section5/FedererCrofton.lean`, `Extras/Supplements/Section5/FedererArea.lean`): Rademacher's theorem plus
Mathlib's `exists_partition_approximatesLinearOn_of_hasFDerivWithinAt` give, for a Lipschitz `f`
on a measurable bounded `s`, a measurable `good ⊆ s` with `volume (s \ good) = 0` and
`H^j (f '' (s \ good)) = 0`, a countable disjoint measurable partition of `good`, and on each
piece an approximating linear map which is a genuine `fderivWithin`.

* `MeasurableLinearizationPartition` — the data, as a structure;
* `exists_measurableLinearizationPartition` — its existence for every positive accuracy function;
* `H_image_le_good_of_measurableLinearizationPartition` — the null residual is discarded;
* `H_image_le_tsum_image_pieces_of_measurableLinearizationPartition` — `H^j (f '' s)` is bounded by
  the sum of the `H^j`-measures of the piecewise images (subadditivity; no measurability of the
  images is needed).

Not here: the singular-linearisation estimate and the injective-projection estimate, which are what
remain of the upper half.

Provenance: swarm `smxg6gcoz`, member m1; recompiled and axiom-audited by the coordinator. Every
declaration prints only [propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.AreaFiniteness
import Mathlib.MeasureTheory.Function.Jacobian

namespace CountingOMinimal.Federer

open MeasureTheory Set Function Filter
open scoped ENNReal NNReal MeasureTheory

noncomputable section

/-- The data supplied by Rademacher's theorem and Mathlib's measurable linearisation partition.
The residual `s \ good` has null source volume and null `H^j`-image. Every approximant is a
within-derivative at a point of `good`, provided `good` is nonempty. -/
structure MeasurableLinearizationPartition {j n : ℕ} (f : Space j → Space n)
    (s : Set (Space j)) (r : (Space j →L[ℝ] Space n) → ℝ≥0) where
  good : Set (Space j)
  pieces : ℕ → Set (Space j)
  approximant : ℕ → Space j →L[ℝ] Space n
  good_subset : good ⊆ s
  good_measurable : MeasurableSet good
  good_differentiable : ∀ x ∈ good, DifferentiableWithinAt ℝ f s x
  residual_volume : volume (s \ good) = 0
  residual_image : H n j (f '' (s \ good)) = 0
  pieces_disjoint : Pairwise (Disjoint on pieces)
  pieces_measurable : ∀ k, MeasurableSet (pieces k)
  pieces_cover : good ⊆ ⋃ k, pieces k
  approximates : ∀ k, ApproximatesLinearOn f (approximant k) (good ∩ pieces k)
      (r (approximant k))
  approximant_eq_fderivWithin : good.Nonempty → ∀ k, ∃ x ∈ good,
      approximant k = fderivWithin ℝ f s x

/-- A Lipschitz image of a source-volume-null set is `H^d`-null. No boundedness or source
measurability is needed. -/
theorem H_image_eq_zero_of_lipschitzOnWith_of_volume_zero {j n : ℕ}
    {s : Set (Space j)} {f : Space j → Space n} {K : ℝ≥0}
    (hf : LipschitzOnWith K f s) (hs : volume s = 0) : H n j (f '' s) = 0 := by
  rw [← nonpos_iff_eq_zero]
  simpa only [hs, mul_zero] using H_image_le_of_lipschitzOnWith hf

/-- Discard a volume-null residual on which a Lipschitz map need not be within-differentiable,
without changing the linearisation estimate's null-image bookkeeping. -/
theorem exists_measurable_good_linearization_domain {j n : ℕ}
    {s : Set (Space j)} {f : Space j → Space n} {K : ℝ≥0}
    (hs : MeasurableSet s) (hf : LipschitzOnWith K f s) :
    ∃ good ⊆ s, MeasurableSet good ∧
      (∀ x ∈ good, DifferentiableWithinAt ℝ f s x) ∧
      volume (s \ good) = 0 ∧ H n j (f '' (s \ good)) = 0 := by
  let bad : Set (Space j) := {x | x ∈ s ∧ ¬ DifferentiableWithinAt ℝ f s x}
  have hbad : volume bad = 0 := by
    have hae : ∀ᵐ x ∂(volume : Measure (Space j)),
        x ∈ s → DifferentiableWithinAt ℝ f s x :=
      (ae_restrict_iff' hs).1 (hf.ae_differentiableWithinAt hs)
    simpa only [bad, not_imp] using (ae_iff.1 hae)
  let N : Set (Space j) := toMeasurable (volume : Measure (Space j)) bad
  have hNmeas : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN : volume N = 0 := by simpa only [N, measure_toMeasurable] using hbad
  let good : Set (Space j) := s \ N
  have hgood_subset : good ⊆ s := sdiff_subset
  have hgood_meas : MeasurableSet good := hs.diff hNmeas
  have hbad_subset : bad ⊆ N := subset_toMeasurable _ _
  have hgood_diff : ∀ x ∈ good, DifferentiableWithinAt ℝ f s x := by
    intro x hx
    by_contra hdiff
    exact hx.2 (hbad_subset ⟨hx.1, hdiff⟩)
  have hresidual_set : s \ good = s ∩ N := by
    ext x
    constructor
    · rintro ⟨hxs, hxnot⟩
      by_cases hxN : x ∈ N
      · exact ⟨hxs, hxN⟩
      · exact (hxnot ⟨hxs, hxN⟩).elim
    · rintro ⟨hxs, hxN⟩
      exact ⟨hxs, fun hsN => hsN.2 hxN⟩
  have hresidual : volume (s \ good) = 0 := by
    rw [hresidual_set]
    exact measure_mono_null inter_subset_right hN
  refine ⟨good, hgood_subset, hgood_meas, hgood_diff, hresidual, ?_⟩
  exact H_image_eq_zero_of_lipschitzOnWith_of_volume_zero
    (hf.mono sdiff_subset) hresidual

/-- Rademacher plus the measurable disjoint linearisation partition, with a source-volume-null
residual whose image is `H^j`-null. The accuracy `r` may depend on the approximating linear map. -/
theorem exists_measurableLinearizationPartition {j n : ℕ}
    {s : Set (Space j)} {f : Space j → Space n} {K : ℝ≥0}
    (hs : MeasurableSet s) (hf : LipschitzOnWith K f s)
    (r : (Space j →L[ℝ] Space n) → ℝ≥0) (hr : ∀ A, r A ≠ 0) :
    Nonempty (MeasurableLinearizationPartition f s r) := by
  obtain ⟨good, hgood_subset, hgood_meas, hgood_diff, hresidual, himage⟩ :=
    exists_measurable_good_linearization_domain hs hf
  have hderiv : ∀ x ∈ good,
      HasFDerivWithinAt f (fderivWithin ℝ f s x) good x := by
    intro x hx
    exact (hgood_diff x hx).hasFDerivWithinAt.mono hgood_subset
  obtain ⟨pieces, approximant, hdisj, hmeas, hcover, happrox, hA⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt
      f good (fderivWithin ℝ f s) hderiv r hr
  exact ⟨{ good := good,
            pieces := pieces,
            approximant := approximant,
            good_subset := hgood_subset,
            good_measurable := hgood_meas,
            good_differentiable := hgood_diff,
            residual_volume := hresidual,
            residual_image := himage,
            pieces_disjoint := hdisj,
            pieces_measurable := hmeas,
            pieces_cover := hcover,
            approximates := happrox,
            approximant_eq_fderivWithin := hA }⟩

/-- The null residual can be discarded from the one-image Hausdorff-measure upper estimate.
This is deliberately an inequality and needs no measurability of either image. -/
theorem H_image_le_good_of_measurableLinearizationPartition {j n : ℕ}
    {s : Set (Space j)} {f : Space j → Space n}
    {r : (Space j →L[ℝ] Space n) → ℝ≥0}
    (P : MeasurableLinearizationPartition f s r) :
    H n j (f '' s) ≤ H n j (f '' P.good) := by
  have himage : f '' s ⊆ f '' P.good ∪ f '' (s \ P.good) := by
    rintro y ⟨x, hx, rfl⟩
    by_cases hxg : x ∈ P.good
    · exact Or.inl ⟨x, hxg, rfl⟩
    · exact Or.inr ⟨x, ⟨hx, hxg⟩, rfl⟩
  calc
    H n j (f '' s) ≤ H n j (f '' P.good ∪ f '' (s \ P.good)) := measure_mono himage
    _ ≤ H n j (f '' P.good) + H n j (f '' (s \ P.good)) := measure_union_le _ _
    _ = H n j (f '' P.good) := by rw [P.residual_image, add_zero]

/-- The good domain is the exact disjoint union of its relatively measurable linearisation pieces. -/
theorem volume_good_eq_tsum_of_measurableLinearizationPartition {j n : ℕ}
    {s : Set (Space j)} {f : Space j → Space n}
    {r : (Space j →L[ℝ] Space n) → ℝ≥0}
    (P : MeasurableLinearizationPartition f s r) :
    volume P.good = ∑' k, volume (P.good ∩ P.pieces k) := by
  have hdisj : Pairwise (Disjoint on fun k => P.good ∩ P.pieces k) :=
    pairwise_disjoint_mono P.pieces_disjoint fun _ => inter_subset_right
  have hmeas : ∀ k, MeasurableSet (P.good ∩ P.pieces k) :=
    fun k => P.good_measurable.inter (P.pieces_measurable k)
  rw [← measure_iUnion hdisj hmeas]
  congr 1
  rw [← inter_iUnion, inter_eq_left.mpr P.pieces_cover]

/-- Reduce a single Lipschitz-image estimate to estimates on its linearisation pieces. -/
theorem H_image_le_tsum_image_pieces_of_measurableLinearizationPartition {j n : ℕ}
    {s : Set (Space j)} {f : Space j → Space n}
    {r : (Space j →L[ℝ] Space n) → ℝ≥0}
    (P : MeasurableLinearizationPartition f s r) :
    H n j (f '' s) ≤ ∑' k, H n j (f '' (P.good ∩ P.pieces k)) := by
  have hcover : (⋃ k, P.good ∩ P.pieces k) = P.good := by
    rw [← inter_iUnion, inter_eq_left]
    exact P.pieces_cover
  calc
    H n j (f '' s) ≤ H n j (f '' P.good) :=
      H_image_le_good_of_measurableLinearizationPartition P
    _ = H n j (⋃ k, f '' (P.good ∩ P.pieces k)) := by rw [← image_iUnion, hcover]
    _ ≤ ∑' k, H n j (f '' (P.good ∩ P.pieces k)) := measure_iUnion_le _

#print axioms CountingOMinimal.Federer.H_image_eq_zero_of_lipschitzOnWith_of_volume_zero
#print axioms CountingOMinimal.Federer.exists_measurable_good_linearization_domain
#print axioms CountingOMinimal.Federer.exists_measurableLinearizationPartition
#print axioms CountingOMinimal.Federer.H_image_le_good_of_measurableLinearizationPartition
#print axioms CountingOMinimal.Federer.volume_good_eq_tsum_of_measurableLinearizationPartition
#print axioms CountingOMinimal.Federer.H_image_le_tsum_image_pieces_of_measurableLinearizationPartition

end
end CountingOMinimal.Federer
