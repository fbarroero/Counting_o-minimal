/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: finite `H^d` for images and graphs of maps with bounded derivative — no convexity needed

Paper context: §5, Proposition 5.6, Definition 5.5's third clause (`H^j A ≠ ⊤`).

This file removes the finiteness obstacle from the `C¹` route in a strong form: boundedness of the
derivative *on the set itself* suffices, with no openness or convexity of the domain.

* `H_image_le_of_lipschitzOnWith` — the quantitative Lipschitz image bound
  `H n d (f '' B) ≤ C^(d:ℝ) * volume B` with the explicit transport constant;
* `H_image_ne_top_of_lipschitz_partition` — finite area from a countable measurable partition with
  one common Lipschitz constant;
* `H_image_ne_top_of_bounded_fderivWithin` — if `B ⊆ Space d` is bounded and measurable,
  `f` is differentiable on `B` and `‖fderivWithin f B x‖ ≤ K` on `B`, then `H n d (f '' B) ≠ ⊤`.
  The proof is the classical one: Mathlib's `exists_partition_approximatesLinearOn_of_hasFDerivWithinAt`
  gives a countable measurable partition of `B` on which `f` is nearly linear, hence Lipschitz with
  a common constant, and the Lipschitz bounds sum;
* `H_graph_ne_top_of_bounded_fderivWithin` and the `IsHJRctifiable` corollaries
  `isHJRctifiable_image_of_contDiffOn_bounded_fderivWithin`,
  `isHJRctifiable_graph_of_contDiffOn_bounded_fderivWithin` (within-derivative and ordinary
  derivative versions) — C¹ images and graphs over bounded open bases with bounded derivative are
  `(H^d,d)`-rectifiable outright.

Consequence for the campaign: on the `C¹` route the finiteness clause is no longer an input — a cell
obtained from a `C¹` decomposition has a chart whose derivative is definable and hence bounded on
the bounded chart domain.

Not proved, as the member reports: finiteness of `H^d` for *arbitrary* bounded definable sets, the
`C¹` density statement, and any finite chart decomposition.

Provenance: swarm `smxek4d9l`, member m1; every declaration prints only
`[propext, Classical.choice, Quot.sound]`.
-/
import CountingOMinimal.Section5.C1
import CountingOMinimal.Section5.MeasureNormalization
import Mathlib.MeasureTheory.Function.Jacobian

namespace CountingOMinimal

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory

noncomputable section

/-- Quantitative Euclidean Hausdorff-measure bound for a Lipschitz image.
The transported constants are finite but deliberately not optimized. -/
theorem H_image_le_of_lipschitzOnWith {d n : ℕ} {B : Set (Space d)}
    {K : NNReal} {f : Space d → Space n} (hf : LipschitzOnWith K f B) :
    let eDom := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
    let eCod := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
    let C : NNReal :=
      ‖(eCod.symm : Space n →L[ℝ] EuclideanSpace ℝ (Fin n))‖₊ *
        (K * ‖(eDom : EuclideanSpace ℝ (Fin d) →L[ℝ] Space d)‖₊)
    H n d (f '' B) ≤ (C : ENNReal) ^ (d : ℝ) * volume B := by
  dsimp only
  let eDom := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  let eCod := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  let C : NNReal :=
    ‖(eCod.symm : Space n →L[ℝ] EuclideanSpace ℝ (Fin n))‖₊ *
      (K * ‖(eDom : EuclideanSpace ℝ (Fin d) →L[ℝ] Space d)‖₊)
  let BE : Set (EuclideanSpace ℝ (Fin d)) := eDom.symm '' B
  let fE : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) :=
    fun x => eCod.symm (f (eDom x))
  have hmaps : MapsTo eDom BE B := by
    rintro x ⟨b, hb, rfl⟩
    simpa [BE] using hb
  have hfcomp : LipschitzOnWith
      (K * ‖(eDom : EuclideanSpace ℝ (Fin d) →L[ℝ] Space d)‖₊) (f ∘ eDom) BE :=
    hf.comp eDom.lipschitzWith.lipschitzOnWith hmaps
  have hfE : LipschitzOnWith C fE BE := by
    exact eCod.symm.lipschitzWith.comp_lipschitzOnWith hfcomp
  have hle := hfE.hausdorffMeasure_image_le (d := (d : ℝ)) (by positivity)
  have himage : (WithLp.toLp 2 '' (f '' B) : Set (EuclideanSpace ℝ (Fin n))) =
      fE '' BE := by
    simp only [BE, fE, image_image]
    congr 1
  rw [H_apply, himage, MeasureTheory.Measure.euclideanHausdorffMeasure_def,
    smul_apply, ENNReal.smul_def]
  let a : ENNReal := Measure.addHaarScalarFactor
    (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[(d : ℝ)]
  change a * μH[(d : ℝ)] (fE '' BE) ≤ (C : ENNReal) ^ (d : ℝ) * volume B
  calc
    a * μH[(d : ℝ)] (fE '' BE) ≤ a * ((C : ENNReal) ^ (d : ℝ) * μH[(d : ℝ)] BE) := by
      gcongr
    _ = (C : ENNReal) ^ (d : ℝ) * (a * μH[(d : ℝ)] BE) := by ac_rfl
    _ = (C : ENNReal) ^ (d : ℝ) * MeasureTheory.Measure.euclideanHausdorffMeasure d BE := by
      dsimp [a]
      rw [MeasureTheory.Measure.euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def]
      rfl
    _ = (C : ENNReal) ^ (d : ℝ) * volume BE := by
      have hvol : (MeasureTheory.Measure.euclideanHausdorffMeasure d :
          Measure (EuclideanSpace ℝ (Fin d))) = volume := by
        simpa using (InnerProductSpace.euclideanHausdorffMeasure_eq_volume
          (V := EuclideanSpace ℝ (Fin d)))
      rw [hvol]
    _ = (C : ENNReal) ^ (d : ℝ) * volume B := by
      have hBEvol : volume BE = volume B := by
        change volume (WithLp.toLp 2 '' B : Set (EuclideanSpace ℝ (Fin d))) = volume B
        exact volume_toLp_image B
      rw [hBEvol]

#print axioms H_image_le_of_lipschitzOnWith

/-- Finite image area from a countable measurable base partition on all pieces of
which the map has one common Lipschitz constant. -/
theorem H_image_ne_top_of_lipschitz_partition {d n : ℕ} {B : Set (Space d)}
    {t : ℕ → Set (Space d)} {f : Space d → Space n} {K : NNReal}
    (hBmeas : MeasurableSet B) (hBbdd : Bornology.IsBounded B)
    (htdisj : Pairwise (Disjoint on t)) (htmeas : ∀ m, MeasurableSet (t m))
    (hBcover : B ⊆ ⋃ m, t m) (hf : ∀ m, LipschitzOnWith K f (B ∩ t m)) :
    H n d (f '' B) ≠ ⊤ := by
  let eDom := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  let eCod := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  let C : NNReal :=
    ‖(eCod.symm : Space n →L[ℝ] EuclideanSpace ℝ (Fin n))‖₊ *
      (K * ‖(eDom : EuclideanSpace ℝ (Fin d) →L[ℝ] Space d)‖₊)
  have hmeas (m : ℕ) : MeasurableSet (B ∩ t m) := hBmeas.inter (htmeas m)
  have hdisj : Pairwise (Disjoint on fun m => B ∩ t m) :=
    pairwise_disjoint_mono htdisj fun _ => inter_subset_right
  have hcover : (⋃ m, B ∩ t m) = B := by
    rw [← inter_iUnion, inter_eq_left]
    exact hBcover
  have hfactor : (C : ENNReal) ^ (d : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (by exact ENNReal.coe_ne_top)
  have hvol : volume B ≠ ⊤ :=
    (hBbdd.measure_lt_top (μ := (volume : Measure (Space d)))).ne
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top hfactor hvol)
  calc
    H n d (f '' B) = H n d (⋃ m, f '' (B ∩ t m)) := by
      rw [← image_iUnion, hcover]
    _ ≤ ∑' m, H n d (f '' (B ∩ t m)) := measure_iUnion_le _
    _ ≤ ∑' m, (C : ENNReal) ^ (d : ℝ) * volume (B ∩ t m) := by
      exact tsum_le_tsum fun m => H_image_le_of_lipschitzOnWith (hf m)
    _ = (C : ENNReal) ^ (d : ℝ) * ∑' m, volume (B ∩ t m) := ENNReal.tsum_mul_left
    _ = (C : ENNReal) ^ (d : ℝ) * volume (⋃ m, B ∩ t m) := by
      rw [measure_iUnion hdisj hmeas]
    _ = (C : ENNReal) ^ (d : ℝ) * volume B := by rw [hcover]

#print axioms H_image_ne_top_of_lipschitz_partition

/-- A bounded measurable set has finite-dimensional image area under a map whose
within-derivative is uniformly bounded.  Neither openness nor convexity is needed. -/
theorem H_image_ne_top_of_bounded_fderivWithin {d n : ℕ} {B : Set (Space d)}
    {f : Space d → Space n} {K : NNReal} (hBmeas : MeasurableSet B)
    (hBbdd : Bornology.IsBounded B) (hf : DifferentiableOn ℝ f B)
    (hK : ∀ x ∈ B, ‖fderivWithin ℝ f B x‖₊ ≤ K) : H n d (f '' B) ≠ ⊤ := by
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
  exact H_image_ne_top_of_lipschitz_partition hBmeas hBbdd htdisj htmeas hBcover hlip

#print axioms H_image_ne_top_of_bounded_fderivWithin

/-- The canonical graph parametrization over a prescribed base set. -/
theorem graphMap_image {d k : ℕ} (f : Space d → Space k) (B : Set (Space d)) :
    graphMap f '' B = graphOf f ∩ {p | fst p ∈ B} := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨by simp [graphOf], by simp [hx]⟩
  · rintro ⟨hp, hxB⟩
    change f (fst p) = snd p at hp
    refine ⟨fst p, hxB, ?_⟩
    rw [graphMap, hp]
    exact pair_fst_snd' p

#print axioms graphMap_image

/-- Graph-area finiteness from a uniform within-derivative bound. -/
theorem H_graph_ne_top_of_bounded_fderivWithin {d k : ℕ} {B : Set (Space d)}
    {f : Space d → Space k} {K : NNReal} (hBmeas : MeasurableSet B)
    (hBbdd : Bornology.IsBounded B) (hf : DifferentiableOn ℝ f B)
    (hK : ∀ x ∈ B, ‖fderivWithin ℝ f B x‖₊ ≤ K) :
    H (d + k) d (graphOf f ∩ {p | fst p ∈ B}) ≠ ⊤ := by
  rw [← graphMap_image]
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
  have hlip (m : ℕ) : LipschitzOnWith (1 + (K + 1)) (graphMap f) (B ∩ t m) := by
    apply lipschitzOnWith_graphMap
    have h : LipschitzOnWith (‖A m‖₊ + 1) f (B ∩ t m) :=
      lipschitzOnWith_iff_restrict.mpr (by simpa using (htapprox m).lipschitzWith)
    exact h.weaken (add_le_add (hA_bound m) le_rfl)
  exact H_image_ne_top_of_lipschitz_partition hBmeas hBbdd htdisj htmeas hBcover hlip

#print axioms H_graph_ne_top_of_bounded_fderivWithin

/-- Bounded full Definition 5.5 rectifiability of a C¹ image on a bounded open base,
with a uniform within-derivative bound replacing the earlier separate finiteness hypothesis. -/
theorem isHJRctifiable_image_of_contDiffOn_bounded_fderivWithin {d n : ℕ}
    {B : Set (Space d)} {f : Space d → Space n} {K : NNReal}
    (hBopen : IsOpen B) (hBbdd : Bornology.IsBounded B) (hf : ContDiffOn ℝ 1 f B)
    (hK : ∀ x ∈ B, ‖fderivWithin ℝ f B x‖₊ ≤ K) : IsHJRctifiable (f '' B) d :=
  (countableJRectification_image_of_contDiffOn hBopen hf).isHJRctifiable
    (H_image_ne_top_of_bounded_fderivWithin hBopen.measurableSet hBbdd
      hf.differentiableOn_one hK)

#print axioms isHJRctifiable_image_of_contDiffOn_bounded_fderivWithin

/-- Graph form of bounded C¹ rectifiability with controlled derivative. -/
theorem isHJRctifiable_graph_of_contDiffOn_bounded_fderivWithin {d k : ℕ}
    {B : Set (Space d)} {f : Space d → Space k} {K : NNReal}
    (hBopen : IsOpen B) (hBbdd : Bornology.IsBounded B) (hf : ContDiffOn ℝ 1 f B)
    (hK : ∀ x ∈ B, ‖fderivWithin ℝ f B x‖₊ ≤ K) :
    IsHJRctifiable (graphOf f ∩ {p | fst p ∈ B}) d :=
  (countableJRectification_graph_of_contDiffOn hBopen hBbdd hf).isHJRctifiable
    (H_graph_ne_top_of_bounded_fderivWithin hBopen.measurableSet hBbdd
      hf.differentiableOn_one hK)

#print axioms isHJRctifiable_graph_of_contDiffOn_bounded_fderivWithin

/-- C¹ image rectifiability with the familiar bound on the ordinary Fréchet derivative. -/
theorem isHJRctifiable_image_of_contDiffOn_bounded_fderiv {d n : ℕ}
    {B : Set (Space d)} {f : Space d → Space n} {K : NNReal}
    (hBopen : IsOpen B) (hBbdd : Bornology.IsBounded B) (hf : ContDiffOn ℝ 1 f B)
    (hK : ∀ x ∈ B, ‖fderiv ℝ f x‖₊ ≤ K) : IsHJRctifiable (f '' B) d := by
  apply isHJRctifiable_image_of_contDiffOn_bounded_fderivWithin hBopen hBbdd hf
  intro x hx
  have hfd : DifferentiableAt ℝ f x :=
    (hf.contDiffAt (hBopen.mem_nhds hx)).differentiableAt one_ne_zero
  rw [hfd.fderivWithin (hBopen.uniqueDiffWithinAt hx)]
  exact hK x hx

#print axioms isHJRctifiable_image_of_contDiffOn_bounded_fderiv

/-- C¹ graph rectifiability with a bound on the ordinary Fréchet derivative. -/
theorem isHJRctifiable_graph_of_contDiffOn_bounded_fderiv {d k : ℕ}
    {B : Set (Space d)} {f : Space d → Space k} {K : NNReal}
    (hBopen : IsOpen B) (hBbdd : Bornology.IsBounded B) (hf : ContDiffOn ℝ 1 f B)
    (hK : ∀ x ∈ B, ‖fderiv ℝ f x‖₊ ≤ K) :
    IsHJRctifiable (graphOf f ∩ {p | fst p ∈ B}) d := by
  apply isHJRctifiable_graph_of_contDiffOn_bounded_fderivWithin hBopen hBbdd hf
  intro x hx
  have hfd : DifferentiableAt ℝ f x :=
    (hf.contDiffAt (hBopen.mem_nhds hx)).differentiableAt one_ne_zero
  rw [hfd.fderivWithin (hBopen.uniqueDiffWithinAt hx)]
  exact hK x hx

#print axioms isHJRctifiable_graph_of_contDiffOn_bounded_fderiv

end
end CountingOMinimal
