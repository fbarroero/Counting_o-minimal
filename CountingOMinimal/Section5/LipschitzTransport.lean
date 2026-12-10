/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: Lipschitz transport of `H`-finiteness in arbitrary dimensions

Paper context: §5, Proposition 5.6.  A reusable measure lemma: a Lipschitz image of a set of finite
`H^j`-measure has finite `H^j`-measure, stated for arbitrary source and target dimensions (the landed
`Section5/AreaFiniteness.lean` versions are `d`-to-`n` with `j = d`).

* `H_image_ne_top_of_lipschitzOnWith_general {m n j}` — `LipschitzOnWith K f B` and
  `H m j B ≠ ⊤` give `H n j (f '' B) ≠ ⊤`;
* `H_image_le_of_lipschitzOnWith_general` — the quantitative form, with the explicit transported
  norm constant.

Provenance: swarm `smxena9sl`, member m6; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.AreaFiniteness

namespace CountingOMinimal

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory

noncomputable section

/-- Quantitative image bound for the Section-5 Hausdorff measure, between arbitrary
ambient dimensions and at arbitrary Hausdorff dimension. No measurability is needed. -/
theorem H_image_le_of_lipschitzOnWith_general {m n j : ℕ} {B : Set (Space m)}
    {K : NNReal} {f : Space m → Space n} (hf : LipschitzOnWith K f B) :
    let eDom := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)
    let eCod := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
    let C : NNReal :=
      ‖(eCod.symm : Space n →L[ℝ] EuclideanSpace ℝ (Fin n))‖₊ *
        (K * ‖(eDom : EuclideanSpace ℝ (Fin m) →L[ℝ] Space m)‖₊)
    H n j (f '' B) ≤ (C : ENNReal) ^ (j : ℝ) * H m j B := by
  dsimp only
  let eDom := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)
  let eCod := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  let C : NNReal :=
    ‖(eCod.symm : Space n →L[ℝ] EuclideanSpace ℝ (Fin n))‖₊ *
      (K * ‖(eDom : EuclideanSpace ℝ (Fin m) →L[ℝ] Space m)‖₊)
  let BE : Set (EuclideanSpace ℝ (Fin m)) := eDom.symm '' B
  let fE : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) :=
    fun x => eCod.symm (f (eDom x))
  have hmaps : MapsTo eDom BE B := by
    rintro x ⟨b, hb, rfl⟩
    simpa [BE] using hb
  have hfcomp : LipschitzOnWith
      (K * ‖(eDom : EuclideanSpace ℝ (Fin m) →L[ℝ] Space m)‖₊) (f ∘ eDom) BE :=
    hf.comp eDom.lipschitzWith.lipschitzOnWith hmaps
  have hfE : LipschitzOnWith C fE BE := by
    exact eCod.symm.lipschitzWith.comp_lipschitzOnWith hfcomp
  have hle := hfE.hausdorffMeasure_image_le (d := (j : ℝ)) (by positivity)
  have himage : (WithLp.toLp 2 '' (f '' B) : Set (EuclideanSpace ℝ (Fin n))) =
      fE '' BE := by
    simp only [BE, fE, image_image]
    congr 1
  rw [H_apply, H_apply, himage]
  change (MeasureTheory.Measure.euclideanHausdorffMeasure j :
      Measure (EuclideanSpace ℝ (Fin n))) (fE '' BE) ≤
    (C : ENNReal) ^ (j : ℝ) * (MeasureTheory.Measure.euclideanHausdorffMeasure j :
      Measure (EuclideanSpace ℝ (Fin m))) BE
  simp_rw [MeasureTheory.Measure.euclideanHausdorffMeasure_def,
    Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  let a : ENNReal := ↑(Measure.addHaarScalarFactor
    (volume : Measure (EuclideanSpace ℝ (Fin j))) μH[(j : ℝ)])
  change a * μH[(j : ℝ)] (fE '' BE) ≤ (C : ENNReal) ^ (j : ℝ) * (a * μH[(j : ℝ)] BE)
  calc
    a * μH[(j : ℝ)] (fE '' BE) ≤ a * ((C : ENNReal) ^ (j : ℝ) * μH[(j : ℝ)] BE) :=
      by gcongr
    _ = (C : ENNReal) ^ (j : ℝ) * (a * μH[(j : ℝ)] BE) := by ac_rfl

/-- If the source has finite `H^j`, every Lipschitz image has finite `H^j`. -/
theorem H_image_ne_top_of_lipschitzOnWith_general {m n j : ℕ} {B : Set (Space m)}
    {K : NNReal} {f : Space m → Space n} (hf : LipschitzOnWith K f B)
    (hB : H m j B ≠ ⊤) : H n j (f '' B) ≠ ⊤ := by
  apply ne_top_of_le_ne_top ?_ (H_image_le_of_lipschitzOnWith_general hf)
  apply ENNReal.mul_ne_top
  · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (by exact ENNReal.coe_ne_top)
  · exact hB

#print axioms CountingOMinimal.H_image_le_of_lipschitzOnWith_general
#print axioms CountingOMinimal.H_image_ne_top_of_lipschitzOnWith_general

end
end CountingOMinimal
