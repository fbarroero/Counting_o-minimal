/-
Copyright: TBD (the repository has no licence or copyright holder yet).

# §5: the geometric core of Federer's 3.2.27 upper bound

Paper: Barroero–Widmer, IMRN 2014, §5, Theorem 5.7 (Federer, *Geometric Measure Theory*,
3.2.27).  Only the upper half `H^j(A) ≤ ∑_I a_I(A)` is used, in the proof of Lemma 5.8.

The affine case is `Section5/LinearCrofton.lean`.  This file adds the two geometric estimates on
which the passage from linear maps to Lipschitz maps rests:

* `lipschitzOnWith_euclideanHausdorffMeasure_image_le` — a `K`-Lipschitz map raises `μHE[d]` by at
  most `K ^ d` (Mathlib has this for the unnormalised `μH[d]`; here for the Euclidean normalisation
  used by the paper's `H n j`);
* `ApproximatesLinearOn.euclideanHausdorffMeasure_image_le` — if `f` is `δ`-approximated on `s` by a
  linear `A` with an antilipschitz constant `K`, then
  `μHE[dim U] (f '' s) ≤ (1 + δ K) ^ dim U * (ofReal A.normDet * volume s)`,
  up to the same normalisation.  Equivalently: a Lipschitz map is locally area-bounded by the
  Jacobian of its linearisation.

Blueprint: `TauCeti/MeasureTheory/Function/AreaFormula/Basic.lean` at TauCeti's pin
`leanprover/lean4:v4.37.0-rc1` (`ApproximatesLinearOn.euclideanHausdorffMeasure_image_le`), read
only — that library is not a dependency of this repository and its toolchain is one RC behind.

What is *not* here, and is the remaining content of the upper half: the countable sheet
decomposition of a Lipschitz image into pieces carrying a fixed injective coordinate projection, and
the nullity of the image of the rank-deficient locus.
-/
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Geometry.Euclidean.Volume.Measure

namespace CountingOMinimal.Federer

open MeasureTheory Set Topology Module
open scoped ENNReal NNReal MeasureTheory

noncomputable section

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace U] [BorelSpace U] [MeasurableSpace V] [BorelSpace V]

omit [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] in
/-- A `K`-Lipschitz map increases the *normalised* Euclidean Hausdorff measure `μHE[d]` by at most
the factor `K ^ d`.  Mathlib's `LipschitzOnWith.hausdorffMeasure_image_le` gives the statement for
`μH[d]`; both sides here are the same positive multiple of it. -/
theorem lipschitzOnWith_euclideanHausdorffMeasure_image_le_rpow {f : U → V} {s : Set U}
    {K : ℝ≥0} (hf : LipschitzOnWith K f s) (d : ℕ) :
    μHE[d] (f '' s) ≤ (K : ℝ≥0∞) ^ (d : ℝ) * μHE[d] s := by
  have h := hf.hausdorffMeasure_image_le (d := (d : ℝ)) (by positivity)
  rw [MeasureTheory.Measure.euclideanHausdorffMeasure_def,
    MeasureTheory.Measure.euclideanHausdorffMeasure_def]
  simp only [smul_apply]
  calc MeasureTheory.Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d)))
        μH[d] * μH[d] (f '' s)
      ≤ MeasureTheory.Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d)))
          μH[d] * ((K : ℝ≥0∞) ^ (d : ℝ) * μH[d] s) := by gcongr
    _ = (K : ℝ≥0∞) ^ (d : ℝ) *
          (MeasureTheory.Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d)))
            μH[d] * μH[d] s) := by
        rw [mul_left_comm]

omit [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] in
/-- The `ℕ`-power form of `lipschitzOnWith_euclideanHausdorffMeasure_image_le_rpow`, which is the
shape in which the estimates are used. -/
theorem lipschitzOnWith_euclideanHausdorffMeasure_image_le {f : U → V} {s : Set U} {K : ℝ≥0}
    (hf : LipschitzOnWith K f s) (d : ℕ) :
    μHE[d] (f '' s) ≤ (K : ℝ≥0∞) ^ d * μHE[d] s := by
  simpa only [ENNReal.rpow_natCast] using lipschitzOnWith_euclideanHausdorffMeasure_image_le_rpow hf d

omit [FiniteDimensional ℝ V] in
/-- **Area bound near a linear map.**  If `f` is approximated on `s` up to `δ` by a linear map `A`
with `‖x‖ ≤ K ‖A x‖`, then the normalised `dim U`-Hausdorff measure of `f '' s` is at most
`(1 + δ K) ^ (dim U)` times `A.normDet · volume s`.  This is the quantitative form of "a Lipschitz
map is area-bounded by the Jacobian of its linearisation" and the pointwise input of Federer's
3.2.27 upper bound. -/
theorem ApproximatesLinearOn.euclideanHausdorffMeasure_image_le {f : U → V} {A : U →L[ℝ] V}
    {s : Set U} {δ K : ℝ≥0} (hf : ApproximatesLinearOn f A s δ) (hA : AntilipschitzWith K A) :
    μHE[finrank ℝ U] (f '' s) ≤
      ((1 + δ * K) ^ finrank ℝ U : ℝ≥0) * (ENNReal.ofReal A.normDet * volume s) := by
  classical
  set g : V → V := f ∘ Function.invFun A with hg_def
  have hg (x : U) : g (A x) = f x := by
    simp only [hg_def, Function.comp_apply]
    rw [Function.leftInverse_invFun hA.injective x]
  have himage : f '' s = g '' (A '' s) := by
    rw [image_image]
    simp only [hg]
  have hlip : LipschitzOnWith (1 + δ * K) g (A '' s) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hxy : ‖x - y‖ ≤ K * ‖A x - A y‖ := by
      simpa [dist_eq_norm] using hA.le_mul_dist x y
    rw [hg, hg, dist_eq_norm, dist_eq_norm, NNReal.coe_add, NNReal.coe_one, NNReal.coe_mul]
    calc ‖f x - f y‖ = ‖(A x - A y) + (f x - f y - A (x - y))‖ := by rw [map_sub]; abel_nf
      _ ≤ ‖A x - A y‖ + ‖f x - f y - A (x - y)‖ := norm_add_le _ _
      _ ≤ ‖A x - A y‖ + δ * (K * ‖A x - A y‖) := by
          gcongr
          exact (hf x hx y hy).trans (by gcongr)
      _ = (1 + δ * K) * ‖A x - A y‖ := by ring
  rw [himage, ENNReal.coe_pow,
    ← (A : U →ₗ[ℝ] V).euclideanHausdorffMeasure_image_eq_normDet_mul_volume]
  exact lipschitzOnWith_euclideanHausdorffMeasure_image_le (d := finrank ℝ U) hlip

end

end CountingOMinimal.Federer
