/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import Mathlib
import CountingOMinimal.Davenport.Defs
import CountingOMinimal.Basic
import CountingOMinimal.Section5.LinearImageBound
import CountingOMinimal.Section6.Geometry
import CountingOMinimal.Section6.OrthogonalMeasure

/-!
# §5 of Barroero--Widmer: Lemma 5.1, the `H^j` bounds under an endomorphism

The paper's Lemma 5.1: for `1 ≤ j ≤ n`, `A ⊆ ℝⁿ` `j`-Hausdorff measurable and `φ` an
endomorphism, `H^j (φ(A)) ≤ ‖φ‖_op^j · H^j(A)`; for an orthogonal projection `H^j (φ(A)) ≤ H^j(A)`;
for `φ ∈ Oₙ(ℝ)`, `H^j (φ(A)) = H^j(A)`.

**The statement was false until the definition of `eucOpNorm` was repaired** (2026-12-09): it was
the `sSup` of an upward-closed set of Lipschitz bounds, hence identically `0` (see
`docs/plan.md` §5ap and `.ultramath/smxg9uxjw/m3/Lemma51.lean`).  With `eucOpNorm` as the `sInf` —
the operator norm, `eucOpNorm_eq_opNorm` in `Section5/LinearImageBound.lean` — the lemma is true and
this file proves it.

The three conjuncts:

* the image bound is the Lipschitz image bound for `H^j`.  Transport along `WithLp.toLp` to
  `EuclideanSpace ℝ (Fin n)` (`Section6Geometry.H_apply_toLp`), where `endApply p` becomes
  `Matrix.toEuclideanCLM (toMatrix p)`, a continuous linear map of norm `eucOpNorm p`; the Euclidean
  Hausdorff measure is a positive multiple of `μH[j]`, so the scalar cancels;
* an orthogonal projection is symmetric and idempotent, so `|p x|² = ⟪x, p x⟫ ≤ |x| |p x|` and
  `eucOpNorm p ≤ 1`;
* an orthogonal matrix induces a linear isometry of `EuclideanSpace`, which preserves `μH[j]`
  (`H_endApply_image'`).

The hypothesis `HausdorffMeasurable j A` is the paper's; the estimates do not need it (Hausdorff
measure is an outer measure), and it is kept on purpose.

Provenance: swarm `smxg9uxjw`, member m3 (`Lemma51Proof.lean`); verified line by line and
recompiled by the coordinator, with the duplicated transport lemmas removed in favour of the ones
already in `Section6/`.
-/

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal NNReal Topology

namespace CountingOMinimal

/-- The general Euclidean Hausdorff-measure image bound for a matrix action: the Lipschitz constant
is the Euclidean operator norm `eucOpNorm p`. -/
theorem H_endApply_image_le_eucOpNorm {n j : ℕ} (hn : 0 < n)
    (A : Set (Space n)) (p : End n) :
    H n j (endApply p '' A) ≤ ENNReal.ofReal (eucOpNorm p ^ j) * H n j A := by
  let E := EuclideanSpace ℝ (Fin n)
  let T : E →L[ℝ] E := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (toMatrix p)
  let BE : Set E := WithLp.toLp 2 '' A
  have hTnorm : eucOpNorm p = ‖T‖ := eucOpNorm_eq_opNorm p hn
  have himage : (WithLp.toLp 2 '' (endApply p '' A) : Set E) = T '' BE := by
    simp only [BE, image_image]
    apply Set.image_congr
    intro x _hx
    rfl
  have hle := T.lipschitzWith.hausdorffMeasure_image_le
    (d := (j : ℝ)) (by positivity) BE
  have hcoeff : (‖T‖₊ : ℝ≥0∞) ^ (j : ℝ) = ENNReal.ofReal (eucOpNorm p ^ j) := by
    rw [hTnorm, ENNReal.ofReal_pow (norm_nonneg T), ofReal_norm, ENNReal.rpow_natCast,
      eNorm_eq_nnNorm]
  rw [Section6Geometry.H_apply_toLp, Section6Geometry.H_apply_toLp, himage]
  change (MeasureTheory.Measure.euclideanHausdorffMeasure j : Measure E) (T '' BE) ≤
    ENNReal.ofReal (eucOpNorm p ^ j) *
      (MeasureTheory.Measure.euclideanHausdorffMeasure j : Measure E) BE
  simp_rw [MeasureTheory.Measure.euclideanHausdorffMeasure_def,
    smul_apply, ENNReal.smul_def, smul_eq_mul]
  let a : ENNReal := ↑(Measure.addHaarScalarFactor
    (volume : Measure (EuclideanSpace ℝ (Fin j))) μH[(j : ℝ)])
  change a * μH[(j : ℝ)] (T '' BE) ≤
    ENNReal.ofReal (eucOpNorm p ^ j) * (a * μH[(j : ℝ)] BE)
  calc
    a * μH[(j : ℝ)] (T '' BE) ≤
        a * ((‖T‖₊ : ℝ≥0∞) ^ (j : ℝ) * μH[(j : ℝ)] BE) :=
      by gcongr
    _ = ENNReal.ofReal (eucOpNorm p ^ j) * (a * μH[(j : ℝ)] BE) := by
      rw [hcoeff]
      ac_rfl

/-- A symmetric idempotent real matrix has Euclidean operator norm at most one. -/
theorem eucOpNorm_le_one_of_isOrthogonalProjection {n : ℕ} (hn : 0 < n)
    {p : End n} (hp : IsOrthogonalProjection p) : eucOpNorm p ≤ 1 := by
  let E := EuclideanSpace ℝ (Fin n)
  let T : E →L[ℝ] E := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (toMatrix p)
  have hsymm : (Matrix.toEuclideanLin (toMatrix p)).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (by
      simpa [Matrix.IsHermitian] using hp.1)
  have hsymmT (x y : E) : inner ℝ (T x) y = inner ℝ x (T y) := hsymm x y
  have hid (x : E) : T (T x) = T x := by
    apply WithLp.ofLp_injective
    change (toMatrix p).mulVec ((toMatrix p).mulVec x.ofLp) = (toMatrix p).mulVec x.ofLp
    rw [Matrix.mulVec_mulVec, hp.2]
  have hsq (x : E) : ‖T x‖ ^ 2 ≤ ‖x‖ * ‖T x‖ := by
    calc
      ‖T x‖ ^ 2 = inner ℝ (T x) (T x) := (real_inner_self_eq_norm_sq _).symm
      _ = inner ℝ x (T (T x)) := hsymmT _ _
      _ = inner ℝ x (T x) := by rw [hid]
      _ ≤ ‖x‖ * ‖T x‖ := real_inner_le_norm _ _
  have hnorm (x : E) : ‖T x‖ ≤ ‖x‖ := by
    by_contra! hxy
    have hpos : 0 < ‖T x‖ := (norm_nonneg x).trans_lt hxy
    have hprod : 0 < (‖T x‖ - ‖x‖) * ‖T x‖ :=
      mul_pos (sub_pos.mpr hxy) hpos
    nlinarith [hsq x]
  apply eucOpNorm_le_of p hn
  intro x
  rw [eucNorm_endApply_eq, one_mul, eucNorm_eq_norm_toLp]
  exact hnorm (WithLp.toLp 2 x)

/-- **Lemma 5.1** (paper, §5), for the repaired Euclidean operator norm. -/
theorem lemma_5_1_proof {n j : ℕ} {A : Set (Space n)}
    (hj : 1 ≤ j) (hjn : j ≤ n) (hA : HausdorffMeasurable j A)
    (p : End n) :
    H n j (endApply p '' A) ≤ ENNReal.ofReal (eucOpNorm p ^ j) * H n j A ∧
      (IsOrthogonalProjection p → H n j (endApply p '' A) ≤ H n j A) ∧
      (p ∈ orthogonalGroup n → H n j (endApply p '' A) = H n j A) := by
  have hn : 0 < n := by omega
  refine ⟨H_endApply_image_le_eucOpNorm hn A p, ?_, ?_⟩
  · intro hp
    have hnorm : eucOpNorm p ≤ 1 := eucOpNorm_le_one_of_isOrthogonalProjection hn hp
    calc
      H n j (endApply p '' A) ≤ ENNReal.ofReal (eucOpNorm p ^ j) * H n j A :=
        H_endApply_image_le_eucOpNorm hn A p
      _ ≤ 1 * H n j A := by
        apply mul_le_mul_of_nonneg_right _ zero_le
        rw [ENNReal.ofReal_le_one]
        exact pow_le_one₀ (eucOpNorm_nonneg p hn) hnorm
      _ = H n j A := one_mul _
  · intro hp
    exact H_endApply_image' hp A

end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.H_endApply_image_le_eucOpNorm
#print axioms CountingOMinimal.eucOpNorm_le_one_of_isOrthogonalProjection
#print axioms CountingOMinimal.lemma_5_1_proof
