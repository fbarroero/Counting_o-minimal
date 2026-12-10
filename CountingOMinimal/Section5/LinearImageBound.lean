/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import Mathlib
import CountingOMinimal.Davenport.Defs
import CountingOMinimal.Basic

/-!
# The Euclidean operator norm of an endomorphism

`Basic.lean` defines `eucOpNorm p` as the **infimum** of the set
`Q p = {c : ℝ | ∀ x, eucNorm (endApply p x) ≤ c * eucNorm x}`, i.e. the paper's `‖φ‖_op` for the
Euclidean norm.  It was defined with `sSup` until 2026-12-09; that set is upward closed, hence
unbounded above, so `Real.sSup` of it was `0`, `eucOpNorm` was identically zero, and Lemma 5.1 was
**false** — machine-checked refutation in `.ultramath/smxg9uxjw/m3/Lemma51.lean` (swarm
`smxg9uxjw` m3), recorded in `docs/plan.md` §5ap.  The `sInf` is the operator norm, as this file
shows.

Everything here assumes `0 < n`, which is exactly the case Lemma 5.1 uses (`1 ≤ j ≤ n`); in
dimension `0` the set `Q p` is all of `ℝ`, so several of these statements are false there and are
not claimed.

Provenance: `eucNorm_eq_norm_toLp` and `eucNorm_endApply_eq` are swarm `smxg9uxjw` m3's, from its
refutation; the `eucOpNorm` API is the coordinator's.
-/

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal NNReal Topology

namespace CountingOMinimal

variable {n : ℕ}

/-- The handwritten Euclidean norm agrees with the norm on the `L²` copy of `ℝⁿ`. -/
theorem eucNorm_eq_norm_toLp (x : Space n) : eucNorm x = ‖WithLp.toLp 2 x‖ := by
  rw [eucNorm, EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _hi
  simp [Real.norm_eq_abs, sq_abs]

/-- The matrix action, read on the `L²` copy, is the continuous linear map
`Matrix.toEuclideanCLM`. -/
theorem eucNorm_endApply_eq (p : End n) (x : Space n) :
    eucNorm (endApply p x) =
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (toMatrix p) (WithLp.toLp 2 x)‖ := by
  rw [eucNorm_eq_norm_toLp]
  congr 1

/-- The defining set of `eucOpNorm` is nonempty: `p` is continuous, being linear on a
finite-dimensional space, and the operator norm of its `L²` copy bounds it. -/
theorem eucOpNorm_set_nonempty (p : End n) :
    ∃ c : ℝ, ∀ x : Space n, eucNorm (endApply p x) ≤ c * eucNorm x := by
  refine ⟨‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (toMatrix p)‖, fun x => ?_⟩
  rw [eucNorm_endApply_eq, eucNorm_eq_norm_toLp]
  exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (toMatrix p)).le_opNorm (WithLp.toLp 2 x)

/-- For `n > 0`, every element of the defining set of `eucOpNorm` is nonnegative. -/
theorem eucOpNorm_set_nonneg (p : End n) (hn : 0 < n) {c : ℝ}
    (hc : ∀ x : Space n, eucNorm (endApply p x) ≤ c * eucNorm x) : 0 ≤ c := by
  let x : Space n := fun _ => 1
  have hxpos : 0 < eucNorm x := by
    rw [eucNorm]
    apply Real.sqrt_pos.mpr
    have hsum : (∑ i : Fin n, (x i) ^ 2) = (n : ℝ) := by simp [x]
    rw [hsum]
    exact_mod_cast hn
  have h := hc x
  have h0 : 0 ≤ eucNorm (endApply p x) := Real.sqrt_nonneg _
  by_contra hneg
  have hneg' : c < 0 := lt_of_not_ge hneg
  nlinarith

/-- `eucOpNorm p` is nonnegative. -/
theorem eucOpNorm_nonneg (p : End n) (hn : 0 < n) : 0 ≤ eucOpNorm p := by
  rw [eucOpNorm]
  exact Real.sInf_nonneg fun _ hc => eucOpNorm_set_nonneg p hn hc

/-- `eucOpNorm` is the *least* admissible constant. -/
theorem eucOpNorm_le_of (p : End n) (hn : 0 < n) {c : ℝ}
    (hc : ∀ x : Space n, eucNorm (endApply p x) ≤ c * eucNorm x) : eucOpNorm p ≤ c := by
  rw [eucOpNorm]
  exact csInf_le ⟨0, fun d hd => eucOpNorm_set_nonneg p hn hd⟩
    (show c ∈ {c : ℝ | ∀ x : Space n, eucNorm (endApply p x) ≤ c * eucNorm x} from hc)

/-- `eucOpNorm p` is the operator norm of `p` for the Euclidean (`L²`) structure. -/
theorem eucOpNorm_eq_opNorm (p : End n) (hn : 0 < n) :
    eucOpNorm p = ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (toMatrix p)‖ := by
  set T := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (toMatrix p) with hT
  refine le_antisymm ?_ ?_
  · refine eucOpNorm_le_of p hn fun x => ?_
    rw [eucNorm_endApply_eq, eucNorm_eq_norm_toLp]
    exact T.le_opNorm (WithLp.toLp 2 x)
  · rw [hT]
    refine le_csInf (eucOpNorm_set_nonempty p) ?_
    intro c hc
    rw [ContinuousLinearMap.opNorm_le_iff (eucOpNorm_set_nonneg p hn hc)]
    intro x
    rw [← eucNorm_eq_norm_toLp x, ← eucNorm_endApply_eq p x]
    exact hc x

/-- `eucOpNorm p` bounds `|p x|`: it is a Lipschitz constant for `endApply p`. -/
theorem eucNorm_endApply_le_eucOpNorm (p : End n) (hn : 0 < n) (x : Space n) :
    eucNorm (endApply p x) ≤ eucOpNorm p * eucNorm x := by
  rw [eucOpNorm_eq_opNorm p hn, eucNorm_endApply_eq, eucNorm_eq_norm_toLp]
  exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (toMatrix p)).le_opNorm (WithLp.toLp 2 x)

end CountingOMinimal
