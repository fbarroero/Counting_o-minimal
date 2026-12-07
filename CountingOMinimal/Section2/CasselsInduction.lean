/-
Copyright: TBD (the repository has no licence or copyright holder yet).

# Cassels' Lemma 8: a basis of a lattice with `|b_i| ≤ i·λ_i`

This file proves `exists_cassels_basis` from `Statement/Section2.lean` by a rank induction
(the route that does not go through the "greedy = shortest outside the span" family, which is
*not* a `ℤ`-basis in general: for `Λ = ℤ^5 + ℤ·(1/2)(1,1,1,1,1)` the greedy vectors are the
standard basis, of index 2).

The argument: let `w` be a shortest non-zero vector of `Λ` (`|w| = λ_1`, `w` primitive,
`Λ ∩ ℝw = ℤw`).  The orthogonal projection `Λ'` of `Λ` onto `w^⊥` is again a lattice, and by
induction it has a `ℤ`-basis `c_1, …, c_{n-1}` with `|c_i| ≤ i·λ_i(Λ')`.  Lifting `c_i` to a
vector `b_{i+1} ∈ Λ` of minimal norm in its coset modulo `ℤw` (the minimum is attained, and
bounded by `|c_i|² + |w|²`) gives a `ℤ`-basis `w, b_2, …, b_n` of `Λ`, and
`|b_{i+1}|² ≤ |c_i|² + λ_1² ≤ i²·λ_i(Λ')² + λ_{i+1}² ≤ (i+1)²·λ_{i+1}²` because
`λ_i(Λ') ≤ λ_{i+1}(Λ)`.  So `|b_j| ≤ j·λ_j`, which is the `(i+1)` of the statement.

The inner product on `Space n = Fin n → ℝ` is written out by hand (`edot`), since `Space n`
carries the sup norm in Mathlib; only bilinearity and Pythagoras are used.
-/
import Mathlib
import CountingOMinimal.Statement.Basic

namespace CountingOMinimal.CasselsInduction

open Module

noncomputable section

variable {n : ℕ}

/-! ## The Euclidean inner product on `ℝⁿ`, written out -/

/-- The Euclidean inner product on `ℝⁿ`. -/
def edot (x y : Space n) : ℝ := ∑ i, x i * y i

@[simp]
theorem edot_apply (x y : Space n) : edot x y = ∑ i, x i * y i := rfl

theorem edot_comm (x y : Space n) : edot x y = edot y x := by
  simp only [edot, mul_comm]

theorem edot_add_left (x y z : Space n) : edot (x + y) z = edot x z + edot y z := by
  simp only [edot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem edot_add_right (x y z : Space n) : edot x (y + z) = edot x y + edot x z := by
  simp only [edot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem edot_smul_left (c : ℝ) (x y : Space n) : edot (c • x) y = c * edot x y := by
  simp only [edot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem edot_smul_right (c : ℝ) (x y : Space n) : edot x (c • y) = c * edot x y := by
  simp only [edot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

theorem edot_neg_left (x y : Space n) : edot (-x) y = -edot x y := by
  simp only [edot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

theorem edot_neg_right (x y : Space n) : edot x (-y) = -edot x y := by
  simp only [edot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

theorem edot_self_nonneg (x : Space n) : 0 ≤ edot x x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- `eucNorm` is the square root of the Euclidean inner product of a vector with itself. -/
theorem eucNorm_sq (x : Space n) : eucNorm x ^ 2 = edot x x := by
  rw [eucNorm, edot, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem eucNorm_nonneg' (x : Space n) : 0 ≤ eucNorm x := Real.sqrt_nonneg _

theorem edot_self_pos {x : Space n} (hx : x ≠ 0) : 0 < edot x x := by
  refine Finset.sum_pos' (fun i _ => mul_self_nonneg (x i)) ?_
  simpa [mul_self_pos, funext_iff] using hx

theorem eucNorm_eq_zero {x : Space n} : eucNorm x = 0 ↔ x = 0 := by
  rw [eucNorm, Real.sqrt_eq_zero (Finset.sum_nonneg fun i _ => sq_nonneg (x i)),
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i))]
  simp [funext_iff]

/-- **Pythagoras**: if `x` is orthogonal to `w`, then `|x + t·w|² = |x|² + t²|w|²`. -/
theorem eucNorm_add_smul_sq (x w : Space n) (h : edot x w = 0) (t : ℝ) :
    eucNorm (x + t • w) ^ 2 = eucNorm x ^ 2 + t ^ 2 * eucNorm w ^ 2 := by
  have expand : edot (x + t • w) (x + t • w) = edot x x + t ^ 2 * edot w w := by
    simp only [edot_add_left, edot_add_right, edot_smul_left, edot_smul_right, h,
      edot_comm w x]
    ring
  rw [eucNorm_sq, eucNorm_sq, eucNorm_sq, expand]

/-- The orthogonal projection of `u` onto the line spanned by `w`, subtracted from `u`: the
component of `u` orthogonal to `w`. -/
def eproj (w u : Space n) : Space n := u - (edot u w / edot w w) • w

theorem eproj_apply (w u : Space n) : eproj w u = u - (edot u w / edot w w) • w := rfl

theorem eproj_orth (w u : Space n) : edot (eproj w u) w = 0 := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [eproj_apply, edot]
  · have hww : edot w w ≠ 0 := ne_of_gt (edot_self_pos hw)
    simp only [eproj_apply, sub_eq_add_neg, edot_add_left, edot_neg_left, edot_smul_left,
      div_mul_cancel₀ _ hww, add_neg_cancel]

theorem eproj_zero (w : Space n) : eproj w 0 = 0 := by
  simp [eproj_apply]

theorem eproj_add (w u v : Space n) : eproj w (u + v) = eproj w u + eproj w v := by
  simp only [eproj_apply, edot_add_left, add_div, add_smul]
  abel

theorem eproj_smul (w : Space n) (c : ℝ) (u : Space n) : eproj w (c • u) = c • eproj w u := by
  simp only [eproj_apply, edot_smul_left, smul_sub, smul_smul, mul_div_assoc]

theorem eproj_of_orth {w u : Space n} (h : edot u w = 0) : eproj w u = u := by
  rw [eproj_apply, h, zero_div, zero_smul, sub_zero]

/-- The projection formula: `u` is its component orthogonal to `w` plus a multiple of `w`. -/
theorem eproj_add_smul (w u : Space n) :
    eproj w u + (edot u w / edot w w) • w = u := by
  simp only [eproj_apply]
  abel

/-- The squared norm decomposition along `w`. -/
theorem eucNorm_sq_eq_eproj {w : Space n} (u : Space n) :
    eucNorm u ^ 2 = eucNorm (eproj w u) ^ 2 + (edot u w / edot w w) ^ 2 * eucNorm w ^ 2 := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [eproj_apply, edot]
  · conv_lhs => rw [← eproj_add_smul w u]
    rw [eucNorm_add_smul_sq _ _ (eproj_orth w u)]

theorem eucNorm_eproj_le {w : Space n} (u : Space n) : eucNorm (eproj w u) ≤ eucNorm u := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [eproj_apply, edot]
  · have h := eucNorm_sq_eq_eproj (w := w) u
    have h2 : 0 ≤ (edot u w / edot w w) ^ 2 * eucNorm w ^ 2 :=
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    nlinarith [eucNorm_nonneg' (eproj w u), eucNorm_nonneg' u]

theorem eproj_eproj {w : Space n} (u : Space n) :
    eproj w (eproj w u) = eproj w u :=
  eproj_of_orth (eproj_orth w u)

/-- **The sharp rounding bound.**  Every `u` is within squared distance `|eproj w u|² + |w|²/4` of
a `ℤ`-multiple of `w` (round the coefficient of `w` to the nearest integer). -/
theorem exists_int_sub_smul_sq_le_quarter {w : Space n} (u : Space n) :
    ∃ m : ℤ, eucNorm (u - (m : ℝ) • w) ^ 2 ≤
      eucNorm (eproj w u) ^ 2 + (1 / 4) * eucNorm w ^ 2 := by
  rcases eq_or_ne w 0 with rfl | hw
  · refine ⟨0, ?_⟩
    simp [eproj_apply, edot]
    positivity
  set t : ℝ := edot u w / edot w w with ht
  refine ⟨round t, ?_⟩
  have h3 : (t - (round t : ℝ)) ^ 2 ≤ 1 / 4 := by
    have h := pow_le_pow_left₀ (abs_nonneg (t - round t)) (abs_sub_round t) 2
    rwa [sq_abs, show ((1 : ℝ) / 2) ^ 2 = 1 / 4 by norm_num] at h
  have hdecomp : u - ((round t : ℤ) : ℝ) • w = eproj w u + (t - (round t : ℝ)) • w := by
    rw [eproj_apply, ← ht, sub_smul]
    abel
  rw [hdecomp, eucNorm_add_smul_sq _ _ (eproj_orth w u)]
  have := mul_le_mul_of_nonneg_right h3 (sq_nonneg (eucNorm w))
  linarith

/-- **The rounding bound.**  Every `u` is within squared distance `|eproj w u|² + |w|²` of a
`ℤ`-multiple of `w` (the corollary of `exists_int_sub_smul_sq_le_quarter` with constant `1`). -/
theorem exists_int_sub_smul_sq_le {w : Space n} (u : Space n) :
    ∃ m : ℤ, eucNorm (u - (m : ℝ) • w) ^ 2 ≤ eucNorm (eproj w u) ^ 2 + eucNorm w ^ 2 := by
  obtain ⟨m, hm⟩ := exists_int_sub_smul_sq_le_quarter (w := w) u
  exact ⟨m, hm.trans (by linarith [sq_nonneg (eucNorm w)])⟩

/-! ## Navigating the lattice: the shortest vector and the projection onto `w^⊥`

The plan of the proof of `exists_cassels_basis` is the rank induction described in the header.
This section supplies the pieces that are used at every step: the shortest non-zero lattice
vector, the fact that the lattice vectors on a line are integral multiples of a shortest one
(primitivity), and the basic properties of the projection `eproj w` onto `w^⊥`. -/

theorem eucNorm_smul (c : ℝ) (x : Space n) : eucNorm (c • x) = |c| * eucNorm x := by
  unfold eucNorm
  rw [show (∑ i, ((c • x) i) ^ 2) = c ^ 2 * ∑ i, (x i) ^ 2 by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem eucNorm_pos {x : Space n} (hx : x ≠ 0) : 0 < eucNorm x :=
  lt_of_le_of_ne (eucNorm_nonneg' x) (fun h => hx (eucNorm_eq_zero.mp h.symm))

theorem eproj_self (w : Space n) : eproj w w = 0 := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [eproj_apply, edot]
  · rw [eproj_apply, div_self (ne_of_gt (edot_self_pos hw)), one_smul, sub_self]

theorem eproj_neg (w u : Space n) : eproj w (-u) = -eproj w u := by
  simp only [eproj_apply, edot_neg_left, neg_div, neg_smul]
  abel

/-- The orthogonal projection onto `w^⊥`, as a linear map. -/
def piLin (w : Space n) : Space n →ₗ[ℝ] Space n where
  toFun := eproj w
  map_add' := eproj_add w
  map_smul' := eproj_smul w

@[simp]
theorem piLin_apply (w u : Space n) : piLin w u = eproj w u := rfl

theorem piLin_self (w : Space n) : piLin w w = 0 := by
  rw [piLin_apply, eproj_self]

/-- The kernel of the projection is the line spanned by `w`. -/
theorem piLin_eq_zero_iff {w : Space n} (u : Space n) :
    piLin w u = 0 ↔ ∃ t : ℝ, u = t • w := by
  constructor
  · intro h
    refine ⟨edot u w / edot w w, ?_⟩
    have h2 := eproj_add_smul w u
    rw [← piLin_apply, h, zero_add] at h2
    exact h2.symm
  · rintro ⟨t, rfl⟩
    rw [piLin_apply, eproj_smul w t w, eproj_self w, smul_zero]

/-- **Primitivity of a shortest vector.**  If `w` is a shortest non-zero vector of `Λ`, then the
lattice vectors on the line `ℝw` are exactly the integral multiples of `w`. -/
theorem eq_int_smul_of_eproj_eq_zero {Λ : Submodule ℤ (Space n)} {w : Space n} (hwΛ : w ∈ Λ)
    (hw : w ≠ 0) (hwmin : ∀ u ∈ Λ, u ≠ 0 → eucNorm w ≤ eucNorm u) {u : Space n}
    (huΛ : u ∈ Λ) (hu : eproj w u = 0) : ∃ z : ℤ, u = (z : ℝ) • w := by
  obtain ⟨t, ht⟩ := (piLin_eq_zero_iff u).mp (by rw [piLin_apply]; exact hu)
  set z : ℤ := ⌊t⌋ with hz
  have hz0 : 0 ≤ t - (z : ℝ) := by
    have := Int.floor_le t
    linarith
  have hz1 : t - (z : ℝ) < 1 := by
    have := Int.lt_floor_add_one t
    linarith
  have hzsmul : (z : ℝ) • w ∈ Λ := by
    rw [Int.cast_smul_eq_zsmul ℝ z w]
    exact Λ.smul_mem z hwΛ
  have hmem : u - (z : ℝ) • w ∈ Λ := Λ.sub_mem huΛ hzsmul
  by_cases htz : t - (z : ℝ) = 0
  · exact ⟨z, by rw [ht, show t = (z : ℝ) by linarith]⟩
  · exfalso
    have heq : u - (z : ℝ) • w = (t - (z : ℝ)) • w := by
      rw [ht, sub_smul]
    have hne' : (t - (z : ℝ)) • w ≠ 0 := smul_ne_zero htz hw
    have hne : u - (z : ℝ) • w ≠ 0 := fun h0 => hne' (by rw [← heq]; exact h0)
    have hlt : eucNorm (u - (z : ℝ) • w) < eucNorm w := by
      rw [heq, eucNorm_smul]
      have h1 : |t - (z : ℝ)| < 1 := by
        rw [abs_of_nonneg hz0]
        exact hz1
      have h2 : 0 < eucNorm w := eucNorm_pos hw
      nlinarith
    exact absurd (hwmin _ hmem hne) (not_le.mpr hlt)

/-- The squared norm of a vector orthogonal to `w` plus a multiple of `w` splits. -/
theorem eucNorm_sq_eproj_add {w c : Space n} (hc : edot c w = 0) (t : ℝ) :
    eucNorm (c + t • w) ^ 2 = eucNorm c ^ 2 + t ^ 2 * eucNorm w ^ 2 :=
  eucNorm_add_smul_sq c w hc t


/-! ## Successive minima of a `ℤ`-submodule of `ℝⁿ` -/

/-- The set whose infimum is the `k`-th successive minimum: the `lam` such that `lam · B₀` contains
`k` linearly independent lattice vectors. -/
def sminSet (Λ : Submodule ℤ (Space n)) (k : ℕ) : Set ℝ :=
  {lam : ℝ | ∃ v : Fin k → Space n,
    (∀ i, v i ∈ Λ) ∧ LinearIndependent ℝ v ∧ ∀ i, eucNorm (v i) ≤ lam}

/-- The `k`-th successive minimum of `Λ`. -/
def smin (Λ : Submodule ℤ (Space n)) (k : ℕ) : ℝ := sInf (sminSet Λ k)

theorem smin_eq_successiveMin (Λ : Lattice n) (i : Fin n) :
    smin Λ.toSubmodule (i.val + 1) = Λ.successiveMin i := rfl

theorem sminSet_nonempty_of {Λ : Submodule ℤ (Space n)} {k : ℕ} {v : Fin k → Space n}
    (hv : ∀ i, v i ∈ Λ) (hli : LinearIndependent ℝ v) : (sminSet Λ k).Nonempty :=
  ⟨∑ i, eucNorm (v i), v, hv, hli,
    fun i => Finset.single_le_sum (fun _ _ => eucNorm_nonneg' _) (Finset.mem_univ i)⟩

theorem sminSet_bddBelow {Λ : Submodule ℤ (Space n)} {k : ℕ} (hk : 0 < k) :
    BddBelow (sminSet Λ k) := by
  refine ⟨0, ?_⟩
  rintro lam ⟨v, -, -, hb⟩
  exact (eucNorm_nonneg' _).trans (hb ⟨0, hk⟩)

theorem sminSet_mono {Λ : Submodule ℤ (Space n)} {k l : ℕ} (hkl : k ≤ l) :
    sminSet Λ l ⊆ sminSet Λ k := by
  rintro lam ⟨v, hv, hli, hb⟩
  refine ⟨fun i => v ⟨i.val, lt_of_lt_of_le i.isLt hkl⟩, fun i => hv _, ?_, fun i => hb _⟩
  exact hli.comp _ fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)

/-- The successive minima are monotone. -/
theorem smin_mono {Λ : Submodule ℤ (Space n)} {k l : ℕ} (hkl : k ≤ l) (hk : 0 < k)
    (hne : (sminSet Λ l).Nonempty) : smin Λ k ≤ smin Λ l :=
  le_csInf hne fun _ hb => csInf_le (sminSet_bddBelow hk) (sminSet_mono hkl hb)

theorem smin_nonneg {Λ : Submodule ℤ (Space n)} {k : ℕ} (hk : 0 < k) : 0 ≤ smin Λ k := by
  refine Real.sInf_nonneg fun lam hx => ?_
  obtain ⟨v, -, -, hb⟩ := hx
  exact (eucNorm_nonneg' _).trans (hb ⟨0, hk⟩)

/-- The defining property of `smin`: it is a lower bound. -/
theorem smin_le {Λ : Submodule ℤ (Space n)} {k : ℕ} (hk : 0 < k) {lam : ℝ}
    (h : lam ∈ sminSet Λ k) : smin Λ k ≤ lam :=
  csInf_le (sminSet_bddBelow hk) h

/-! ## The Euclidean and the sup norm are equivalent -/

/-- The sup norm is bounded by the Euclidean norm (a local copy of
`CountingOMinimal.norm_le_eucNorm`, so that this file needs only `Statement/Basic.lean`). -/
theorem supNorm_le_eucNorm (x : Space n) : ‖x‖ ≤ eucNorm x := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem eucNorm_le_sqrt_mul_norm (x : Space n) : eucNorm x ≤ Real.sqrt n * ‖x‖ := by
  have h : ∑ i, (x i) ^ 2 ≤ (n : ℝ) * ‖x‖ ^ 2 := by
    calc ∑ i, (x i) ^ 2 ≤ ∑ _i : Fin n, ‖x‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            simpa [Real.norm_eq_abs, sq_abs] using
              pow_le_pow_left₀ (norm_nonneg (x i)) (norm_le_pi_norm x i) 2
      _ = (n : ℝ) * ‖x‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  calc eucNorm x = Real.sqrt (∑ i, (x i) ^ 2) := rfl
    _ ≤ Real.sqrt ((n : ℝ) * ‖x‖ ^ 2) := Real.sqrt_le_sqrt h
    _ = Real.sqrt n * ‖x‖ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (norm_nonneg x)]

/-! ## A lattice has finitely many points in a bounded set, and a shortest vector -/

theorem finite_inter_eucBall {Λ : Submodule ℤ (Space n)} [DiscreteTopology Λ] (R : ℝ) :
    {x : Space n | x ∈ Λ ∧ eucNorm x ≤ R}.Finite := by
  have hclosed : IsClosed (Λ : Set (Space n)) := by
    have h := AddSubgroup.isClosed_of_discreteTopology (U := Λ.toAddSubgroup)
    simpa using h
  have hbdd : Bornology.IsBounded (Metric.closedBall (0 : Space n) R) :=
    Metric.isBounded_closedBall
  have hfin : (Metric.closedBall (0 : Space n) R ∩ (Λ : Set (Space n))).Finite :=
    Metric.finite_isBounded_inter_isClosed (DiscreteTopology.isDiscrete) hbdd hclosed
  refine hfin.subset ?_
  rintro x ⟨hxΛ, hxR⟩
  exact ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using (supNorm_le_eucNorm x).trans hxR, hxΛ⟩

/-- **A shortest non-zero lattice vector exists** (and by construction minimises `eucNorm`). -/
theorem exists_shortest {Λ : Submodule ℤ (Space n)} [DiscreteTopology Λ] (hne : Λ ≠ ⊥) :
    ∃ w ∈ Λ, w ≠ 0 ∧ ∀ u ∈ Λ, u ≠ 0 → eucNorm w ≤ eucNorm u := by
  obtain ⟨u₀, hu₀Λ, hu₀ne⟩ := (Submodule.ne_bot_iff Λ).mp hne
  obtain ⟨w, hwS, hwmin⟩ := Set.exists_min_image
    {x : Space n | x ∈ Λ ∧ eucNorm x ≤ eucNorm u₀ ∧ x ≠ 0} eucNorm
    ((finite_inter_eucBall (Λ := Λ) (eucNorm u₀)).subset fun x hx => ⟨hx.1, hx.2.1⟩)
    ⟨u₀, hu₀Λ, le_rfl, hu₀ne⟩
  refine ⟨w, hwS.1, hwS.2.2, fun u huΛ hune => ?_⟩
  by_cases h : eucNorm u ≤ eucNorm u₀
  · exact hwmin u ⟨huΛ, h, hune⟩
  · push Not at h
    exact (hwmin u₀ ⟨hu₀Λ, le_rfl, hu₀ne⟩).trans h.le

/-- A `ℤ`-submodule all of whose non-zero elements have length `≥ ρ > 0` is discrete. -/
theorem discreteTopology_of_forall_le {Λ : Submodule ℤ (Space n)} {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ x ∈ Λ, x ≠ 0 → ρ ≤ eucNorm x) : DiscreteTopology Λ := by
  refine DiscreteTopology.of_forall_le_dist (r := ρ / (2 * (Real.sqrt n + 1)))
    (by positivity) ?_
  intro x y hxy
  set w : Space n := ((x : Λ) : Space n) - ((y : Λ) : Space n) with hw
  have hsub : w ∈ Λ := by rw [hw]; exact Λ.sub_mem x.2 y.2
  have hne : w ≠ 0 := by
    rw [hw]
    intro h0
    exact hxy (Subtype.ext (sub_eq_zero.mp h0))
  have h1 : ρ ≤ eucNorm w := h _ hsub hne
  have h2 : eucNorm w ≤ Real.sqrt n * ‖w‖ := eucNorm_le_sqrt_mul_norm w
  rw [div_le_iff₀ (by positivity), dist_eq_norm]
  change ρ ≤ ‖w‖ * (2 * (Real.sqrt n + 1))
  have h4 : Real.sqrt n ≤ 2 * (Real.sqrt n + 1) := by nlinarith [Real.sqrt_nonneg n]
  nlinarith [norm_nonneg w]


/-! ## The projected lattice and the comparison of successive minima across levels -/

/-- **The successive minima of the projected lattice are at most those of the lattice.**  If
`v 0, …, v k` are linearly independent lattice vectors of length `≤ lam`, then `k` of their
projections onto `w^⊥` are linearly independent lattice vectors of the projected lattice of
length `≤ lam`; hence `λ_k(π(Λ)) ≤ λ_{k+1}(Λ)`. -/
theorem smin_map_piLin_le {Λ : Submodule ℤ (Space n)} {w : Space n} (hw : w ≠ 0) {k : ℕ}
    (hk : 0 < k) (hne : (sminSet Λ (k + 1)).Nonempty) :
    smin (Λ.map (LinearMap.restrictScalars ℤ (piLin w))) k ≤ smin Λ (k + 1) := by
  set L' : Submodule ℤ (Space n) := Λ.map (LinearMap.restrictScalars ℤ (piLin w)) with hL'
  refine le_csInf hne fun lam hlam => ?_
  obtain ⟨v, hvΛ, hvLI, hvnorm⟩ := hlam
  set f : Fin (k + 1) → Space n := fun j => piLin w (v j)
  -- the projections are lattice vectors of the projected lattice, of length `≤ lam`
  have hfmem : ∀ j, f j ∈ L' := fun j => Submodule.mem_map.mpr ⟨v j, hvΛ j, rfl⟩
  have hfnorm : ∀ j, eucNorm (f j) ≤ lam := fun j =>
    (eucNorm_eproj_le (v j)).trans (hvnorm j)
  -- their span has dimension at least `k`
  set U : Submodule ℝ (Space n) := Submodule.span ℝ (Set.range v) with hU
  have hUfin : finrank ℝ ↥U = k + 1 := by
    rw [hU]
    simpa [Set.finrank] using (linearIndependent_iff_card_eq_finrank_span.mp hvLI).symm
  have hker_le : finrank ℝ ↥(LinearMap.ker ((piLin w).comp U.subtype)) ≤ 1 := by
    by_cases hwU : w ∈ U
    · have hle : LinearMap.ker ((piLin w).comp U.subtype) ≤
          Submodule.span ℝ {(⟨w, hwU⟩ : U)} := by
        intro x hx
        rw [LinearMap.mem_ker] at hx
        obtain ⟨t, ht⟩ := (piLin_eq_zero_iff (x : Space n)).mp (by simpa using hx)
        rw [Submodule.mem_span_singleton]
        exact ⟨t, Subtype.ext (by simp [ht])⟩
      have hmono := Submodule.finrank_mono hle
      rwa [finrank_span_singleton (by simpa using hw)] at hmono
    · have hbot : LinearMap.ker ((piLin w).comp U.subtype) = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        rw [LinearMap.mem_ker] at hx
        obtain ⟨t, ht⟩ := (piLin_eq_zero_iff (x : Space n)).mp (by simpa using hx)
        have hxU : (x : Space n) ∈ U := x.2
        rcases eq_or_ne t 0 with h0 | h0
        · exact Subtype.ext (by simp [ht, h0])
        · exfalso
          apply hwU
          have hx' : (x : Space n) = t • w := ht
          have hw_eq : w = t⁻¹ • (x : Space n) := by
            rw [hx', smul_smul, inv_mul_cancel₀ h0, one_smul]
          rw [hw_eq]
          exact U.smul_mem _ hxU
      rw [hbot]
      simp
  have hrange_eq : finrank ℝ ↥(LinearMap.range ((piLin w).comp U.subtype)) =
      finrank ℝ (Submodule.span ℝ (Set.range f)) := by
    rw [LinearMap.range_comp, Submodule.range_subtype, hU, Submodule.map_span, ← Set.range_comp]
    rfl
  have hfr : k ≤ finrank ℝ (Submodule.span ℝ (Set.range f)) := by
    have hsum := LinearMap.finrank_range_add_finrank_ker ((piLin w).comp U.subtype)
    rw [hUfin, hrange_eq] at hsum
    omega
  -- extract `k` independent projections
  obtain ⟨κ, a, ha_inj, ha_span, ha_li⟩ := exists_linearIndependent' ℝ f
  let _fintype : Fintype κ := Fintype.ofInjective a ha_inj
  have hcard : k ≤ Fintype.card κ := by
    have h1 : Fintype.card κ = finrank ℝ ↥(Submodule.span ℝ (Set.range (f ∘ a))) :=
      linearIndependent_iff_card_eq_finrank_span.mp ha_li
    have h2 : finrank ℝ ↥(Submodule.span ℝ (Set.range (f ∘ a))) =
        finrank ℝ ↥(Submodule.span ℝ (Set.range f)) := by rw [ha_span]
    omega
  obtain ⟨e, he_inj⟩ : ∃ e : Fin k → κ, Function.Injective e := by
    classical
    exact ⟨fun i => (Fintype.equivFin κ).symm (Fin.castLE hcard i),
      fun i j hij => by simpa using (Fintype.equivFin κ).symm.injective hij⟩
  refine smin_le hk ⟨fun i => f (a (e i)), fun i => hfmem _, ?_, fun i => hfnorm _⟩
  exact ha_li.comp e he_inj

/-! ## The rank induction

`Claim n m` is the induction hypothesis: a `m`-dimensional lattice `Λ` spanning a subspace
`V ⊆ ℝⁿ` has a `ℤ`-basis `b` with `|b i| ≤ (i+1)·λ_{i+1}`.  The step projects onto `w^⊥` for a
shortest vector `w` and applies the hypothesis in dimension `m`. -/

/-- The projection onto `w^⊥` lowers the dimension by one. -/
theorem finrank_map_piLin (w : Space n) (hw : w ≠ 0) (V : Submodule ℝ (Space n)) (hwV : w ∈ V) :
    finrank ℝ ↥(Submodule.map (piLin w) V) + 1 = finrank ℝ ↥V := by
  have hker : finrank ℝ ↥(LinearMap.ker ((piLin w).comp V.subtype)) = 1 := by
    have hle : LinearMap.ker ((piLin w).comp V.subtype) = Submodule.span ℝ {(⟨w, hwV⟩ : V)} := by
      ext x
      rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
      constructor
      · intro hx
        obtain ⟨t, ht⟩ := (piLin_eq_zero_iff (x : Space n)).mp (by simpa using hx)
        exact ⟨t, Subtype.ext (by simp [ht])⟩
      · rintro ⟨t, ht⟩
        have hx' : (x : Space n) = t • w := by rw [← ht]; rfl
        rw [LinearMap.comp_apply]
        change piLin w (x : Space n) = 0
        rw [hx', piLin_apply, eproj_smul w t w, eproj_self w, smul_zero]
    rw [hle, finrank_span_singleton (by simpa using hw)]
  have hrange : LinearMap.range ((piLin w).comp V.subtype) = Submodule.map (piLin w) V := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hsum := LinearMap.finrank_range_add_finrank_ker ((piLin w).comp V.subtype)
  rw [hrange, hker] at hsum
  omega

/-- The induction claim. -/
def Claim (n m : ℕ) : Prop :=
  ∀ (V : Submodule ℝ (Space n)) (Λ : Submodule ℤ (Space n)), DiscreteTopology Λ →
    (∀ x ∈ Λ, x ∈ V) → Submodule.span ℝ (Λ : Set (Space n)) = V → finrank ℝ V = m →
    ∃ b : Fin m → Space n, (∀ i, b i ∈ Λ) ∧ LinearIndependent ℝ b ∧
      Submodule.span ℤ (Set.range b) = Λ ∧
      ∀ i : Fin m, eucNorm (b i) ≤ ((i : ℕ) + 1) * smin Λ ((i : ℕ) + 1)

theorem claim_all (n : ℕ) : ∀ m, Claim n m := by
  intro m
  induction m with
  | zero =>
      intro V Λ hdisc hsub hspan hfin
      have hV : V = ⊥ := (Submodule.finrank_eq_zero (R := ℝ) (S := V)).mp hfin
      have hΛ : Λ = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        simpa [hV] using hsub x hx
      refine ⟨fun i => i.elim0, fun i => i.elim0, linearIndependent_empty_type, ?_,
        fun i => i.elim0⟩
      rw [hΛ]
      simp
  | succ m ih =>
      intro V Λ hdisc hsub hspan hfin
      have hΛne : Λ ≠ ⊥ := by
        intro h
        have hV : V = ⊥ := by rw [← hspan, h]; simp
        rw [hV] at hfin
        simp at hfin
      obtain ⟨w, hwΛ, hwne, hwmin⟩ := @exists_shortest n Λ hdisc hΛne
      have hwV : w ∈ V := hsub w hwΛ
      -- `λ_1 = |w|`
      have hind1 : LinearIndependent ℝ (fun _ : Fin 1 => w) :=
        linearIndependent_unique_iff.mpr hwne
      have hmem1 : eucNorm w ∈ sminSet Λ 1 :=
        ⟨fun _ => w, fun _ => hwΛ, hind1, fun _ => le_rfl⟩
      have hw_smin : eucNorm w = smin Λ 1 := by
        refine le_antisymm ?_ (smin_le one_pos hmem1)
        refine le_csInf ⟨_, hmem1⟩ ?_
        rintro lam ⟨v, hv, hli, hb⟩
        exact (hwmin _ (hv 0) (LinearIndependent.ne_zero 0 hli)).trans (hb 0)
      -- the projected lattice
      set L' : Submodule ℤ (Space n) := Λ.map (LinearMap.restrictScalars ℤ (piLin w)) with hL'
      have hL'small : ∀ x ∈ L', x ≠ 0 → eucNorm w / 2 ≤ eucNorm x := by
        rintro x hx hxne
        obtain ⟨u, huΛ, hxu⟩ := Submodule.mem_map.mp hx
        have hxu' : piLin w u = x := by simpa using hxu
        subst hxu'
        simp only [piLin_apply] at hxne ⊢
        by_contra hlt
        rw [not_le] at hlt
        obtain ⟨j, hj⟩ := exists_int_sub_smul_sq_le_quarter (w := w) u
        have hmem : u - (j : ℝ) • w ∈ Λ := Λ.sub_mem huΛ (by
          rw [Int.cast_smul_eq_zsmul ℝ j w]
          exact Λ.smul_mem j hwΛ)
        have hpos : 0 < eucNorm w := eucNorm_pos hwne
        have hlt2 : eucNorm (u - (j : ℝ) • w) < eucNorm w := by
          have hsq : eucNorm (u - (j : ℝ) • w) ^ 2 < eucNorm w ^ 2 := by
            have h1 : eucNorm (eproj w u) ^ 2 < eucNorm w ^ 2 / 4 := by
              have hp : eucNorm (eproj w u) ^ 2 < (eucNorm w / 2) ^ 2 :=
                pow_lt_pow_left₀ hlt (eucNorm_nonneg' _) (by norm_num)
              have he : (eucNorm w / 2) ^ 2 = eucNorm w ^ 2 / 4 := by ring
              linarith [hp, he]
            nlinarith [hj, h1, hpos]
          nlinarith [eucNorm_nonneg' (u - (j : ℝ) • w), hpos]
        have hzero : u - (j : ℝ) • w = 0 := by
          by_contra h0
          exact absurd (hwmin _ hmem h0) (not_le.mpr hlt2)
        apply hxne
        have h1 : u = (j : ℝ) • w := by rw [← sub_eq_zero]; exact hzero
        rw [h1, eproj_smul w _ w, eproj_self w, smul_zero]
      have hdisc' : DiscreteTopology L' :=
        discreteTopology_of_forall_le (div_pos (eucNorm_pos hwne) (by norm_num)) hL'small
      -- the span of `L'` is the projection of `V`, of dimension `m`
      have hspan' : Submodule.span ℝ (L' : Set (Space n)) = Submodule.map (piLin w) V := by
        have hcar : (L' : Set (Space n)) = piLin w '' (Λ : Set (Space n)) := rfl
        rw [hcar, ← Submodule.map_span, hspan]
      have hfin' : finrank ℝ (Submodule.span ℝ (L' : Set (Space n))) = m := by
        have h1 := finrank_map_piLin w hwne V hwV
        rw [hspan']
        omega
      -- the induction hypothesis in dimension `m`
      obtain ⟨c, hcL', hcLI, hcspan, hcb⟩ := ih (Submodule.span ℝ (L' : Set (Space n))) L'
        hdisc' (fun x hx => Submodule.subset_span hx) rfl hfin'
      -- lift the `c i` to lattice vectors of minimal `w`-coordinate
      choose u huΛ huc0 using fun i => Submodule.mem_map.mp (hcL' i)
      have huc : ∀ i, piLin w (u i) = c i := fun i => by simpa using huc0 i
      choose j hj using fun i => exists_int_sub_smul_sq_le_quarter (w := w) (u i)
      let b' : Fin m → Space n := fun i => u i - (j i : ℝ) • w
      have hb'val : ∀ i, b' i = u i - (j i : ℝ) • w := fun i => rfl
      have hb'Λ : ∀ i, b' i ∈ Λ := fun i => Λ.sub_mem (huΛ i) (by
        rw [Int.cast_smul_eq_zsmul ℝ (j i) w]
        exact Λ.smul_mem (j i) hwΛ)
      have hb'pi : ∀ i, piLin w (b' i) = c i := by
        intro i
        have hlin : piLin w (u i - (j i : ℝ) • w) = piLin w (u i) := by
          rw [map_sub, map_smul, piLin_self w, smul_zero, sub_zero]
        rw [hb'val i, hlin, huc i]
      have hb'sq : ∀ i, eucNorm (b' i) ^ 2 ≤ eucNorm (c i) ^ 2 + (1 / 4) * eucNorm w ^ 2 := by
        intro i
        have h := hj i
        rw [← huc i]
        exact h
      -- the new basis
      let b : Fin (m + 1) → Space n := Fin.cons w b'
      have hb0 : b 0 = w := rfl
      have hbsucc : ∀ i : Fin m, b i.succ = b' i := fun i => rfl
      have hbΛ : ∀ i, b i ∈ Λ := by
        intro i
        refine Fin.cases ?_ ?_ i
        · rw [hb0]; exact hwΛ
        · intro k; rw [hbsucc]; exact hb'Λ k
      have hbind : LinearIndependent ℝ b := by
        rw [Fintype.linearIndependent_iff]
        intro a ha
        have h1 : ∑ i : Fin m, a i.succ • c i = 0 := by
          have h0 := congrArg (piLin w) ha
          simp only [map_sum, map_smul, map_zero] at h0
          rw [Fin.sum_univ_succ] at h0
          have hz : piLin w (b 0) = 0 := by rw [hb0, piLin_apply, eproj_self w]
          simp only [hz, smul_zero, zero_add] at h0
          simpa [hbsucc, hb'pi] using h0
        have hcs : ∀ i : Fin m, a i.succ = 0 :=
          (Fintype.linearIndependent_iff.mp hcLI) (fun i : Fin m => a i.succ) h1
        have ha0 : a 0 = 0 := by
          rw [Fin.sum_univ_succ] at ha
          have : a 0 • w = 0 := by simpa [hb0, hbsucc, hcs] using ha
          rcases smul_eq_zero.mp this with h | h
          · exact h
          · exact absurd h hwne
        intro k
        refine Fin.cases ha0 (fun i => hcs i) k
      -- the `ℤ`-span is all of `Λ`
      have hspanZ : Submodule.span ℤ (Set.range b) = Λ := by
        refine le_antisymm ?_ ?_
        · rw [Submodule.span_le]
          rintro x ⟨i, rfl⟩
          exact hbΛ i
        · intro x hx
          have hx' : piLin w x ∈ L' := Submodule.mem_map.mpr ⟨x, hx, rfl⟩
          rw [← hcspan] at hx'
          rw [Submodule.mem_span_range_iff_exists_fun] at hx'
          obtain ⟨z, hz⟩ := hx'
          have hzx : piLin w (∑ i : Fin m, (z i) • b i.succ) = piLin w x := by
            rw [map_sum]
            simp only [map_zsmul]
            rw [← hz]
            exact Finset.sum_congr rfl fun i _ => by rw [hbsucc, hb'pi]
          have hmem : x - ∑ i : Fin m, (z i) • b i.succ ∈ Λ :=
            Λ.sub_mem hx (Submodule.sum_mem _ fun i _ => Λ.smul_mem (z i) (hbΛ i.succ))
          have hzero : piLin w (x - ∑ i : Fin m, (z i) • b i.succ) = 0 := by
            rw [map_sub, hzx, sub_self]
          obtain ⟨t, ht⟩ := eq_int_smul_of_eproj_eq_zero hwΛ hwne hwmin hmem (by
            simpa using hzero)
          have hdec : x = (t : ℝ) • b 0 + ∑ i : Fin m, (z i) • b i.succ := by
            rw [hb0]
            rw [← ht]
            abel
          rw [hdec]
          refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun i _ => ?_)
          · rw [Int.cast_smul_eq_zsmul ℝ t (b 0)]
            exact Submodule.smul_mem _ t (Submodule.subset_span ⟨0, rfl⟩)
          · exact Submodule.smul_mem _ (z i) (Submodule.subset_span ⟨i.succ, rfl⟩)
      -- the length bound
      have hbnd : ∀ i : Fin (m + 1), eucNorm (b i) ≤ ((i : ℕ) + 1) * smin Λ ((i : ℕ) + 1) := by
        intro i
        refine Fin.cases ?_ ?_ i
        · rw [hb0, hw_smin]
          norm_num
        · intro k
          rw [hbsucc]
          simp only [Fin.val_succ]
          -- a witness that `sminSet Λ (k+2)` is non-empty
          have hne : (sminSet Λ ((k : ℕ) + 2)).Nonempty := by
            refine sminSet_nonempty_of (Λ := Λ) (k := (k : ℕ) + 2)
              (v := fun i => b ⟨i.val, by omega⟩) (fun i => hbΛ _) ?_
            exact hbind.comp _ fun a c hac => Fin.ext (by simpa using congrArg Fin.val hac)
          have hmono1 : smin L' ((k : ℕ) + 1) ≤ smin Λ ((k : ℕ) + 2) :=
            smin_map_piLin_le hwne (by omega) (by simpa using hne)
          have hmono2 : smin Λ 1 ≤ smin Λ ((k : ℕ) + 2) :=
            smin_mono (by omega) one_pos (by simpa using hne)
          have hnn : 0 ≤ smin Λ ((k : ℕ) + 2) := smin_nonneg (by omega)
          have hc := hcb k
          have h1 : eucNorm (b' k) ^ 2 ≤ (((k : ℕ) + 1) * smin Λ ((k : ℕ) + 2)) ^ 2 +
              (1 / 4) * (smin Λ ((k : ℕ) + 2)) ^ 2 := by
            have h0 := hb'sq k
            rw [hw_smin] at h0
            have hcnn : 0 ≤ eucNorm (c k) := eucNorm_nonneg' _
            have hsnn : 0 ≤ smin L' ((k : ℕ) + 1) := smin_nonneg (by omega)
            have hle1 : eucNorm (c k) ≤ ((k : ℕ) + 1) * smin L' ((k : ℕ) + 1) := hc
            have hle2 : ((k : ℕ) + 1) * smin L' ((k : ℕ) + 1) ≤
                ((k : ℕ) + 1) * smin Λ ((k : ℕ) + 2) := by
              have : (0:ℝ) ≤ ((k : ℕ) + 1) := by positivity
              exact mul_le_mul_of_nonneg_left hmono1 this
            have hsq2 : eucNorm (c k) ^ 2 ≤ (((k : ℕ) + 1) * smin Λ ((k : ℕ) + 2)) ^ 2 := by
              have h1' : 0 ≤ ((k : ℕ) + 1) * smin L' ((k : ℕ) + 1) := by positivity
              calc eucNorm (c k) ^ 2 ≤ (((k : ℕ) + 1) * smin L' ((k : ℕ) + 1)) ^ 2 := by
                    exact pow_le_pow_left₀ hcnn hle1 2
                _ ≤ (((k : ℕ) + 1) * smin Λ ((k : ℕ) + 2)) ^ 2 := by
                    exact pow_le_pow_left₀ h1' hle2 2
            have hsq3 : (1 / 4 : ℝ) * (smin Λ 1) ^ 2 ≤ (1 / 4) * (smin Λ ((k : ℕ) + 2)) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (smin_nonneg one_pos) hmono2 2)
                (by norm_num)
            linarith
          have h3 : eucNorm (b' k) ^ 2 ≤ (((k : ℕ) + 2) * smin Λ ((k : ℕ) + 2)) ^ 2 := by
            nlinarith
          have hcast : (↑((k : ℕ) + 1) + 1 : ℝ) = ((k : ℕ) + 2 : ℝ) := by push_cast; ring
          rw [hcast]
          have hnn2 : (0 : ℝ) ≤ ((k : ℕ) + 2 : ℝ) * smin Λ ((k : ℕ) + 2) :=
            mul_nonneg (by positivity) hnn
          nlinarith
      exact ⟨b, hbΛ, hbind, hspanZ, hbnd⟩

/-! ## Cassels' Lemma 8 -/

/-- **Cassels' Lemma 8** (Cassels, *An Introduction to the Geometry of Numbers*, Lemma 8 p. 135;
see Barroero–Widmer, §2): every lattice `Λ ⊆ ℝⁿ` has a `ℤ`-basis `b` with `|bᵢ| ≤ i·λᵢ`, here
with the paper's `0`-based indexing `eucNorm (b i) ≤ (i+1)·λ_{i+1}`. -/
theorem exists_cassels_basis' {n : ℕ} (Λ : Lattice n) :
    ∃ b : Basis (Fin n) ℝ (Space n),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) ∧
      ∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i := by
  obtain ⟨b, -, hbLI, hbspan, hbb⟩ := claim_all n n ⊤ Λ.toSubmodule Λ.discrete
    (fun x _ => Submodule.mem_top) (by simp [Λ.span_top]) (by simp)
  have hspan_top : Submodule.span ℝ (Set.range b) = ⊤ := by
    rw [← Submodule.span_span_of_tower (R := ℤ), hbspan]
    exact Λ.span_top
  refine ⟨Basis.mk hbLI hspan_top.ge, ?_, ?_⟩
  · simpa using hbspan.symm
  · simpa [smin_eq_successiveMin] using hbb

namespace Statement

/-- **Cassels' Lemma 8** in the exact form of `CountingOMinimal/Statement/Section2.lean`
(which states it as `exists_cassels_basis`): every lattice `Λ ⊆ ℝⁿ` has an `ℝ`-basis whose
`ℤ`-span is `Λ` and whose `i`-th vector has length at most `(i+1)·λ_{i+1}`.  Proved unconditionally (only
`Mathlib` and `CountingOMinimal.*`), with no further hypotheses. -/
theorem exists_cassels_basis_induction {n : ℕ} (Λ : Lattice n) :
    ∃ b : Basis (Fin n) ℝ (Space n), Λ.toSubmodule = Submodule.span ℤ (Set.range b) ∧
      ∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i :=
  exists_cassels_basis' Λ

end Statement

end

end CountingOMinimal.CasselsInduction
