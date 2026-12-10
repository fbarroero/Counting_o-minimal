/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# The volume of the Euclidean unit ball: the quantitative input of Lemma 2.2

`Statement.lemma_2_2` needs Minkowski's second theorem with the sharp constant
`2^j / unitBallVolume j`.  Every induction proof of the sharp product bound ends by comparing
`2^(n-1)/B_(n-1)` with `2^n/B_n`, which is exactly the inequality `B_n ≤ 2 * B_(n-1)`; the
repository currently only knows `0 < unitBallVolume j` (`Foundation.unitBallVolume_pos`).

This file proves, from `Mathlib` and the definition layer only (no `sorry`, every result with
`#print axioms` = `[propext, Classical.choice, Quot.sound]`):

* `unitBallVolume_eq_gamma : unitBallVolume n = √π ^ n / Γ(n/2 + 1)` for `n ≥ 1` — the closed form,
  via `EuclideanSpace.volume_closedBall` and the volume-preserving `WithLp` identification;
* `unitBallVolume_zero = 1`, `_one = 2`, `_two = π`, `_three = 4π/3`;
* `unitBallVolume_succ_le : unitBallVolume (n+1) ≤ 2 * unitBallVolume n` — the inequality
  `B_n ≤ 2 B_(n-1)`, by the inclusion `B_(n+1) ⊆ [-1,1] × B_n` and the product-measure split
  `Space (n+1) = ℝ × Space n` (no integrals, no Gamma);
* `kappa_le_kappa_succ : 2^(n-1)/B_(n-1) ≤ 2^n/B_n` — the bookkeeping step of any induction that
  produces the constant one dimension at a time;
* `unitBallVolume_le_two_pow : B_n ≤ 2^n` and `one_le_kappa : 1 ≤ 2^n/B_n` (consistency of the
  sharp constant), `kappa_one : 2^1/B_1 = 1` (the sharp bound is an equality in dimension one);
* `volume_real_image_unitBall : vol (A '' B_n) = |det A| · B_n` — the bridge from `B_n` to the
  volume of an ellipsoid with prescribed semiaxes, i.e. to the body of the sharp second theorem;
* `two_pow_two_div_unitBallVolume_two_lt_minkConst : 2^2/B_2 = 4/π < minkConst 2 = 4/3`, i.e. the
  repository's constant `(4/3)^(n(n-1)/2)` is *strictly larger* than the paper's `2^n/B_n` already
  at `n = 2`, so `minkowski_abs` cannot give Lemma 2.2.
-/
import Mathlib
import CountingOMinimal.Basic
import CountingOMinimal.Section2.Glue

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Real

namespace CountingOMinimal.BallVolume

noncomputable section

variable {n : ℕ}

/-! ## The ball as a set -/

/-- The closed Euclidean unit ball of `Space n`, the set whose volume is `unitBallVolume n`. -/
def unitBall (n : ℕ) : Set (Space n) := {x | eucNorm x ≤ 1}

@[simp]
theorem mem_unitBall {x : Space n} : x ∈ unitBall n ↔ eucNorm x ≤ 1 := Iff.rfl

theorem unitBallVolume_eq_measureReal (n : ℕ) : unitBallVolume n = volume.real (unitBall n) := rfl

/-! ## `Space n` versus `EuclideanSpace ℝ (Fin n)` -/

/-- The identity `Space n ≃ᵐ EuclideanSpace ℝ (Fin n)` (`WithLp` of the identity) is volume
preserving. -/
theorem measurePreserving_toE (n : ℕ) :
    MeasurePreserving (fun x : Space n => toE x) :=
  PiLp.volume_preserving_toLp (ι := Fin n)

theorem volume_unitBall_eq_closedBall (n : ℕ) :
    volume (unitBall n) = volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have hpre : unitBall n = (fun x : Space n => toE x) ⁻¹'
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    ext x
    simp [unitBall, eucNorm_eq, Metric.mem_closedBall, dist_zero_right]
  rw [hpre]
  exact (measurePreserving_toE n).measure_preimage measurableSet_closedBall.nullMeasurableSet

theorem volumeReal_unitBall_eq_closedBall (n : ℕ) :
    volume.real (unitBall n) =
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rw [measureReal_def, measureReal_def, volume_unitBall_eq_closedBall]

/-! ## The closed form -/

/-- **The volume of the `n`-dimensional Euclidean unit ball**: `B_n = √π^n / Γ(n/2 + 1)`. -/
theorem unitBallVolume_eq_gamma (n : ℕ) (hn : 1 ≤ n) :
    unitBallVolume n = Real.sqrt π ^ n / Real.Gamma ((n : ℝ) / 2 + 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have h1 : (0 : ℝ) < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have hpos : 0 < Real.sqrt π ^ n / Real.Gamma ((n : ℝ) / 2 + 1) := by
    have : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  rw [unitBallVolume_eq_measureReal, volumeReal_unitBall_eq_closedBall, measureReal_def,
    EuclideanSpace.volume_closedBall, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal hpos.le]

/-! ## `B_1` and `B_2` -/

theorem unitBallVolume_one : unitBallVolume 1 = 2 := by
  have h3 : Real.Gamma (3 / 2 : ℝ) = (1 / 2) * Real.sqrt π := by
    have h := Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 from by norm_num, Real.Gamma_one_half_eq] at h
    rw [h]
  have hcast : ((1 : ℕ) : ℝ) / 2 + 1 = 3 / 2 := by norm_num
  rw [unitBallVolume_eq_gamma 1 le_rfl, hcast, h3]
  have h1 : (0 : ℝ) < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  field_simp

theorem unitBallVolume_two : unitBallVolume 2 = Real.pi := by
  rw [unitBallVolume_eq_gamma 2 (by norm_num)]
  have hcast : ((2 : ℕ) : ℝ) / 2 + 1 = 2 := by norm_num
  rw [hcast, Real.Gamma_two, div_one, Real.sq_sqrt Real.pi_pos.le]

/-! ## The ball has finite volume, and is measurable -/

theorem measurableSet_unitBall (n : ℕ) : MeasurableSet (unitBall n) := by
  have h : unitBall n = (fun x : Space n => toE x) ⁻¹'
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    ext x
    simp [unitBall, eucNorm_eq, Metric.mem_closedBall, dist_zero_right]
  rw [h]
  exact measurableSet_closedBall.preimage (measurePreserving_toE n).measurable

/-- The unit ball sits in the cube `[-1,1]^n`. -/
theorem unitBall_subset_cube (n : ℕ) :
    unitBall n ⊆ Set.Icc (fun _ : Fin n => (-1 : ℝ)) (fun _ => 1) := by
  intro x hx
  simp only [mem_unitBall] at hx
  have hS : 0 ≤ ∑ k : Fin n, (x k) ^ 2 := Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hsq : (eucNorm x) ^ 2 = ∑ k : Fin n, (x k) ^ 2 := by
    simp only [eucNorm]
    exact Real.sq_sqrt hS
  have hnn : 0 ≤ eucNorm x := Real.sqrt_nonneg _
  have hsum : ∑ k : Fin n, (x k) ^ 2 ≤ 1 := by nlinarith
  simp only [Set.mem_Icc, Pi.le_def]
  have hsingle : ∀ i : Fin n, (x i) ^ 2 ≤ ∑ k : Fin n, (x k) ^ 2 := fun i =>
    Finset.single_le_sum (f := fun k => (x k) ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  exact ⟨fun i => by nlinarith [hsingle i], fun i => by nlinarith [hsingle i]⟩

theorem volume_unitBall_ne_top (n : ℕ) : volume (unitBall n) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := ∏ i : Fin n, ENNReal.ofReal (1 - (-1))) (by simp) ?_
  calc volume (unitBall n) ≤ volume (Set.Icc (fun _ : Fin n => (-1 : ℝ)) (fun _ => 1)) :=
        measure_mono (unitBall_subset_cube n)
    _ = ∏ i : Fin n, ENNReal.ofReal (1 - (-1)) := Real.volume_Icc_pi

/-! ## `B_(n+1) ≤ 2 * B_n` -/

/-- In the coordinates `x ↦ (x 0, x 1, x 2, …)` of `Space (n+1) = ℝ × Space n`, the unit ball is
contained in `[-1,1] × (unit ball of Space n)`. -/
theorem image_unitBall_subset (n : ℕ) :
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 '' unitBall (n + 1) ⊆
      Set.Icc (-1 : ℝ) 1 ×ˢ unitBall n := by
  rintro ⟨a, y⟩ ⟨x, hx, hxy⟩
  simp only [mem_unitBall] at hx ⊢
  have hS : 0 ≤ ∑ i : Fin (n + 1), (x i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hsq : (eucNorm x) ^ 2 = ∑ i : Fin (n + 1), (x i) ^ 2 := by
    simp only [eucNorm]
    exact Real.sq_sqrt hS
  have hnn : 0 ≤ eucNorm x := Real.sqrt_nonneg _
  have hsum : ∑ i : Fin (n + 1), (x i) ^ 2 ≤ 1 := by nlinarith
  obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hxy
  have hx0 : x 0 = a := by simpa using h1
  have hy : Fin.tail x = y := by simpa using h2
  constructor
  · rw [Set.mem_Icc, ← hx0]
    have hsingle : (x 0) ^ 2 ≤ ∑ i : Fin (n + 1), (x i) ^ 2 :=
      Finset.single_le_sum (f := fun i => (x i) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ 0)
    constructor <;> nlinarith
  · rw [mem_unitBall, ← hy]
    show √(∑ j : Fin n, (x j.succ) ^ 2) ≤ 1
    rw [Fin.sum_univ_succ] at hsum
    rw [Real.sqrt_le_one]
    nlinarith

/-- **`B_(n+1) ≤ 2 B_n`** by the inclusion `unitBall (n+1) ⊆ [-1,1] × unitBall n`. -/
theorem unitBallVolume_succ_le (n : ℕ) : unitBallVolume (n + 1) ≤ 2 * unitBallVolume n := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 with he
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have himg : volume (e '' unitBall (n + 1)) = volume (unitBall (n + 1)) := by
    have heq : e '' unitBall (n + 1) = e.symm ⁻¹' unitBall (n + 1) := by
      ext p
      constructor
      · rintro ⟨z, hz, rfl⟩
        simpa using hz
      · intro hp
        exact ⟨e.symm p, hp, by simp⟩
    rw [heq, ← Measure.map_apply hmp.symm.measurable (measurableSet_unitBall (n + 1)),
      hmp.symm.map_eq]
  have hmono : volume (e '' unitBall (n + 1)) ≤ volume (Set.Icc (-1 : ℝ) 1 ×ˢ unitBall n) :=
    measure_mono (image_unitBall_subset n)
  have hbox : volume (Set.Icc (-1 : ℝ) 1 ×ˢ unitBall n) =
      ENNReal.ofReal 2 * volume (unitBall n) := by
    rw [Measure.volume_eq_prod ℝ (Space n), Measure.prod_prod, Real.volume_Icc]
    norm_num
  have hne : ENNReal.ofReal 2 * volume (unitBall n) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_unitBall_ne_top n)
  calc unitBallVolume (n + 1) = (volume (unitBall (n + 1))).toReal := rfl
    _ = (volume (e '' unitBall (n + 1))).toReal := by rw [himg]
    _ ≤ (ENNReal.ofReal 2 * volume (unitBall n)).toReal :=
        ENNReal.toReal_mono hne (hmono.trans_eq hbox)
    _ = 2 * unitBallVolume n := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)]
        rfl

/-! ## The bookkeeping step of the sharp induction -/

/-- The step that any induction proof of Minkowski's second theorem with the sharp constant has to
make: the constant `2^n / B_n` grows with `n` because `B_n ≤ 2 B_(n-1)`.  Hence an induction that
produces `2^(n-1)/B_(n-1)` also produces `2^n/B_n`. -/
theorem kappa_le_kappa_succ (n : ℕ) (hn : 1 ≤ n) :
    (2 : ℝ) ^ (n - 1) / unitBallVolume (n - 1) ≤ (2 : ℝ) ^ n / unitBallVolume n := by
  have hstep : unitBallVolume ((n - 1) + 1) ≤ 2 * unitBallVolume (n - 1) :=
    unitBallVolume_succ_le (n - 1)
  rw [Nat.sub_add_cancel hn] at hstep
  have hpos1 : 0 < unitBallVolume (n - 1) := unitBallVolume_pos _
  have hpos2 : 0 < unitBallVolume n := unitBallVolume_pos _
  rw [div_le_div_iff₀ hpos1 hpos2]
  have hp : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) * 2 := by
    calc (2 : ℝ) ^ n = (2 : ℝ) ^ ((n - 1) + 1) := by rw [Nat.sub_add_cancel hn]
      _ = (2 : ℝ) ^ (n - 1) * 2 := by rw [pow_succ]
  rw [hp]
  nlinarith [hstep, pow_pos (by norm_num : (0 : ℝ) < 2) (n - 1)]

/-- The sharp constant in dimension one is exactly one: `2^1 / B_1 = 1`, which is the (exact)
base case of the same induction. -/
theorem kappa_one : (2 : ℝ) ^ 1 / unitBallVolume 1 = 1 := by
  rw [unitBallVolume_one]
  norm_num

/-! ## The repository's constant is not the paper's -/

theorem two_pow_two_div_unitBallVolume_two : (2 : ℝ) ^ 2 / unitBallVolume 2 = 4 / Real.pi := by
  rw [unitBallVolume_two]
  norm_num

/-- The constant `C N = (4/3)^(N(N-1)/2)` that the *rounding* induction of Minkowski's second
theorem produces.  That induction is not in the tree any more — the sharp constant is proved by
Davenport's folding argument in `Section2/MinkowskiSharp.lean` — but the constant is kept here so
that the comparison below stays on record. -/
def minkConst : ℕ → ℝ
  | 0 => 1
  | (n + 1) => (4 / 3) ^ n * minkConst n

theorem minkConst_pos (N : ℕ) : 0 < minkConst N := by
  induction N with
  | zero => norm_num [minkConst]
  | succ n ih => rw [minkConst]; positivity

/-- `minkConst 2 = (4/3)^(2·1/2) = 4/3`. -/
theorem minkConst_two : minkConst 2 = 4 / 3 := by
  norm_num [minkConst]

/-- **The gap.** At `n = 2` the paper's constant `2^n/B_n = 4/π` is *strictly* smaller than the
repository's `minkConst 2 = 4/3`.  So `CountingOMinimal.minkowski_abs` (whose constant is
`minkConst`) cannot yield Lemma 2.2's constant; some sharpening is unavoidable. -/
theorem two_pow_two_div_unitBallVolume_two_lt_minkConst :
    (2 : ℝ) ^ 2 / unitBallVolume 2 < minkConst 2 := by
  rw [two_pow_two_div_unitBallVolume_two, minkConst_two]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  rw [div_lt_div_iff₀ (by linarith : (0 : ℝ) < Real.pi) (by norm_num : (0 : ℝ) < 3)]
  nlinarith

/-! ## Further arithmetic of the constants -/

/-- `B_0 = 1`: in `Space 0` the unit ball is the whole (one-point) space. -/
theorem unitBallVolume_zero : unitBallVolume 0 = 1 := by
  have h : {x : Space 0 | eucNorm x ≤ 1} = Set.univ := by
    ext x
    simp [eucNorm]
  rw [unitBallVolume, h, volume_pi_eq_dirac, measureReal_def]
  simp

/-- The unit ball is contained in the cube, so `B_n ≤ 2^n`. -/
theorem unitBallVolume_le_two_pow (n : ℕ) : unitBallVolume n ≤ 2 ^ n := by
  have hbox : volume.real (Set.Icc (fun _ : Fin n => (-1 : ℝ)) (fun _ => 1)) = 2 ^ n := by
    rw [measureReal_def,
      Real.volume_Icc_pi_toReal (a := fun _ : Fin n => (-1 : ℝ)) (b := fun _ => 1)
        (fun i => by norm_num)]
    simp [Finset.prod_const]
    norm_num
  calc unitBallVolume n = volume.real (unitBall n) := rfl
    _ ≤ volume.real (Set.Icc (fun _ : Fin n => (-1 : ℝ)) (fun _ => 1)) :=
        measureReal_mono (unitBall_subset_cube n) (by rw [Real.volume_Icc_pi]; simp)
    _ = 2 ^ n := hbox

/-- The sharp constant `2^n/B_n` is at least `1` (and exactly `1` in dimension one). -/
theorem one_le_kappa (n : ℕ) : 1 ≤ (2 : ℝ) ^ n / unitBallVolume n := by
  have hpos : 0 < unitBallVolume n := unitBallVolume_pos n
  rw [le_div_iff₀ hpos, one_mul]
  exact unitBallVolume_le_two_pow n

/-- `B_2 = π > 3`. -/
theorem three_le_unitBallVolume_two : 3 ≤ unitBallVolume 2 := by
  rw [unitBallVolume_two]
  exact Real.pi_gt_three.le

#print axioms CountingOMinimal.BallVolume.unitBallVolume_eq_gamma
#print axioms CountingOMinimal.BallVolume.unitBallVolume_one
#print axioms CountingOMinimal.BallVolume.unitBallVolume_two
#print axioms CountingOMinimal.BallVolume.unitBallVolume_succ_le
#print axioms CountingOMinimal.BallVolume.kappa_le_kappa_succ
#print axioms CountingOMinimal.BallVolume.two_pow_two_div_unitBallVolume_two_lt_minkConst
#print axioms CountingOMinimal.BallVolume.unitBallVolume_zero
#print axioms CountingOMinimal.BallVolume.unitBallVolume_le_two_pow
#print axioms CountingOMinimal.BallVolume.one_le_kappa
#print axioms CountingOMinimal.BallVolume.kappa_one
#print axioms CountingOMinimal.BallVolume.three_le_unitBallVolume_two

/-! ## The ball under a linear map, and `B_3` -/

/-- **The volume of a linear image of the unit ball**: `vol(A • B_n) = |det A| · B_n`.  This is the
bridge from `unitBallVolume_eq_gamma` to the volume of the ellipsoid with semiaxes `λ₁, …, λ_n`
(the body that any sharp form of Minkowski's second theorem has to handle). -/
theorem volume_real_image_unitBall {n : ℕ} (A : Space n →ₗ[ℝ] Space n) :
    volume.real (A '' unitBall n) = |LinearMap.det A| * unitBallVolume n := by
  have h1 : volume (A '' unitBall n) =
      ENNReal.ofReal |LinearMap.det A| * volume (unitBall n) :=
    Measure.addHaar_image_linearMap volume A (unitBall n)
  rw [measureReal_def, h1, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), ← measureReal_def]
  rfl

theorem unitBallVolume_three : unitBallVolume 3 = 4 * Real.pi / 3 := by
  rw [unitBallVolume_eq_gamma 3 (by norm_num)]
  have hcast : ((3 : ℕ) : ℝ) / 2 + 1 = 5 / 2 := by norm_num
  have h5 : Real.Gamma (5 / 2 : ℝ) = (3 / 4) * Real.sqrt π := by
    have h1 := Real.Gamma_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0)
    have h2 := Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 from by norm_num, Real.Gamma_one_half_eq] at h2
    rw [show (3 / 2 : ℝ) + 1 = 5 / 2 from by norm_num, h2] at h1
    rw [h1]
    ring
  rw [hcast, h5]
  have hp : (0 : ℝ) < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have hp3 : (Real.sqrt π) ^ 3 = Real.pi * Real.sqrt π := by
    rw [pow_succ, Real.sq_sqrt Real.pi_pos.le]
  rw [hp3]
  field_simp

end
end CountingOMinimal.BallVolume

#print axioms CountingOMinimal.BallVolume.volume_real_image_unitBall
#print axioms CountingOMinimal.BallVolume.unitBallVolume_three
