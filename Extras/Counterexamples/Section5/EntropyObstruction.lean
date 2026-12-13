/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: finite `H^d` does not give a covering exponent

Paper context: §5, Proposition 5.6; `Extras/Supplements/Section5/EntropyFiniteness.lean` (which turns a covering exponent
`N(A,ε) ≤ c ε^{-d}` into `H n d A ≠ ⊤`).

The converse fails, and this file proves it: a bounded countable planar set with `H 2 1 = 0` and yet
**no** finite covering exponent of exponent 1.

* `exists_bounded_hausdorffMeasure_zero_no_coveringExponent` — `∃ A, IsBounded A ∧ μH[1] A = 0 ∧ ∀ c ≠ ⊤,
  ¬ HasCoveringExponent A c 1`; the witness `gridUnion` is the union over `k` of a `k²×k²` grid with
  spacing `4/k³`, so `k⁴ ≤ coveringNumber (k⁻³)`, forcing `k ≤ c` for every `k ≥ 2`;
* `not_hasCoveringExponent_toLp_gridUnion`, `exists_bounded_H_zero_no_coveringExponent` — the same at
  exactly the interface `H_ne_top_of_hasCoveringExponent_toLp` consumes (Euclidean transport, project
  `H 2 1`, no norm caveat).

Consequence: the entropy route of `Extras/Supplements/Section5/EntropyFiniteness.lean` is genuinely *stronger* than
finiteness and cannot be fed by `H^d`-finiteness alone; any use of it needs geometric regularity of the
set (the witness is countable, hence not definable in the intended sense — no definable case is
refuted here).

Provenance: swarm `smxg3lrvs`, member m4; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import Extras.Supplements.Section5.EntropyFiniteness

open Set Function Metric
open scoped ENNReal NNReal Topology MeasureTheory BigOperators

namespace CountingOMinimal.EntropyObstruction

noncomputable section

/-- The finite grid used at stage `k`: `k⁴` points, spaced by `4/k³`. -/
def grid (k : ℕ) (z : Fin (k * k) × Fin (k * k)) : Space 2 :=
  fun i => if i = 0 then 4 * (z.1.1 : ℝ) / (k : ℝ) ^ 3
    else 4 * (z.2.1 : ℝ) / (k : ℝ) ^ 3

def gridUnion : Set (Space 2) := ⋃ k, Set.range (grid k)

lemma countable_gridUnion : gridUnion.Countable := by
  apply Set.countable_iUnion
  intro k
  exact Set.countable_range (grid k)

lemma gridUnion_subset_closedBall : gridUnion ⊆ Metric.closedBall 0 8 := by
  intro p hp
  obtain ⟨k, z, rfl⟩ := Set.mem_iUnion.mp hp
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
  intro i
  by_cases hi : i = 0
  · subst i
    simp only [grid, if_pos]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    by_cases hk : k = 0
    · subst k
      norm_num
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hz : z.1.1 ≤ k ^ 3 := by
        have hlt := z.1.2
        have hkk : k * k ≤ k ^ 3 := by
          rw [pow_succ']
          nlinarith
        omega
      have hz' : (z.1.1 : ℝ) ≤ (k : ℝ) ^ 3 := by exact_mod_cast hz
      have hk0 : (0 : ℝ) < (k : ℝ) ^ 3 := by positivity
      rw [div_le_iff₀ hk0]
      nlinarith
  · simp only [grid, if_neg hi]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    by_cases hk : k = 0
    · subst k
      norm_num
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hz : z.2.1 ≤ k ^ 3 := by
        have hlt := z.2.2
        have hkk : k * k ≤ k ^ 3 := by
          rw [pow_succ']
          nlinarith
        omega
      have hz' : (z.2.1 : ℝ) ≤ (k : ℝ) ^ 3 := by exact_mod_cast hz
      have hk0 : (0 : ℝ) < (k : ℝ) ^ 3 := by positivity
      rw [div_le_iff₀ hk0]
      nlinarith

lemma isBounded_gridUnion : Bornology.IsBounded gridUnion :=
  Metric.isBounded_closedBall.subset gridUnion_subset_closedBall

lemma hausdorffMeasure_gridUnion_eq_zero : μH[(1 : ℝ)] gridUnion = 0 := by
  letI := MeasureTheory.Measure.nullSingletonClass_hausdorff (Space 2) (by norm_num : 0 < (1 : ℝ))
  exact countable_gridUnion.measure_zero _

lemma one_le_abs_natCast_sub {a b : ℕ} (h : a ≠ b) : 1 ≤ |(a : ℝ) - (b : ℝ)| := by
  rcases lt_or_gt_of_ne h with hab | hba
  · have hab' : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    rw [abs_of_neg (sub_neg.mpr hab')]
    have hs : a + 1 ≤ b := hab
    have hs' : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hs
    linarith
  · have hba' : (b : ℝ) < (a : ℝ) := by exact_mod_cast hba
    rw [abs_of_pos (sub_pos.mpr hba')]
    have hs : b + 1 ≤ a := hba
    have hs' : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hs
    linarith

lemma four_div_pow_le_grid_dist {k : ℕ} (hk : 0 < k)
    {z w : Fin (k * k) × Fin (k * k)} (hzw : z ≠ w) :
    4 / (k : ℝ) ^ 3 ≤ dist (grid k z) (grid k w) := by
  have hk0 : (0 : ℝ) < (k : ℝ) ^ 3 := by exact_mod_cast pow_pos hk 3
  have hfac : 0 ≤ 4 / (k : ℝ) ^ 3 := by positivity
  have hcases : z.1 ≠ w.1 ∨ z.2 ≠ w.2 := by
    by_cases h : z.1 = w.1
    · refine Or.inr ?_
      intro h₂
      exact hzw (Prod.ext h h₂)
    · exact Or.inl h
  rcases hcases with h | h
  · have habs := one_le_abs_natCast_sub (a := z.1.1) (b := w.1.1)
      (fun hv => h (Fin.ext hv))
    calc
      4 / (k : ℝ) ^ 3 = (4 / (k : ℝ) ^ 3) * 1 := by ring
      _ ≤ (4 / (k : ℝ) ^ 3) * |(z.1.1 : ℝ) - (w.1.1 : ℝ)| :=
        mul_le_mul_of_nonneg_left habs hfac
      _ = |(4 / (k : ℝ) ^ 3) * ((z.1.1 : ℝ) - (w.1.1 : ℝ))| := by
        rw [abs_mul, abs_of_nonneg hfac]
      _ = |4 * (z.1.1 : ℝ) / (k : ℝ) ^ 3 - 4 * (w.1.1 : ℝ) / (k : ℝ) ^ 3| := by
        congr 1; ring
      _ = dist (grid k z 0) (grid k w 0) := by simp [grid, Real.dist_eq]
      _ ≤ dist (grid k z) (grid k w) := dist_le_pi_dist _ _ 0
  · have habs := one_le_abs_natCast_sub (a := z.2.1) (b := w.2.1)
      (fun hv => h (Fin.ext hv))
    calc
      4 / (k : ℝ) ^ 3 = (4 / (k : ℝ) ^ 3) * 1 := by ring
      _ ≤ (4 / (k : ℝ) ^ 3) * |(z.2.1 : ℝ) - (w.2.1 : ℝ)| :=
        mul_le_mul_of_nonneg_left habs hfac
      _ = |(4 / (k : ℝ) ^ 3) * ((z.2.1 : ℝ) - (w.2.1 : ℝ))| := by
        rw [abs_mul, abs_of_nonneg hfac]
      _ = |4 * (z.2.1 : ℝ) / (k : ℝ) ^ 3 - 4 * (w.2.1 : ℝ) / (k : ℝ) ^ 3| := by
        congr 1; ring
      _ = dist (grid k z 1) (grid k w 1) := by simp [grid, Real.dist_eq]
      _ ≤ dist (grid k z) (grid k w) := dist_le_pi_dist _ _ 1

lemma grid_injective {k : ℕ} (hk : 0 < k) : Function.Injective (grid k) := by
  intro z w hzw
  by_contra hne
  have hdist := four_div_pow_le_grid_dist hk hne
  rw [hzw, dist_self] at hdist
  have hk0 : (0 : ℝ) < (k : ℝ) ^ 3 := by exact_mod_cast pow_pos hk 3
  have : 0 < 4 / (k : ℝ) ^ 3 := by positivity
  linarith

lemma encard_range_grid {k : ℕ} (hk : 0 < k) :
    (Set.range (grid k)).encard = (k ^ 4 : ℕ) := by
  rw [(grid_injective hk).encard_range, ENat.card_prod]
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_prod, Fintype.card_fin]
  norm_cast
  ring

/-- The positive radius used at stage `k`. -/
def stageRadius (k : ℕ) : ℝ≥0 := (k : ℝ≥0)⁻¹ ^ 3

lemma coe_stageRadius (k : ℕ) : ((stageRadius k : ℝ≥0) : ℝ) = 1 / (k : ℝ) ^ 3 := by
  simp [stageRadius, div_eq_mul_inv]

lemma separated_range_grid {k : ℕ} (hk : 0 < k) :
    Metric.IsSeparated (2 * (stageRadius k : ℝ≥0∞)) (Set.range (grid k)) := by
  rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩ hzw
  have hne : z ≠ w := by
    intro h
    subst w
    exact hzw rfl
  have hd := four_div_pow_le_grid_dist hk hne
  rw [edist_dist]
  have hcast : (2 * (stageRadius k : ℝ≥0∞)) = ENNReal.ofReal (2 / (k : ℝ) ^ 3) := by
    rw [show 2 / (k : ℝ) ^ 3 = 2 * (1 / (k : ℝ) ^ 3) by ring]
    rw [← ENNReal.ofReal_coe_nnreal (p := stageRadius k),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    rw [coe_stageRadius]
  rw [hcast]
  apply (ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hzw)).2
  have hk0 : (0 : ℝ) < (k : ℝ) ^ 3 := by exact_mod_cast pow_pos hk 3
  have hdiv : (2 : ℝ) < 4 := by norm_num
  calc
    2 / (k : ℝ) ^ 3 < 4 / (k : ℝ) ^ 3 := by
      apply div_lt_div_of_pos_right hdiv hk0
    _ ≤ dist (grid k z) (grid k w) := hd

lemma card_le_coveringNumber_stage {k : ℕ} (hk : 0 < k) :
    (k ^ 4 : ℕ∞) ≤ Metric.coveringNumber (stageRadius k) gridUnion := by
  calc
    (k ^ 4 : ℕ∞) = (Set.range (grid k)).encard := (encard_range_grid hk).symm
    _ ≤ Metric.packingNumber (2 * stageRadius k) gridUnion :=
      (separated_range_grid hk).encard_le_packingNumber
        (Set.subset_iUnion (fun k => Set.range (grid k)) k)
    _ ≤ Metric.externalCoveringNumber (stageRadius k) gridUnion :=
      Metric.packingNumber_two_mul_le_externalCoveringNumber _ _
    _ ≤ Metric.coveringNumber (stageRadius k) gridUnion :=
      Metric.externalCoveringNumber_le_coveringNumber _ _

lemma stageRadius_le_ediam_gridUnion {k : ℕ} (hk : 2 ≤ k) :
    (stageRadius k : ℝ≥0∞) ≤ Metric.ediam gridUnion := by
  have hkpos : 0 < k := by omega
  have hkkm : 1 < k * k := by nlinarith
  let z : Fin (k * k) × Fin (k * k) := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let w : Fin (k * k) × Fin (k * k) := (⟨1, hkkm⟩, ⟨0, by omega⟩)
  have hzw : z ≠ w := by
    intro h
    have hv := congrArg (fun q : Fin (k * k) × Fin (k * k) => q.1.1) h
    norm_num [z, w] at hv
  have hzmem : grid k z ∈ gridUnion :=
    Set.mem_iUnion.mpr ⟨k, Set.mem_range_self _⟩
  have hwmem : grid k w ∈ gridUnion :=
    Set.mem_iUnion.mpr ⟨k, Set.mem_range_self _⟩
  have hd := four_div_pow_le_grid_dist hkpos hzw
  have he := Metric.edist_le_ediam_of_mem hzmem hwmem
  rw [edist_dist] at he
  rw [← ENNReal.ofReal_coe_nnreal (p := stageRadius k), coe_stageRadius]
  apply (ENNReal.ofReal_le_ofReal ?_).trans he
  have hk0 : (0 : ℝ) < (k : ℝ) ^ 3 := by exact_mod_cast pow_pos hkpos 3
  have h14 : 1 / (k : ℝ) ^ 3 ≤ 4 / (k : ℝ) ^ 3 := by
    have hnonneg : 0 ≤ 3 / (k : ℝ) ^ 3 := by positivity
    calc
      1 / (k : ℝ) ^ 3 = 4 / (k : ℝ) ^ 3 - 3 / (k : ℝ) ^ 3 := by ring
      _ ≤ 4 / (k : ℝ) ^ 3 := by linarith
  exact h14.trans hd

lemma inv_stageRadius_rpow_one {k : ℕ} (hk : 0 < k) :
    ((stageRadius k : ℝ≥0∞)⁻¹ ^ (1 : ℝ)) = (k : ℝ≥0∞) ^ 3 := by
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  have hr : stageRadius k ≠ 0 := by simp [stageRadius, hk0]
  have hnn : (stageRadius k)⁻¹ = (k : ℝ≥0) ^ 3 := by simp [stageRadius]
  rw [ENNReal.rpow_one, ← ENNReal.coe_inv hr, hnn]
  simp

lemma coveringExponent_stage_bound {k : ℕ} (hk : 2 ≤ k) {c : ℝ≥0∞}
    (h : Metric.HasCoveringExponent gridUnion c 1) : (k : ℝ≥0∞) ≤ c := by
  have hkpos : 0 < k := by omega
  have hlow := card_le_coveringNumber_stage hkpos
  have hlow' : ((k ^ 4 : ℕ∞) : ℝ≥0∞) ≤
      (Metric.coveringNumber (stageRadius k) gridUnion : ℝ≥0∞) := by
    exact_mod_cast hlow
  have hle := hlow'.trans (h.coveringNumber_le _ (stageRadius_le_ediam_gridUnion hk))
  rw [inv_stageRadius_rpow_one hkpos] at hle
  have hle' : (k : ℝ≥0∞) * (k : ℝ≥0∞) ^ 3 ≤ c * (k : ℝ≥0∞) ^ 3 := by
    convert hle using 1 <;> norm_cast <;> ring
  exact (ENNReal.mul_le_mul_iff_left (by positivity) (by finiteness)).mp hle'

/-- **Finite Hausdorff measure does not imply bounded covering exponent.**  The same
bounded planar set is countable, hence has zero one-dimensional Hausdorff measure,
but admits no finite constant for `Metric.HasCoveringExponent` at exponent one. -/
theorem not_hasCoveringExponent_gridUnion (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    ¬ Metric.HasCoveringExponent gridUnion c 1 := by
  intro h
  obtain ⟨k, hk⟩ := exists_nat_gt c.toReal
  have hkc : c < (k : ℝ≥0∞) := by
    apply (ENNReal.toReal_lt_toReal hc (by simp)).mp
    simpa using hk
  apply (not_lt_of_ge (coveringExponent_stage_bound (k := max 2 k) (le_max_left _ _) h))
  exact hkc.trans_le (by norm_cast; exact_mod_cast le_max_right 2 k)

/-- The exact Euclidean-image form used by `H_ne_top_of_hasCoveringExponent_toLp`. -/
theorem not_hasCoveringExponent_toLp_gridUnion (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    ¬ Metric.HasCoveringExponent (WithLp.toLp 2 '' gridUnion) c 1 := by
  intro hE
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)
  let K : ℝ≥0 := max ‖(e : EuclideanSpace ℝ (Fin 2) →L[ℝ] Space 2)‖₊ 1
  have hK : K ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have he : LipschitzOnWith K e (WithLp.toLp 2 '' gridUnion) :=
    (e.lipschitzWith.weaken (show ‖(e : EuclideanSpace ℝ (Fin 2) →L[ℝ] Space 2)‖₊ ≤ K
      from le_max_left _ _)).lipschitzOnWith
  have hmap := hE.image_lipschitzOn he hK (by norm_num : (0 : ℝ) ≤ 1)
  have himage : e '' (WithLp.toLp 2 '' gridUnion) = gridUnion := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, ⟨z, hz, rfl⟩, rfl⟩ := hx
      exact hz
    · intro hx
      exact ⟨WithLp.toLp 2 x, ⟨x, hx, rfl⟩, WithLp.ofLp_toLp 2 x⟩
  rw [himage] at hmap
  exact not_hasCoveringExponent_gridUnion ((K : ℝ≥0∞) ^ (1 : ℝ) * c)
    (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.coe_ne_top) hc) hmap

/-- Zero project Hausdorff measure of a countable set, in positive dimension. -/
theorem H_eq_zero_of_countable {n d : ℕ} {A : Set (Space n)} (hd : 0 < d)
    (hA : A.Countable) : H n d A = 0 := by
  rw [H_apply]
  have hA' : (WithLp.toLp 2 '' A : Set (EuclideanSpace ℝ (Fin n))).Countable := hA.image _
  letI := MeasureTheory.Measure.nullSingletonClass_hausdorff
    (EuclideanSpace ℝ (Fin n)) (d := (d : ℝ)) (by exact_mod_cast hd)
  have hz : μH[(d : ℝ)] (WithLp.toLp 2 '' A : Set (EuclideanSpace ℝ (Fin n))) = 0 :=
    hA'.measure_zero _
  simp [MeasureTheory.Measure.euclideanHausdorffMeasure_def, hz]

lemma H_gridUnion_eq_zero : H 2 1 gridUnion = 0 :=
  H_eq_zero_of_countable (by norm_num) countable_gridUnion

theorem exists_bounded_H_zero_no_coveringExponent :
    ∃ A : Set (Space 2), Bornology.IsBounded A ∧ H 2 1 A = 0 ∧
      ∀ c : ℝ≥0∞, c ≠ ⊤ → ¬ Metric.HasCoveringExponent
        (WithLp.toLp 2 '' A : Set (EuclideanSpace ℝ (Fin 2))) c 1 :=
  ⟨gridUnion, isBounded_gridUnion, H_gridUnion_eq_zero, not_hasCoveringExponent_toLp_gridUnion⟩

theorem exists_bounded_hausdorffMeasure_zero_no_coveringExponent :
    ∃ A : Set (Space 2), Bornology.IsBounded A ∧ μH[(1 : ℝ)] A = 0 ∧
      ∀ c : ℝ≥0∞, c ≠ ⊤ → ¬ Metric.HasCoveringExponent A c 1 :=
  ⟨gridUnion, isBounded_gridUnion, hausdorffMeasure_gridUnion_eq_zero,
    not_hasCoveringExponent_gridUnion⟩

#print axioms CountingOMinimal.EntropyObstruction.not_hasCoveringExponent_toLp_gridUnion
#print axioms CountingOMinimal.EntropyObstruction.exists_bounded_H_zero_no_coveringExponent
#print axioms CountingOMinimal.EntropyObstruction.not_hasCoveringExponent_gridUnion
#print axioms CountingOMinimal.EntropyObstruction.exists_bounded_hausdorffMeasure_zero_no_coveringExponent

end
end CountingOMinimal.EntropyObstruction
