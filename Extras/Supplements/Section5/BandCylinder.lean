/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: the cylinder theorem, and the band case in arbitrary codimension

Paper context: §5, Proposition 5.6.

**The cylinder theorem.**  `hausdorffMeasure_prod_Icc_ne_top_nat`: for a set `A` in *any* metric space
with `μH[d] A ≠ ⊤` and any interval `[a,b]`, the product `A × [a,b]` has `μH[d+1] ≠ ⊤`.  Proved with
the covering characterisation (minimal covers of `A` at scale `r`, the interval cut into `r`-pieces),
so it does not need any product/Fubini theorem for Hausdorff measure — and in particular it is the
*correct* form of the "product" idea, with the extra dimension paid for by the interval factor.
`product_hausdorffMeasure_ne_top_of_H` converts the paper's `H n d` into `μH[d]` on `Space n`, and
`prodRealIsometry_image_prod_eq_verticalCylinder`, `H_verticalCylinder_ne_top_nat`,
`H_ne_top_of_bounded_subset_verticalCylinder_nat` are the cylinder forms.

**The band induction step.**  `H_ereBand_cell_ne_top_of_cellMeasureFiniteAt_nat`: if every bounded
`d`-cell has finite `H^d`, `X` is a `d`-index cell and `F < G` are `EReal` endpoints with bounded
band, then the band over `X` has finite `H^{d+1}` — in *any* ambient dimension.  So the `ivl` case of
`(T)` at `d+1` follows from `(T)` at `d`.  (An independent route to the same conclusion is
`Section5/GraphOnlyReduction.lean`, where bands are shown to be graphs up to a coordinate permutation;
both are kept.)

What remains is the graph case `(G)` at codimension `> 1`.

Provenance: swarm `smxg3lrvs`, member m1; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import Extras.Supplements.Section5.MonotoneGraphFiniteness
import Extras.Supplements.Section5.BandGraphCover
import CountingOMinimal.Section5.GeneralDimAssembly
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

namespace CountingOMinimal

open MeasureTheory Set Function Filter Metric
open scoped ENNReal NNReal MeasureTheory Topology BigOperators

noncomputable section

/-- At each positive diameter scale, a strict upper bound for Hausdorff measure
is realized by a countable cover. -/
lemma exists_cover_of_hausdorffMeasure_lt_nat
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {d : ℕ} (hd : 0 < d) {A : Set X} {C : ℝ≥0∞}
    (hC : μH[(d : ℝ)] A < C) {r : ℝ≥0∞} (hr : 0 < r) :
    ∃ t : ℕ → Set X, A ⊆ ⋃ n, t n ∧ (∀ n, ediam (t n) ≤ r) ∧
      ∑' n, ediam (t n) ^ (d : ℝ) < C := by
  rw [Measure.hausdorffMeasure_apply] at hC
  have h := ((le_iSup (fun _ : 0 < r =>
        ⨅ (t : ℕ → Set X) (_ : A ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ r),
          ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (d : ℝ)) hr).trans
    (le_iSup (fun r : ℝ≥0∞ =>
      ⨆ (_ : 0 < r),
        ⨅ (t : ℕ → Set X) (_ : A ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ r),
          ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (d : ℝ)) r)).trans_lt hC
  obtain ⟨t, h⟩ := iInf_lt_iff.mp h
  obtain ⟨hAt, h⟩ := iInf_lt_iff.mp h
  obtain ⟨htr, ht⟩ := iInf_lt_iff.mp h
  refine ⟨t, hAt, htr, ?_⟩
  have heq : (∑' n, ediam (t n) ^ (d : ℝ)) =
      ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (d : ℝ) := by
    apply tsum_congr
    intro n
    by_cases hn : (t n).Nonempty
    · simp [hn]
    · rw [Set.not_nonempty_iff_eq_empty.mp hn]
      simp [hd.ne']
  rw [heq]
  exact ht

/-- A cover of `[a,b]` by steps of real length `q`.
The extra interval makes the cover work also when `a = b`. -/

lemma mem_cylinderIntervals {a b q t : ℝ} (hq : 0 < q) (hab : a ≤ b)
    (ht : t ∈ Set.Icc a b) :
    ∃ j : Fin (Nat.ceil ((b - a) / q) + 1), t ∈ Set.Icc
      (a + j.1 * q) (min b (a + (j.1 + 1) * q)) := by
  let k := Nat.floor ((t - a) / q)
  have ht0 : 0 ≤ (t - a) / q := div_nonneg (sub_nonneg.mpr ht.1) hq.le
  have hkN : k < Nat.ceil ((b - a) / q) + 1 := by
    apply Nat.lt_succ_of_le
    calc
      k ≤ Nat.ceil ((t - a) / q) := Nat.floor_le_ceil _
      _ ≤ Nat.ceil ((b - a) / q) := Nat.ceil_le_ceil
        ((div_le_div_iff_of_pos_right hq).mpr (sub_le_sub_right ht.2 a))
  let j : Fin (Nat.ceil ((b - a) / q) + 1) := ⟨k, hkN⟩
  refine ⟨j, ?_, ?_⟩
  · have h := Nat.floor_le ht0
    change (k : ℝ) ≤ (t - a) / q at h
    have h' := (le_div_iff₀ hq).mp h
    dsimp [j]
    nlinarith
  · apply le_min ht.2
    have h := Nat.lt_floor_add_one ((t - a) / q)
    change (t - a) / q < (k : ℝ) + 1 at h
    have h' := (div_lt_iff₀ hq).mp h
    dsimp [j]
    nlinarith

lemma ediam_cylinderIntervals_le {a b q : ℝ} (hq : 0 < q)
    (j : Fin (Nat.ceil ((b - a) / q) + 1)) :
    ediam (Set.Icc (a + j.1 * q) (min b (a + (j.1 + 1) * q))) ≤ ENNReal.ofReal q := by
  rw [Real.ediam_Icc]
  apply ENNReal.ofReal_le_ofReal
  have hj : a + j.1 * q ≤ a + (j.1 + 1) * q := by
    have hq' := hq.le
    nlinarith
  rcases le_total (a + j.1 * q) b with hjb | hbj
  · by_cases hb : b ≤ a + (j.1 + 1) * q
    · rw [min_eq_left hb]
      have hlen : b - (a + j.1 * q) ≤ q := by
        by_contra! hbad
        nlinarith
      exact hlen
    · rw [min_eq_right (le_of_not_ge hb)]
      nlinarith
  · have hempty : min b (a + (j.1 + 1) * q) ≤ a + j.1 * q := by
      exact le_trans (min_le_left _ _) hbj
    exact (sub_nonpos.mpr hempty).trans hq.le

end

end CountingOMinimal

namespace CountingOMinimal

open MeasureTheory Set Function Filter Metric
open scoped ENNReal NNReal MeasureTheory Topology BigOperators

noncomputable section

/-- Lift a bounded-cost base cover to a cover of an interval cylinder.
The geometric perturbation `δ n` makes every vertical step positive. -/
lemma exists_cylinder_cover_of_nat
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {d : ℕ} (hd : 0 < d) {A : Set X} {a b r : ℝ} (hab : a ≤ b)
    (hr : 0 < r) (hr1 : r ≤ 1) {C : ℝ≥0∞} (t : ℕ → Set X)
    (hAt : A ⊆ ⋃ n, t n) (htr : ∀ n, ediam (t n) ≤ ENNReal.ofReal (r / 8))
    (htcost : ∑' n, ediam (t n) ^ (d : ℝ) ≤ C) :
    ∃ (K : ℕ → ℕ) (T : (Σ n, Fin (K n)) → Set (X × ℝ)),
      A ×ˢ Set.Icc a b ⊆ ⋃ z, T z ∧ (∀ z, ediam (T z) ≤ ENNReal.ofReal r) ∧
      ∑' z, ediam (T z) ^ ((d + 1 : ℕ) : ℝ) ≤
        ((ENNReal.ofReal (b - a) + 2) * (4 : ℝ≥0∞) ^ (d : ℝ)) * (C + 2) := by
  classical
  let δ : ℕ → ℝ := fun n => r / 8 * (1 / 2 : ℝ) ^ n
  let ρ : ℕ → ℝ := fun n => (ediam (t n)).toReal
  let q : ℕ → ℝ := fun n => 2 * (ρ n + δ n)
  let K : ℕ → ℕ := fun n => Nat.ceil ((b - a) / q n) + 1
  let U : ℕ → Set X := fun n => if hn : (t n).Nonempty then
    Metric.closedEBall hn.some (ENNReal.ofReal (ρ n + δ n)) else ∅
  let T : (Σ n, Fin (K n)) → Set (X × ℝ) := fun z =>
    U z.1 ×ˢ Set.Icc (a + z.2.1 * q z.1)
      (min b (a + (z.2.1 + 1) * q z.1))
  have hδpos (n : ℕ) : 0 < δ n := by
    dsimp [δ]
    positivity
  have hρ0 (n : ℕ) : 0 ≤ ρ n := ENNReal.toReal_nonneg
  have hqpos (n : ℕ) : 0 < q n := by
    dsimp [q]
    positivity
  have hfin (n : ℕ) : ediam (t n) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (htr n)
  have hρ_eq (n : ℕ) : ENNReal.ofReal (ρ n) = ediam (t n) := by
    exact ENNReal.ofReal_toReal (hfin n)
  have hρle (n : ℕ) : ρ n ≤ r / 8 := by
    have h := (ENNReal.toReal_le_toReal (hfin n) ENNReal.ofReal_ne_top).mpr (htr n)
    simpa only [ρ, ENNReal.toReal_ofReal (by positivity : 0 ≤ r / 8)] using h
  have hδle (n : ℕ) : δ n ≤ r / 8 := by
    dsimp [δ]
    have hp : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ r / 8)]
  have hqle (n : ℕ) : q n ≤ r / 2 := by
    dsimp [q]
    nlinarith [hρle n, hδle n]
  have hqr (n : ℕ) : ENNReal.ofReal (q n) ≤ ENNReal.ofReal r := by
    apply ENNReal.ofReal_le_ofReal
    nlinarith [hqle n]
  have hq_eq (n : ℕ) : ENNReal.ofReal (q n) =
      2 * (ediam (t n) + ENNReal.ofReal (δ n)) := by
    rw [show q n = 2 * (ρ n + δ n) from rfl]
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_add (hρ0 n) (hδpos n).le, hρ_eq]
    norm_num
  have htU (n : ℕ) : t n ⊆ U n := by
    intro x hx
    by_cases hn : (t n).Nonempty
    · simp only [U, dif_pos hn]
      change edist x hn.some ≤ ENNReal.ofReal (ρ n + δ n)
      have hx' : edist x hn.some ≤ ediam (t n) :=
        Metric.ediam_le_iff.mp le_rfl x hx hn.some hn.some_mem
      apply hx'.trans
      rw [ENNReal.ofReal_add (hρ0 n) (hδpos n).le, hρ_eq]
      exact le_add_right le_rfl
    · rw [Set.not_nonempty_iff_eq_empty.mp hn] at hx
      exact hx.elim
  have hUdiam (n : ℕ) : ediam (U n) ≤ ENNReal.ofReal (q n) := by
    by_cases hn : (t n).Nonempty
    · simp only [U, dif_pos hn]
      apply Metric.ediam_closedEBall_le.trans
      rw [show q n = 2 * (ρ n + δ n) from rfl,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    · simp [U, hn]
  have hcover : A ×ˢ Set.Icc a b ⊆ ⋃ z, T z := by
    rintro ⟨x, s⟩ ⟨hxA, hs⟩
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp (hAt hxA)
    obtain ⟨j, hsj⟩ := mem_cylinderIntervals (hqpos n) hab hs
    let z : Σ n, Fin (K n) := ⟨n, j⟩
    apply Set.mem_iUnion.mpr
    refine ⟨z, htU n hxn, hsj⟩
  have hdiamq : ∀ z, ediam (T z) ≤ ENNReal.ofReal (q z.1) := by
    rintro ⟨n, j⟩
    apply Metric.ediam_le_iff.mpr
    rintro ⟨x, s⟩ ⟨hxU, hsI⟩ ⟨y, v⟩ ⟨hyU, hvI⟩
    rw [Prod.edist_eq]
    apply max_le
    · exact (Metric.ediam_le_iff.mp (hUdiam n) x hxU y hyU)
    · have hj := ediam_cylinderIntervals_le (a := a) (b := b) (hqpos n) j
      exact Metric.ediam_le_iff.mp hj s hsI v hvI
  have hdiam : ∀ z, ediam (T z) ≤ ENNReal.ofReal r := fun z =>
    (hdiamq z).trans (hqr z.1)
  have hKreal (n : ℕ) : (K n : ℝ) ≤ (b - a) / q n + 2 := by
    have hnonneg : 0 ≤ (b - a) / q n := div_nonneg (sub_nonneg.mpr hab) (hqpos n).le
    have h := Nat.ceil_lt_add_one hnonneg
    dsimp [K]
    push_cast
    linarith
  have hpieceReal (n : ℕ) : (K n : ℝ) * q n ^ (d + 1) ≤
      (b - a + 2 * q n) * q n ^ d := by
    calc
      (K n : ℝ) * q n ^ (d + 1) ≤ ((b - a) / q n + 2) * q n ^ (d + 1) :=
        mul_le_mul_of_nonneg_right (hKreal n) (by positivity)
      _ = (b - a + 2 * q n) * q n ^ d := by
        rw [pow_succ]
        field_simp [(hqpos n).ne']
        <;> ring
  have hpiece (n : ℕ) :
      (∑' j : Fin (K n), ediam (T ⟨n, j⟩) ^ ((d + 1 : ℕ) : ℝ)) ≤
        ((ENNReal.ofReal (b - a) + 2) * (4 : ℝ≥0∞) ^ (d : ℝ)) *
          (ediam (t n) ^ (d : ℝ) + ENNReal.ofReal (δ n) ^ (d : ℝ)) := by
    have hcost0 :
        (∑' j : Fin (K n), ediam (T ⟨n, j⟩) ^ ((d + 1 : ℕ) : ℝ)) ≤
          (K n : ℝ≥0∞) * ENNReal.ofReal (q n) ^ ((d + 1 : ℕ) : ℝ) := by
      rw [tsum_fintype]
      calc
        ∑ j : Fin (K n), ediam (T ⟨n, j⟩) ^ ((d + 1 : ℕ) : ℝ) ≤
            ∑ _j : Fin (K n), ENNReal.ofReal (q n) ^ ((d + 1 : ℕ) : ℝ) := by
          apply Finset.sum_le_sum
          intro j _
          exact ENNReal.rpow_le_rpow (hdiamq ⟨n, j⟩) (by positivity)
        _ = (K n : ℝ≥0∞) * ENNReal.ofReal (q n) ^ ((d + 1 : ℕ) : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hreal0 : (K n : ℝ≥0∞) * ENNReal.ofReal (q n) ^ ((d + 1 : ℕ) : ℝ) =
        ENNReal.ofReal ((K n : ℝ) * q n ^ (d + 1)) := by
      rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (K n : ℝ)),
        ENNReal.ofReal_pow (hqpos n).le]
      simp only [ENNReal.ofReal_natCast, ENNReal.rpow_natCast]
    have hreal1 : ENNReal.ofReal ((b - a + 2 * q n) * q n ^ d) =
        (ENNReal.ofReal (b - a) + 2 * ENNReal.ofReal (q n)) *
          ENNReal.ofReal (q n) ^ (d : ℝ) := by
      rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ b - a + 2 * q n),
        ENNReal.ofReal_add (sub_nonneg.mpr hab) (by positivity : (0 : ℝ) ≤ 2 * q n),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_pow (hqpos n).le]
      simp only [ENNReal.ofReal_ofNat, ENNReal.rpow_natCast]
    have hq1 : ENNReal.ofReal (q n) ≤ 1 := by
      apply (hqr n).trans
      simpa using ENNReal.ofReal_le_ofReal hr1
    have hpow : ENNReal.ofReal (q n) ^ (d : ℝ) ≤
        (4 : ℝ≥0∞) ^ (d : ℝ) *
          (ediam (t n) ^ (d : ℝ) + ENNReal.ofReal (δ n) ^ (d : ℝ)) := by
      rw [hq_eq, ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ d)]
      calc
        (2 : ℝ≥0∞) ^ (d : ℝ) *
            (ediam (t n) + ENNReal.ofReal (δ n)) ^ (d : ℝ) ≤
            (2 : ℝ≥0∞) ^ (d : ℝ) * ((2 : ℝ≥0∞) ^ (d : ℝ) *
              (ediam (t n) ^ (d : ℝ) + ENNReal.ofReal (δ n) ^ (d : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _
              (by positivity : (0 : ℝ) ≤ d)) bot_le
        _ = (4 : ℝ≥0∞) ^ (d : ℝ) *
            (ediam (t n) ^ (d : ℝ) + ENNReal.ofReal (δ n) ^ (d : ℝ)) := by
          rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ d)]
          ac_rfl
    calc
      (∑' j : Fin (K n), ediam (T ⟨n, j⟩) ^ ((d + 1 : ℕ) : ℝ)) ≤
          (K n : ℝ≥0∞) * ENNReal.ofReal (q n) ^ ((d + 1 : ℕ) : ℝ) := hcost0
      _ = ENNReal.ofReal ((K n : ℝ) * q n ^ (d + 1)) := hreal0
      _ ≤ ENNReal.ofReal ((b - a + 2 * q n) * q n ^ d) :=
        ENNReal.ofReal_le_ofReal (hpieceReal n)
      _ = (ENNReal.ofReal (b - a) + 2 * ENNReal.ofReal (q n)) *
          ENNReal.ofReal (q n) ^ (d : ℝ) := hreal1
      _ ≤ (ENNReal.ofReal (b - a) + 2) *
          ((4 : ℝ≥0∞) ^ (d : ℝ) *
            (ediam (t n) ^ (d : ℝ) + ENNReal.ofReal (δ n) ^ (d : ℝ))) := by
        gcongr
        · have h2q : 2 * ENNReal.ofReal (q n) ≤ 2 := by
            calc
              2 * ENNReal.ofReal (q n) ≤ 2 * 1 :=
                mul_le_mul_of_nonneg_left hq1 (by norm_num)
              _ = 2 := mul_one _
          exact h2q
      _ = ((ENNReal.ofReal (b - a) + 2) * (4 : ℝ≥0∞) ^ (d : ℝ)) *
          (ediam (t n) ^ (d : ℝ) + ENNReal.ofReal (δ n) ^ (d : ℝ)) := by
        rw [mul_assoc]
  have hextra : (∑' n, ENNReal.ofReal (δ n) ^ (d : ℝ)) ≤ 2 := by
    have hterm (n : ℕ) : ENNReal.ofReal (δ n) ^ (d : ℝ) ≤
        ENNReal.ofReal (r / 8) ^ (d : ℝ) * (2 : ℝ≥0∞)⁻¹ ^ n := by
      have hx : (2 : ℝ≥0∞)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
        norm_num
      calc
        ENNReal.ofReal (δ n) ^ (d : ℝ) =
            (ENNReal.ofReal (r / 8) * (2 : ℝ≥0∞)⁻¹ ^ n) ^ (d : ℝ) := by
          dsimp [δ]
          rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ r / 8),
            ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2), hhalf]
        _ = ENNReal.ofReal (r / 8) ^ (d : ℝ) *
            ((2 : ℝ≥0∞)⁻¹ ^ n) ^ (d : ℝ) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
        _ ≤ ENNReal.ofReal (r / 8) ^ (d : ℝ) * (2 : ℝ≥0∞)⁻¹ ^ n := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [ENNReal.rpow_natCast]
          exact pow_le_of_le_one (by positivity) hx hd.ne'
    calc
      (∑' n, ENNReal.ofReal (δ n) ^ (d : ℝ)) ≤
          ∑' n, ENNReal.ofReal (r / 8) ^ (d : ℝ) * (2 : ℝ≥0∞)⁻¹ ^ n := by
        exact ENNReal.tsum_le_tsum hterm
      _ = ENNReal.ofReal (r / 8) ^ (d : ℝ) * 2 := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
      _ ≤ 2 := by
        have hc : ENNReal.ofReal (r / 8) ^ (d : ℝ) ≤ 1 := by
          apply ENNReal.rpow_le_one _ (by positivity)
          simpa using ENNReal.ofReal_le_ofReal (show r / 8 ≤ 1 by linarith)
        calc
          ENNReal.ofReal (r / 8) ^ (d : ℝ) * 2 ≤ 1 * 2 := by gcongr
          _ = 2 := one_mul _
  refine ⟨K, T, hcover, hdiam, ?_⟩
  rw [tsum_sigma' (fun z => ediam (T z) ^ ((d + 1 : ℕ) : ℝ))]
  calc
    (∑' (n : ℕ) (j : Fin (K n)), ediam (T ⟨n, j⟩) ^ ((d + 1 : ℕ) : ℝ)) ≤
        ∑' n, ((ENNReal.ofReal (b - a) + 2) * (4 : ℝ≥0∞) ^ (d : ℝ)) *
          (ediam (t n) ^ (d : ℝ) + ENNReal.ofReal (δ n) ^ (d : ℝ)) :=
      ENNReal.tsum_le_tsum hpiece
    _ = ((ENNReal.ofReal (b - a) + 2) * (4 : ℝ≥0∞) ^ (d : ℝ)) *
        ((∑' n, ediam (t n) ^ (d : ℝ)) + ∑' n, ENNReal.ofReal (δ n) ^ (d : ℝ)) := by
      simp_rw [mul_add]
      rw [ENNReal.tsum_add, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    _ ≤ ((ENNReal.ofReal (b - a) + 2) * (4 : ℝ≥0∞) ^ (d : ℝ)) * (C + 2) := by
      gcongr

end

end CountingOMinimal

namespace CountingOMinimal

open MeasureTheory Set Function Filter Metric
open scoped ENNReal NNReal MeasureTheory Topology BigOperators

noncomputable section

/-- Finite `d`-dimensional Hausdorff measure propagates from an arbitrary set
in a metric space to its product with a compact real interval, in dimension
`d + 1`, for positive natural `d`. No measurability of the set is assumed. -/
theorem hausdorffMeasure_prod_Icc_ne_top_nat
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {d : ℕ} (hd : 0 < d) {A : Set X}
    (hA : μH[(d : ℝ)] A ≠ ⊤) {a b : ℝ} (hab : a ≤ b) :
    μH[((d + 1 : ℕ) : ℝ)] (A ×ˢ Set.Icc a b) ≠ ⊤ := by
  classical
  let r : ℕ → ℝ := fun N => 1 / (((N + 1 : ℕ) : ℝ))
  have hrpos (N : ℕ) : 0 < r N := by dsimp [r]; positivity
  have hrle (N : ℕ) : r N ≤ 1 := by
    dsimp [r]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ))).mpr
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    norm_num
  have hr : Tendsto (fun N => ENNReal.ofReal (r N)) atTop (𝓝 0) := by
    have heq : (fun N => ENNReal.ofReal (r N)) =
        fun N : ℕ => (((N + 1 : ℕ) : ℝ≥0∞))⁻¹ := by
      funext N
      dsimp [r]
      rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
      norm_num [ENNReal.ofReal_add, Nat.cast_add, Nat.cast_one]
    rw [heq]
    exact ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  let C₀ : ℝ≥0∞ := μH[(d : ℝ)] A + 1
  have hC₀ : μH[(d : ℝ)] A < C₀ := ENNReal.lt_add_right hA one_ne_zero
  have hC₀top : C₀ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hA, ENNReal.one_ne_top⟩
  have hbase (N : ℕ) := exists_cover_of_hausdorffMeasure_lt_nat hd hC₀
    (r := ENNReal.ofReal (r N / 8)) (by positivity)
  let t : ℕ → ℕ → Set X := fun N => Classical.choose (hbase N)
  have ht (N : ℕ) := Classical.choose_spec (hbase N)
  have hcyl (N : ℕ) := exists_cylinder_cover_of_nat (A := A) hd hab (hrpos N)
    (hrle N) (t N) (ht N).1 (ht N).2.1 (ht N).2.2.le
  let K : ℕ → ℕ → ℕ := fun N => Classical.choose (hcyl N)
  let T : ∀ N, (Σ n, Fin (K N n)) → Set (X × ℝ) := fun N =>
    Classical.choose (Classical.choose_spec (hcyl N))
  have hT (N : ℕ) := Classical.choose_spec (Classical.choose_spec (hcyl N))
  let D : ℝ≥0∞ := (ENNReal.ofReal (b - a) + 2) * (4 : ℝ≥0∞) ^ (d : ℝ)
  have hDtop : D ≠ ⊤ := by
    apply ENNReal.mul_ne_top
    · exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, by norm_num⟩
    · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num)
  have hBtop : D * (C₀ + 2) ≠ ⊤ :=
    ENNReal.mul_ne_top hDtop (ENNReal.add_ne_top.mpr ⟨hC₀top, by norm_num⟩)
  apply ne_top_of_le_ne_top hBtop
  calc
    μH[((d + 1 : ℕ) : ℝ)] (A ×ˢ Set.Icc a b) ≤
        liminf (fun N => ∑' z, ediam (T N z) ^ ((d + 1 : ℕ) : ℝ)) atTop :=
      Measure.hausdorffMeasure_le_liminf_tsum _ _ _ hr T
        (Eventually.of_forall fun N z => (hT N).2.1 z)
        (Eventually.of_forall fun N => (hT N).1)
    _ ≤ D * (C₀ + 2) :=
      liminf_le_of_frequently_le' (Eventually.of_forall fun N => (hT N).2.2).frequently

end

end CountingOMinimal

#print axioms CountingOMinimal.exists_cover_of_hausdorffMeasure_lt_nat
#print axioms CountingOMinimal.mem_cylinderIntervals
#print axioms CountingOMinimal.ediam_cylinderIntervals_le
#print axioms CountingOMinimal.exists_cylinder_cover_of_nat
#print axioms CountingOMinimal.hausdorffMeasure_prod_Icc_ne_top_nat

namespace CountingOMinimal

open MeasureTheory Set Function Filter Metric
open scoped ENNReal NNReal MeasureTheory Topology BigOperators

noncomputable section

/-- The reverse norm-equivalence transport from the repository's normalized
Euclidean `H` to Hausdorff measure in the product (`sup`) metric. -/
theorem product_hausdorffMeasure_ne_top_of_H {n d : ℕ} {A : Set (Space n)}
    (hA : H n d A ≠ ⊤) : (μH[(d : ℝ)] : Measure (Space n)) A ≠ ⊤ := by
  let eCod := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  let AE : Set (EuclideanSpace ℝ (Fin n)) := WithLp.toLp 2 '' A
  have hnorm : (μH[(d : ℝ)] : Measure (EuclideanSpace ℝ (Fin n))) AE ≠ ⊤ := by
    rw [H_apply, Measure.euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def] at hA
    intro htop
    apply hA
    exact ENNReal.mul_eq_top.mpr (Or.inl
      ⟨by exact_mod_cast Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero d, htop⟩)
  have hle := eCod.lipschitzWith.hausdorffMeasure_image_le
    (d := (d : ℝ)) (by positivity) AE
  have hAE : eCod '' AE = A := by
    change eCod '' (eCod.symm '' A) = A
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa using hz
    · intro hx
      refine ⟨eCod.symm x, ⟨x, hx, rfl⟩, by simp⟩
  rw [← hAE]
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by exact ENNReal.coe_ne_top)) hnorm)
    hle

/-- A cylinder in the `init`/`lastCoord` coordinates. -/
def verticalCylinder {m : ℕ} (A : Set (Space m)) (J : Set ℝ) : Set (Space (m + 1)) :=
  {p | init p ∈ A ∧ lastCoord p ∈ J}

lemma prodRealIsometry_image_prod_eq_verticalCylinder {m : ℕ}
    (A : Set (Space m)) (J : Set ℝ) :
    MonotoneGraph.prodRealIsometry m '' (A ×ˢ J) = verticalCylinder A J := by
  ext p
  constructor
  · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    exact ⟨by simp [MonotoneGraph.prodRealIsometry_apply, verticalCylinder, hx],
      by simp [MonotoneGraph.prodRealIsometry_apply, verticalCylinder, ht]⟩
  · intro hp
    refine ⟨(init p, lastCoord p), ⟨hp.1, hp.2⟩, ?_⟩
    rw [MonotoneGraph.prodRealIsometry_apply, snocPt_init_lastCoord]

/-- Exact-dimensional finiteness of a cylinder over a set with finite `H^d`. -/
theorem H_verticalCylinder_ne_top_nat {m d : ℕ} (hd : 0 < d)
    {A : Set (Space m)} (hA : H m d A ≠ ⊤) {a b : ℝ} (hab : a ≤ b) :
    H (m + 1) (d + 1) (verticalCylinder A (Set.Icc a b)) ≠ ⊤ := by
  apply GeneralMonotoneGrid.H_ne_top_of_product_hausdorffMeasure_ne_top
  rw [← prodRealIsometry_image_prod_eq_verticalCylinder,
    (MonotoneGraph.prodRealIsometry m).hausdorffMeasure_image]
  exact hausdorffMeasure_prod_Icc_ne_top_nat hd (product_hausdorffMeasure_ne_top_of_H hA) hab

/-- Finiteness is inherited by any bounded set whose projection to the first
coordinates is contained in a set of finite exact-dimensional measure. -/
theorem H_ne_top_of_bounded_subset_verticalCylinder_nat {m d : ℕ} (hd : 0 < d)
    {A : Set (Space m)} (hA : H m d A ≠ ⊤) {B : Set (Space (m + 1))}
    (hB : Bornology.IsBounded B) (hBA : ∀ p ∈ B, init p ∈ A) :
    H (m + 1) (d + 1) B ≠ ⊤ := by
  have hJ : Bornology.IsBounded (lastCoord '' B) := lipschitzWith_lastCoord.isBounded_image hB
  obtain ⟨a, ha⟩ := hJ.bddBelow
  obtain ⟨b, hb⟩ := hJ.bddAbove
  let a₀ := min (a - 1) (b - 1)
  let b₀ := max (a + 1) (b + 1)
  have hab : a₀ ≤ b₀ := by
    dsimp [a₀, b₀]
    exact (min_le_left _ _).trans ((by linarith : a - 1 ≤ a + 1).trans (le_max_left _ _))
  have hcyl := H_verticalCylinder_ne_top_nat hd hA hab
  apply ne_top_of_le_ne_top hcyl (measure_mono ?_)
  intro p hp
  refine ⟨hBA p hp, ?_⟩
  have ha' : a ≤ lastCoord p := ha ⟨p, hp, rfl⟩
  have hb' : lastCoord p ≤ b := hb ⟨p, hp, rfl⟩
  have hamin : a₀ ≤ a := (min_le_left _ _).trans (by linarith)
  have hbmax : b ≤ b₀ := (by linarith : b ≤ b + 1).trans (le_max_right _ _)
  exact ⟨hamin.trans ha', hb'.trans hbmax⟩

end

end CountingOMinimal

#print axioms CountingOMinimal.product_hausdorffMeasure_ne_top_of_H
#print axioms CountingOMinimal.prodRealIsometry_image_prod_eq_verticalCylinder
#print axioms CountingOMinimal.H_verticalCylinder_ne_top_nat
#print axioms CountingOMinimal.H_ne_top_of_bounded_subset_verticalCylinder_nat

namespace CountingOMinimal

open MeasureTheory Set Function Filter Metric
open scoped ENNReal NNReal MeasureTheory Topology BigOperators

noncomputable section

/-- Band step in arbitrary ambient codimension: finite exact-dimensional
measure of the base implies finite measure of every bounded band over it.
Endpoint regularity and definability are unnecessary at this stage. -/
theorem H_ereBand_ne_top_of_base_nat {m d : ℕ} (hd : 0 < d)
    {X : Set (Space m)} (hX : H m d X ≠ ⊤) {F G : Space m → EReal}
    (hbdd : Bornology.IsBounded (Ruled.ereBand X F G)) :
    H (m + 1) (d + 1) (Ruled.ereBand X F G) ≠ ⊤ :=
  H_ne_top_of_bounded_subset_verticalCylinder_nat hd hX hbdd (fun _ hp => hp.1)

/-- **General band induction step.**  If exact-dimensional cell finiteness is
known at `d > 0`, then every bounded `EReal` band over a definable set of
geometric dimension `d`, in arbitrary ambient dimension, has finite `H^(d+1)`.
This is precisely `(B_{d+1})` in the form used by the dimension induction. -/
theorem H_ereBand_ne_top_of_cellMeasureFiniteAt_nat
    (S : OMinStructure) {d : ℕ} (hd : 0 < d)
    (hfinite : BoundedCellMeasureFiniteAt S d) {m : ℕ} {X : Set (Space m)}
    (hXdef : S.IsDefinable m X) (hXdim : dim S m X = (d : WithBot ℕ))
    {F G : Space m → EReal} (hFG : ∀ x ∈ X, F x < G x)
    (hbdd : Bornology.IsBounded (Ruled.ereBand X F G)) :
    H (m + 1) (d + 1) (Ruled.ereBand X F G) ≠ ⊤ := by
  have hXbdd : Bornology.IsBounded X :=
    MCellBand.isBounded_base_of_bounded_ereBand hFG hbdd
  have hXfin : H m d X ≠ ⊤ :=
    (boundedCellMeasureFiniteAt_iff S d).mp hfinite hXdef hXbdd hXdim
  exact H_ereBand_ne_top_of_base_nat hd hXfin hbdd

end

end CountingOMinimal

#print axioms CountingOMinimal.H_ereBand_ne_top_of_base_nat
#print axioms CountingOMinimal.H_ereBand_ne_top_of_cellMeasureFiniteAt_nat

namespace CountingOMinimal

open MeasureTheory Set Function Filter Metric
open scoped ENNReal NNReal MeasureTheory Topology BigOperators

noncomputable section

/-- Cell-specialized form of the general band induction step. -/
theorem H_ereBand_cell_ne_top_of_cellMeasureFiniteAt_nat
    (S : OMinStructure) {d : ℕ} (hd : 0 < d)
    (hfinite : BoundedCellMeasureFiniteAt S d) {m : ℕ} {X : Set (Space m)}
    (hX : IsCell S m X d) {F G : Space m → EReal} (hFG : ∀ x ∈ X, F x < G x)
    (hbdd : Bornology.IsBounded (Ruled.ereBand X F G)) :
    H (m + 1) (d + 1) (Ruled.ereBand X F G) ≠ ⊤ :=
  H_ereBand_ne_top_of_cellMeasureFiniteAt_nat S hd hfinite
    (IsCell.definable S hX) (dim_cell hX) hFG hbdd

end

end CountingOMinimal

#print axioms CountingOMinimal.H_ereBand_cell_ne_top_of_cellMeasureFiniteAt_nat
