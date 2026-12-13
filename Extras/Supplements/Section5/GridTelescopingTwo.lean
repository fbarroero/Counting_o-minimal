/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: the two-dimensional grid telescoping, and a refutation of the naive claim

Paper context: §5, Proposition 5.6, route (a).  The `d = 2` instance of the grid argument, kept
separately because it contains the counterexample to the estimate the coordinator proposed:

* `unweighted_telescoping_claim_false` — the *unweighted* bound `Σ_Q δ_Q ≤ 2^d(2M)` (independent of
  the grid size `N`) is **false**: `f(i,j) = (i+j)/2` on a `9×9` grid is separately increasing with
  total oscillation `81 > 72`;
* `weighted_totalOsc_le` — the correct form, `N^{-(d-1)} Σ δ_Q ≤ 2dM`;
* `H_two_monotone_graph_ne_top`, `hausdorffMeasure_two_monotone_graph_le` — the `d = 2` graph
  finiteness theorem with the quantitative product-metric bound, plus the explicit cover
  (`graph_subset_iUnion_coverBox`, `coverCost_le`, `ediam_coverBox_le`).

Superseded in generality by `Extras/Supplements/Section5/MonotoneGraphFiniteness.lean`; kept for the refutation and the
explicit two-dimensional cover.

Provenance: swarm `smxg1v05h`, member m1; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.Measure
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace CountingOMinimal.MonotoneGrid

noncomputable section

/-- Diagonal oscillation across the `(i,j)` cell of a grid with `N` cells in
each direction. For a function separately nondecreasing in the two variables,
this is the difference between its supremum and infimum on that cell. -/
def cellOsc (f : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  f (i + 1) (j + 1) - f i j

/-- The finite unweighted oscillation sum appearing in the proposed route (a). -/
def totalOsc (N : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ range N, ∑ j ∈ range N, cellOsc f i j

/-- The `d = 2` unweighted oscillation estimate proposed in route (a), with the
bound `2^d * (2 * M)` written as `8 * M`. -/
def UnweightedTelescopingClaim : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℕ → ℝ) (M : ℝ),
    (∀ i j, f i j ≤ f (i + 1) j) →
    (∀ i j, f i j ≤ f i (j + 1)) →
    (∀ i ≤ N, ∀ j ≤ N, |f i j| ≤ M) →
    totalOsc N f ≤ 8 * M

/-- A machine-checked counterexample to the unweighted `d = 2` claim.
For `f i j = (i+j)/2` and `N = 9`, every cell oscillation is `1`, hence the sum
is `81`, while `8 * M = 72`. -/
theorem unweighted_telescoping_claim_false : ¬ UnweightedTelescopingClaim := by
  intro h
  have hbad := h 9 (fun i j => ((i : ℝ) + (j : ℝ)) / 2) 9 (by
    intro i j
    norm_num
    linarith) (by
    intro i j
    norm_num
    linarith) (by
    intro i hi j hj
    rw [abs_of_nonneg (by positivity)]
    have hi' : (i : ℝ) ≤ 9 := by exact_mod_cast hi
    have hj' : (j : ℝ) ≤ 9 := by exact_mod_cast hj
    linarith)
  norm_num [totalOsc, cellOsc, Finset.sum_range_succ] at hbad

/-- Split a diagonal cell increment into two axis-aligned increments. -/
lemma cellOsc_eq_steps (f : ℕ → ℕ → ℝ) (i j : ℕ) :
    cellOsc f i j = (f (i + 1) j - f i j) + (f (i + 1) (j + 1) - f (i + 1) j) := by
  simp only [cellOsc]
  ring

/-- Summing first-coordinate steps over a row telescopes. -/
lemma sum_xsteps (N : ℕ) (f : ℕ → ℕ → ℝ) (j : ℕ) :
    ∑ i ∈ range N, (f (i + 1) j - f i j) = f N j - f 0 j := by
  simpa using Finset.sum_range_sub (fun i => f i j) N

/-- **Corrected weighted telescoping lemma, `d = 2`.** If `|f| ≤ M` at grid
vertices, then `(1/N) * Σ cellOsc ≤ 4M`. No regularity is used in this algebraic
statement; separate monotonicity is what identifies `cellOsc` with the actual
oscillation. The factor `1/N` is essential: the unweighted assertion is false. -/
theorem weighted_totalOsc_le (N : ℕ) (f : ℕ → ℕ → ℝ) (M : ℝ)
    (hM : ∀ i ≤ N, ∀ j ≤ N, |f i j| ≤ M) :
    (N : ℝ)⁻¹ * totalOsc N f ≤ 4 * M := by
  have hpoint (i : ℕ) (hi : i ≤ N) (j : ℕ) (hj : j ≤ N) :
      -M ≤ f i j ∧ f i j ≤ M := by
    exact abs_le.mp (hM i hi j hj)
  have hM0 : 0 ≤ M := by
    have h := hpoint 0 (Nat.zero_le N) 0 (Nat.zero_le N)
    linarith
  have hx (j : ℕ) (hj : j ∈ range N) :
      ∑ i ∈ range N, (f (i + 1) j - f i j) ≤ 2 * M := by
    rw [sum_xsteps]
    have hjN : j ≤ N := Nat.le_of_lt (mem_range.mp hj)
    have hN := hpoint N le_rfl j hjN
    have h0 := hpoint 0 (Nat.zero_le N) j hjN
    linarith
  have hy (i : ℕ) (hi : i ∈ range N) :
      ∑ j ∈ range N, (f (i + 1) (j + 1) - f (i + 1) j) ≤ 2 * M := by
    have htel := Finset.sum_range_sub (fun j => f (i + 1) j) N
    rw [htel]
    have hiN : i + 1 ≤ N := mem_range.mp hi
    have hN := hpoint (i + 1) hiN N le_rfl
    have h0 := hpoint (i + 1) hiN 0 (Nat.zero_le N)
    linarith
  have hsum : totalOsc N f ≤ 4 * M * N := by
    simp_rw [totalOsc, cellOsc_eq_steps, Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    calc
      (∑ x ∈ range N, ∑ y ∈ range N, (f (y + 1) x - f y x)) +
          ∑ i ∈ range N, ∑ j ∈ range N, (f (i + 1) (j + 1) - f (i + 1) j)
          ≤ (∑ _j ∈ range N, 2 * M) + ∑ _i ∈ range N, 2 * M := by
            exact add_le_add (Finset.sum_le_sum hx) (Finset.sum_le_sum hy)
      _ = 4 * M * N := by simp; ring
  cases N with
  | zero => simp [totalOsc, hM0]
  | succ N =>
      have hN : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      norm_num only [Nat.cast_add, Nat.cast_one] at hsum
      calc
        ((N + 1 : ℕ) : ℝ)⁻¹ * totalOsc (N + 1) f
            ≤ ((N + 1 : ℕ) : ℝ)⁻¹ * (4 * M * (N + 1)) := by
              exact mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 4 * M := by
          field_simp
          push_cast
          ring

#print axioms unweighted_telescoping_claim_false
#print axioms weighted_totalOsc_le

/-! ## Direct boxes for a separately monotone graph -/

open Set Function Filter
open scoped ENNReal NNReal MeasureTheory Topology

/-- The closed unit square, used to state the monotonicity and boundedness hypotheses. -/
def closedUnitSquare : Set (Space 2) :=
  Set.pi Set.univ (fun _ => Set.Icc 0 1)

/-- The half-open unit square, exactly partitioned by the half-open grid cells. -/
def halfOpenUnitSquare : Set (Space 2) :=
  Set.pi Set.univ (fun _ => Set.Ico 0 1)

/-- A grid vertex in the unit square. -/
def gridPoint (N i j : ℕ) : Space 2 :=
  ![(i : ℝ) / N, (j : ℝ) / N]

/-- The function sampled at the grid vertices. -/
def gridSample (f : Space 2 → ℝ) (N i j : ℕ) : ℝ := f (gridPoint N i j)

/-- Number of height intervals of length `1/N` needed above a grid cell. -/
def verticalCount (f : Space 2 → ℝ) (N i j : ℕ) : ℕ :=
  ⌊(N : ℝ) * cellOsc (gridSample f N) i j⌋₊ + 1

/-- Indices of the finite box cover at scale `1/N`. -/
abbrev CoverIndex (N : ℕ) (f : Space 2 → ℝ) :=
  Σ ij : Fin N × Fin N, Fin (verticalCount f N ij.1.val ij.2.val)

/-- Cartesian coordinate box. -/
def coordinateBox {n : ℕ} (a b : Space n) : Set (Space n) :=
  Set.pi Set.univ (fun k => Set.Icc (a k) (b k))

/-- The box over a base grid cell and one height interval. -/
def coverBox (N : ℕ) (f : Space 2 → ℝ) (q : CoverIndex N f) : Set (Space 3) :=
  let i := q.1.1.val
  let j := q.1.2.val
  let k := q.2.val
  let a := gridSample f N i j
  coordinateBox ![(i : ℝ) / N, (j : ℝ) / N, a + (k : ℝ) / N]
    ![((i + 1 : ℕ) : ℝ) / N, ((j + 1 : ℕ) : ℝ) / N,
      a + ((k + 1 : ℕ) : ℝ) / N]

/-- A coordinate box whose side lengths are at most `r` has diameter at most `r`. -/
lemma ediam_coordinateBox_le {n : ℕ} {a b : Space n} {r : ℝ}
    (h : ∀ k, b k - a k ≤ r) : Metric.ediam (coordinateBox a b) ≤ ENNReal.ofReal r := by
  apply Metric.ediam_pi_le_of_le
  intro k
  rw [Real.ediam_Icc]
  exact ENNReal.ofReal_le_ofReal (h k)

/-- All boxes in the cover have diameter at most `1/N`. -/
lemma ediam_coverBox_le {N : ℕ} (hN : 0 < N) (f : Space 2 → ℝ) (q : CoverIndex N f) :
    Metric.ediam (coverBox N f q) ≤ 1 / (N : ℝ≥0∞) := by
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  rw [show (1 / (N : ℝ≥0∞)) = ENNReal.ofReal (N : ℝ)⁻¹ by
    rw [ENNReal.ofReal_inv_of_pos hNreal, ENNReal.ofReal_natCast]
    simp only [one_div]]
  apply ediam_coordinateBox_le
  intro k
  fin_cases k <;> simp [coverBox] <;> field_simp <;> ring_nf <;> exact le_rfl

/-- Membership of a point of `[0,1)` in its closed grid interval. -/
lemma mem_grid_interval {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Set.Ico 0 1) :
    let i := ⌊t * N⌋₊
    i < N ∧ t ∈ Set.Icc ((i : ℝ) / N) (((i + 1 : ℕ) : ℝ) / N) := by
  let i := ⌊t * N⌋₊
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hnonneg : 0 ≤ t * (N : ℝ) := mul_nonneg ht.1 (Nat.cast_nonneg N)
  have hi : i < N := by
    rw [Nat.floor_lt hnonneg]
    nlinarith [ht.2]
  refine ⟨hi, ?_, ?_⟩
  · apply (div_le_iff₀ hNreal).2
    have h := Nat.floor_le hnonneg
    simpa [i, mul_comm] using h
  · apply (le_div_iff₀ hNreal).2
    have h := (Nat.lt_floor_add_one (t * (N : ℝ))).le
    simpa [i, Nat.cast_add, Nat.cast_one, mul_comm] using h

/-- The one-dimensional height interval selected by the floor of `N * (z-a)`. -/
lemma mem_height_interval {N : ℕ} (hN : 0 < N) {a z δ : ℝ}
    (haz : a ≤ z) (hzδ : z ≤ a + δ) :
    let k := ⌊(N : ℝ) * (z - a)⌋₊
    k < ⌊(N : ℝ) * δ⌋₊ + 1 ∧
      z ∈ Set.Icc (a + (k : ℝ) / N) (a + ((k + 1 : ℕ) : ℝ) / N) := by
  let k := ⌊(N : ℝ) * (z - a)⌋₊
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hδ : 0 ≤ δ := by linarith
  have hnonneg : 0 ≤ (N : ℝ) * (z - a) := mul_nonneg hNreal.le (sub_nonneg.mpr haz)
  have hNδ : 0 ≤ (N : ℝ) * δ := mul_nonneg hNreal.le hδ
  have hk : k < ⌊(N : ℝ) * δ⌋₊ + 1 := by
    have hle : ⌊(N : ℝ) * (z - a)⌋₊ ≤ ⌊(N : ℝ) * δ⌋₊ := by
      apply Nat.floor_le_floor
      exact mul_le_mul_of_nonneg_left (by linarith) hNreal.le
    omega
  have hlow : (k : ℝ) / N ≤ z - a := by
    apply (div_le_iff₀ hNreal).2
    have h := Nat.floor_le hnonneg
    simpa [k, mul_comm] using h
  have hupp : z - a ≤ ((k + 1 : ℕ) : ℝ) / N := by
    apply (le_div_iff₀ hNreal).2
    have h := (Nat.lt_floor_add_one ((N : ℝ) * (z - a))).le
    simpa [k, Nat.cast_add, Nat.cast_one, mul_comm] using h
  exact ⟨hk, by linarith, by linarith⟩

/-- Every grid vertex up to `N` lies in the closed unit square. -/
lemma gridPoint_mem_closedUnitSquare {N : ℕ} (hN : 0 < N) {i j : ℕ}
    (hi : i ≤ N) (hj : j ≤ N) : gridPoint N i j ∈ closedUnitSquare := by
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [closedUnitSquare, Set.mem_univ_pi]
  intro k
  fin_cases k <;> simp only [gridPoint, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.tail_cons] <;> constructor
  · exact div_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg N)
  · apply (div_le_one hNreal).2
    exact_mod_cast hi
  · exact div_nonneg (Nat.cast_nonneg j) (Nat.cast_nonneg N)
  · apply (div_le_one hNreal).2
    exact_mod_cast hj

/-- The explicit finite box cover of a product-monotone graph. No continuity,
measurability, or differentiability is needed for the covering itself. -/
theorem graph_subset_iUnion_coverBox {N : ℕ} (hN : 0 < N) (f : Space 2 → ℝ)
    (hmono : ∀ x ∈ closedUnitSquare, ∀ y ∈ closedUnitSquare,
      (∀ k, x k ≤ y k) → f x ≤ f y) :
    {p : Space 3 | init p ∈ halfOpenUnitSquare ∧ lastCoord p = f (init p)} ⊆
      ⋃ q : CoverIndex N f, coverBox N f q := by
  intro p hp
  have hx : ∀ k, init p k ∈ Set.Ico (0 : ℝ) 1 := by
    simpa only [halfOpenUnitSquare, Set.mem_univ_pi] using hp.1
  have hix := mem_grid_interval hN (hx 0)
  have hjy := mem_grid_interval hN (hx 1)
  let i := ⌊(init p 0) * N⌋₊
  let j := ⌊(init p 1) * N⌋₊
  change i < N ∧ _ at hix
  change j < N ∧ _ at hjy
  have hxmem : init p ∈ closedUnitSquare := by
    simp only [closedUnitSquare, Set.mem_univ_pi]
    intro k
    exact ⟨(hx k).1, (hx k).2.le⟩
  have hlo : gridPoint N i j ∈ closedUnitSquare :=
    gridPoint_mem_closedUnitSquare hN hix.1.le hjy.1.le
  have hhi : gridPoint N (i + 1) (j + 1) ∈ closedUnitSquare :=
    gridPoint_mem_closedUnitSquare hN hix.1 hjy.1
  have hlower : ∀ k, gridPoint N i j k ≤ init p k := by
    intro k
    fin_cases k
    · exact hix.2.1
    · exact hjy.2.1
  have hupper : ∀ k, init p k ≤ gridPoint N (i + 1) (j + 1) k := by
    intro k
    fin_cases k
    · exact hix.2.2
    · exact hjy.2.2
  have haz : gridSample f N i j ≤ f (init p) :=
    hmono _ hlo _ hxmem hlower
  have hzupper := hmono _ hxmem _ hhi hupper
  change f (init p) ≤ gridSample f N (i + 1) (j + 1) at hzupper
  have hzδ : f (init p) ≤ gridSample f N i j + cellOsc (gridSample f N) i j := by
    dsimp [cellOsc]
    linarith
  have hk := mem_height_interval hN haz hzδ
  let k := ⌊(N : ℝ) * (f (init p) - gridSample f N i j)⌋₊
  change k < verticalCount f N i j ∧ _ at hk
  let q : CoverIndex N f :=
    ⟨(⟨i, hix.1⟩, ⟨j, hjy.1⟩), ⟨k, hk.1⟩⟩
  refine Set.mem_iUnion.mpr ⟨q, ?_⟩
  change p ∈ coverBox N f q
  simp only [coverBox, coordinateBox, Set.mem_univ_pi]
  intro c
  fin_cases c
  · exact hix.2
  · exact hjy.2
  · change lastCoord p ∈ Set.Icc _ _
    rw [hp.2]
    exact hk.2

/-- Each diagonal grid oscillation is nonnegative for a product-monotone function. -/
lemma cellOsc_gridSample_nonneg {N : ℕ} (hN : 0 < N) (f : Space 2 → ℝ)
    (hmono : ∀ x ∈ closedUnitSquare, ∀ y ∈ closedUnitSquare,
      (∀ k, x k ≤ y k) → f x ≤ f y) {i j : ℕ} (hi : i < N) (hj : j < N) :
    0 ≤ cellOsc (gridSample f N) i j := by
  apply sub_nonneg.mpr
  apply hmono _ (gridPoint_mem_closedUnitSquare hN hi.le hj.le)
    _ (gridPoint_mem_closedUnitSquare hN hi hj)
  intro k
  fin_cases k <;> simp [gridPoint] <;> gcongr <;> norm_num

/-- Boundedness on the closed square gives the grid bounds used by the telescoping lemma. -/
lemma abs_gridSample_le {N : ℕ} (hN : 0 < N) {f : Space 2 → ℝ} {M : ℝ}
    (hM : ∀ x ∈ closedUnitSquare, |f x| ≤ M) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    |gridSample f N i j| ≤ M :=
  hM _ (gridPoint_mem_closedUnitSquare hN hi hj)

/-- Total number of boxes, indexed on the natural-number grid. -/
def totalVerticalCount (N : ℕ) (f : Space 2 → ℝ) : ℝ :=
  ∑ i ∈ range N, ∑ j ∈ range N, (verticalCount f N i j : ℝ)

/-- Pointwise count bound `floor(Nδ) + 1 ≤ 1 + Nδ`. -/
lemma verticalCount_cast_le {N : ℕ} (hN : 0 < N) (f : Space 2 → ℝ)
    (hmono : ∀ x ∈ closedUnitSquare, ∀ y ∈ closedUnitSquare,
      (∀ k, x k ≤ y k) → f x ≤ f y) {i j : ℕ} (hi : i < N) (hj : j < N) :
    (verticalCount f N i j : ℝ) ≤ 1 + N * cellOsc (gridSample f N) i j := by
  have hδ := cellOsc_gridSample_nonneg hN f hmono hi hj
  have hNδ : 0 ≤ (N : ℝ) * cellOsc (gridSample f N) i j := by positivity
  have h := Nat.floor_le hNδ
  simp only [verticalCount, Nat.cast_add, Nat.cast_one]
  linarith

/-- The height-box counts are controlled by the unweighted oscillation sum. -/
lemma totalVerticalCount_le {N : ℕ} (hN : 0 < N) (f : Space 2 → ℝ)
    (hmono : ∀ x ∈ closedUnitSquare, ∀ y ∈ closedUnitSquare,
      (∀ k, x k ≤ y k) → f x ≤ f y) :
    totalVerticalCount N f ≤ N * N + N * totalOsc N (gridSample f N) := by
  calc
    totalVerticalCount N f
        ≤ ∑ i ∈ range N, ∑ j ∈ range N,
          (1 + N * cellOsc (gridSample f N) i j) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      exact verticalCount_cast_le hN f hmono (mem_range.mp hi) (mem_range.mp hj)
    _ = N * N + N * totalOsc N (gridSample f N) := by
      simp only [totalOsc, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, smul_eq_mul, one_mul]
      simp_rw [← Finset.mul_sum]
      ring

/-- Uniform bound after multiplying the box count by the squared side length. -/
lemma scaled_totalVerticalCount_le {N : ℕ} (hN : 0 < N) (f : Space 2 → ℝ) {M : ℝ}
    (hmono : ∀ x ∈ closedUnitSquare, ∀ y ∈ closedUnitSquare,
      (∀ k, x k ≤ y k) → f x ≤ f y)
    (hM : ∀ x ∈ closedUnitSquare, |f x| ≤ M) :
    ((N : ℝ)⁻¹) ^ 2 * totalVerticalCount N f ≤ 1 + 4 * M := by
  have hcount := totalVerticalCount_le hN f hmono
  have htel : (N : ℝ)⁻¹ * totalOsc N (gridSample f N) ≤ 4 * M :=
    weighted_totalOsc_le N (gridSample f N) M (fun i hi j hj =>
      abs_gridSample_le hN hM hi hj)
  calc
    ((N : ℝ)⁻¹) ^ 2 * totalVerticalCount N f
        ≤ ((N : ℝ)⁻¹) ^ 2 * (N * N + N * totalOsc N (gridSample f N)) := by
      exact mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = 1 + (N : ℝ)⁻¹ * totalOsc N (gridSample f N) := by
      field_simp <;> ring
    _ ≤ 1 + 4 * M := add_le_add (le_refl 1) htel

/-- Casting the real box count to `ENNReal`. -/
lemma ofReal_totalVerticalCount (N : ℕ) (f : Space 2 → ℝ) :
    ENNReal.ofReal (totalVerticalCount N f) =
      ∑ i ∈ range N, ∑ j ∈ range N, (verticalCount f N i j : ℝ≥0∞) := by
  simp only [totalVerticalCount]
  rw [ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro j hj
      exact ENNReal.ofReal_natCast _
    · intro j hj
      positivity
  · intro i hi
    positivity

/-- Finite quadratic covering cost at scale `1/N`. -/
def coverCost (N : ℕ) (f : Space 2 → ℝ) : ℝ≥0∞ :=
  ∑ q : CoverIndex N f, Metric.ediam (coverBox N f q) ^ (2 : ℝ)

/-- **Uniform quadratic covering bound for a bounded monotone graph.** -/
theorem coverCost_le {N : ℕ} (hN : 0 < N) (f : Space 2 → ℝ) {M : ℝ}
    (hmono : ∀ x ∈ closedUnitSquare, ∀ y ∈ closedUnitSquare,
      (∀ k, x k ≤ y k) → f x ≤ f y)
    (hM : ∀ x ∈ closedUnitSquare, |f x| ≤ M) :
    coverCost N f ≤ ENNReal.ofReal (1 + 4 * M) := by
  have hscaled := scaled_totalVerticalCount_le hN f hmono hM
  calc
    coverCost N f ≤ ∑ _q : CoverIndex N f,
        (1 / (N : ℝ≥0∞)) ^ (2 : ℝ) := by
      apply Finset.sum_le_sum
      intro q hq
      exact ENNReal.rpow_le_rpow (ediam_coverBox_le hN f q) (by norm_num)
    _ = (1 / (N : ℝ≥0∞)) ^ (2 : ℝ) * ENNReal.ofReal (totalVerticalCount N f) := by
      rw [ofReal_totalVerticalCount, Fintype.sum_sigma, Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ∑ j : Fin N,
        (verticalCount f N i j.val : ℝ≥0∞) * (1 / (N : ℝ≥0∞)) ^ (2 : ℝ)) N]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
        (verticalCount f N i j : ℝ≥0∞) * (1 / (N : ℝ≥0∞)) ^ (2 : ℝ)) N]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      exact mul_comm _ _
    _ = ENNReal.ofReal (((N : ℝ)⁻¹) ^ 2 * totalVerticalCount N f) := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ ((N : ℝ)⁻¹) ^ 2),
        ENNReal.ofReal_pow (by positivity : 0 ≤ (N : ℝ)⁻¹)]
      rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast hN), ENNReal.ofReal_natCast]
      simp only [ENNReal.rpow_two, one_div]
    _ ≤ ENNReal.ofReal (1 + 4 * M) := ENNReal.ofReal_le_ofReal hscaled

/-- Hausdorff `2`-measure bound in the product metric on `Space 3`. -/
theorem hausdorffMeasure_two_monotone_graph_le (f : Space 2 → ℝ) {M : ℝ}
    (hmono : ∀ x ∈ closedUnitSquare, ∀ y ∈ closedUnitSquare,
      (∀ k, x k ≤ y k) → f x ≤ f y)
    (hM : ∀ x ∈ closedUnitSquare, |f x| ≤ M) :
    (μH[(2 : ℝ)] : MeasureTheory.Measure (Space 3))
      {p : Space 3 | init p ∈ halfOpenUnitSquare ∧ lastCoord p = f (init p)} ≤
        ENNReal.ofReal (1 + 4 * M) := by
  let G : Set (Space 3) :=
    {p : Space 3 | init p ∈ halfOpenUnitSquare ∧ lastCoord p = f (init p)}
  let r : ℕ → ℝ≥0∞ := fun N => 1 / (N : ℝ≥0∞)
  have hr : Tendsto r atTop (𝓝 0) := by
    dsimp [r]
    simp only [one_div, ENNReal.tendsto_inv_nat_nhds_zero]
  have ht : ∀ᶠ N in atTop, ∀ q : CoverIndex N f,
      Metric.ediam (coverBox N f q) ≤ r N := by
    filter_upwards [eventually_ge_atTop 1] with N hN q
    exact ediam_coverBox_le (by omega) f q
  have hst : ∀ᶠ N in atTop, G ⊆ ⋃ q : CoverIndex N f, coverBox N f q := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact graph_subset_iUnion_coverBox (by omega) f hmono
  have hcover := MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum
    (2 : ℝ) G r hr (fun N q => coverBox N f q) ht hst
  have hcost : ∀ᶠ N in atTop, coverCost N f ≤ ENNReal.ofReal (1 + 4 * M) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact coverCost_le (by omega) f hmono hM
  calc
    (μH[(2 : ℝ)] : MeasureTheory.Measure (Space 3)) G
        ≤ liminf (fun N => coverCost N f) atTop := hcover
    _ ≤ ENNReal.ofReal (1 + 4 * M) :=
      Filter.liminf_le_of_frequently_le hcost.frequently

/-- Finiteness of the repository's transported Euclidean Hausdorff measure follows
from finiteness in the product metric on `Space n`. -/
theorem H_ne_top_of_product_hausdorffMeasure_ne_top {n d : ℕ} {A : Set (Space n)}
    (hA : (μH[(d : ℝ)] : MeasureTheory.Measure (Space n)) A ≠ ⊤) : H n d A ≠ ⊤ := by
  let eCod := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  have hle := eCod.symm.lipschitzWith.hausdorffMeasure_image_le
    (d := (d : ℝ)) (by positivity) A
  have hfactor : ((‖(eCod.symm : Space n →L[ℝ] EuclideanSpace ℝ (Fin n))‖₊ : ℝ≥0∞) ^
      (d : ℝ)) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (by exact ENNReal.coe_ne_top)
  have himg : (μH[(d : ℝ)] : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))
      (eCod.symm '' A) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hfactor hA) hle
  have himage : (WithLp.toLp 2 '' A : Set (EuclideanSpace ℝ (Fin n))) = eCod.symm '' A := rfl
  rw [H_apply, himage, MeasureTheory.Measure.euclideanHausdorffMeasure_def,
    smul_apply, ENNReal.smul_def]
  exact ENNReal.mul_ne_top (by simp) himg

/-- **Finite Euclidean `H²` area of a bounded product-monotone graph** over the
half-open unit square. Separate nondecreasing monotonicity gives the product-order
hypothesis. No continuity or differentiability is assumed. -/
theorem H_two_monotone_graph_ne_top (f : Space 2 → ℝ) {M : ℝ}
    (hmono : ∀ x ∈ closedUnitSquare, ∀ y ∈ closedUnitSquare,
      (∀ k, x k ≤ y k) → f x ≤ f y)
    (hM : ∀ x ∈ closedUnitSquare, |f x| ≤ M) :
    H 3 2 {p : Space 3 | init p ∈ halfOpenUnitSquare ∧ lastCoord p = f (init p)} ≠ ⊤ :=
  H_ne_top_of_product_hausdorffMeasure_ne_top
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hausdorffMeasure_two_monotone_graph_le f hmono hM))

#print axioms hausdorffMeasure_two_monotone_graph_le
#print axioms H_two_monotone_graph_ne_top
#print axioms coverCost_le
#print axioms graph_subset_iUnion_coverBox
#print axioms ediam_coverBox_le
#print axioms mem_grid_interval
#print axioms mem_height_interval

end

end CountingOMinimal.MonotoneGrid
