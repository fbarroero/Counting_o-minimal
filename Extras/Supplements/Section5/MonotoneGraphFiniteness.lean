/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: the graph of a bounded product-monotone function has finite `H^d` — the analytic heart

Paper context: §5, Proposition 5.6, the grid/slab route: finiteness of `H^d` for a graph via a
grid/slab covering, with no derivatives and no area formula.

**Main theorem.**  `H_productMonotoneOn_graph_subset_ne_top`: for `d > 0`, a function
`f : Space d → ℝ` that is **product-monotone on** `B ⊆ [0,1)^d` (`x ≤ y` coordinatewise ⇒ `f x ≤ f y`),
with `|f| ≤ M` on `B`, the graph over `B` has finite `H^d`.  There is **no** continuity,
differentiability, measurability or definability hypothesis.  `hausdorffMeasure_monotone_graph_le`
gives the quantitative bound `μH[d] ≤ 1 + 2dM` (product metric).

The two ingredients:

* `totalOsc_le`, `weighted_totalOsc_le` — over an `N^d` grid, `Σ δ_Q ≤ 2dM·N^{d-1}`, i.e.
  `N^{-(d-1)} Σ δ_Q ≤ 2dM`, by telescoping along coordinate paths (`Fin.insertNthEquiv`);
* `graphCoverCost_le` — the graph over a grid cell is covered by `⌊Nδ_Q⌋+1` height boxes, so the
  total covering cost is uniformly bounded as `N → ∞`.

**A correction to the coordinator's brief.**  The *unweighted* estimate I proposed
(`Σ_Q δ_Q ≤ 2^d(2M)`, independent of `N`) is **false**, and `unweighted_telescoping_claim_false`
proves it: `f(i,j) = (i+j)/2` on a `9×9` grid is separately increasing with `Σδ = 81 > 72`.  The
correct form carries the weight `N^{-(d-1)}`, which is exactly what the cube cover needs.  Likewise
the brief's step "monotone ⇒ Lipschitz with constant `δ_Q/ℓ`" is false (`Section5/Obstruction.lean`),
and the covering avoids it entirely.

`monotoneExtension` extends a product-monotone `f` on `B` to a globally product-monotone function on
the cube, so monotonicity is only needed on the set itself.

What remains for `(T)`: the band case, graph *towers*, and the assembly over the finitely many cells
that `Extras/Supplements/Section3/MonotoneCells.lean` produces.

Provenance: swarm `smxg1v05h`, member m1; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.Measure
import Mathlib.Tactic

open scoped BigOperators ENNReal NNReal MeasureTheory Topology
open Finset Set Function Filter MeasureTheory

namespace CountingOMinimal.GeneralMonotoneGrid

noncomputable section

/-- A grid cell is indexed by its lower corner. -/
abbrev Cell (d N : ℕ) := Fin d → Fin N

/-- Coordinates of the lower grid corner. -/
def lower {d N : ℕ} (q : Cell d N) : Fin d → ℕ := fun i => q i

/-- Coordinates of the opposite (upper) grid corner. -/
def upper {d N : ℕ} (q : Cell d N) : Fin d → ℕ := fun i => q i + 1

/-- After `k` steps of the coordinate path from the lower to the upper corner,
precisely the coordinates with index `< k` have been incremented. -/
def path {d N : ℕ} (q : Cell d N) (k : ℕ) : Fin d → ℕ :=
  fun i => if i.val < k then q i + 1 else q i

@[simp] lemma path_zero {d N : ℕ} (q : Cell d N) : path q 0 = lower q := by
  funext i
  simp [path, lower]

@[simp] lemma path_d {d N : ℕ} (q : Cell d N) : path q d = upper q := by
  funext i
  simp [path, upper, i.isLt]

/-- One increment of the coordinate path. -/
def pathStep {d N : ℕ} (f : (Fin d → ℕ) → ℝ) (q : Cell d N) (k : ℕ) : ℝ :=
  f (path q (k + 1)) - f (path q k)

/-- Diagonal cell oscillation. For a coordinatewise nondecreasing function this
is its actual oscillation on the cell. -/
def osc {d N : ℕ} (f : (Fin d → ℕ) → ℝ) (q : Cell d N) : ℝ :=
  f (upper q) - f (lower q)

/-- Total diagonal oscillation over the `N^d` grid cells. -/
def totalOsc (d N : ℕ) (f : (Fin d → ℕ) → ℝ) : ℝ :=
  ∑ q : Cell d N, osc f q

lemma osc_eq_sum_pathSteps {d N : ℕ} (f : (Fin d → ℕ) → ℝ) (q : Cell d N) :
    osc f q = ∑ k ∈ range d, pathStep f q k := by
  simp only [osc, pathStep]
  rw [← path_zero q, ← path_d q]
  exact (Finset.sum_range_sub (fun k => f (path q k)) d).symm

/-- A coordinate line, with the other coordinates frozen at their path values. -/
def lineTuple {e N : ℕ} (kk : Fin (e + 1)) (r : Fin e → Fin N) (k a : ℕ) :
    Fin (e + 1) → ℕ :=
  Fin.insertNth kk a (fun u => if (kk.succAbove u).val < k then r u + 1 else r u)

lemma path_inserted_k {e N : ℕ} {k : ℕ} (hk : k < e + 1) (r : Fin e → Fin N)
    (a : Fin N) :
    let kk : Fin (e + 1) := ⟨k, hk⟩
    path ((Fin.insertNthEquiv (fun _ : Fin (e + 1) => Fin N) kk) (a, r)) k =
      lineTuple kk r k a := by
  let kk : Fin (e + 1) := ⟨k, hk⟩
  funext j
  refine Fin.succAboveCases kk ?_ (fun u => ?_) j
  · simp [path, lineTuple, kk]
  · simp [path, lineTuple, kk]

lemma path_inserted_succ {e N : ℕ} {k : ℕ} (hk : k < e + 1) (r : Fin e → Fin N)
    (a : Fin N) :
    let kk : Fin (e + 1) := ⟨k, hk⟩
    path ((Fin.insertNthEquiv (fun _ : Fin (e + 1) => Fin N) kk) (a, r)) (k + 1) =
      lineTuple kk r k (a + 1) := by
  let kk : Fin (e + 1) := ⟨k, hk⟩
  funext j
  refine Fin.succAboveCases kk ?_ (fun u => ?_) j
  · simp [path, lineTuple, kk]
  · simp only [path, lineTuple, kk, Fin.insertNthEquiv_apply, Fin.insertNth_apply_succAbove]
    by_cases hlt : (kk.succAbove u).val < k
    · have hle : (kk.succAbove u).val ≤ k := by omega
      dsimp [kk] at hlt hle ⊢
      simp [hlt, hle]
    · have hne : (kk.succAbove u).val ≠ k := by
        intro heq
        have hjeq : kk.succAbove u = kk := by
          apply Fin.ext
          exact heq
        exact kk.succAbove_ne u hjeq
      have hle : ¬ (kk.succAbove u).val ≤ k := by omega
      dsimp [kk] at hlt hne hle ⊢
      simp [hlt, hle]

lemma lineTuple_le {e N : ℕ} (kk : Fin (e + 1)) (r : Fin e → Fin N)
    {k a : ℕ} (ha : a ≤ N) (j : Fin (e + 1)) : lineTuple kk r k a j ≤ N := by
  refine Fin.succAboveCases kk ?_ (fun u => ?_) j
  · simpa [lineTuple] using ha
  · simp only [lineTuple, Fin.insertNth_apply_succAbove]
    by_cases h : (kk.succAbove u).val < k
    · simp [h, (r u).isLt]
    · simp [h, (r u).isLt.le]

lemma sum_lineSteps_le {e N : ℕ} (f : (Fin (e + 1) → ℕ) → ℝ) (M : ℝ)
    (hM : ∀ q : Fin (e + 1) → ℕ, (∀ j, q j ≤ N) → |f q| ≤ M)
    (kk : Fin (e + 1)) (r : Fin e → Fin N) (k : ℕ) :
    ∑ a : Fin N, (f (lineTuple kk r k (a.val + 1)) - f (lineTuple kk r k a.val)) ≤ 2 * M := by
  rw [Fin.sum_univ_eq_sum_range (fun a => f (lineTuple kk r k (a + 1)) -
    f (lineTuple kk r k a)) N]
  have htel := Finset.sum_range_sub (fun a => f (lineTuple kk r k a)) N
  rw [htel]
  have hN := abs_le.mp (hM (lineTuple kk r k N) (lineTuple_le kk r le_rfl))
  have h0 := abs_le.mp (hM (lineTuple kk r k 0) (lineTuple_le kk r (Nat.zero_le N)))
  linarith

lemma pathStep_inserted {e N : ℕ} (f : (Fin (e + 1) → ℕ) → ℝ) {k : ℕ}
    (hk : k < e + 1) (r : Fin e → Fin N) (a : Fin N) :
    let kk : Fin (e + 1) := ⟨k, hk⟩
    pathStep f ((Fin.insertNthEquiv (fun _ : Fin (e + 1) => Fin N) kk) (a, r)) k =
      f (lineTuple kk r k (a.val + 1)) - f (lineTuple kk r k a.val) := by
  let kk : Fin (e + 1) := ⟨k, hk⟩
  simp only [pathStep]
  rw [path_inserted_k hk, path_inserted_succ hk]

/-- Telescoping in one fixed coordinate direction. -/
lemma sum_pathSteps_le_succ {e N : ℕ} (f : (Fin (e + 1) → ℕ) → ℝ) (M : ℝ)
    (hM : ∀ q : Fin (e + 1) → ℕ, (∀ j, q j ≤ N) → |f q| ≤ M)
    {k : ℕ} (hk : k < e + 1) :
    ∑ q : Cell (e + 1) N, pathStep f q k ≤ 2 * M * N ^ e := by
  let kk : Fin (e + 1) := ⟨k, hk⟩
  let E := Fin.insertNthEquiv (fun _ : Fin (e + 1) => Fin N) kk
  calc
    (∑ q : Cell (e + 1) N, pathStep f q k) =
        ∑ z : Fin N × (Fin e → Fin N), pathStep f (E z) k := (E.sum_comp _).symm
    _ = ∑ a : Fin N, ∑ r : Fin e → Fin N, pathStep f (E (a, r)) k :=
      Fintype.sum_prod_type _
    _ = ∑ r : Fin e → Fin N, ∑ a : Fin N, pathStep f (E (a, r)) k := by
      rw [Finset.sum_comm]
    _ = ∑ r : Fin e → Fin N, ∑ a : Fin N,
        (f (lineTuple kk r k (a.val + 1)) - f (lineTuple kk r k a.val)) := by
      apply Finset.sum_congr rfl
      intro r hr
      apply Finset.sum_congr rfl
      intro a ha
      exact pathStep_inserted f hk r a
    _ ≤ ∑ _r : Fin e → Fin N, 2 * M := by
      apply Finset.sum_le_sum
      intro r hr
      exact sum_lineSteps_le f M hM kk r k
    _ = 2 * M * N ^ e := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul]
      norm_num only [Nat.cast_pow]
      ring

/-- Telescoping in a fixed coordinate, with the exponent written in terms of `d`. -/
lemma sum_pathSteps_le {d N : ℕ} (f : (Fin d → ℕ) → ℝ) (M : ℝ)
    (hM : ∀ q : Fin d → ℕ, (∀ j, q j ≤ N) → |f q| ≤ M)
    {k : ℕ} (hk : k < d) :
    ∑ q : Cell d N, pathStep f q k ≤ 2 * M * N ^ (d - 1) := by
  cases d with
  | zero => omega
  | succ e => simpa using sum_pathSteps_le_succ f M hM hk

/-- **General-d unweighted grid estimate.** The unweighted sum carries the factor
`N^(d-1)`; the proposed dimension-independent unweighted bound in route (a) is
therefore false as soon as `d = 2`. -/
theorem totalOsc_le (d N : ℕ) (f : (Fin d → ℕ) → ℝ) (M : ℝ)
    (hM : ∀ q : Fin d → ℕ, (∀ j, q j ≤ N) → |f q| ≤ M) :
    totalOsc d N f ≤ 2 * d * M * N ^ (d - 1) := by
  simp_rw [totalOsc, osc_eq_sum_pathSteps]
  rw [Finset.sum_comm]
  calc
    (∑ k ∈ range d, ∑ q : Cell d N, pathStep f q k)
        ≤ ∑ _k ∈ range d, 2 * M * N ^ (d - 1) := by
      apply Finset.sum_le_sum
      intro k hk
      exact sum_pathSteps_le f M hM (mem_range.mp hk)
    _ = 2 * d * M * N ^ (d - 1) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

/-- **Corrected general-d weighted telescoping lemma.** This is the weight needed
by a direct `d`-dimensional cube cover, not the false weight-free assertion. -/
theorem weighted_totalOsc_le {d N : ℕ} (hN : 0 < N) (f : (Fin d → ℕ) → ℝ) (M : ℝ)
    (hM : ∀ q : Fin d → ℕ, (∀ j, q j ≤ N) → |f q| ≤ M) :
    ((N : ℝ)⁻¹) ^ (d - 1) * totalOsc d N f ≤ 2 * d * M := by
  calc
    ((N : ℝ)⁻¹) ^ (d - 1) * totalOsc d N f
        ≤ ((N : ℝ)⁻¹) ^ (d - 1) * (2 * d * M * N ^ (d - 1)) := by
      exact mul_le_mul_of_nonneg_left (totalOsc_le d N f M hM) (by positivity)
    _ = 2 * d * M := by
      have hNreal : (N : ℝ) ≠ 0 := by positivity
      rw [inv_pow]
      field_simp

#print axioms totalOsc_le
#print axioms weighted_totalOsc_le

/-! ## Direct box covers for product-monotone graphs in every dimension -/

/-- Closed and half-open unit cubes. -/
def closedUnitCube (d : ℕ) : Set (Space d) := Set.pi univ (fun _ => Icc 0 1)
def halfOpenUnitCube (d : ℕ) : Set (Space d) := Set.pi univ (fun _ => Ico 0 1)

/-- Point of the unit cube attached to an integer grid tuple. -/
def samplePoint {d N : ℕ} (u : Fin d → ℕ) : Space d := fun i => (u i : ℝ) / N

/-- A real function sampled at integer grid tuples. -/
def sample {d N : ℕ} (f : Space d → ℝ) (u : Fin d → ℕ) : ℝ := f (samplePoint (N := N) u)

/-- Oscillation of the sampled function on a grid cell. -/
def gridOsc {d N : ℕ} (f : Space d → ℝ) (q : Cell d N) : ℝ := osc (sample (N := N) f) q

/-- Height boxes of size `1/N` required over a cell. -/
def graphVerticalCount {d N : ℕ} (f : Space d → ℝ) (q : Cell d N) : ℕ :=
  ⌊(N : ℝ) * gridOsc f q⌋₊ + 1

abbrev GraphCoverIndex (d N : ℕ) (f : Space d → ℝ) :=
  Σ q : Cell d N, Fin (graphVerticalCount f q)

/-- Coordinate box and its graph-cover specialisation. -/
def coordBox {n : ℕ} (a b : Space n) : Set (Space n) := Set.pi univ (fun k => Icc (a k) (b k))

def graphCoverBox {d N : ℕ} (f : Space d → ℝ) (z : GraphCoverIndex d N f) : Set (Space (d + 1)) :=
  let q := z.1
  let k := z.2.val
  let a := sample (N := N) f (lower q)
  coordBox (snocPt (samplePoint (N := N) (lower q)) (a + k / N))
    (snocPt (samplePoint (N := N) (upper q)) (a + (k + 1 : ℕ) / N))

lemma ediam_coordBox_le {n : ℕ} {a b : Space n} {r : ℝ}
    (h : ∀ k, b k - a k ≤ r) : Metric.ediam (coordBox a b) ≤ ENNReal.ofReal r := by
  apply Metric.ediam_pi_le_of_le
  intro k
  rw [Real.ediam_Icc]
  exact ENNReal.ofReal_le_ofReal (h k)

lemma samplePoint_mem_closedUnitCube {d N : ℕ} (hN : 0 < N) (u : Fin d → ℕ)
    (hu : ∀ i, u i ≤ N) : samplePoint (N := N) u ∈ closedUnitCube d := by
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [closedUnitCube, Set.mem_univ_pi]
  intro i
  exact ⟨div_nonneg (Nat.cast_nonneg _) hNreal.le,
    (div_le_one hNreal).2 (by exact_mod_cast hu i)⟩

/-- Floor-index grid interval in one coordinate. -/
lemma mem_unitGrid_interval {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Set.Ico 0 1) :
    let i := ⌊t * N⌋₊
    i < N ∧ t ∈ Icc ((i : ℝ) / N) (((i + 1 : ℕ) : ℝ) / N) := by
  let i := ⌊t * N⌋₊
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hnonneg : 0 ≤ t * (N : ℝ) := mul_nonneg ht.1 (Nat.cast_nonneg N)
  have hi : i < N := by
    rw [Nat.floor_lt hnonneg]
    nlinarith [ht.2]
  refine ⟨hi, ?_, ?_⟩
  · apply (div_le_iff₀ hNreal).2
    simpa [i, mul_comm] using Nat.floor_le hnonneg
  · apply (le_div_iff₀ hNreal).2
    have h := (Nat.lt_floor_add_one (t * (N : ℝ))).le
    simpa [i, Nat.cast_add, Nat.cast_one, mul_comm] using h

lemma mem_unitHeight_interval {N : ℕ} (hN : 0 < N) {a z δ : ℝ}
    (haz : a ≤ z) (hzδ : z ≤ a + δ) :
    let k := ⌊(N : ℝ) * (z - a)⌋₊
    k < ⌊(N : ℝ) * δ⌋₊ + 1 ∧
      z ∈ Icc (a + (k : ℝ) / N) (a + ((k + 1 : ℕ) : ℝ) / N) := by
  let k := ⌊(N : ℝ) * (z - a)⌋₊
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hδ : 0 ≤ δ := by linarith
  have hnonneg : 0 ≤ (N : ℝ) * (z - a) := mul_nonneg hNreal.le (sub_nonneg.mpr haz)
  have hk : k < ⌊(N : ℝ) * δ⌋₊ + 1 := by
    have hle : ⌊(N : ℝ) * (z - a)⌋₊ ≤ ⌊(N : ℝ) * δ⌋₊ :=
      Nat.floor_le_floor (mul_le_mul_of_nonneg_left (by linarith) hNreal.le)
    omega
  have hlow : (k : ℝ) / N ≤ z - a := by
    apply (div_le_iff₀ hNreal).2
    simpa [k, mul_comm] using Nat.floor_le hnonneg
  have hupp : z - a ≤ ((k + 1 : ℕ) : ℝ) / N := by
    apply (le_div_iff₀ hNreal).2
    have h := (Nat.lt_floor_add_one ((N : ℝ) * (z - a))).le
    simpa [k, Nat.cast_add, Nat.cast_one, mul_comm] using h
  exact ⟨hk, by linarith, by linarith⟩

/-- Diameter of any box in the graph cover is at most `1/N`. -/
lemma ediam_graphCoverBox_le {d N : ℕ} (hN : 0 < N) (f : Space d → ℝ)
    (z : GraphCoverIndex d N f) : Metric.ediam (graphCoverBox f z) ≤ 1 / (N : ℝ≥0∞) := by
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  rw [show (1 / (N : ℝ≥0∞)) = ENNReal.ofReal (N : ℝ)⁻¹ by
    rw [ENNReal.ofReal_inv_of_pos hNreal, ENNReal.ofReal_natCast]
    simp only [one_div]]
  apply ediam_coordBox_le
  intro i
  by_cases hi : i.val < d
  · simp only [graphCoverBox, snocPt, dif_pos hi]
    change ((z.1 ⟨i, hi⟩ + 1 : ℕ) : ℝ) / N - (z.1 ⟨i, hi⟩ : ℝ) / N ≤ (N : ℝ)⁻¹
    push_cast
    field_simp
    ring_nf
    exact le_rfl
  · simp only [graphCoverBox, snocPt, dif_neg hi]
    push_cast
    field_simp
    ring_nf
    exact le_rfl

/-- Nonnegativity of a sampled cell oscillation. -/
lemma gridOsc_nonneg {d N : ℕ} (hN : 0 < N) (f : Space d → ℝ)
    (hmono : ∀ x ∈ closedUnitCube d, ∀ y ∈ closedUnitCube d,
      (∀ i, x i ≤ y i) → f x ≤ f y) (q : Cell d N) : 0 ≤ gridOsc f q := by
  apply sub_nonneg.mpr
  apply hmono
  · exact samplePoint_mem_closedUnitCube hN (lower q) (fun i => (q i).isLt.le)
  · exact samplePoint_mem_closedUnitCube hN (upper q) (fun i => (q i).isLt)
  · intro i
    simp only [samplePoint, lower, upper]
    gcongr
    exact_mod_cast Nat.le_succ (q i).val

lemma abs_sample_le {d N : ℕ} (hN : 0 < N) {f : Space d → ℝ} {M : ℝ}
    (hM : ∀ x ∈ closedUnitCube d, |f x| ≤ M) (u : Fin d → ℕ)
    (hu : ∀ i, u i ≤ N) : |sample (N := N) f u| ≤ M :=
  hM _ (samplePoint_mem_closedUnitCube hN u hu)

/-- The explicit finite cover of a bounded product-monotone graph. -/
theorem graph_subset_iUnion_graphCoverBox {d N : ℕ} (hN : 0 < N) (f : Space d → ℝ)
    (hmono : ∀ x ∈ closedUnitCube d, ∀ y ∈ closedUnitCube d,
      (∀ i, x i ≤ y i) → f x ≤ f y) :
    {p : Space (d + 1) | init p ∈ halfOpenUnitCube d ∧ lastCoord p = f (init p)} ⊆
      ⋃ z : GraphCoverIndex d N f, graphCoverBox f z := by
  intro p hp
  have hx : ∀ i, init p i ∈ Set.Ico (0 : ℝ) 1 := by
    simpa only [halfOpenUnitCube, Set.mem_univ_pi] using hp.1
  let q : Cell d N := fun i => ⟨⌊(init p i) * N⌋₊, (mem_unitGrid_interval hN (hx i)).1⟩
  have hq (i : Fin d) : init p i ∈
      Icc ((q i : ℝ) / N) (((q i + 1 : ℕ) : ℝ) / N) := by
    exact (mem_unitGrid_interval hN (hx i)).2
  have hxmem : init p ∈ closedUnitCube d := by
    simp only [closedUnitCube, Set.mem_univ_pi]
    intro i
    exact ⟨(hx i).1, (hx i).2.le⟩
  have hlo : samplePoint (N := N) (lower q) ∈ closedUnitCube d :=
    samplePoint_mem_closedUnitCube hN (lower q) (fun i => (q i).isLt.le)
  have hhi : samplePoint (N := N) (upper q) ∈ closedUnitCube d :=
    samplePoint_mem_closedUnitCube hN (upper q) (fun i => (q i).isLt)
  have haz : sample (N := N) f (lower q) ≤ f (init p) := by
    apply hmono _ hlo _ hxmem
    intro i
    exact (hq i).1
  have hzupper : f (init p) ≤ sample (N := N) f (upper q) := by
    apply hmono _ hxmem _ hhi
    intro i
    exact (hq i).2
  have hzδ : f (init p) ≤ sample (N := N) f (lower q) + gridOsc f q := by
    dsimp [gridOsc, osc]
    linarith
  have hk := mem_unitHeight_interval hN haz hzδ
  let k := ⌊(N : ℝ) * (f (init p) - sample (N := N) f (lower q))⌋₊
  change k < graphVerticalCount f q ∧ _ at hk
  let z : GraphCoverIndex d N f := ⟨q, ⟨k, hk.1⟩⟩
  refine Set.mem_iUnion.mpr ⟨z, ?_⟩
  simp only [graphCoverBox, coordBox, Set.mem_univ_pi]
  intro i
  by_cases hi : i.val < d
  · simp only [snocPt, dif_pos hi]
    exact hq ⟨i, hi⟩
  · have hil : i = Fin.last d := by
      apply Fin.ext
      simp only [Fin.val_last]
      omega
    subst i
    change lastCoord p ∈ Set.Icc _ _
    simp only [snocPt, Fin.val_last, Nat.lt_irrefl, dite_eq_right]
    rw [hp.2]
    exact hk.2

/-- Total number of height boxes. -/
def totalGraphVerticalCount (d N : ℕ) (f : Space d → ℝ) : ℝ :=
  ∑ q : Cell d N, (graphVerticalCount f q : ℝ)

lemma graphVerticalCount_cast_le {d N : ℕ} (hN : 0 < N) (f : Space d → ℝ)
    (hmono : ∀ x ∈ closedUnitCube d, ∀ y ∈ closedUnitCube d,
      (∀ i, x i ≤ y i) → f x ≤ f y) (q : Cell d N) :
    (graphVerticalCount f q : ℝ) ≤ 1 + N * gridOsc f q := by
  have hδ := gridOsc_nonneg hN f hmono q
  have hNδ : 0 ≤ (N : ℝ) * gridOsc f q := by positivity
  have h := Nat.floor_le hNδ
  simp only [graphVerticalCount, Nat.cast_add, Nat.cast_one]
  linarith

lemma totalGraphVerticalCount_le {d N : ℕ} (hN : 0 < N) (f : Space d → ℝ)
    (hmono : ∀ x ∈ closedUnitCube d, ∀ y ∈ closedUnitCube d,
      (∀ i, x i ≤ y i) → f x ≤ f y) :
    totalGraphVerticalCount d N f ≤ N ^ d + N * totalOsc d N (sample (N := N) f) := by
  calc
    totalGraphVerticalCount d N f ≤ ∑ q : Cell d N, (1 + N * gridOsc f q) := by
      apply Finset.sum_le_sum
      intro q hq
      exact graphVerticalCount_cast_le hN f hmono q
    _ = N ^ d + N * totalOsc d N (sample (N := N) f) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, one_mul, totalOsc]
      norm_num only [Nat.cast_pow]
      simp_rw [← Finset.mul_sum]
      simp only [gridOsc, mul_one]

lemma scaled_totalGraphVerticalCount_le {d N : ℕ} (hN : 0 < N) (hd : 0 < d)
    (f : Space d → ℝ) {M : ℝ}
    (hmono : ∀ x ∈ closedUnitCube d, ∀ y ∈ closedUnitCube d,
      (∀ i, x i ≤ y i) → f x ≤ f y)
    (hM : ∀ x ∈ closedUnitCube d, |f x| ≤ M) :
    ((N : ℝ)⁻¹) ^ d * totalGraphVerticalCount d N f ≤ 1 + 2 * d * M := by
  cases d with
  | zero => omega
  | succ e =>
      norm_num only [Nat.cast_add, Nat.cast_one] at ⊢
      have htel : ((N : ℝ)⁻¹) ^ e * totalOsc (e + 1) N (sample (N := N) f) ≤
          2 * (e + 1) * M := by
        simpa using weighted_totalOsc_le hN (sample (N := N) f) M
          (fun u hu => abs_sample_le hN hM u hu)
      calc
        ((N : ℝ)⁻¹) ^ (e + 1) * totalGraphVerticalCount (e + 1) N f
            ≤ ((N : ℝ)⁻¹) ^ (e + 1) *
              (N ^ (e + 1) + N * totalOsc (e + 1) N (sample (N := N) f)) := by
          exact mul_le_mul_of_nonneg_left (totalGraphVerticalCount_le hN f hmono)
            (by positivity)
        _ = 1 + ((N : ℝ)⁻¹) ^ e * totalOsc (e + 1) N (sample (N := N) f) := by
          simp only [pow_succ]
          field_simp
          simp only [one_div, inv_pow, mul_add,
            inv_mul_cancel₀ (pow_ne_zero e (by positivity : (N : ℝ) ≠ 0)), one_mul]
        _ ≤ 1 + 2 * (e + 1) * M := add_le_add (le_refl 1) htel

lemma ofReal_totalGraphVerticalCount (d N : ℕ) (f : Space d → ℝ) :
    ENNReal.ofReal (totalGraphVerticalCount d N f) =
      ∑ q : Cell d N, (graphVerticalCount f q : ℝ≥0∞) := by
  rw [totalGraphVerticalCount, ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro q hq
    exact ENNReal.ofReal_natCast _
  · intro q hq
    positivity

/-- Cost of the finite cover by `d`-th powers of diameters. -/
def graphCoverCost (d N : ℕ) (f : Space d → ℝ) : ℝ≥0∞ :=
  ∑ z : GraphCoverIndex d N f, Metric.ediam (graphCoverBox f z) ^ (d : ℝ)

/-- **Uniform `d`-dimensional covering cost for a bounded monotone graph.** -/
theorem graphCoverCost_le {d N : ℕ} (hN : 0 < N) (hd : 0 < d) (f : Space d → ℝ) {M : ℝ}
    (hmono : ∀ x ∈ closedUnitCube d, ∀ y ∈ closedUnitCube d,
      (∀ i, x i ≤ y i) → f x ≤ f y)
    (hM : ∀ x ∈ closedUnitCube d, |f x| ≤ M) :
    graphCoverCost d N f ≤ ENNReal.ofReal (1 + 2 * d * M) := by
  have hscaled := scaled_totalGraphVerticalCount_le hN hd f hmono hM
  calc
    graphCoverCost d N f ≤ ∑ _z : GraphCoverIndex d N f,
        (1 / (N : ℝ≥0∞)) ^ (d : ℝ) := by
      apply Finset.sum_le_sum
      intro z hz
      exact ENNReal.rpow_le_rpow (ediam_graphCoverBox_le hN f z) (by positivity)
    _ = (1 / (N : ℝ≥0∞)) ^ (d : ℝ) * ENNReal.ofReal (totalGraphVerticalCount d N f) := by
      rw [ofReal_totalGraphVerticalCount, Fintype.sum_sigma]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      exact mul_comm _ _
    _ = ENNReal.ofReal (((N : ℝ)⁻¹) ^ d * totalGraphVerticalCount d N f) := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ ((N : ℝ)⁻¹) ^ d),
        ENNReal.ofReal_pow (by positivity : 0 ≤ (N : ℝ)⁻¹)]
      rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast hN), ENNReal.ofReal_natCast]
      simp only [one_div, ENNReal.rpow_natCast]
    _ ≤ ENNReal.ofReal (1 + 2 * d * M) := ENNReal.ofReal_le_ofReal hscaled

/-- Hausdorff `d`-measure bound in the product metric on `Space (d+1)`. -/
theorem hausdorffMeasure_monotone_graph_le {d : ℕ} (hd : 0 < d) (f : Space d → ℝ) {M : ℝ}
    (hmono : ∀ x ∈ closedUnitCube d, ∀ y ∈ closedUnitCube d,
      (∀ i, x i ≤ y i) → f x ≤ f y)
    (hM : ∀ x ∈ closedUnitCube d, |f x| ≤ M) :
    (μH[(d : ℝ)] : MeasureTheory.Measure (Space (d + 1)))
      {p : Space (d + 1) | init p ∈ halfOpenUnitCube d ∧ lastCoord p = f (init p)} ≤
        ENNReal.ofReal (1 + 2 * d * M) := by
  let G : Set (Space (d + 1)) :=
    {p : Space (d + 1) | init p ∈ halfOpenUnitCube d ∧ lastCoord p = f (init p)}
  let r : ℕ → ℝ≥0∞ := fun N => 1 / (N : ℝ≥0∞)
  have hr : Tendsto r atTop (𝓝 0) := by
    dsimp [r]
    simp only [one_div, ENNReal.tendsto_inv_nat_nhds_zero]
  have ht : ∀ᶠ N in atTop, ∀ z : GraphCoverIndex d N f,
      Metric.ediam (graphCoverBox f z) ≤ r N := by
    filter_upwards [eventually_ge_atTop 1] with N hN z
    exact ediam_graphCoverBox_le (by omega) f z
  have hst : ∀ᶠ N in atTop, G ⊆ ⋃ z : GraphCoverIndex d N f, graphCoverBox f z := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact graph_subset_iUnion_graphCoverBox (by omega) f hmono
  have hcover := MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum
    (d : ℝ) G r hr (fun N z => graphCoverBox f z) ht hst
  have hcost : ∀ᶠ N in atTop, graphCoverCost d N f ≤ ENNReal.ofReal (1 + 2 * d * M) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact graphCoverCost_le (by omega) hd f hmono hM
  calc
    (μH[(d : ℝ)] : MeasureTheory.Measure (Space (d + 1))) G
        ≤ liminf (fun N => graphCoverCost d N f) atTop := hcover
    _ ≤ ENNReal.ofReal (1 + 2 * d * M) :=
      Filter.liminf_le_of_frequently_le hcost.frequently

/-- Transport product-metric Hausdorff finiteness to the repository's Euclidean `H`. -/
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

/-- **Finite Euclidean exact-dimensional area of a bounded product-monotone graph**
over a half-open unit cube, in every positive dimension. No continuity,
measurability, differentiability, or definability is assumed. -/
theorem H_monotone_graph_ne_top {d : ℕ} (hd : 0 < d) (f : Space d → ℝ) {M : ℝ}
    (hmono : ∀ x ∈ closedUnitCube d, ∀ y ∈ closedUnitCube d,
      (∀ i, x i ≤ y i) → f x ≤ f y)
    (hM : ∀ x ∈ closedUnitCube d, |f x| ≤ M) :
    H (d + 1) d {p : Space (d + 1) |
      init p ∈ halfOpenUnitCube d ∧ lastCoord p = f (init p)} ≠ ⊤ :=
  H_ne_top_of_product_hausdorffMeasure_ne_top
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hausdorffMeasure_monotone_graph_le hd f hmono hM))

/-- The same finiteness theorem over an arbitrary subset of the unit cube. -/
theorem H_monotone_graph_subset_ne_top {d : ℕ} (hd : 0 < d) (f : Space d → ℝ) {M : ℝ}
    {B : Set (Space d)} (hB : B ⊆ halfOpenUnitCube d)
    (hmono : ∀ x ∈ closedUnitCube d, ∀ y ∈ closedUnitCube d,
      (∀ i, x i ≤ y i) → f x ≤ f y)
    (hM : ∀ x ∈ closedUnitCube d, |f x| ≤ M) :
    H (d + 1) d {p : Space (d + 1) | init p ∈ B ∧ lastCoord p = f (init p)} ≠ ⊤ := by
  apply ne_top_of_le_ne_top (H_monotone_graph_ne_top hd f hmono hM)
  apply measure_mono
  intro p hp
  exact ⟨hB hp.1, hp.2⟩

/-! ### Monotonicity only on the base: the predecessor-supremum extension -/

/-- Base points lying coordinatewise below `x`. -/
def predecessors {d : ℕ} (B : Set (Space d)) (x : Space d) : Set (Space d) :=
  {b | b ∈ B ∧ ∀ i, b i ≤ x i}

/-- Values whose supremum defines the monotone extension. -/
def extensionValues {d : ℕ} (f : Space d → ℝ) (B : Set (Space d)) (M : ℝ)
    (x : Space d) : Set ℝ := insert (-M) (f '' predecessors B x)

/-- The bounded product-monotone extension by predecessor suprema. -/
def monotoneExtension {d : ℕ} (f : Space d → ℝ) (B : Set (Space d)) (M : ℝ) :
    Space d → ℝ := fun x => sSup (extensionValues f B M x)

lemma extensionValues_nonempty {d : ℕ} (f : Space d → ℝ) (B : Set (Space d))
    (M : ℝ) (x : Space d) : (extensionValues f B M x).Nonempty := by
  exact ⟨-M, mem_insert _ _⟩

lemma extensionValues_bddAbove {d : ℕ} {f : Space d → ℝ} {B : Set (Space d)} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ x ∈ B, |f x| ≤ M) (x : Space d) :
    BddAbove (extensionValues f B M x) := by
  refine ⟨M, ?_⟩
  intro z hz
  rcases hz with rfl | ⟨b, hb, rfl⟩
  · linarith
  · exact (abs_le.mp (hM b hb.1)).2

lemma negM_le_monotoneExtension {d : ℕ} {f : Space d → ℝ} {B : Set (Space d)} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ x ∈ B, |f x| ≤ M) (x : Space d) :
    -M ≤ monotoneExtension f B M x :=
  le_csSup (extensionValues_bddAbove hM0 hM x) (mem_insert _ _)

lemma monotoneExtension_le {d : ℕ} {f : Space d → ℝ} {B : Set (Space d)} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ x ∈ B, |f x| ≤ M) (x : Space d) :
    monotoneExtension f B M x ≤ M := by
  apply csSup_le (extensionValues_nonempty f B M x)
  intro z hz
  rcases hz with rfl | ⟨b, hb, rfl⟩
  · linarith
  · exact (abs_le.mp (hM b hb.1)).2

lemma monotoneExtension_mono {d : ℕ} {f : Space d → ℝ} {B : Set (Space d)} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ x ∈ B, |f x| ≤ M) {x y : Space d}
    (hxy : ∀ i, x i ≤ y i) : monotoneExtension f B M x ≤ monotoneExtension f B M y := by
  apply csSup_le_csSup (extensionValues_bddAbove hM0 hM y)
    (extensionValues_nonempty f B M x)
  apply Set.insert_subset_insert
  apply Set.image_mono
  intro b hb
  exact ⟨hb.1, fun i => (hb.2 i).trans (hxy i)⟩

lemma monotoneExtension_eq_on {d : ℕ} {f : Space d → ℝ} {B : Set (Space d)} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ x ∈ B, |f x| ≤ M)
    (hmono : ∀ x ∈ B, ∀ y ∈ B, (∀ i, x i ≤ y i) → f x ≤ f y)
    {x : Space d} (hx : x ∈ B) : monotoneExtension f B M x = f x := by
  apply le_antisymm
  · apply csSup_le (extensionValues_nonempty f B M x)
    intro z hz
    rcases hz with rfl | ⟨b, hb, rfl⟩
    · exact (abs_le.mp (hM x hx)).1
    · exact hmono b hb.1 x hx hb.2
  · apply le_csSup (extensionValues_bddAbove hM0 hM x)
    exact mem_insert_of_mem _ ⟨x, ⟨hx, fun _ => le_rfl⟩, rfl⟩

/-- **Base-local monotonicity suffices.** A bounded product-monotone function on
any base `B` extends to the whole cube, without changing its values on `B`. -/
theorem H_productMonotoneOn_graph_subset_ne_top {d : ℕ} (hd : 0 < d) (f : Space d → ℝ)
    {M : ℝ} {B : Set (Space d)} (hB : B ⊆ halfOpenUnitCube d) (hM0 : 0 ≤ M)
    (hmono : ∀ x ∈ B, ∀ y ∈ B, (∀ i, x i ≤ y i) → f x ≤ f y)
    (hM : ∀ x ∈ B, |f x| ≤ M) :
    H (d + 1) d {p : Space (d + 1) | init p ∈ B ∧ lastCoord p = f (init p)} ≠ ⊤ := by
  let F := monotoneExtension f B M
  have hset : {p : Space (d + 1) | init p ∈ B ∧ lastCoord p = f (init p)} =
      {p : Space (d + 1) | init p ∈ B ∧ lastCoord p = F (init p)} := by
    ext p
    constructor
    · rintro ⟨hp, hval⟩
      exact ⟨hp, hval.trans (monotoneExtension_eq_on hM0 hM hmono hp).symm⟩
    · rintro ⟨hp, hval⟩
      exact ⟨hp, hval.trans (monotoneExtension_eq_on hM0 hM hmono hp)⟩
  rw [hset]
  apply H_monotone_graph_subset_ne_top hd F hB
  · intro x hx y hy hxy
    exact monotoneExtension_mono hM0 hM hxy
  · intro x hx
    exact abs_le.mpr ⟨negM_le_monotoneExtension hM0 hM x,
      monotoneExtension_le hM0 hM x⟩

#print axioms hausdorffMeasure_monotone_graph_le
#print axioms H_monotone_graph_ne_top
#print axioms H_monotone_graph_subset_ne_top
#print axioms H_productMonotoneOn_graph_subset_ne_top
#print axioms graphCoverCost_le

end

end CountingOMinimal.GeneralMonotoneGrid
