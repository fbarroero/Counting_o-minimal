/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section5.GeneralCrofton
import CountingOMinimal.Section5.FedererAssembly

/-!
# §5: the coordinate Crofton bound without boundedness, and a second proof of Lemma 5.8

The scaled point-Crofton bound of `Section5/GeneralCrofton.lean` was proved for **bounded** definable
sets.  This file removes that hypothesis by a countable exhaustion:

* `boundedShell A k = A ∩ (ball k \ ball (k-1))` — a countable partition of any `A` into bounded,
  pairwise disjoint, definable shells (`boundedShell_pairwise_disjoint`, `iUnion_boundedShell`);
* **`pointCroftonUpperENNConst_definable_dim_le_unbounded`** — the scaled point-Crofton bound
  `PointCroftonUpperENNConst (regularAreaConst j n) j A` for a definable `A` with `dim A ≤ j` and
  **no boundedness assumption**, by countable point-multiplicity assembly over the shells;
* `pointCroftonUpperENNConst_cell_unbounded` — the same for a cell of its exact positive proper index,
  with no boundedness;
* `lemma_5_8_unbounded_exhaustion` — **Lemma 5.8 verbatim, a second proof**, with `E` independent of
  `T` (boundedness is used only for the finiteness and (5.2) steps, as in the paper).

This answers the stronger residual `CellPointCroftonUpperENN` of `Section5/CellPointCrofton.lean` in
scaled form, which is what the §5 statement layer needs.
-/

/-!
# Bounded exhaustion for the scaled coordinate Crofton inequality

The chart argument in `GeneralCrofton` applies to bounded definable sets.  This
file removes that boundedness assumption without any measurability hypothesis:
a set is partitioned into its intersections with bounded concentric shells,
and point Crofton is assembled over the resulting pairwise-disjoint countable
family.  The constant is unchanged.
-/

namespace CountingOMinimal.GeneralCrofton

open MeasureTheory Set Function Bornology Filter Topology
open scoped ENNReal NNReal MeasureTheory BigOperators ContDiff
open CroftonFiniteness MaximalRank CodimOne GraphChart

noncomputable section

/-- The intersection of `A` with the shell between radii `k` and `k + 1`. -/
def boundedShell {n : ℕ} (A : Set (Space n)) (k : ℕ) : Set (Space n) :=
  A ∩ (Metric.ball 0 ((k : ℝ) + 1) \ Metric.ball 0 (k : ℝ))

lemma boundedShell_subset {n : ℕ} {A : Set (Space n)} {k : ℕ} :
    boundedShell A k ⊆ A := inter_subset_left

lemma boundedShell_subset_ball {n : ℕ} {A : Set (Space n)} {k : ℕ} :
    boundedShell A k ⊆ Metric.ball 0 ((k : ℝ) + 1) :=
  inter_subset_right.trans diff_subset

lemma isBounded_boundedShell {n : ℕ} {A : Set (Space n)} {k : ℕ} :
    IsBounded (boundedShell A k) :=
  Metric.isBounded_ball.subset boundedShell_subset_ball

lemma definable_boundedShell (S : OMinStructure) {n : ℕ} {A : Set (Space n)}
    (hA : S.Definable n A) (k : ℕ) : S.Definable n (boundedShell A k) := by
  have houter : S.Definable n (Metric.ball (0 : Space n) ((k : ℝ) + 1)) :=
    definable_ball _ (by positivity)
  have hinner : S.Definable n (Metric.ball (0 : Space n) (k : ℝ)) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using S.definable_empty n
    · exact definable_ball _ (by exact_mod_cast hk)
  exact S.definable_inter hA
    (S.definable_inter houter (S.definable_compl n hinner))

lemma boundedShell_pairwise_disjoint {n : ℕ} (A : Set (Space n)) :
    Pairwise (Disjoint on boundedShell A) := by
  intro i j hij
  change Disjoint (boundedShell A i) (boundedShell A j)
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hi_lower : (i : ℝ) ≤ dist x 0 := by
    exact not_lt.mp (by simpa only [Metric.mem_ball] using hxi.2.2)
  have hi_upper : dist x 0 < (i : ℝ) + 1 := by
    simpa only [Metric.mem_ball] using hxi.2.1
  have hj_lower : (j : ℝ) ≤ dist x 0 := by
    exact not_lt.mp (by simpa only [Metric.mem_ball] using hxj.2.2)
  have hj_upper : dist x 0 < (j : ℝ) + 1 := by
    simpa only [Metric.mem_ball] using hxj.2.1
  rcases lt_or_gt_of_ne hij with hij' | hji'
  · have hcast : (i : ℝ) + 1 ≤ (j : ℝ) := by
      exact_mod_cast (Nat.succ_le_iff.mpr hij')
    linarith
  · have hcast : (j : ℝ) + 1 ≤ (i : ℝ) := by
      exact_mod_cast (Nat.succ_le_iff.mpr hji')
    linarith

lemma iUnion_boundedShell {n : ℕ} (A : Set (Space n)) :
    (⋃ k, boundedShell A k) = A := by
  apply Set.Subset.antisymm
  · exact iUnion_subset fun _ => boundedShell_subset
  · intro x hx
    let k := ⌊dist x 0⌋₊
    have hlo : (k : ℝ) ≤ dist x 0 := Nat.floor_le dist_nonneg
    have hhi : dist x 0 < (k : ℝ) + 1 := by
      simpa [k] using Nat.lt_floor_add_one (dist x 0)
    refine mem_iUnion.mpr ⟨k, hx, Metric.mem_ball.mpr hhi, ?_⟩
    intro hxinner
    exact (not_lt_of_ge hlo) (Metric.mem_ball.mp hxinner)

/-- **Scaled point Crofton for unbounded definable sets.**  Only the dimension
bound is needed; boundedness in the chart formulation is eliminated by the
bounded-shell partition. -/
theorem pointCroftonUpperENNConst_definable_dim_le_unbounded (S : OMinStructure)
    {n j : ℕ} (hn : 0 < n) (hj : 0 < j) (hjn : j < n) {A : Set (Space n)}
    (hA : S.Definable n A) (hdim : dim S n A ≤ (j : WithBot ℕ)) :
    PointCroftonUpperENNConst (regularAreaConst j n) j A := by
  rw [← iUnion_boundedShell A]
  apply pointCroftonUpperENNConst_iUnion (boundedShell_pairwise_disjoint A)
  intro k
  simpa only [PointCroftonUpperENNConst, ScaledFiberCrofton, coordinateFiberSum] using
    scaledFiberCrofton_definable_dim_le S hn hj hjn
      (definable_boundedShell S hA k) (isBounded_boundedShell (A := A) (k := k))
      ((dim_mono (boundedShell_subset (A := A) (k := k))).trans hdim)

/-- In particular, the analytic scaled bound holds for cells of their exact
positive proper index, with no boundedness assumption on the cell. -/
theorem pointCroftonUpperENNConst_cell_unbounded (S : OMinStructure)
    {n j : ℕ} {C : Set (Space n)} (hC : IsCell S n C j)
    (hj : 1 ≤ j) (hjn : j < n) :
    PointCroftonUpperENNConst (regularAreaConst j n) j C := by
  apply pointCroftonUpperENNConst_definable_dim_le_unbounded S (by omega) (by omega) hjn
    (IsCell.definable S hC)
  rw [dim_cell hC]

/-- **Lemma 5.8 in every dimension**, with constants independent of the family
parameter.  The proper-codimension case uses the unbounded-shell theorem above;
boundedness is needed only for the finiteness and (5.2) steps. -/
theorem lemma_5_8_unbounded_exhaustion {m n : ℕ} (S : OMinStructure)
    (Z : Set (Space (m + n))) (hZ : S.IsDefinableFamily Z)
    (j : ℕ) (hj : 1 ≤ j) (hbdd : ∀ T : Space m, Bornology.IsBounded (fiber Z T))
    (hdim : ∀ T : Space m, dim S n (fiber Z T) ≤ (j : WithBot ℕ)) :
    ∃ E : Finset (Fin n) → ℝ, ∀ T : Space m,
      (H n j).real (fiber Z T) ≤
        ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          E I * volume.real (I.restrict '' fiber Z T) := by
  classical
  by_cases hjn : n ≤ j
  · exact lemma_5_8_of_le S Z hZ (j := j) hj hbdd hdim hjn
  have hjn' : j < n := Nat.lt_of_not_ge hjn
  have hn : 0 < n := by omega
  let K : ℝ≥0∞ := regularAreaConst j n
  let P := Finset.powersetCard j (Finset.univ : Finset (Fin n))
  have hreal (T : Space m) : (H n j).real (fiber Z T) ≤
      K.toReal * ∑ I ∈ P, fiberIntegral I (fiber Z T) := by
    have hupper : H n j (fiber Z T) ≤ K * ∑ I ∈ P,
        ∫⁻ y : I → ℝ, (fiberCount I (fiber Z T) y : ℝ≥0∞) := by
      simpa only [K, P, PointCroftonUpperENNConst] using
        pointCroftonUpperENNConst_definable_dim_le_unbounded S hn (by omega) hjn'
          (lemma_3_1_vi_proof S hZ T) (hdim T)
    have hItop (I : Finset (Fin n)) (hI : I ∈ P) :
        (∫⁻ y : I → ℝ, (fiberCount I (fiber Z T) y : ℝ≥0∞)) ≠ ⊤ := by
      apply fiberLintegral_ne_top_of_bounded_dim_le S hn Z hZ I hbdd _ T
      intro U
      rw [show I.card = j from (Finset.mem_powersetCard.mp hI).2]
      exact hdim U
    have hQtop : (∑ I ∈ P, ∫⁻ y : I → ℝ,
        (fiberCount I (fiber Z T) y : ℝ≥0∞)) ≠ ⊤ := ENNReal.sum_ne_top.mpr hItop
    have hKtop : K ≠ ⊤ := regularAreaConst_ne_top j n
    change (H n j (fiber Z T)).toReal ≤ _
    calc
      (H n j (fiber Z T)).toReal ≤ (K * ∑ I ∈ P, ∫⁻ y : I → ℝ,
          (fiberCount I (fiber Z T) y : ℝ≥0∞)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hKtop hQtop) hupper
      _ = K.toReal * (∑ I ∈ P, ∫⁻ y : I → ℝ,
          (fiberCount I (fiber Z T) y : ℝ≥0∞)).toReal := ENNReal.toReal_mul
      _ = K.toReal * ∑ I ∈ P, fiberIntegral I (fiber Z T) := by
        rw [ENNReal.toReal_sum hItop]
        rfl
  have hchoice : ∀ I : Finset (Fin n), ∃ E : ℝ, I ∈ P → ∀ T : Space m,
      fiberIntegral I (fiber Z T) ≤ E * volume.real (I.restrict '' fiber Z T) := by
    intro I
    by_cases hI : I ∈ P
    · obtain ⟨E, hE⟩ := eq_5_2_proved S Z hZ j hj hbdd hdim I hI
      exact ⟨E, fun _ => hE⟩
    · exact ⟨0, fun h => (hI h).elim⟩
  choose E hE using hchoice
  refine ⟨fun I => K.toReal * E I, fun T => (hreal T).trans ?_⟩
  calc
    K.toReal * (∑ I ∈ P, fiberIntegral I (fiber Z T)) ≤
        K.toReal * ∑ I ∈ P, E I * volume.real (I.restrict '' fiber Z T) := by
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      exact Finset.sum_le_sum fun I hI => hE I hI T
    _ = ∑ I ∈ P, (K.toReal * E I) * volume.real (I.restrict '' fiber Z T) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro I hI
      ring

#print axioms boundedShell_pairwise_disjoint
#print axioms iUnion_boundedShell
#print axioms pointCroftonUpperENNConst_definable_dim_le_unbounded
#print axioms pointCroftonUpperENNConst_cell_unbounded
#print axioms lemma_5_8_unbounded_exhaustion

end
end CountingOMinimal.GeneralCrofton
