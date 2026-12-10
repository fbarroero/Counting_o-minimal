/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section5.FedererCrofton

/-!
# §5: the glue layer for coordinate point Crofton

Assembling a point-Crofton bound from pieces needs three things, all proved here for general `j` and
independently of any chart method:

* `fiberCount_mono`, `pointCroftonRHS_mono` — point multiplicity, and its integral sum over the
  coordinate projections, are monotone in the set;
* `pointCroftonUpperENN_union_null`, `pointCroftonUpperENN_of_subset_diff_null` — a point-Crofton
  bound survives adding an `H^j`-null set, and passes from `A ⊆ C` when `H^j(C \ A) = 0` (with the
  `Const`-scaled versions);
* `pointCroftonUpperENN_of_finite_disjoint_null_cover` — **the assembly**: the bound for a set
  follows from the bound on the members of a finite pairwise-disjoint cover together with an
  `H^j`-null remainder.

This is the `ℝ≥0∞` bookkeeping every chart or exhaustion route to `CellPointCroftonUpperENN` needs.
-/

namespace CountingOMinimal
namespace CroftonFiniteness

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- Point multiplicity is monotone in the set, with no measurability hypothesis. -/
theorem fiberCount_mono {n : ℕ} {A B : Set (Space n)} (hAB : A ⊆ B)
    (I : Finset (Fin n)) (y : I → ℝ) :
    (fiberCount I A y : ℝ≥0∞) ≤ fiberCount I B y := by
  unfold fiberCount
  gcongr

/-- The sum of coordinate point-multiplicity integrals is monotone in the set. -/
theorem pointCroftonRHS_mono {n : ℕ} (j : ℕ) {A B : Set (Space n)}
    (hAB : A ⊆ B) :
    (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
      ∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞)) ≤
    ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
      ∫⁻ y : I → ℝ, (fiberCount I B y : ℝ≥0∞) := by
  apply Finset.sum_le_sum
  intro I _hI
  apply lintegral_mono
  intro y
  exact fiberCount_mono hAB I y

/-- Adding a set of `H^j`-measure zero preserves the untruncated point-Crofton
upper bound. Neither set is assumed measurable. -/
theorem pointCroftonUpperENN_union_null {n j : ℕ} {A N : Set (Space n)}
    (hN : H n j N = 0) (hA : PointCroftonUpperENN j A) :
    PointCroftonUpperENN j (A ∪ N) := by
  unfold PointCroftonUpperENN at hA ⊢
  calc
    H n j (A ∪ N) ≤ H n j A + H n j N := measure_union_le _ _
    _ = H n j A := by rw [hN, add_zero]
    _ ≤ _ := hA
    _ ≤ _ := pointCroftonRHS_mono j (subset_union_left : A ⊆ A ∪ N)

/-- A set satisfies point Crofton as soon as it has a subset satisfying point
Crofton whose relative complement is `H^j`-null. -/
theorem pointCroftonUpperENN_of_subset_diff_null {n j : ℕ}
    {A C : Set (Space n)} (hAC : A ⊆ C) (hnull : H n j (C \ A) = 0)
    (hA : PointCroftonUpperENN j A) : PointCroftonUpperENN j C := by
  unfold PointCroftonUpperENN at hA ⊢
  calc
    H n j C = H n j A := (measure_eq_measure_of_null_sdiff hAC hnull).symm
    _ ≤ _ := hA
    _ ≤ _ := pointCroftonRHS_mono j hAC

/-- Null exceptional sets can also be added in the constant-factor form,
without changing the constant. -/
theorem pointCroftonUpperENNConst_union_null {n j : ℕ} {K : ℝ≥0∞}
    {A N : Set (Space n)} (hN : H n j N = 0)
    (hA : PointCroftonUpperENNConst K j A) :
    PointCroftonUpperENNConst K j (A ∪ N) := by
  unfold PointCroftonUpperENNConst at hA ⊢
  calc
    H n j (A ∪ N) ≤ H n j A + H n j N := measure_union_le _ _
    _ = H n j A := by rw [hN, add_zero]
    _ ≤ _ := hA
    _ ≤ K * (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ∫⁻ y : I → ℝ, (fiberCount I (A ∪ N) y : ℝ≥0∞)) :=
      by
        apply mul_le_mul_right
        exact pointCroftonRHS_mono j (subset_union_left : A ⊆ A ∪ N)

/-- The constant-factor point-Crofton bound passes from a subset whose
relative complement is `H^j`-null, with the same constant. -/
theorem pointCroftonUpperENNConst_of_subset_diff_null {n j : ℕ} {K : ℝ≥0∞}
    {A C : Set (Space n)} (hAC : A ⊆ C) (hnull : H n j (C \ A) = 0)
    (hA : PointCroftonUpperENNConst K j A) :
    PointCroftonUpperENNConst K j C := by
  unfold PointCroftonUpperENNConst at hA ⊢
  calc
    H n j C = H n j A := (measure_eq_measure_of_null_sdiff hAC hnull).symm
    _ ≤ _ := hA
    _ ≤ K * (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ∫⁻ y : I → ℝ, (fiberCount I C y : ℝ≥0∞)) :=
      by
        apply mul_le_mul_right
        exact pointCroftonRHS_mono j hAC

/-- A finite family of pairwise-disjoint good pieces, together with an
arbitrary `H^j`-null residual, gives point Crofton on the whole set. The
pieces need only be subsets of the ambient set; they need not cover it
pointwise. -/
theorem pointCroftonUpperENN_of_finite_disjoint_null_cover {n j : ℕ}
    {C : Set (Space n)} (D : Finset (Set (Space n)))
    (hsub : ⋃₀ (D : Set (Set (Space n))) ⊆ C)
    (hdisj : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B)
    (hpiece : ∀ A ∈ D, PointCroftonUpperENN j A)
    (hnull : H n j (C \ ⋃₀ (D : Set (Set (Space n)))) = 0) :
    PointCroftonUpperENN j C :=
  pointCroftonUpperENN_of_subset_diff_null hsub hnull
    (pointCroftonUpperENN_sUnion_finset D hdisj hpiece)

#print axioms fiberCount_mono
#print axioms pointCroftonRHS_mono
#print axioms pointCroftonUpperENN_union_null
#print axioms pointCroftonUpperENN_of_subset_diff_null
#print axioms pointCroftonUpperENNConst_union_null
#print axioms pointCroftonUpperENNConst_of_subset_diff_null
#print axioms pointCroftonUpperENN_of_finite_disjoint_null_cover

end
end CroftonFiniteness
end CountingOMinimal
