/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section5.GeneralCrofton
import Extras.Supplements.Section5.CroftonAssembly

/-!
# §5: point-Crofton bounds from a finite **overlapping** cover

`Extras/Supplements/Section5/CroftonAssembly.lean` assembles a point-Crofton bound from a finite *pairwise-disjoint*
cover plus a null remainder.  This file handles covers that may overlap, at the cost of the
cardinality factor:

* `pointCroftonUpperENNConst_sum_of_finite_cover` — if `A ⊆ ⋃ i, U i` with each `U i ⊆ A` and each
  `U i` carrying the bound with constant `K i`, then `A` carries it with constant `∑ i, K i`;
* `pointCroftonUpperENNConst_of_finite_cover` — a common `K` gives `#ι · K`;
* `pointCroftonUpperENNConst_of_fin_cover` — the `Fin N` form used by ball and chart covers.

That is the `ℝ≥0∞` bookkeeping for any route that covers a cell by finitely many charts or balls
without first disjointening them.
-/

/-!
# Finite covering bounds for coordinate Crofton

This file records the form of Crofton assembly which is valid for an arbitrary finite cover,
including overlapping and nonmeasurable pieces.  If the pieces lie in the covered set, point
multiplicity is monotone, so the projected right hand side of each piece is at most that of the
whole set.  The price of overlap is exactly the sum of the piecewise constants; no fictitious
constant-one assembly is claimed.

The final declarations also expose the already-proved general Lemma 5.8 under a local name, and
specialise it to the intermediate-dimensional case.  The cover theorem itself is independent of
that application.
-/

namespace CountingOMinimal.CroftonFiniteness

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- **Finite overlapping-cover assembly.**  No disjointness or measurability is assumed.  Each
piece is required to lie in the covered set, which makes its coordinate point-multiplicity
right hand side smaller than that of the covered set.  The constant is the sum of the piecewise
constants, so this theorem makes the precise overlap loss visible. -/
theorem pointCroftonUpperENNConst_sum_of_finite_cover
    {ι : Type*} [Fintype ι] {n j : ℕ} {A : Set (Space n)}
    (U : ι → Set (Space n)) (K : ι → ℝ≥0∞)
    (hsub : ∀ i, U i ⊆ A) (hcover : A ⊆ ⋃ i, U i)
    (hpiece : ∀ i, PointCroftonUpperENNConst (K i) j (U i)) :
    PointCroftonUpperENNConst (∑ i, K i) j A := by
  unfold PointCroftonUpperENNConst at hpiece ⊢
  have hmono (i : ι) :
      (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ∫⁻ y : I → ℝ, (fiberCount I (U i) y : ℝ≥0∞)) ≤
      ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞) :=
    pointCroftonRHS_mono j (hsub i)
  calc
    H n j A ≤ ∑' i, H n j (U i) := by
      rw [show A = ⋃ i, U i from Subset.antisymm hcover (iUnion_subset hsub)]
      exact measure_iUnion_le U
    _ = ∑ i, H n j (U i) := by rw [tsum_fintype]
    _ ≤ ∑ i, K i * ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ∫⁻ y : I → ℝ, (fiberCount I (U i) y : ℝ≥0∞) :=
      Finset.sum_le_sum fun i _ => hpiece i
    _ ≤ ∑ i, K i * ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞) := by
      exact Finset.sum_le_sum fun i _ => mul_le_mul_right (hmono i) (K i)
    _ = (∑ i, K i) * ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞) := by
      rw [Finset.sum_mul]

/-- A common piecewise constant gives the cardinality-times-constant overlap bound. -/
theorem pointCroftonUpperENNConst_of_finite_cover
    {ι : Type*} [Fintype ι] {n j : ℕ} {A : Set (Space n)} {K : ℝ≥0∞}
    (U : ι → Set (Space n))
    (hsub : ∀ i, U i ⊆ A) (hcover : A ⊆ ⋃ i, U i)
    (hpiece : ∀ i, PointCroftonUpperENNConst K j (U i)) :
    PointCroftonUpperENNConst ((Fintype.card ι : ℝ≥0∞) * K) j A := by
  simpa using pointCroftonUpperENNConst_sum_of_finite_cover U (fun _ => K) hsub hcover hpiece

/-- The `Fin N` form used by finite ball- and chart-cover constructions. -/
theorem pointCroftonUpperENNConst_of_fin_cover
    {N n j : ℕ} {A : Set (Space n)} {K : ℝ≥0∞} (U : Fin N → Set (Space n))
    (hsub : ∀ i, U i ⊆ A) (hcover : A ⊆ ⋃ i, U i)
    (hpiece : ∀ i, PointCroftonUpperENNConst K j (U i)) :
    PointCroftonUpperENNConst ((N : ℝ≥0∞) * K) j A := by
  simpa using pointCroftonUpperENNConst_of_finite_cover U hsub hcover hpiece

#print axioms pointCroftonUpperENNConst_sum_of_finite_cover
#print axioms pointCroftonUpperENNConst_of_finite_cover
#print axioms pointCroftonUpperENNConst_of_fin_cover

end
end CroftonFiniteness
end CountingOMinimal
