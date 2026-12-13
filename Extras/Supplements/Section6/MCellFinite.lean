/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section5.MCellArcs
import Extras.Supplements.Section5.SurfacesInR3
import CountingOMinimal.Section6.HFinite
import CountingOMinimal.Section6.Core

/-!
# §6: the finiteness residual — M-cell bridge, and unconditional for ambient dimension ≤ 3

* `boundedDefinableHFinite_of_finitePermutedMCellChartsFromTwo` — the M-cell decomposition
  property of `Section5/MCellArcs.lean` implies `BoundedDefinableHFinite S`, through the cell
  assembly of `Section6/HFinite.lean`; the index-one cells are unconditional
  (`OneDim.isHJRctifiable_cell_of_index_one`), and index `≥ 2` is where the permuted charts enter;
* `boundedCellExactRectifiable_of_finitePermutedMCellChartsFromTwo`,
  `boundedCellExactMeasureFinite_of_finitePermutedMCellChartsFromTwo` — the cell forms;
* `boundedDefinableHFinite_of_ambient_le_three` — **unconditional, every `j`, for ambient
  dimension `n ≤ 3`**, from the bounded-cell finiteness already proved for `Space 0`, `Space 1`,
  `Space 2` and `Space 3`.  (The `j ≤ 1` case is unconditional in every ambient dimension already;
  see `HFinite.lean`.)

What is *not* proved: the general residual.  For ambient dimension `n ≥ 4` it is the bounded
graph-cell `H²`-finiteness of `Section5/TwoDimAssembly.lean`, or the full M-cell chart property.
-/

namespace CountingOMinimal

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory

noncomputable section

/-- Extract the exact-dimensional finiteness clause from rectifiability. -/
theorem IsHJRctifiable.measure_ne_top' {n j : ℕ} {A : Set (Space n)}
    (hA : IsHJRctifiable A j) : H n j A ≠ ⊤ :=
  hA.choose_spec.2.2.2.2

/-- A recursively defined M-cell has finite Hausdorff measure at its own index. -/
theorem MCellArcs.IsMCell.measure_ne_top {n d : ℕ} {C : Set (Space n)}
    (hC : MCellArcs.IsMCell n C d) : H n d C ≠ ⊤ :=
  hC.isHJRctifiable.measure_ne_top'

/-- The finite permuted M-cell decomposition hypothesis gives exact rectifiability
of every bounded cell.  Index one is unconditional; indices zero and `n` are
handled by the general reduction. -/
theorem boundedCellExactRectifiable_of_finitePermutedMCellChartsFromTwo
    (S : OMinStructure) (regular : MCellArcs.FinitePermutedMCellChartsFromTwo S) :
    BoundedCellExactRectifiable S := by
  apply boundedCellExactRectifiable_of_positiveProper
  intro n C d hC hd hdn hbdd
  by_cases hd1 : d = 1
  · subst d
    exact OneDim.isHJRctifiable_cell_of_index_one S hC hbdd
  · have hd2 : 2 ≤ d := by omega
    exact (regular hC hd2 hdn hbdd).isHJRctifiable

/-- In particular, the M-cell decomposition hypothesis proves the cell form of
exact-dimensional Hausdorff-measure finiteness. -/
theorem boundedCellExactMeasureFinite_of_finitePermutedMCellChartsFromTwo
    (S : OMinStructure) (regular : MCellArcs.FinitePermutedMCellChartsFromTwo S) :
    BoundedCellExactMeasureFinite S := by
  intro n C d hC hbdd
  exact (boundedCellExactRectifiable_of_finitePermutedMCellChartsFromTwo S regular
    hC hbdd).measure_ne_top'

/-- The remaining flatness/coordinate-choice input in the M-cell route implies
the exact Section 6 bounded-definable finiteness residual. -/
theorem boundedDefinableHFinite_of_finitePermutedMCellChartsFromTwo
    (S : OMinStructure) (regular : MCellArcs.FinitePermutedMCellChartsFromTwo S) :
    BoundedDefinableHFinite S := by
  classical
  have cells : BoundedCellExactRectifiable S :=
    boundedCellExactRectifiable_of_finitePermutedMCellChartsFromTwo S regular
  intro n j A hdef hbdd hdim
  by_cases hn : n = 0
  · subst n
    by_cases hj : j = 0
    · subst j
      exact H_ne_top_of_isBounded hbdd
    · have hj0 : 0 < j := Nat.pos_of_ne_zero hj
      have hnull := (isHJRctifiable_top_of_isBounded (A := A) hbdd).higher_measure_eq_zero hj0
      rw [hnull]
      exact ENNReal.zero_ne_top
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    obtain ⟨D, hDcell, _hDdisj, hDcover, hDadapted⟩ :=
      theorem36Hypothesis_unconditional (S := S) n hnpos A hdef
    let E : Finset (Set (Space n)) := D.filter (fun C => C ⊆ A)
    have hAE : A = ⋃₀ (E : Set (Set (Space n))) := by
      apply Subset.antisymm
      · intro x hxA
        obtain ⟨C, hCD, hxC⟩ := hDcover x
        have hCA : C ⊆ A := by
          rcases hDadapted C hCD with hCA | hdisj
          · exact hCA
          · exact False.elim (Set.disjoint_left.1 hdisj hxC hxA)
        exact ⟨C, by simp [E, hCD, hCA], hxC⟩
      · intro x hx
        obtain ⟨C, hCE, hxC⟩ := hx
        exact ((Finset.mem_filter.1 hCE).2) hxC
    rw [hAE, sUnion_eq_biUnion]
    apply measure_biUnion_ne_top E.finite_toSet
    intro C hCE
    have hdata : C ∈ D ∧ C ⊆ A := Finset.mem_filter.1 hCE
    obtain ⟨e, hC⟩ := hDcell C hdata.1
    have hej : e ≤ j := (dim_le_iff (S := S)).1 hdim C e hC hdata.2
    have hCbdd : Bornology.IsBounded C := hbdd.subset hdata.2
    rcases hej.eq_or_lt with he | he
    · subst e
      exact (cells hC hCbdd).measure_ne_top'
    · have hnull := (cells hC hCbdd).higher_measure_eq_zero he
      rw [hnull]
      exact ENNReal.zero_ne_top

/-- Every bounded cell on the line is rectifiable at its own index. -/
theorem boundedCellExactRectifiable_space_one (S : OMinStructure)
    {C : Set (Space 1)} {d : ℕ} (hC : IsCell S 1 C d)
    (hbdd : Bornology.IsBounded C) : IsHJRctifiable C d := by
  have hd : d ≤ 1 := hC.index_le
  interval_cases d
  · exact hC.isHJRctifiable_zero
  · exact OneDim.isHJRctifiable_cell_of_index_one S hC hbdd

/-- The Section 6 finiteness residual for subsets of `Space 0`. -/
theorem boundedDefinableHFinite_space_zero (S : OMinStructure)
    {j : ℕ} (A : Set (Space 0)) (_hdef : S.Definable 0 A)
    (hbdd : Bornology.IsBounded A) (_hdim : dim S 0 A ≤ (j : WithBot ℕ)) :
    H 0 j A ≠ ⊤ := by
  by_cases hj : j = 0
  · subst j
    exact H_ne_top_of_isBounded hbdd
  · have hnull := (isHJRctifiable_top_of_isBounded (A := A) hbdd).higher_measure_eq_zero
      (Nat.pos_of_ne_zero hj)
    rw [hnull]
    exact ENNReal.zero_ne_top

/-- The Section 6 finiteness residual on the line, for every `j`. -/
theorem boundedDefinableHFinite_space_one (S : OMinStructure)
    {j : ℕ} (A : Set (Space 1)) (hdef : S.Definable 1 A)
    (hbdd : Bornology.IsBounded A) (hdim : dim S 1 A ≤ (j : WithBot ℕ)) :
    H 1 j A ≠ ⊤ := by
  exact H_ne_top_of_dim_le_of_cell_rectification S A hdef hbdd hdim
    (fun C _e hC hCA => boundedCellExactRectifiable_space_one S hC (hbdd.subset hCA))

/-- Every bounded cell in the plane is rectifiable at its own index. -/
theorem boundedCellExactRectifiable_space_two (S : OMinStructure)
    {C : Set (Space 2)} {d : ℕ} (hC : IsCell S 2 C d)
    (hbdd : Bornology.IsBounded C) : IsHJRctifiable C d := by
  have hd : d ≤ 2 := hC.index_le
  interval_cases d
  · exact hC.isHJRctifiable_zero
  · exact OneDim.isHJRctifiable_cell_of_index_one S hC hbdd
  · exact isHJRctifiable_cell_two_of_measure_finite S hC
      (bounded_cell_two_measure_finite_space_two S hC hbdd)

/-- Every bounded cell in three-space is rectifiable at its own index. -/
theorem boundedCellExactRectifiable_space_three (S : OMinStructure)
    {C : Set (Space 3)} {d : ℕ} (hC : IsCell S 3 C d)
    (hbdd : Bornology.IsBounded C) : IsHJRctifiable C d := by
  have hd : d ≤ 3 := hC.index_le
  interval_cases d
  · exact hC.isHJRctifiable_zero
  · exact OneDim.isHJRctifiable_cell_of_index_one S hC hbdd
  · exact isHJRctifiable_cell_two_of_measure_finite S hC
      (bounded_cell_two_measure_finite_space_three S hC hbdd)
  · exact isHJRctifiable_top_of_isBounded hbdd

/-- The complete Section 6 finiteness residual is unconditional in the plane,
for every Hausdorff dimension `j`. -/
theorem boundedDefinableHFinite_space_two (S : OMinStructure)
    {j : ℕ} (A : Set (Space 2)) (hdef : S.Definable 2 A)
    (hbdd : Bornology.IsBounded A) (hdim : dim S 2 A ≤ (j : WithBot ℕ)) :
    H 2 j A ≠ ⊤ := by
  exact H_ne_top_of_dim_le_of_cell_rectification S A hdef hbdd hdim
    (fun C _e hC hCA => boundedCellExactRectifiable_space_two S hC (hbdd.subset hCA))

/-- The complete Section 6 finiteness residual is unconditional in three-space,
for every Hausdorff dimension `j`. -/
theorem boundedDefinableHFinite_space_three (S : OMinStructure)
    {j : ℕ} (A : Set (Space 3)) (hdef : S.Definable 3 A)
    (hbdd : Bornology.IsBounded A) (hdim : dim S 3 A ≤ (j : WithBot ℕ)) :
    H 3 j A ≠ ⊤ := by
  exact H_ne_top_of_dim_le_of_cell_rectification S A hdef hbdd hdim
    (fun C _e hC hCA => boundedCellExactRectifiable_space_three S hC (hbdd.subset hCA))

/-- Unconditional Section 6 finiteness in every ambient dimension at most three,
without any restriction on the Hausdorff dimension `j`. -/
theorem boundedDefinableHFinite_of_ambient_le_three (S : OMinStructure)
    {n j : ℕ} (A : Set (Space n)) (hdef : S.Definable n A)
    (hbdd : Bornology.IsBounded A) (hdim : dim S n A ≤ (j : WithBot ℕ))
    (hn : n ≤ 3) : H n j A ≠ ⊤ := by
  interval_cases n
  · exact boundedDefinableHFinite_space_zero S A hdef hbdd hdim
  · exact boundedDefinableHFinite_space_one S A hdef hbdd hdim
  · exact boundedDefinableHFinite_space_two S A hdef hbdd hdim
  · exact boundedDefinableHFinite_space_three S A hdef hbdd hdim

end
end CountingOMinimal

#print axioms CountingOMinimal.MCellArcs.IsMCell.measure_ne_top
#print axioms CountingOMinimal.boundedCellExactRectifiable_of_finitePermutedMCellChartsFromTwo
#print axioms CountingOMinimal.boundedCellExactMeasureFinite_of_finitePermutedMCellChartsFromTwo
#print axioms CountingOMinimal.boundedDefinableHFinite_of_finitePermutedMCellChartsFromTwo
#print axioms CountingOMinimal.boundedCellExactRectifiable_space_one
#print axioms CountingOMinimal.boundedCellExactRectifiable_space_two
#print axioms CountingOMinimal.boundedCellExactRectifiable_space_three
#print axioms CountingOMinimal.boundedDefinableHFinite_space_zero
#print axioms CountingOMinimal.boundedDefinableHFinite_space_one
#print axioms CountingOMinimal.boundedDefinableHFinite_space_two
#print axioms CountingOMinimal.boundedDefinableHFinite_space_three
#print axioms CountingOMinimal.boundedDefinableHFinite_of_ambient_le_three
