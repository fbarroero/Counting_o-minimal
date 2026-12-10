/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section5.FiniteCharts
import CountingOMinimal.Section5.TwoDimAssembly
import CountingOMinimal.Section6.Core

/-!
# §6: the finite-`H^j` residual, reduced to §5's cell-rectification properties

`BoundedDefinableHFinite S` (a bounded definable set of dimension `≤ j` has finite `H^j`) is the
second residual named in `Core.lean`.  This file assembles it from a cell decomposition, and
records what is *unconditional*:

* `H_ne_top_of_dim_le_of_cell_rectification` — the assembly: an adapted finite cell partition of
  `A` (`theorem36Hypothesis_unconditional`), index `= j` cells from the finiteness field of
  `IsHJRctifiable`, index `< j` cells from `higher_measure_eq_zero`, and `j ≥ n` from boundedness
  or nullity;
* `boundedDefinableHFinite_of_cellExactRectifiable` — §5's `BoundedCellExactRectifiable` implies
  the residual;
* `boundedDefinableHFinite_of_finiteLipschitzCellChartsFromTwo` — **§5's finite Lipschitz chart
  property implies the residual**, so one proof of that property closes §6's finiteness input too;
* `boundedDefinableHFinite_at_most_one` — **unconditional** for `j ≤ 1` (points and the `d = 1`
  rectification of `Section5/DimensionOne.lean`);
* `boundedDefinableHFinite_at_most_two_of_cellMeasureFinite`,
  `..._of_graphMeasureFinite` — `j ≤ 2`, including sets of dimension below two, from the
  corresponding `Section5/TwoDimAssembly.lean` properties.

The general residual is *not* proved here: through this assembly it is the statement that bounded
`d`-cells have finite `H^d`, which is the open half of Proposition 5.6.
-/

namespace CountingOMinimal

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory

noncomputable section

/-- Finite-measure assembly at a fixed Hausdorff dimension. -/
theorem H_ne_top_of_dim_le_of_cell_rectification
    (S : OMinStructure) {n j : ℕ} (A : Set (Space n))
    (hdef : S.Definable n A) (hbdd : Bornology.IsBounded A)
    (hdim : dim S n A ≤ (j : WithBot ℕ))
    (hcell : ∀ (C : Set (Space n)) (e : ℕ), IsCell S n C e → C ⊆ A →
      IsHJRctifiable C e) : H n j A ≠ ⊤ := by
  classical
  by_cases hjn : j < n
  · have hn : 0 < n := by omega
    obtain ⟨D, hDcell, _hDdisj, hDcover, hDadapted⟩ :=
      theorem36Hypothesis_unconditional (S := S) n hn A hdef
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
    refine measure_biUnion_ne_top E.finite_toSet ?_
    intro C hCE
    have hdata : C ∈ D ∧ C ⊆ A := Finset.mem_filter.1 hCE
    obtain ⟨e, hC⟩ := hDcell C hdata.1
    have hej : e ≤ j := by
      have h := (le_dim_of_cell hC hdata.2).trans hdim
      exact_mod_cast h
    rcases hcell C e hC hdata.2 with ⟨T, hTc, hTrect, hdiff₁, hdiff₂, hfin⟩
    rcases hej.eq_or_lt with he | he
    · subst e
      exact hfin
    · have hzero : H n j C = 0 :=
        IsHJRctifiable.higher_measure_eq_zero ⟨T, hTc, hTrect, hdiff₁, hdiff₂, hfin⟩ he
      rw [hzero]
      exact ENNReal.zero_ne_top
  · have hnj : n ≤ j := by omega
    rcases hnj.eq_or_lt with hnj | hnj
    · subst j
      exact H_ne_top_of_isBounded hbdd
    · have hzero : H n j A = 0 :=
        (isHJRctifiable_top_of_isBounded hbdd).higher_measure_eq_zero hnj
      rw [hzero]
      exact ENNReal.zero_ne_top

/-- Exact-dimensional rectification of bounded cells implies the §6 residual. -/
theorem boundedDefinableHFinite_of_cellExactRectifiable
    (S : OMinStructure) (cells : BoundedCellExactRectifiable S) :
    BoundedDefinableHFinite S := by
  intro n j A hdef hbdd hdim
  exact H_ne_top_of_dim_le_of_cell_rectification S A hdef hbdd hdim
    (fun C e hC hCA => cells hC (hbdd.subset hCA))

/-- Finite Lipschitz cell charts imply the complete §6 Hausdorff-finiteness residual. -/
theorem boundedDefinableHFinite_of_finiteLipschitzCellChartsFromTwo
    (S : OMinStructure) (regular : FiniteLipschitzCellChartsFromTwo S) :
    BoundedDefinableHFinite S := by
  apply boundedDefinableHFinite_of_cellExactRectifiable S
  exact boundedCellExactRectifiable_of_positiveProper S
    (boundedPositiveProperCellExactRectifiable_of_finiteLipschitzCellChartsFromTwo S regular)

/-- Unconditional low-dimensional fragment of the §6 residual. -/
theorem boundedDefinableHFinite_at_most_one (S : OMinStructure) :
    ∀ {n j : ℕ} (A : Set (Space n)), S.Definable n A → Bornology.IsBounded A →
      dim S n A ≤ (j : WithBot ℕ) → j ≤ 1 → H n j A ≠ ⊤ := by
  intro n j A hdef hbdd hdim hj
  apply H_ne_top_of_dim_le_of_cell_rectification S A hdef hbdd hdim
  intro C e hC hCA
  have hej : e ≤ j := by
    have h := (le_dim_of_cell hC hCA).trans hdim
    exact_mod_cast h
  have he1 : e ≤ 1 := hej.trans hj
  have hCbdd : Bornology.IsBounded C := hbdd.subset hCA
  by_cases he : e = 0
  · subst e
    simpa using hC.isHJRctifiable_zero
  · have he' : e = 1 := by omega
    subst e
    exact OneDim.isHJRctifiable_cell_of_index_one S hC hCbdd

/-- The `j ≤ 2` fragment follows from exact `H²`-finiteness of bounded 2-cells.
The rectification-modulo-null-sets input in dimension two is already proved. -/
theorem boundedDefinableHFinite_at_most_two_of_cellMeasureFinite
    (S : OMinStructure) (hfinite : BoundedCellTwoExactMeasureFinite S) :
    ∀ {n j : ℕ} (A : Set (Space n)), S.Definable n A → Bornology.IsBounded A →
      dim S n A ≤ (j : WithBot ℕ) → j ≤ 2 → H n j A ≠ ⊤ := by
  intro n j A hdef hbdd hdim hj
  apply H_ne_top_of_dim_le_of_cell_rectification S A hdef hbdd hdim
  intro C e hC hCA
  have hej : e ≤ j := by
    have h := (le_dim_of_cell hC hCA).trans hdim
    exact_mod_cast h
  have he2 : e ≤ 2 := hej.trans hj
  have hCbdd : Bornology.IsBounded C := hbdd.subset hCA
  by_cases he : e = 0
  · subst e
    simpa using hC.isHJRctifiable_zero
  by_cases he' : e = 1
  · subst e
    exact OneDim.isHJRctifiable_cell_of_index_one S hC hCbdd
  · have he'' : e = 2 := by omega
    subst e
    exact isHJRctifiable_cell_two_of_measure_finite S hC (hfinite hC hCbdd)

/-- The graph-only finiteness statement in `Section5/TwoDimAssembly.lean` is enough
for the whole `j ≤ 2` fragment, including sets of dimension below two. -/
theorem boundedDefinableHFinite_at_most_two_of_graphMeasureFinite
    (S : OMinStructure) (hgraph : BoundedGraphCellTwoExactMeasureFinite S) :
    ∀ {n j : ℕ} (A : Set (Space n)), S.Definable n A → Bornology.IsBounded A →
      dim S n A ≤ (j : WithBot ℕ) → j ≤ 2 → H n j A ≠ ⊤ :=
  boundedDefinableHFinite_at_most_two_of_cellMeasureFinite S
    (boundedCellTwoExactMeasureFinite_of_graph S hgraph)

end

end CountingOMinimal

#print axioms CountingOMinimal.H_ne_top_of_dim_le_of_cell_rectification
#print axioms CountingOMinimal.boundedDefinableHFinite_of_cellExactRectifiable
#print axioms CountingOMinimal.boundedDefinableHFinite_of_finiteLipschitzCellChartsFromTwo
#print axioms CountingOMinimal.boundedDefinableHFinite_at_most_one
#print axioms CountingOMinimal.boundedDefinableHFinite_at_most_two_of_cellMeasureFinite
#print axioms CountingOMinimal.boundedDefinableHFinite_at_most_two_of_graphMeasureFinite
