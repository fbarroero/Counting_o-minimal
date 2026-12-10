/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: Proposition 5.6 from *finite* Lipschitz cell charts in dimension at least two

Paper: F. Barroero and M. Widmer, *Counting Lattice Points and O-Minimal Structures*,
IMRN 2014, §5, Proposition 5.6.

`Section5/Reduction.lean` proves 5.6 from a *countable* rectification of every bounded cell plus a
separate finiteness clause `H^d C ≠ ⊤`.  This file replaces that pair by a single hypothesis which
delivers both at once:

`FiniteLipschitzCellChartsFromTwo S` — every bounded proper cell of index `d ≥ 2` has a **finite**
exact parametrization by bounded-domain Lipschitz images (`FiniteBoundedLipschitzParametrization`).

Finiteness is the point: a finite exact cover by rectifiable pieces gives `H^d C ≠ ⊤` for free
(`isHJRctifiable_of_finite_exact_cover`), so no independent area-finiteness theorem is needed.
Index one is the landed unconditional `OneDim.isHJRctifiable_cell_of_index_one`
(`Section5/DimensionOne.lean`); index zero and the full index are handled inside
`proposition_5_6_of_positiveProperCellExactRectifiable`.

Consequently this is the sharpest current target of the rectifiability campaign: construct finite
Lipschitz charts for cells of index `d ≥ 2`.  Provenance: swarm `smxei0lx1`, member m2; every
declaration prints only `[propext, Classical.choice, Quot.sound]`.
-/
import CountingOMinimal.Section5.Reduction
import CountingOMinimal.Section5.DimensionOne

namespace CountingOMinimal

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory

noncomputable section

/-- A finite exact parametrization by bounded-domain Lipschitz images from `Space d`.
The maps need only be Lipschitz on their respective domains. -/
def FiniteBoundedLipschitzParametrization {n d : ℕ} (C : Set (Space n)) : Prop :=
  ∃ (k : ℕ) (B : Fin k → Set (Space d)) (L : Fin k → NNReal)
      (f : Fin k → Space d → Space n),
    (∀ i, Bornology.IsBounded (B i)) ∧
    (∀ i, LipschitzOnWith (L i) (f i) (B i)) ∧
    C = ⋃ i, f i '' B i

/-- A finite bounded Lipschitz parametrization gives full `(H^d,d)`-rectifiability,
including the exact-dimensional measure-finiteness clause. -/
theorem FiniteBoundedLipschitzParametrization.isHJRctifiable {n d : ℕ}
    {C : Set (Space n)} (hC : FiniteBoundedLipschitzParametrization (d := d) C) :
    IsHJRctifiable C d := by
  obtain ⟨k, B, L, f, hB, hf, hcover⟩ := hC
  let T : Set (Set (Space n)) := Set.range (fun i => f i '' B i)
  apply isHJRctifiable_of_finite_exact_cover (T := T) (Set.finite_range _)
  · rintro A ⟨i, rfl⟩
    exact ⟨B i, L i, f i, hB i, hf i, rfl⟩
  · rw [hcover]
    ext x
    simp [T]

/-- **The single M1 regularity input.**  Every bounded proper-dimensional cell of index at
least two admits a finite exact bounded-domain Lipschitz parametrization in its own
dimension.  No `IsHJRctifiable` or Hausdorff-measure assertion is part of this hypothesis:
only the elementary Lipschitz chart data above are required. -/
def FiniteLipschitzCellChartsFromTwo (S : OMinStructure) : Prop :=
  ∀ {n : ℕ} {C : Set (Space n)} {d : ℕ}, IsCell S n C d →
    2 ≤ d → d < n → Bornology.IsBounded C →
      FiniteBoundedLipschitzParametrization (d := d) C

/-- The M1 cell goal follows from the single finite-chart hypothesis above.  The only
remaining positive-proper case, index one, is discharged by the proved one-dimensional
cell theorem. -/
theorem boundedPositiveProperCellExactRectifiable_of_finiteLipschitzCellChartsFromTwo
    (S : OMinStructure) (regular : FiniteLipschitzCellChartsFromTwo S) :
    BoundedPositiveProperCellExactRectifiable S := by
  intro n C d hC hd hdn hbdd
  by_cases hd1 : d = 1
  · subst d
    exact OneDim.isHJRctifiable_cell_of_index_one S hC hbdd
  · have hd2 : 2 ≤ d := by omega
    exact (regular hC hd2 hdn hbdd).isHJRctifiable

/-- **Proposition 5.6 verbatim from one regularity hypothesis.**  Index-zero and
full-index cells, lower-dimensional cells in a decomposition, and nullity in higher
Hausdorff dimensions are supplied by the landed general reduction. -/
theorem proposition_5_6_of_finiteLipschitzCellChartsFromTwo
    (S : OMinStructure) (regular : FiniteLipschitzCellChartsFromTwo S)
    {n : ℕ} {A : Set (Space n)}
    (hdef : S.IsDefinable n A) (hbdd : Bornology.IsBounded A) {d : ℕ}
    (hdim : dim S n A = (d : WithBot ℕ)) (hd : 0 < d) :
    ∀ j : ℕ, d ≤ j → j ≤ n → IsHJRctifiable A j :=
  proposition_5_6_of_positiveProperCellExactRectifiable S
    (boundedPositiveProperCellExactRectifiable_of_finiteLipschitzCellChartsFromTwo S regular)
    hdef hbdd hdim hd

end
end CountingOMinimal

#print axioms CountingOMinimal.FiniteBoundedLipschitzParametrization.isHJRctifiable
#print axioms CountingOMinimal.boundedPositiveProperCellExactRectifiable_of_finiteLipschitzCellChartsFromTwo
#print axioms CountingOMinimal.proposition_5_6_of_finiteLipschitzCellChartsFromTwo
