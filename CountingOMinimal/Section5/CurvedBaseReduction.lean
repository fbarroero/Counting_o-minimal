/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: `d = 2` reduced to one vector-valued planar finiteness statement

Paper context: §5, Proposition 5.6.  After `Section5/PlanarGraphFiniteness.lean` the only open shape at
`d = 2` was a graph over a 2-cell in `Space n`, `n ≥ 3` (a surface over a *curved* base).  This file
reduces the whole of `d = 2` to a single planar statement, and it does so without using the scalar
planar theorem:

* `C1FullCellVectorImageTwoExactMeasureFinite S` — the input: for a full-index planar cell
  `B ⊆ Space 2`, a map `G : Space 2 → Space m` of class `C¹` on `B`, definable on `B`, with bounded
  image, the image has finite `H²`;
* `BoundedTotalPlanarImageTwoExactMeasureFinite S` — the stronger total form (every total continuous
  definable `G` with bounded range);
* `boundedCellTwoExactMeasureFinite_of_c1FullCellVector` (and the total variant), the graph-only
  residual `boundedGraphCellTwoExactMeasureFinite_of_c1FullCellVector`, and the capstone
  `proposition_5_6_dimension_two_of_c1FullCellVector` — **Proposition 5.6 at `d = 2` from that one
  input**.

The proof uses the definable chart of a 2-cell, a common `C¹` refinement of *all* coordinates of the
resulting map, and `H²`-nullity of the images of cells of index `< 2`.

So the remaining content of `d = 2` is a statement about vector-valued `C¹` images of planar cells —
not a graph statement over curved bases.  Nothing here proves that input.

Provenance: swarm `smxfd0g23`, member m5; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.TwoDimAssembly

namespace CountingOMinimal
namespace CurvedBaseReduction

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory Topology ContDiff

noncomputable section

/-- Finiteness for bounded images of the whole parameter plane under total continuous definable
vector-valued maps.  Unlike the landed planar theorem, the target dimension is arbitrary and the
map need not be a scalar graph. -/
def BoundedTotalPlanarImageTwoExactMeasureFinite (S : OMinStructure) : Prop :=
  ∀ {m : ℕ} (G : Space 2 → Space m), Continuous G →
    S.Definable (2 + m) (graphOf G) →
    Bornology.IsBounded (G '' (univ : Set (Space 2))) →
    H m 2 (G '' (univ : Set (Space 2))) ≠ ⊤

/-- The smaller analytic input: full-index planar cells, a vector-valued map which is `C¹` on the
cell, a definable restricted graph, and a bounded image. -/
def C1FullCellVectorImageTwoExactMeasureFinite (S : OMinStructure) : Prop :=
  ∀ {m : ℕ} {B : Set (Space 2)} {G : Space 2 → Space m}, IsCell S 2 B 2 →
    ContDiffOn ℝ 1 G B → DMapOn S B G →
    Bornology.IsBounded (G '' B) → H m 2 (G '' B) ≠ ⊤

/-- A definable cell chart turns every bounded 2-cell, in every ambient dimension, into a bounded
total continuous definable vector image of the parameter plane. -/
theorem boundedCellTwoExactMeasureFinite_of_totalPlanarImage
    (S : OMinStructure) (hplanar : BoundedTotalPlanarImageTwoExactMeasureFinite S) :
    BoundedCellTwoExactMeasureFinite S := by
  intro n C hC hbdd
  obtain ⟨c, hcdef⟩ := IsCell.exists_definableCellChart (S := S) hC
  have himage : c.φ '' (univ : Set (Space 2)) = C := by
    ext y
    constructor
    · rintro ⟨u, -, rfl⟩
      exact c.mapsTo (mem_univ u)
    · intro hy
      obtain ⟨u, hu⟩ := c.surjOn y hy
      exact ⟨u, mem_univ u, hu⟩
  rw [← himage] at hbdd ⊢
  exact hplanar c.φ c.contφ hcdef hbdd

/-- The graph-only residual in `TwoDimAssembly` follows from the same planar vector input. -/
theorem boundedGraphCellTwoExactMeasureFinite_of_totalPlanarImage
    (S : OMinStructure) (hplanar : BoundedTotalPlanarImageTwoExactMeasureFinite S) :
    BoundedGraphCellTwoExactMeasureFinite S := by
  have hcell : BoundedCellTwoExactMeasureFinite S :=
    boundedCellTwoExactMeasureFinite_of_totalPlanarImage S hplanar
  intro n X F hX hFc hFd hbdd
  exact hcell (IsCell.graph hX hFc hFd) hbdd

/-- A common `C¹` refinement of all coordinates reduces total planar vector images to the
full-index `C¹` input.  Cells of index below two have `H²`-null image by the landed rectification
modulo null sets and higher-nullity theorems. -/
theorem boundedTotalPlanarImageTwoExactMeasureFinite_of_c1FullCellVector
    (S : OMinStructure) (hfull : C1FullCellVectorImageTwoExactMeasureFinite S) :
    BoundedTotalPlanarImageTwoExactMeasureFinite S := by
  classical
  intro m G hGcont hGdef hbdd
  let fs : Finset (Space 2 → ℝ) :=
    Finset.univ.image (fun i : Fin m => fun u => G u i)
  have hfs : ∀ f ∈ fs, S.Definable (2 + 1) (graphOn f) := by
    intro f hf
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hf
    exact definable_graphOn_coordinate S hGdef i
  obtain ⟨D, ⟨hDcell, hDdisj, hDcover, -⟩, -, hDcont⟩ :=
    (DefinableFDeriv.c1RefinedBase_two_proved S) ∅ fs (univ : Set (Space 2))
      (by simp) hfs (definable_univ S 2)
  have hcover : G '' (univ : Set (Space 2)) ⊆
      ⋃ B ∈ (D : Set (Set (Space 2))), G '' B := by
    rintro y ⟨u, -, rfl⟩
    obtain ⟨B, hBD, huB⟩ := hDcover u
    simp only [mem_iUnion]
    exact ⟨B, hBD, u, huB, rfl⟩
  have hfin : H m 2 (⋃ B ∈ (D : Set (Set (Space 2))), G '' B) ≠ ⊤ := by
    apply measure_biUnion_ne_top D.finite_toSet
    intro B hBD
    obtain ⟨e, hB⟩ := hDcell B hBD
    by_cases he2 : e = 2
    · subst e
      apply hfull hB
      · apply contDiffOn_pi.mpr
        intro i
        exact hDcont B hBD (fun u => G u i) (Finset.mem_image.mpr
          ⟨i, Finset.mem_univ i, rfl⟩)
      · exact definableMap_restrict S (IsCell.definable S hB)
          (dmapOn_univ_of_graphOf hGdef) (subset_univ B)
      · exact hbdd.subset (image_mono (subset_univ B))
    · have helt : e < 2 := lt_of_le_of_ne hB.index_le he2
      have hreg : ∀ k : ℕ, 1 ≤ k → k ≤ e → C1RefinedBase S k := by
        intro k hk hke
        have hk1 : k = 1 := by omega
        subst k
        exact c1RefinedBase_one
      have hrect := isJRectifiableModuloNull_definableContinuous_image_cell
        S e hreg hB G hGcont hGdef
      rw [hrect.higher_measure_eq_zero helt]
      simp
  exact ne_top_of_le_ne_top hfin (measure_mono hcover)

/-- The full curved-base cell finiteness problem reduced to full-index planar `C¹` vector images. -/
theorem boundedCellTwoExactMeasureFinite_of_c1FullCellVector
    (S : OMinStructure) (hfull : C1FullCellVectorImageTwoExactMeasureFinite S) :
    BoundedCellTwoExactMeasureFinite S :=
  boundedCellTwoExactMeasureFinite_of_totalPlanarImage S
    (boundedTotalPlanarImageTwoExactMeasureFinite_of_c1FullCellVector S hfull)

/-- The original graph-only input, reduced to full-index planar `C¹` vector images. -/
theorem boundedGraphCellTwoExactMeasureFinite_of_c1FullCellVector
    (S : OMinStructure) (hfull : C1FullCellVectorImageTwoExactMeasureFinite S) :
    BoundedGraphCellTwoExactMeasureFinite S :=
  boundedGraphCellTwoExactMeasureFinite_of_totalPlanarImage S
    (boundedTotalPlanarImageTwoExactMeasureFinite_of_c1FullCellVector S hfull)

/-- Proposition 5.6 at `d = 2` from the named planar vector-valued `C¹` input. -/
theorem proposition_5_6_dimension_two_of_c1FullCellVector
    (S : OMinStructure) (hfull : C1FullCellVectorImageTwoExactMeasureFinite S)
    {n : ℕ} {A : Set (Space n)}
    (hdef : S.IsDefinable n A) (hbdd : Bornology.IsBounded A)
    (hdim : dim S n A = (2 : WithBot ℕ)) :
    ∀ j : ℕ, 2 ≤ j → j ≤ n → IsHJRctifiable A j :=
  proposition_5_6_dimension_two_of_cellMeasureFinite S
    (boundedCellTwoExactMeasureFinite_of_c1FullCellVector S hfull) hdef hbdd hdim

end
end CurvedBaseReduction
end CountingOMinimal

#print axioms CountingOMinimal.CurvedBaseReduction.boundedCellTwoExactMeasureFinite_of_totalPlanarImage
#print axioms CountingOMinimal.CurvedBaseReduction.boundedGraphCellTwoExactMeasureFinite_of_totalPlanarImage
#print axioms CountingOMinimal.CurvedBaseReduction.boundedTotalPlanarImageTwoExactMeasureFinite_of_c1FullCellVector
#print axioms CountingOMinimal.CurvedBaseReduction.boundedCellTwoExactMeasureFinite_of_c1FullCellVector
#print axioms CountingOMinimal.CurvedBaseReduction.boundedGraphCellTwoExactMeasureFinite_of_c1FullCellVector
#print axioms CountingOMinimal.CurvedBaseReduction.proposition_5_6_dimension_two_of_c1FullCellVector
