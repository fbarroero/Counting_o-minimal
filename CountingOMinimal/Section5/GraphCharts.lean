/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: the graph/isometry interface a Lipschitz (M-)cell decomposition should produce

Paper: F. Barroero and M. Widmer, *Counting Lattice Points and O-Minimal Structures*,
IMRN 2014, §5, Proposition 5.6.

`Section5/FiniteCharts.lean` reduces Proposition 5.6 to finite exact parametrizations of bounded
cells of index `d ≥ 2` by bounded-domain Lipschitz images.  This file records the *structured*
form in which a Lipschitz (`M`-)cell decomposition actually delivers that input, and proves the
assembly once and for all:

* `IsBoundedLipschitzGraphPiece A` — `A` is the image, under an ambient isometry `Space (d+k) ≃ᵢ
  Space n`, of a bounded Lipschitz graph over a bounded base.  The isometry clause covers the
  coordinate permutations that put an `M`-cell into standard graph form;
* `IsJRectifiable.image_isometryEquiv`, `IsBoundedLipschitzGraphPiece.isJRectifiable`,
  `.isHJRctifiable` — such a piece satisfies both clauses of Definition 5.5;
* `isHJRctifiable_of_finite_lipschitzGraph_cover` — finite exact graph covers assemble, and
  finiteness gives `H^d ≠ ⊤` for free;
* `FiniteLipschitzGraphCellDecomposition S` — the hypothesis: every bounded cell of index
  `2 ≤ d < n` has a finite exact cover by such pieces.  It implies
  `BoundedPositiveProperCellExactRectifiable` (index one is the unconditional
  `OneDim.isHJRctifiable_cell_of_index_one`) and hence Proposition 5.6 verbatim;
* `isBoundedLipschitzGraphPiece_permuted_graph` — the constructor a decomposition proof will use
  when a cell is already a graph up to a coordinate permutation.

So the campaign's target has two interchangeable forms: finite Lipschitz parametrizations
(`FiniteCharts.lean`) or finite Lipschitz graph covers up to isometry (this file); an `M`-cell
decomposition naturally produces the second.

Provenance: swarm `smxei0lx1`, member m5; every declaration prints only
`[propext, Classical.choice, Quot.sound]`.
-/
import CountingOMinimal.Section5.C1
import CountingOMinimal.Section5.Reduction
import CountingOMinimal.Section5.DimensionOne

namespace CountingOMinimal

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory

noncomputable section

/-- A bounded Lipschitz graph piece of dimension `d`, up to an ambient isometry.
The isometry clause includes the coordinate permutations used to put an M-cell in
standard graph form.  No definability or openness assumption is needed here. -/
def IsBoundedLipschitzGraphPiece {n d : ℕ} (A : Set (Space n)) : Prop :=
  ∃ (k : ℕ) (e : Space (d + k) ≃ᵢ Space n) (B : Set (Space d))
    (K : NNReal) (f : Space d → Space k),
    Bornology.IsBounded B ∧ LipschitzOnWith K f B ∧
      e '' (graphOf f ∩ {p | fst p ∈ B}) = A

/-- Isometric images of rectifiable sets are rectifiable, with the same domain
and Lipschitz constant. -/
theorem IsJRectifiable.image_isometryEquiv {m n j : ℕ} {A : Set (Space m)}
    (hA : IsJRectifiable A j) (e : Space m ≃ᵢ Space n) :
    IsJRectifiable (e '' A) j := by
  obtain ⟨B, L, f, hB, hf, rfl⟩ := hA
  refine ⟨B, L, e ∘ f, hB, ?_, ?_⟩
  · simpa using e.isometry.lipschitzWith.comp_lipschitzOnWith hf
  · exact (Set.image_image e f B).symm

/-- A bounded Lipschitz graph piece is rectifiable in its base dimension. -/
theorem IsBoundedLipschitzGraphPiece.isJRectifiable {n d : ℕ} {A : Set (Space n)}
    (hA : IsBoundedLipschitzGraphPiece (d := d) A) : IsJRectifiable A d := by
  obtain ⟨k, e, B, K, f, hB, hf, rfl⟩ := hA
  exact (isJRectifiable_graph_of_lipschitzOnWith hB hf).image_isometryEquiv e

/-- A bounded Lipschitz graph piece already satisfies both clauses of
Definition 5.5, including finite exact-dimensional Hausdorff measure. -/
theorem IsBoundedLipschitzGraphPiece.isHJRctifiable {n d : ℕ} {A : Set (Space n)}
    (hA : IsBoundedLipschitzGraphPiece (d := d) A) : IsHJRctifiable A d :=
  hA.isJRectifiable.isHJRctifiable

/-- A finite exact cover by bounded Lipschitz graph pieces gives
`(H^d,d)`-rectifiability. -/
theorem isHJRctifiable_of_finite_lipschitzGraph_cover {n d : ℕ}
    {A : Set (Space n)} {T : Set (Set (Space n))}
    (hTf : T.Finite) (hAT : A = ⋃₀ T)
    (hT : ∀ B ∈ T, IsBoundedLipschitzGraphPiece (d := d) B) : IsHJRctifiable A d :=
  isHJRctifiable_of_finite_exact_cover hTf
    (fun B hB => (hT B hB).isJRectifiable) hAT

/-- The single remaining regularity input in the finite-Lipschitz-cell route.
Only bounded proper cells of index at least two occur: index one is already
proved, while index zero and full index are handled by the landed reduction. -/
def FiniteLipschitzGraphCellDecomposition (S : OMinStructure) : Prop :=
  ∀ {n : ℕ} {C : Set (Space n)} {d : ℕ}, IsCell S n C d →
    2 ≤ d → d < n → Bornology.IsBounded C →
    ∃ T : Set (Set (Space n)), T.Finite ∧ C = ⋃₀ T ∧
      ∀ A ∈ T, IsBoundedLipschitzGraphPiece (d := d) A

/-- Every bounded positive proper-dimensional cell is rectifiable, assuming
finite Lipschitz graph decompositions only for cells of index at least two.
The `d = 1` branch is unconditional. -/
theorem boundedPositiveProperCellExactRectifiable_of_finiteLipschitzGraphCellDecomposition
    (S : OMinStructure) (regular : FiniteLipschitzGraphCellDecomposition S) :
    BoundedPositiveProperCellExactRectifiable S := by
  intro n C d hC hd hdn hCbounded
  by_cases hd1 : d = 1
  · subst d
    exact OneDim.isHJRctifiable_cell_of_index_one S hC hCbounded
  · have hd2 : 2 ≤ d := by omega
    obtain ⟨T, hTf, hCT, hT⟩ := regular hC hd2 hdn hCbounded
    exact isHJRctifiable_of_finite_lipschitzGraph_cover hTf hCT hT

/-- Proposition 5.6, with no change of statement, from the single named finite
Lipschitz graph cell decomposition hypothesis. -/
theorem proposition_5_6_of_finiteLipschitzGraphCellDecomposition
    (S : OMinStructure) (regular : FiniteLipschitzGraphCellDecomposition S)
    {n : ℕ} {A : Set (Space n)}
    (hdef : S.IsDefinable n A) (hbdd : Bornology.IsBounded A) {d : ℕ}
    (hdim : dim S n A = (d : WithBot ℕ)) (hd : 0 < d) :
    ∀ j : ℕ, d ≤ j → j ≤ n → IsHJRctifiable A j :=
  proposition_5_6_of_positiveProperCellExactRectifiable S
    (boundedPositiveProperCellExactRectifiable_of_finiteLipschitzGraphCellDecomposition
      S regular) hdef hbdd hdim hd

/-- Coordinate permutation as an isometry of the supremum metric on `Space n`. -/
def spacePermIsometry {n : ℕ} (σ : Fin n ≃ Fin n) : Space n ≃ᵢ Space n :=
  IsometryEquiv.piCongrLeft (Y := fun _ : Fin n => ℝ) σ

/-- Convenience constructor for the output of the usual
permutation-then-Lipschitz-graph formulation of an M-cell decomposition. -/
theorem isBoundedLipschitzGraphPiece_permuted_graph {d k : ℕ}
    (σ : Fin (d + k) ≃ Fin (d + k)) (B : Set (Space d))
    (K : NNReal) (f : Space d → Space k)
    (hB : Bornology.IsBounded B) (hf : LipschitzOnWith K f B) :
    IsBoundedLipschitzGraphPiece (d := d)
      (spacePermIsometry σ '' (graphOf f ∩ {p | fst p ∈ B})) :=
  ⟨k, spacePermIsometry σ, B, K, f, hB, hf, rfl⟩

end

end CountingOMinimal

#print axioms CountingOMinimal.IsJRectifiable.image_isometryEquiv
#print axioms CountingOMinimal.IsBoundedLipschitzGraphPiece.isJRectifiable
#print axioms CountingOMinimal.IsBoundedLipschitzGraphPiece.isHJRctifiable
#print axioms CountingOMinimal.isHJRctifiable_of_finite_lipschitzGraph_cover
#print axioms CountingOMinimal.boundedPositiveProperCellExactRectifiable_of_finiteLipschitzGraphCellDecomposition
#print axioms CountingOMinimal.proposition_5_6_of_finiteLipschitzGraphCellDecomposition
#print axioms CountingOMinimal.isBoundedLipschitzGraphPiece_permuted_graph
