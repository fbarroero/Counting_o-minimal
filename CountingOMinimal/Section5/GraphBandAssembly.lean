/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: Proposition 5.6 in full from the graph and band cases of the cell structure

Paper: Barroero–Widmer, IMRN 2014, §5, Proposition 5.6.  Assembly only — no geometry is proved here.

A `d`-cell in `Space (m+1)` is, by the constructor, either a **graph** over a cell of index `d`, or a
**band** over a cell of index `d-1`.  This file states those two geometric facts once and derives from
them everything else:

* `BoundedGraphMeasureFiniteAt S d` — **(G_d)**: for a definable `X ⊆ Space m` with
  `dim X = d` (any `m`, i.e. any codimension) and a continuous definable `f` with bounded graph,
  `H (m+1) d (graph) ≠ ⊤`;
* `BoundedBandMeasureFiniteAt S d` — **(B_d)**: the same for a bounded band between continuous
  definable `EReal` endpoints `F < G` over a cell of dimension `d-1`;
* `BoundedGraphBandMeasureFinite S` — the two packages together, in one statement;
* `boundedCellMeasureFiniteAt_of_graphBand`, `boundedCellMeasureFiniteAt_all_of_graphBand` — every
  bounded `d`-cell has finite `H^d`, for every `d`;
* **`H_ne_top_of_dim_eq_of_graphBand`** — the finiteness clause `(T)` for every bounded definable set;
* **`proposition_5_6_of_graphBand`** — Proposition 5.6, verbatim, for every bounded definable
  `A ⊆ Space n` of dimension `d`, all `j` with `d ≤ j ≤ n`;
* `graphBand_of_indexed` and the `_indexed_` variants — a form indexed so that a single induction on
  `d` can supply the hypotheses level by level.

So after this file, Proposition 5.6 in complete generality is exactly `BoundedGraphBandMeasureFinite S`:
the graph case over higher-codimension bases, and the band case.  (Special cases already landed:
`Section5/GeneralGraphFiniteness.lean` gives (G_d) when `m = d`; `Extras/Supplements/Section5/BandGraphCover.lean` and
`Extras/Supplements/Section5/TwoDim.lean` give bands over one-cells in any ambient dimension.)

Provenance: swarm `smxg3lrvs`, member m8; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.GeneralDimAssembly

namespace CountingOMinimal

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory Topology ContDiff

noncomputable section

/-- **(G_d)**, exactly in the higher-codimension-base form: a bounded definable scalar graph
over a definable `d`-dimensional subset of `Space m` has finite `H^d`, with no restriction on
`m` relative to `d`. -/
def BoundedGraphMeasureFiniteAt (S : OMinStructure) (d : ℕ) : Prop :=
  ∀ {m : ℕ} {X : Set (Space m)} {f : Space m → ℝ},
    S.IsDefinable m X → dim S m X = (d : WithBot ℕ) →
    ContinuousOn f X →
    S.Definable (m + 1) {p | init p ∈ X ∧ lastCoord p = f (init p)} →
    Bornology.IsBounded {p | init p ∈ X ∧ lastCoord p = f (init p)} →
    H (m + 1) d {p | init p ∈ X ∧ lastCoord p = f (init p)} ≠ ⊤

/-- **(B_d)**, with the base index written as `d - 1` as in the cell constructor: a bounded
band between continuous definable `EReal` endpoints over a definable `(d-1)`-dimensional base
has finite `H^d`. -/
def BoundedBandMeasureFiniteAt (S : OMinStructure) (d : ℕ) : Prop :=
  ∀ {m : ℕ} {X : Set (Space m)} {F G : Space m → EReal},
    S.IsDefinable m X → dim S m X = ((d - 1 : ℕ) : WithBot ℕ) →
    ContinuousOn F X → ContinuousOn G X →
    S.Definable (m + 1) {p | init p ∈ X ∧ F (init p) = (lastCoord p : EReal)} →
    S.Definable (m + 1) {p | init p ∈ X ∧ G (init p) = (lastCoord p : EReal)} →
    (∀ x ∈ X, F x < G x) →
    Bornology.IsBounded {p | init p ∈ X ∧ F (init p) < (lastCoord p : EReal) ∧
      (lastCoord p : EReal) < G (init p)} →
    H (m + 1) d {p | init p ∈ X ∧ F (init p) < (lastCoord p : EReal) ∧
      (lastCoord p : EReal) < G (init p)} ≠ ⊤

/-- The single remaining geometric package, in successor-index form to avoid subtraction:
all bounded definable graphs, and all bounded definable bands over a base of index `d`. -/
def BoundedGraphBandMeasureFinite (S : OMinStructure) : Prop :=
  (∀ {m d : ℕ} {X : Set (Space m)} {f : Space m → ℝ},
    S.IsDefinable m X → dim S m X = (d : WithBot ℕ) →
    ContinuousOn f X →
    S.Definable (m + 1) {p | init p ∈ X ∧ lastCoord p = f (init p)} →
    Bornology.IsBounded {p | init p ∈ X ∧ lastCoord p = f (init p)} →
    H (m + 1) d {p | init p ∈ X ∧ lastCoord p = f (init p)} ≠ ⊤) ∧
  (∀ {m d : ℕ} {X : Set (Space m)} {F G : Space m → EReal},
    S.IsDefinable m X → dim S m X = (d : WithBot ℕ) →
    ContinuousOn F X → ContinuousOn G X →
    S.Definable (m + 1) {p | init p ∈ X ∧ F (init p) = (lastCoord p : EReal)} →
    S.Definable (m + 1) {p | init p ∈ X ∧ G (init p) = (lastCoord p : EReal)} →
    (∀ x ∈ X, F x < G x) →
    Bornology.IsBounded {p | init p ∈ X ∧ F (init p) < (lastCoord p : EReal) ∧
      (lastCoord p : EReal) < G (init p)} →
    H (m + 1) (d + 1) {p | init p ∈ X ∧ F (init p) < (lastCoord p : EReal) ∧
      (lastCoord p : EReal) < G (init p)} ≠ ⊤)

/-- The indexed graph inputs for all `d` give the graph half of the package. -/
theorem graphHalf_of_graphMeasureFiniteAt (S : OMinStructure)
    (hG : ∀ d, BoundedGraphMeasureFiniteAt S d) {m d : ℕ}
    {X : Set (Space m)} {f : Space m → ℝ}
    (hX : S.IsDefinable m X) (hdim : dim S m X = (d : WithBot ℕ))
    (hf : ContinuousOn f X)
    (hgr : S.Definable (m + 1) {p | init p ∈ X ∧ lastCoord p = f (init p)})
    (hbdd : Bornology.IsBounded {p | init p ∈ X ∧ lastCoord p = f (init p)}) :
    H (m + 1) d {p | init p ∈ X ∧ lastCoord p = f (init p)} ≠ ⊤ :=
  hG d hX hdim hf hgr hbdd

/-- The indexed band inputs at successor indices give the band half of the package.
No assertion `(B_0)` is needed (or appropriate for counting measure). -/
theorem bandHalf_of_bandMeasureFiniteAt (S : OMinStructure)
    (hB : ∀ e : ℕ, BoundedBandMeasureFiniteAt S (e + 1)) {m d : ℕ}
    {X : Set (Space m)} {F G : Space m → EReal}
    (hX : S.IsDefinable m X) (hdim : dim S m X = (d : WithBot ℕ))
    (hF : ContinuousOn F X) (hGcont : ContinuousOn G X)
    (hFd : S.Definable (m + 1) {p | init p ∈ X ∧ F (init p) = (lastCoord p : EReal)})
    (hGd : S.Definable (m + 1) {p | init p ∈ X ∧ G (init p) = (lastCoord p : EReal)})
    (hFG : ∀ x ∈ X, F x < G x)
    (hbdd : Bornology.IsBounded {p | init p ∈ X ∧ F (init p) < (lastCoord p : EReal) ∧
      (lastCoord p : EReal) < G (init p)}) :
    H (m + 1) (d + 1) {p | init p ∈ X ∧ F (init p) < (lastCoord p : EReal) ∧
      (lastCoord p : EReal) < G (init p)} ≠ ⊤ := by
  simpa using hB d hX (by simpa using hdim) hF hGcont hFd hGd hFG hbdd

/-- Combine the separately indexed `(G_d)` and successor-indexed `(B_{d+1})` hypotheses. -/
theorem graphBand_of_indexed (S : OMinStructure)
    (hG : ∀ d, BoundedGraphMeasureFiniteAt S d)
    (hB : ∀ e : ℕ, BoundedBandMeasureFiniteAt S (e + 1)) :
    BoundedGraphBandMeasureFinite S := by
  constructor
  · intro m d X f hX hdim hf hgr hbdd
    exact graphHalf_of_graphMeasureFiniteAt S hG hX hdim hf hgr hbdd
  · intro m d X F G hX hdim hF hGcont hFd hGd hFG hbdd
    exact bandHalf_of_bandMeasureFiniteAt S hB hX hdim hF hGcont hFd hGd hFG hbdd

/-- The graph and band inputs imply finiteness for every bounded cell at its own index.
The point and interval constructors use the landed unconditional base cases. -/
theorem boundedCellMeasureFiniteAt_of_graphBand (S : OMinStructure)
    (hGB : BoundedGraphBandMeasureFinite S) (d : ℕ) : BoundedCellMeasureFiniteAt S d := by
  intro n C hC hbdd
  cases hC with
  | point r =>
      exact boundedCellMeasureFiniteAt_zero S (IsCell.point r) hbdd
  | interval a b hab =>
      exact boundedCellMeasureFiniteAt_one S (IsCell.interval a b hab) hbdd
  | @graph m X e f hX hf hgr =>
      exact hGB.1 (IsCell.definable S hX) (dim_cell hX) hf hgr hbdd
  | @ivl m X e F G hX hF hG hFd hGd hFG =>
      exact hGB.2 (IsCell.definable S hX) (dim_cell hX) hF hG hFd hGd hFG hbdd

/-- The all-`d` cell-finiteness input needed by `GeneralDimAssembly`. -/
theorem boundedCellMeasureFiniteAt_all_of_graphBand (S : OMinStructure)
    (hGB : BoundedGraphBandMeasureFinite S) : ∀ d, BoundedCellMeasureFiniteAt S d :=
  boundedCellMeasureFiniteAt_of_graphBand S hGB

/-- **(T)** from exactly the graph/band package. -/
theorem H_ne_top_of_dim_eq_of_graphBand (S : OMinStructure)
    (hGB : BoundedGraphBandMeasureFinite S) {n d : ℕ} {A : Set (Space n)}
    (hdef : S.IsDefinable n A) (hbdd : Bornology.IsBounded A)
    (hdim : dim S n A = (d : WithBot ℕ)) : H n d A ≠ ⊤ :=
  H_ne_top_of_dim_eq_of_cellMeasureFiniteAt S
    (boundedCellMeasureFiniteAt_of_graphBand S hGB d) hdef hbdd hdim

/-- Proposition 5.6 from exactly the graph/band package, for every `j` with `d ≤ j ≤ n`. -/
theorem proposition_5_6_of_graphBand (S : OMinStructure)
    (hGB : BoundedGraphBandMeasureFinite S) {n d : ℕ} {A : Set (Space n)}
    (hdef : S.IsDefinable n A) (hbdd : Bornology.IsBounded A)
    (hdim : dim S n A = (d : WithBot ℕ)) :
    ∀ j : ℕ, d ≤ j → j ≤ n → IsHJRctifiable A j :=
  proposition_5_6_of_cellMeasureFiniteAt_all S
    (boundedCellMeasureFiniteAt_all_of_graphBand S hGB) hdef hbdd hdim

/-- **(T)** directly from separately indexed graph and band hypotheses. -/
theorem H_ne_top_of_dim_eq_of_indexed_graphBand (S : OMinStructure)
    (hG : ∀ d, BoundedGraphMeasureFiniteAt S d)
    (hB : ∀ e : ℕ, BoundedBandMeasureFiniteAt S (e + 1))
    {n d : ℕ} {A : Set (Space n)}
    (hdef : S.IsDefinable n A) (hbdd : Bornology.IsBounded A)
    (hdim : dim S n A = (d : WithBot ℕ)) : H n d A ≠ ⊤ :=
  H_ne_top_of_dim_eq_of_graphBand S (graphBand_of_indexed S hG hB) hdef hbdd hdim

/-- Proposition 5.6 directly from separately indexed graph and band hypotheses. -/
theorem proposition_5_6_of_indexed_graphBand (S : OMinStructure)
    (hG : ∀ d, BoundedGraphMeasureFiniteAt S d)
    (hB : ∀ e : ℕ, BoundedBandMeasureFiniteAt S (e + 1))
    {n d : ℕ} {A : Set (Space n)}
    (hdef : S.IsDefinable n A) (hbdd : Bornology.IsBounded A)
    (hdim : dim S n A = (d : WithBot ℕ)) :
    ∀ j : ℕ, d ≤ j → j ≤ n → IsHJRctifiable A j :=
  proposition_5_6_of_graphBand S (graphBand_of_indexed S hG hB) hdef hbdd hdim

end

end CountingOMinimal

#print axioms CountingOMinimal.graphBand_of_indexed
#print axioms CountingOMinimal.boundedCellMeasureFiniteAt_of_graphBand
#print axioms CountingOMinimal.boundedCellMeasureFiniteAt_all_of_graphBand
#print axioms CountingOMinimal.H_ne_top_of_dim_eq_of_graphBand
#print axioms CountingOMinimal.proposition_5_6_of_graphBand
#print axioms CountingOMinimal.H_ne_top_of_dim_eq_of_indexed_graphBand
#print axioms CountingOMinimal.proposition_5_6_of_indexed_graphBand
