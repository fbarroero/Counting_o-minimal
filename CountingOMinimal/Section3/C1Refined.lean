/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §3: the C¹ ladder is structurally complete — everything rests on density and the band step

Paper context: §5, Proposition 5.6, through `Section3/C1Decomposition.lean` and
`Section3/FDerivDefinable.lean`.

This file closes the *bookkeeping* of the C¹ cell-decomposition route in every dimension, leaving
two named geometric inputs.  Proved here:

* `piecewiseContDiff_of_c1RefinedBase`, `cellRefineContDiff_of_c1RefinedBase` — an adapted C¹
  family decomposition yields piecewise C¹ and C¹ refinement;
* `c1RefinedBase_of_dense : CellDecompositionFam S n → CellDecomposition S n → DenseContDiffOC S n →
  CellRefineContDiff S n → C1RefinedBase S n` — density plus the already-landed lower-index
  refinement gives the decomposition;
* `c1RefinedBase_two_of_dense` and `piecewiseContDiff_two_of_dense` — in dimension two, density
  alone suffices (the lower-index refinement is the landed `cellRefineContDiff_two`);
* `denseContDiffOC_two_iff_c1RefinedBase`, `denseContDiffOC_two_iff_piecewiseContDiff` — at
  dimension two, **C¹ density, the C¹ cell decomposition and piecewise C¹ are equivalent**;
* `exists_subdecomp_contDiff_of_c1RefinedBase`, `subdecomp_graph_contDiff_of_c1RefinedBase` — the
  relative C¹ decomposition of any definable set and the general graph-constructor step, with no
  C¹ chart hypothesis;
* `IvlCellRefineContDiff S n` — successor refinement restricted to outer-`ivl` cells — proved
  unconditionally at `n = 1` (`ivlCellRefineContDiff_one`), and
  `cellRefineContDiff_succ_of_c1RefinedBase : C1RefinedBase S n → IvlCellRefineContDiff S n →
  CellRefineContDiff S (n+1)`;
* `c1RefinedBase_add_two_all_of_dense`, `c1RefinedBase_pos_all_of_dense`,
  `piecewiseContDiff_pos_all_of_dense` — from C¹ density at every level plus the band step from
  level two onward, piecewise C¹ holds in every positive dimension.

So the C¹ route to Proposition 5.6 needs exactly two things: `DenseContDiffOC S n` for all `n`
(the C¹ locus of a definable scalar function is dense — proved at `n = 1` in
`Section3/FDerivDefinable.lean`) and the band step `IvlCellRefineContDiff S n` for `n ≥ 2`.

Not proved here (as the member reported): `DenseContDiffOC S n` for `n ≥ 2`, `IvlCellRefineContDiff
S n` for `n ≥ 2`, and no rectifiability conclusion.

Provenance: swarm `smxek4d9l`, member m3; every declaration prints only
`[propext, Classical.choice, Quot.sound]`.
-/

import CountingOMinimal.Section3.FDerivDefinable
import CountingOMinimal.Section3.LevelTwo
import CountingOMinimal.Section3.CR.Main

open Set Function
open scoped Topology ContDiff

namespace CountingOMinimal
noncomputable section

variable {S : OMinStructure}
open DefinableFDeriv

/-- A C¹ refined base gives piecewise-C¹ decomposition: take the target to be
the whole space and the family of functions to be a singleton. -/
theorem piecewiseContDiff_of_c1RefinedBase {n : ℕ}
    (h : C1RefinedBase S n) : PiecewiseContDiff S n := by
  classical
  intro f hf
  obtain ⟨D, hD, -, hcont⟩ := h ∅ {f} (univ : Set (Space n))
    (by simp) (by simpa using hf) (definable_univ S n)
  refine ⟨D, hD.1, hD.2.1, hD.2.2.1, ?_⟩
  intro C hC
  exact hcont C hC f (Finset.mem_singleton_self f)

/-- The C¹ analogue of `cellRefine_of_refinedBase`: adapted decomposition of
`{C}` followed by retaining the cells contained in `C`. -/
theorem cellRefineContDiff_of_c1RefinedBase {n : ℕ}
    (h : C1RefinedBase S n) : CellRefineContDiff S n := by
  classical
  intro C d hC _hd g hg
  obtain ⟨D, ⟨hcells, hdisj, hcover, -⟩, hfam, hcont⟩ :=
    h {C} {g} C (by simpa using IsCell.definable S hC) (by simpa using hg)
      (IsCell.definable S hC)
  have hpart : Partitions D C := hfam C (by simp)
  refine ⟨D.filter (fun C' => decide (C' ⊆ C)), ?_, ?_, ?_, ?_⟩
  · intro C' hC'
    rw [Finset.mem_filter] at hC'
    obtain ⟨hCD, hsub⟩ := hC'
    obtain ⟨e, he⟩ := hcells C' hCD
    exact ⟨e, he, of_decide_eq_true hsub⟩
  · intro C' hC' C'' hC'' hne
    rw [Finset.mem_filter] at hC' hC''
    exact hdisj C' hC'.1 C'' hC''.1 hne
  · intro p hp
    obtain ⟨C', hCD, hpC'⟩ := hcover p
    have hsub : C' ⊆ C := by
      rcases hpart C' hCD with hh | hh
      · exact hh
      · exact absurd (disjoint_left.mp hh hpC' hp) not_false
    exact ⟨C', Finset.mem_filter.mpr ⟨hCD, decide_eq_true hsub⟩, hpC'⟩
  · intro C' hC'
    rw [Finset.mem_filter] at hC'
    exact hcont C' hC'.1 g (by simp)

/-- Relative C¹ cell decomposition of an arbitrary definable set, obtained
from an adapted C¹ refined base by retaining the cells inside the set. -/
theorem exists_subdecomp_contDiff_of_c1RefinedBase {n : ℕ}
    (h : C1RefinedBase S n) {X : Set (Space n)} (hX : S.Definable n X)
    (g : Space n → ℝ) (hg : S.Definable (n + 1) (graphOn g)) :
    ∃ D : Finset (Set (Space n)),
      (∀ C' ∈ D, ∃ e : ℕ, IsCell S n C' e ∧ C' ⊆ X) ∧
        (∀ C' ∈ D, ∀ C'' ∈ D, C' ≠ C'' → Disjoint C' C'') ∧
          (∀ p ∈ X, ∃ C' ∈ D, p ∈ C') ∧ ∀ C' ∈ D, ContDiffOn ℝ 1 g C' := by
  classical
  obtain ⟨D, ⟨hcells, hdisj, hcover, hpart⟩, -, hcont⟩ :=
    h ∅ {g} X (by simp) (by simpa using hg) hX
  refine ⟨D.filter (fun C' => decide (C' ⊆ X)), ?_, ?_, ?_, ?_⟩
  · intro C' hC'
    rw [Finset.mem_filter] at hC'
    obtain ⟨hCD, hsub⟩ := hC'
    obtain ⟨e, he⟩ := hcells C' hCD
    exact ⟨e, he, of_decide_eq_true hsub⟩
  · intro C' hC' C'' hC'' hne
    rw [Finset.mem_filter] at hC' hC''
    exact hdisj C' hC'.1 C'' hC''.1 hne
  · intro p hp
    obtain ⟨C', hCD, hpC'⟩ := hcover p
    have hsub : C' ⊆ X := by
      rcases hpart C' hCD with hh | hh
      · exact hh
      · exact absurd (disjoint_left.mp hh hpC' hp) not_false
    exact ⟨C', Finset.mem_filter.mpr ⟨hCD, decide_eq_true hsub⟩, hpC'⟩
  · intro C' hC'
    rw [Finset.mem_filter] at hC'
    exact hcont C' hC'.1 g (by simp)

/-- The graph-constructor induction step for C¹ cell decomposition.  Unlike
the naive chart argument, this needs no differentiability of a cell chart:
regularity is transferred by composition with the globally smooth `init`
projection in `subdecomp_graph_contDiff`. -/
theorem subdecomp_graph_contDiff_of_c1RefinedBase {n : ℕ}
    (hbase : C1RefinedBase S n) {X : Set (Space n)} {f : Space n → ℝ}
    (hXdef : S.Definable n X) (hf : ContinuousOn f X)
    (hgr : S.Definable (n + 1) {p : Space (n + 1) |
      init p ∈ X ∧ lastCoord p = f (init p)})
    (g : Space (n + 1) → ℝ) (hg : S.Definable (n + 2) (graphOn g)) :
    ∃ D : Finset (Set (Space (n + 1))),
      (∀ C' ∈ D, ∃ e : ℕ, IsCell S (n + 1) C' e ∧
        C' ⊆ {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)}) ∧
        (∀ C' ∈ D, ∀ C'' ∈ D, C' ≠ C'' → Disjoint C' C'') ∧
          (∀ p ∈ {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)},
            ∃ C' ∈ D, p ∈ C') ∧ ∀ C' ∈ D, ContDiffOn ℝ 1 g C' :=
  subdecomp_graph_contDiff hXdef hf hgr
    (fun h hh => exists_subdecomp_contDiff_of_c1RefinedBase hbase hXdef h hh) g hg

/-- The graph step in `Space 3` again has density in dimension two as its only
non-cell input.  The interval-band constructor is not covered by this theorem. -/
theorem subdecomp_graph_three_contDiff_of_dense
    (hdense : DenseContDiffOC S 2) {X : Set (Space 2)} {f : Space 2 → ℝ}
    (hXdef : S.Definable 2 X) (hf : ContinuousOn f X)
    (hgr : S.Definable 3 {p : Space 3 |
      init p ∈ X ∧ lastCoord p = f (init p)})
    (g : Space 3 → ℝ) (hg : S.Definable 4 (graphOn g)) :
    ∃ D : Finset (Set (Space 3)),
      (∀ C' ∈ D, ∃ e : ℕ, IsCell S 3 C' e ∧
        C' ⊆ {p : Space 3 | init p ∈ X ∧ lastCoord p = f (init p)}) ∧
        (∀ C' ∈ D, ∀ C'' ∈ D, C' ≠ C'' → Disjoint C' C'') ∧
          (∀ p ∈ {p : Space 3 | init p ∈ X ∧ lastCoord p = f (init p)},
            ∃ C' ∈ D, p ∈ C') ∧ ∀ C' ∈ D, ContDiffOn ℝ 1 g C' :=
  subdecomp_graph_contDiff_of_c1RefinedBase
    (c1RefinedBase_of_cdFam_pc (cellDecompositionFam_two (S := S))
      (piecewiseContDiff_of_cellRefine (cellDecomposition_two (S := S))
        (openSubsetContDiffOC_of_dense S hdense) (cellRefineContDiff_two (S := S))))
    hXdef hf hgr g hg

/-- The interval-band residue of C¹ cell refinement in the successor
dimension.  This is precisely `CellRefineContDiff S (n + 1)` restricted to
cells whose outer constructor is `ivl`; no graph or point case is included. -/
def IvlCellRefineContDiff (S : OMinStructure) (n : ℕ) : Prop :=
  ∀ {d : ℕ} {X : Set (Space n)} {f g : Space n → EReal},
    IsCell S n X d → d + 1 < n + 1 → ContinuousOn f X → ContinuousOn g X →
      S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
        f (init p) = (lastCoord p : EReal)} →
      S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
        g (init p) = (lastCoord p : EReal)} →
      (∀ x ∈ X, f x < g x) →
      ∀ (g₀ : Space (n + 1) → ℝ), S.Definable (n + 2) (graphOn g₀) →
        ∃ D : Finset (Set (Space (n + 1))),
          (∀ C' ∈ D, ∃ e : ℕ, IsCell S (n + 1) C' e ∧
            C' ⊆ {p : Space (n + 1) | init p ∈ X ∧
              f (init p) < (lastCoord p : EReal) ∧
                (lastCoord p : EReal) < g (init p)}) ∧
            (∀ C' ∈ D, ∀ C'' ∈ D, C' ≠ C'' → Disjoint C' C'') ∧
              (∀ p ∈ {p : Space (n + 1) | init p ∈ X ∧
                f (init p) < (lastCoord p : EReal) ∧
                  (lastCoord p : EReal) < g (init p)}, ∃ C' ∈ D, p ∈ C') ∧
                ∀ C' ∈ D, ContDiffOn ℝ 1 g₀ C'

/-- Full C¹ refinement in the successor dimension from a refined C¹ base and
exactly the interval-band residue.  Point and interval cells use the landed
one-dimensional theorem; graph cells use the smooth projection argument. -/
theorem cellRefineContDiff_succ_of_c1RefinedBase {n : ℕ}
    (hbase : C1RefinedBase S n) (hivl : IvlCellRefineContDiff S n) :
    CellRefineContDiff S (n + 1) := by
  intro C d hC hd
  cases hC with
  | point r =>
      intro g hg
      exact subdecomp_of_index_le_one_contDiff _ _ _ (IsCell.point r) (by omega) g hg
  | interval a b hab =>
      intro g hg
      exact subdecomp_of_index_le_one_contDiff _ _ _ (IsCell.interval a b hab) (by omega) g hg
  | graph hX hf hgr =>
      intro g hg
      exact subdecomp_graph_contDiff_of_c1RefinedBase hbase
        (IsCell.definable S hX) hf hgr g hg
  | ivl hX hf hg' hfd hgd hfg =>
      intro g hg
      exact hivl hX hd hf hg' hfd hgd hfg g hg

/-- The first band interface is unconditional: the index bound forces its
base to have index zero, which is exactly the landed singleton-base case. -/
theorem ivlCellRefineContDiff_one : IvlCellRefineContDiff S 1 := by
  intro d X f g hX hd _hf _hg _hfd _hgd hfg g₀ hg₀
  exact subdecomp_ivl_of_index_zero_contDiff hX (by omega) hfg g₀ hg₀

/-- General reduction of the adapted C¹ decomposition to density of the C¹
locus, using the ordinary cell-decomposition and lower-cell-refinement inputs. -/
theorem c1RefinedBase_of_dense {n : ℕ}
    (hfam : CellDecompositionFam S n) (hcd : CellDecomposition S n)
    (hdense : DenseContDiffOC S n) (href : CellRefineContDiff S n) :
    C1RefinedBase S n :=
  c1RefinedBase_of_cdFam_pc hfam
    (piecewiseContDiff_of_cellRefine hcd
      (openSubsetContDiffOC_of_dense S hdense) href)

/-- In dimension two, every landed cell-side input is available.  The sole
hypothesis is the genuinely analytic density theorem. -/
theorem c1RefinedBase_two_of_dense
    (hdense : DenseContDiffOC S 2) : C1RefinedBase S 2 :=
  c1RefinedBase_of_dense (cellDecompositionFam_two (S := S))
    (cellDecomposition_two (S := S)) hdense (cellRefineContDiff_two (S := S))

/-- In `Space 3`, two-dimensional C¹ density discharges the graph and
low-dimensional constructor cases, leaving only the explicitly named band
interface `IvlCellRefineContDiff S 2`. -/
theorem cellRefineContDiff_three_of_dense_two
    (hdense : DenseContDiffOC S 2) (hivl : IvlCellRefineContDiff S 2) :
    CellRefineContDiff S 3 :=
  cellRefineContDiff_succ_of_c1RefinedBase
    (c1RefinedBase_two_of_dense hdense) hivl

/-- The density input implies the previously stated piecewise-C¹ target. -/
theorem piecewiseContDiff_two_of_dense
    (hdense : DenseContDiffOC S 2) : PiecewiseContDiff S 2 :=
  piecewiseContDiff_of_c1RefinedBase (c1RefinedBase_two_of_dense hdense)

/-- Density of the C¹ locus is exactly the missing input for the full adapted
family formulation in dimension two, not merely a sufficient condition. -/
theorem denseContDiffOC_two_iff_c1RefinedBase :
    DenseContDiffOC S 2 ↔ C1RefinedBase S 2 := by
  constructor
  · exact c1RefinedBase_two_of_dense
  · intro h
    exact denseContDiffOC_of_piecewiseContDiff S
      (piecewiseContDiff_of_c1RefinedBase h)

/-- The corresponding equivalence for the weaker piecewise formulation. -/
theorem denseContDiffOC_two_iff_piecewiseContDiff :
    DenseContDiffOC S 2 ↔ PiecewiseContDiff S 2 := by
  constructor
  · exact piecewiseContDiff_two_of_dense
  · exact denseContDiffOC_of_piecewiseContDiff S

/-- Induction from dimension two: if C¹ density is available at every level
and the band residue is available at every level from two onward, then the
full adapted C¹ decomposition follows in every dimension at least two. -/
theorem c1RefinedBase_add_two_all_of_dense
    (hdense : ∀ m : ℕ, DenseContDiffOC S (m + 1))
    (hivl : ∀ m : ℕ, IvlCellRefineContDiff S (m + 2)) :
    ∀ m : ℕ, C1RefinedBase S (m + 2) := by
  intro m
  induction m with
  | zero =>
      exact c1RefinedBase_two_of_dense (hdense 1)
  | succ m ih =>
      have href : CellRefineContDiff S (m + 3) :=
        cellRefineContDiff_succ_of_c1RefinedBase ih (hivl m)
      have hfam : CellDecompositionFam S (m + 3) :=
        cellDecompositionFam_of_piecewiseContinuity
          (piecewiseContinuity_succ_unconditional (m + 2))
      have hcd : CellDecomposition S (m + 3) :=
        cellDecomposition_pos_unconditional (m + 3) (by omega)
      exact c1RefinedBase_of_dense hfam hcd (hdense (m + 2)) href

/-- The all-positive-level form, with the landed one-dimensional base case
included. -/
theorem c1RefinedBase_pos_all_of_dense
    (hdense : ∀ m : ℕ, DenseContDiffOC S (m + 1))
    (hivl : ∀ m : ℕ, IvlCellRefineContDiff S (m + 2)) :
    ∀ n : ℕ, 1 ≤ n → C1RefinedBase S n := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
      cases n with
      | zero => exact c1RefinedBase_one
      | succ n => exact c1RefinedBase_add_two_all_of_dense hdense hivl n

/-- In particular, piecewise-C¹ decomposition at every positive level follows
from those same two explicitly standing inputs. -/
theorem piecewiseContDiff_pos_all_of_dense
    (hdense : ∀ m : ℕ, DenseContDiffOC S (m + 1))
    (hivl : ∀ m : ℕ, IvlCellRefineContDiff S (m + 2)) :
    ∀ n : ℕ, 1 ≤ n → PiecewiseContDiff S n := by
  intro n hn
  exact piecewiseContDiff_of_c1RefinedBase
    (c1RefinedBase_pos_all_of_dense hdense hivl n hn)

end
end CountingOMinimal

#print axioms CountingOMinimal.piecewiseContDiff_of_c1RefinedBase
#print axioms CountingOMinimal.cellRefineContDiff_of_c1RefinedBase
#print axioms CountingOMinimal.exists_subdecomp_contDiff_of_c1RefinedBase
#print axioms CountingOMinimal.subdecomp_graph_contDiff_of_c1RefinedBase
#print axioms CountingOMinimal.subdecomp_graph_three_contDiff_of_dense
#print axioms CountingOMinimal.cellRefineContDiff_succ_of_c1RefinedBase
#print axioms CountingOMinimal.ivlCellRefineContDiff_one
#print axioms CountingOMinimal.c1RefinedBase_of_dense
#print axioms CountingOMinimal.c1RefinedBase_two_of_dense
#print axioms CountingOMinimal.cellRefineContDiff_three_of_dense_two
#print axioms CountingOMinimal.piecewiseContDiff_two_of_dense
#print axioms CountingOMinimal.denseContDiffOC_two_iff_c1RefinedBase
#print axioms CountingOMinimal.denseContDiffOC_two_iff_piecewiseContDiff
#print axioms CountingOMinimal.c1RefinedBase_add_two_all_of_dense
#print axioms CountingOMinimal.c1RefinedBase_pos_all_of_dense
#print axioms CountingOMinimal.piecewiseContDiff_pos_all_of_dense
