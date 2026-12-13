/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# The intersection of two cells need not be a cell

This file machine-checks the counterexample that rules out the naive refinement route for
Theorem 3.6: *refining a cell partition by intersecting its members does not produce cells*.

In `Space 2 = ℝ²` the graph of `x ↦ x` and the graph of `x ↦ x²` are both cells of Definition
3.3 (they are graphs of continuous functions over the cell `univ ⊆ ℝ`, and their graphs are
semialgebraic, hence definable).  Their intersection is the two-point set `{(0,0), (1,1)}`,
which is not preconnected, hence (Lemma 3.4, `IsCell.isPreconnected`) not a cell.

Consequently the "refinement calculus" for cell decompositions cannot be the pointwise
intersection of cells: the trace of a cell on another cell has to be decomposed by induction
on the base cell of the second one.  The dimension-one refinement statements that do hold are
`theorem36_one_family` and the cut-collection partition facts in `Refine.lean`.
-/
import CountingOMinimal.Section3.Cells
import CountingOMinimal.Section3.CellsDefinable

open Set Function
open scoped Topology

namespace CountingOMinimal
noncomputable section

/-! ## 1. The two-point set is not preconnected -/

/-- The origin of `Space 2 = ℝ²`. -/
def ptZero : Space 2 := fun _ => 0

/-- The point `(1,1) ∈ ℝ²`. -/
def ptOneCI : Space 2 := fun _ => 1

theorem ptZero_ne_ptOne : ptZero ≠ ptOneCI := by
  intro h
  have h0 := congrFun h 0
  simp [ptZero, ptOneCI] at h0

/-- **A two-point set is not preconnected.** -/
theorem not_isPreconnected_pair : ¬ IsPreconnected ({ptZero, ptOneCI} : Set (Space 2)) := by
  intro h
  have hcl0 : IsClosed ({ptZero} : Set (Space 2)) := isClosed_singleton
  have hcl1 : IsClosed ({ptOneCI} : Set (Space 2)) := isClosed_singleton
  have hcov : ({ptZero, ptOneCI} : Set (Space 2)) ⊆ {ptZero} ∪ {ptOneCI} := by
    intro x hx
    rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr hx
  have hdisj : Disjoint ({ptZero} : Set (Space 2)) {ptOneCI} := by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact ptZero_ne_ptOne (hx.symm.trans hx')
  have hinter : ({ptZero, ptOneCI} : Set (Space 2)) ∩ ({ptZero} ∩ {ptOneCI}) = ∅ := by
    rw [Disjoint.inter_eq hdisj, Set.inter_empty]
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp h {ptZero} {ptOneCI} hcl0 hcl1 hcov hinter
    with h0 | h1
  · have hmem : ptOneCI ∈ ({ptZero} : Set (Space 2)) := h0 (by simp)
    rw [mem_singleton_iff] at hmem
    exact ptZero_ne_ptOne hmem.symm
  · have hmem : ptZero ∈ ({ptOneCI} : Set (Space 2)) := h1 (by simp)
    rw [mem_singleton_iff] at hmem
    exact ptZero_ne_ptOne hmem

/-- **Two points of `ℝ²` do not form a cell.** -/
theorem not_isCell_pair (S : OMinStructure) (d : ℕ) :
    ¬ IsCell S 2 ({ptZero, ptOneCI} : Set (Space 2)) d := fun h =>
  not_isPreconnected_pair (IsCell.isPreconnected h)

/-! ## 2. The graphs of `x` and of `x²` are cells -/

/-- The graph `{(x, x)}` of the identity of `ℝ`. -/
def graphId : Set (Space 2) := {p | lastCoord p = init p 0}

/-- The graph `{(x, x²)}` of the squaring map. -/
def graphSq : Set (Space 2) := {p | lastCoord p = (init p 0) ^ 2}

theorem isSemialgebraic_graphId : IsSemialgebraic 2 graphId := by
  have h := IsSemialgebraic.zero (n := 2) (MvPolynomial.X 1 - MvPolynomial.X 0)
  have hset : {x : Space 2 | MvPolynomial.eval x (MvPolynomial.X 1 - MvPolynomial.X 0) = 0}
      = graphId := by
    ext p
    simp [graphId, init, lastCoord, sub_eq_zero]
  rwa [hset] at h

theorem isSemialgebraic_graphSq : IsSemialgebraic 2 graphSq := by
  have h := IsSemialgebraic.zero (n := 2) (MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2)
  have hset : {x : Space 2 | MvPolynomial.eval x (MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2) = 0}
      = graphSq := by
    ext p
    simp [graphSq, init, lastCoord, sub_eq_zero]
  rwa [hset] at h

/-- `univ ⊆ ℝ` is a cell. -/
theorem isCell_univ_one (S : OMinStructure) : IsCell S 1 (univ : Set (Space 1)) 1 := by
  have h : IsCell S 1 {x : Space 1 | (⊥ : EReal) < (x 0 : EReal) ∧ (x 0 : EReal) < ⊤} 1 :=
    IsCell.interval ⊥ ⊤ (by simp)
  convert h using 1
  ext x
  simp

/-- **The graph of the identity of `ℝ` is a cell of `ℝ²`.** -/
theorem isCell_graphId (S : OMinStructure) : IsCell S 2 graphId 1 := by
  have hX : IsCell S 1 (univ : Set (Space 1)) 1 := isCell_univ_one S
  have hcont : ContinuousOn (fun x : Space 1 => x 0) univ :=
    (continuous_apply (0 : Fin 1)).continuousOn
  have hdef : S.Definable 2 {p : Space 2 | init p ∈ (univ : Set (Space 1)) ∧
      lastCoord p = (fun x : Space 1 => x 0) (init p)} := by
    have hsem := S.semialgebraic 2 isSemialgebraic_graphId
    convert hsem using 1
    ext p
    simp [graphId]
  have h := IsCell.graph hX hcont hdef
  convert h using 1
  ext p
  simp [graphId]

/-- **The graph of the squaring map is a cell of `ℝ²`.** -/
theorem isCell_graphSq (S : OMinStructure) : IsCell S 2 graphSq 1 := by
  have hX : IsCell S 1 (univ : Set (Space 1)) 1 := isCell_univ_one S
  have hcont : ContinuousOn (fun x : Space 1 => x 0 ^ 2) univ :=
    ((continuous_apply (0 : Fin 1)).pow 2).continuousOn
  have hdef : S.Definable 2 {p : Space 2 | init p ∈ (univ : Set (Space 1)) ∧
      lastCoord p = (fun x : Space 1 => x 0 ^ 2) (init p)} := by
    have hsem := S.semialgebraic 2 isSemialgebraic_graphSq
    convert hsem using 1
    ext p
    simp [graphSq]
  have h := IsCell.graph hX hcont hdef
  convert h using 1
  ext p
  simp [graphSq]

/-! ## 3. Their intersection is the two-point set -/

theorem graphId_inter_graphSq : graphId ∩ graphSq = ({ptZero, ptOneCI} : Set (Space 2)) := by
  ext p
  constructor
  · intro hp
    obtain ⟨h1, h2⟩ := hp
    simp only [graphId, graphSq, mem_ofPred_eq] at h1 h2
    have hx : init p 0 = (init p 0) ^ 2 := by rw [h1] at h2; exact h2
    have hcoord : ∀ i : Fin 2, p i = init p 0 := by
      intro i
      fin_cases i
      · rfl
      · rw [← h1]; rfl
    have hfac : init p 0 * (init p 0 - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfac with hzero | hone
    · left
      funext i
      rw [hcoord i, hzero]
      simp [ptZero]
    · right
      have h1' : init p 0 = 1 := by linarith
      funext i
      rw [hcoord i, h1']
      simp [ptOneCI]
  · intro hp
    rcases hp with hp | hp
    · subst hp
      constructor <;> simp [graphId, graphSq, ptZero, init, lastCoord]
    · subst hp
      constructor <;> simp [graphId, graphSq, ptOneCI, init, lastCoord]

/-- **The intersection of two cells of `ℝ²` is not in general a cell.** -/
theorem inter_graphId_graphSq_not_isCell (S : OMinStructure) (d : ℕ) :
    ¬ IsCell S 2 (graphId ∩ graphSq) d := by
  rw [graphId_inter_graphSq]
  exact not_isCell_pair S d

end
end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.not_isPreconnected_pair
#print axioms CountingOMinimal.not_isCell_pair
#print axioms CountingOMinimal.isCell_graphId
#print axioms CountingOMinimal.isCell_graphSq
#print axioms CountingOMinimal.graphId_inter_graphSq
#print axioms CountingOMinimal.inter_graphId_graphSq_not_isCell
