/-
# The shortest non-zero vector of a `ℤ`-submodule, in an arbitrary inner product space

`CountingOMinimal/Section2/MinkowskiTransport.lean` proves `exists_shortest` for submodules of
`EuclideanSpace ℝ (Fin N)`, by minimising over a finite set of lattice points.  The two reduction
hypotheses of `exists_minkowski_second_of_disc_covol` — `hdiscP` (proved in
`Section2/ProjDisc.lean`) and `hcovol` — are both stated with a shortest vector *supplied by the
caller*, so the caller needs an existence theorem in the space it works in.

This file proves the general form, valid in any finite-dimensional real inner product space, and
in fact without `IsZLattice ℝ L` (only discreteness and `L ≠ ⊥` are used):

* `exists_shortest_norm`: `∃ y ∈ L, y ≠ 0 ∧ ∀ v ∈ L, v ≠ 0 → ‖y‖ ≤ ‖v‖`;
* `exists_shortest_succMin`: the same `y` also satisfies `succMin L 1 = ‖y‖`, i.e. the infimum
  defining the first successive minimum is attained.

The proofs rest on `CountingOMinimal.Cassels.exists_min_norm` (minimisation of the norm over the
points of `L` in a bounded set, from `Metric.finite_isBounded_inter_isClosed`) with the zero
vector removed.
-/
import CountingOMinimal.Section2.Cassels
import CountingOMinimal.Section2.MinkowskiTransport

open Submodule

namespace CountingOMinimal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The non-zero points of the closed ball of radius `r` around `0`. -/
def puncturedBall (r : ℝ) : Set E := Metric.closedBall (0 : E) r \ {0}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem mem_puncturedBall {r : ℝ} {x : E} :
    x ∈ puncturedBall (E := E) r ↔ ‖x‖ ≤ r ∧ x ≠ 0 := by
  simp [puncturedBall, Metric.mem_closedBall, dist_eq_norm]

/-- **A non-trivial discrete `ℤ`-submodule has a non-zero vector of minimal norm.**  No
`IsZLattice`, no spanning: discreteness and `L ≠ ⊥` suffice. -/
theorem exists_shortest_norm (L : Submodule ℤ E) [DiscreteTopology L] (hne : L ≠ ⊥) :
    ∃ y ∈ L, y ≠ 0 ∧ ∀ v ∈ L, v ≠ 0 → ‖y‖ ≤ ‖v‖ := by
  classical
  -- some non-zero lattice vector
  obtain ⟨v₀, hv₀L, hv₀0⟩ : ∃ v : E, v ∈ L ∧ v ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (by rw [eq_bot_iff]; intro x hx; simpa using h x hx)
  -- the non-zero lattice vectors in the ball of radius `‖v₀‖`
  have hbd : Bornology.IsBounded (puncturedBall (E := E) ‖v₀‖) :=
    Metric.isBounded_closedBall.subset Set.sdiff_subset
  have hne' : (puncturedBall (E := E) ‖v₀‖ ∩ (L : Set E)).Nonempty :=
    ⟨v₀, mem_puncturedBall.mpr ⟨le_rfl, hv₀0⟩, hv₀L⟩
  obtain ⟨y, hy, hmin⟩ := CountingOMinimal.Cassels.exists_min_norm L hbd hne'
  have hyS : y ∈ puncturedBall (E := E) ‖v₀‖ := hy.1
  have hyL : y ∈ L := hy.2
  have hyball : ‖y‖ ≤ ‖v₀‖ := (mem_puncturedBall.mp hyS).1
  have hy0 : y ≠ 0 := (mem_puncturedBall.mp hyS).2
  refine ⟨y, hyL, hy0, fun v hvL hv0 => ?_⟩
  by_cases hle : ‖v‖ ≤ ‖v₀‖
  · exact hmin v ⟨mem_puncturedBall.mpr ⟨hle, hv0⟩, hvL⟩
  · exact hyball.trans (not_le.mp hle).le

/-- **Attainment of the first successive minimum.**  The shortest non-zero vector of a non-trivial
discrete `ℤ`-submodule has norm exactly `succMin L 1`. -/
theorem exists_shortest_succMin (L : Submodule ℤ E) [DiscreteTopology L] (hne : L ≠ ⊥) :
    ∃ y ∈ L, y ≠ 0 ∧ (∀ v ∈ L, v ≠ 0 → ‖y‖ ≤ ‖v‖) ∧ succMin L 1 = ‖y‖ := by
  obtain ⟨y, hyL, hy0, hmin⟩ := exists_shortest_norm L hne
  have hmem : ‖y‖ ∈ smSet L 1 :=
    ⟨fun _ => y, fun _ => hyL, linearIndependent_unique_iff.mpr hy0, fun _ => le_rfl⟩
  have hne1 : (smSet L 1).Nonempty := ⟨_, hmem⟩
  have hlow : ‖y‖ ≤ succMin L 1 := by
    refine le_csInf hne1 ?_
    rintro lam ⟨v, hvL, hli, hb⟩
    have hv0 : v ⟨0, one_pos⟩ ≠ 0 := LinearIndependent.ne_zero _ hli
    exact (hmin _ (hvL _) hv0).trans (hb ⟨0, one_pos⟩)
  exact ⟨y, hyL, hy0, hmin, le_antisymm (succMin_le L one_pos hmem) hlow⟩

/-- The form in which the callers of `hdiscP` and `hcovol` need it: a lattice spanning a
non-trivial space is non-trivial, so the shortest vector exists. -/
theorem exists_shortest_of_isZLattice (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    [Nontrivial E] :
    ∃ y ∈ L, y ≠ 0 ∧ ∀ v ∈ L, v ≠ 0 → ‖y‖ ≤ ‖v‖ := by
  refine exists_shortest_norm L ?_
  intro hbot
  have htop : (⊤ : Submodule ℝ E) = ⊥ := by
    rw [← IsZLattice.span_top (K := ℝ) (L := L), hbot]; simp
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hmem : x ∈ (⊥ : Submodule ℝ E) := htop ▸ Submodule.mem_top
  exact hx (by simpa using hmem)

end CountingOMinimal
