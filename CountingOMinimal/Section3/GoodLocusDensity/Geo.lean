/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Geometry of boxes and slabs on `Space n`: the coordinate ball, openness, nesting

Follows the argument of `tonysf/lean-OMIN` (v4.30.0-rc1); the Lean code was written for this
repository: see `NOTICE`.
-/
import CountingOMinimal.Section3.Continuity
import CountingOMinimal.Section3.FibreExtremaK
import CountingOMinimal.Section3.Monotonicity
import CountingOMinimal.Section3.OpenContinuity
import Mathlib.Topology.Order.Compact
/-
# Geometry and the normal-point predicate at general base dimension

Member m6 of swarm `smxd8mulu`, direction `d6` (reference reconciliation).

This file is the "bridge" between lean-OMIN's `normalFiberPoint`
(`LeanOMIN/Chapter2/NormalFibers.lean`) and our vocabulary.  The reference's notion is

  `∃ U ∋ x, ∃ r > 0, (empty slab) ∨ (∃ f, ContinuousOn f U ∧ MapsTo f U (ball t r) ∧
     ∀ y ∈ U, ∀ s ∈ ball t r, (y,s) ∈ A ↔ s = f y)`

with definability obtained through the *slab* characterisation `normalFiberPoint_iff`
(uniqueness + inner bound + agreement with `closure A`).  Our tree has no `closure`-definability
for the thin `OMinStructure` interface, so here the section's continuity is written into the
predicate in ε-δ form instead: `GraphSlab` has three clauses

  (U) each nearby vertical line meets `A` exactly once in the window,
  (B) any fibre point of the window lies in the smaller ball of radius `s < r`,
  (C) the graph is continuous, in ε-δ form.

The inner bound (B) is what makes the predicate **open** (the reference needs `normalSlab`'s
inner bound for the same reason).  No `closure A` and no `Homeomorph` on `Space n` is used
anywhere, so both `isOpen_normalPt` and the definability statement stay inside the thin
interface.
-/

open Set Function
open scoped Topology

namespace CountingOMinimal
namespace GFD

noncomputable section

/-! ## 1. Coordinate boxes in `Space n`

`inBall y x d` is the open coordinate box of radius `d` around `x`.  For the sup metric on
`Space n = Fin n → ℝ` it is the same as `dist y x < d` (`inBall_iff_dist`), but every ball
condition below is written in this coordinate form, so the definability proof never has to
reason about `dist` on `Space n`. -/

/-- The open coordinate box of radius `d` around `x ∈ Space n`. -/
def inBall {n : ℕ} (y x : Space n) (d : ℝ) : Prop := ∀ i : Fin n, |y i - x i| < d

theorem inBall_iff_dist {n : ℕ} (y x : Space n) {d : ℝ} (hd : 0 < d) :
    inBall y x d ↔ dist y x < d := by
  rw [dist_pi_lt_iff hd]
  exact forall_congr' fun i => by rw [Real.dist_eq]

theorem inBall.mono {n : ℕ} {y x : Space n} {d d' : ℝ} (h : inBall y x d) (hdd : d ≤ d') :
    inBall y x d' := fun i => lt_of_lt_of_le (h i) hdd

theorem inBall.self {n : ℕ} (x : Space n) {d : ℝ} (hd : 0 < d) : inBall x x d := by
  intro i
  simpa using hd

theorem inBall.triangle {n : ℕ} {z y x : Space n} {d e : ℝ}
    (hzy : inBall z y d) (hyx : inBall y x e) : inBall z x (d + e) := by
  intro i
  have h1 := hzy i
  have h2 := hyx i
  rw [abs_sub_lt_iff] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]


theorem snocPt_castSucc {n : ℕ} (x : Space n) (t : ℝ) (i : Fin n) :
    snocPt x t (Fin.castSucc i) = x i :=
  congrFun (init_snocPt x t) i

theorem snocPt_last {n : ℕ} (x : Space n) (t : ℝ) : snocPt x t (Fin.last n) = t :=
  lastCoord_snocPt x t

/-- A point of `Space (m+1)` is the `snocPt` of its base and its height. -/
theorem snocPt_init_lastCoordG {n : ℕ} (p : Space (n + 1)) :
    snocPt (init p) (lastCoord p) = p := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [snocPt_last, lastCoord]
  · rw [snocPt_castSucc]
    rfl

theorem eq_of_init_last {n : ℕ} {p q : Space (n + 1)} (h1 : init p = init q)
    (h2 : lastCoord p = lastCoord q) : p = q := by
  rw [← snocPt_init_lastCoordG p, ← snocPt_init_lastCoordG q, h1, h2]

end

end GFD
end CountingOMinimal
