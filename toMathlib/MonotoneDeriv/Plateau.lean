/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# The derivative at the start of a plateau

If a monotone function takes the same value at two points, its derivative at
the smaller point vanishes provided its domain contains a right neighbourhood
of that point. Both open and order-connected domains give this neighbourhood.
-/

open Filter Set Topology

/-- A function that is constant immediately to the right of a point can only
have derivative zero there. -/
theorem HasDerivAt.eq_zero_of_eventuallyEq_right {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} {a : ℝ} {d : E} (hd : HasDerivAt g d a)
    (hconst : g =ᶠ[𝓝[>] a] fun _ => g a) : d = 0 := by
  have hzero : HasDerivWithinAt g 0 (Ioi a) a :=
    (hasDerivWithinAt_const a (Ioi a) (g a)).congr_of_eventuallyEq hconst rfl
  exact (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi a)).symm.trans
    (hzero.derivWithin (uniqueDiffWithinAt_Ioi a))

/-- Equal values at two distinct points force the derivative at the smaller
point to vanish if the domain contains a right neighbourhood there. -/
theorem MonotoneOn.hasDerivAt_eq_zero_of_eq {S : Set ℝ} {g : ℝ → ℝ}
    (hg : MonotoneOn g S) {a b d : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hab : a < b)
    (hS : S ∈ 𝓝[>] a) (heq : g a = g b) (hd : HasDerivAt g d a) : d = 0 := by
  apply hd.eq_zero_of_eventuallyEq_right
  filter_upwards [Ioo_mem_nhdsGT hab, hS] with t ht htS
  exact le_antisymm ((hg htS hb ht.2.le).trans_eq heq.symm) (hg ha htS ht.1.le)
