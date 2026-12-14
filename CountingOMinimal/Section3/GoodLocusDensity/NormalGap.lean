/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Normal points from a continuous gap: the last step of the density argument

Follows the argument of `tonysf/lean-OMIN` (v4.30.0-rc1); the Lean code was written for this
repository: see `NOTICE`.
-/
import CountingOMinimal.Section3.GoodLocusDensity.NormalPoint

open Set Function
open scoped Topology

namespace CountingOMinimal
namespace GFD

noncomputable section

variable {m : ℕ}

/-- **Gap continuity gives a normal point.**

lean-OMIN `normalFiberPoint_of_continuous_gap`, in the `NormalPt` form of `NormalPoint.lean`.
On an open `W`, a definable height `β` is continuous together with two continuous bounds
`lo < β < hi` that separate every fibre point different from `β y`; and membership of `β y` in
the fibre does not depend on `y`.  Then `(x, β x)` is a normal point.

This is the only place where the *continuous section* of the normal-point predicate is used, and
it is exactly why the predicate has to contain the section-continuity clause rather than bare
vertical uniqueness. -/
theorem normalPt_of_continuous_gap {A : Set (Space (m + 1))} {W : Set (Space m)}
    {β lo hi : Space m → ℝ} {x : Space m}
    (hW : IsOpen W) (hxW : x ∈ W)
    (hβ : ContinuousOn β W) (hlo : ContinuousOn lo W) (hhi : ContinuousOn hi W)
    (hgap : ∀ y ∈ W, lo y < β y ∧ β y < hi y ∧
      ∀ t : ℝ, snocPt y t ∈ A → t ≠ β y → t ≤ lo y ∨ hi y ≤ t)
    (htrace : ∀ y ∈ W, (snocPt y (β y) ∈ A ↔ snocPt x (β x) ∈ A)) :
    NormalPt A (snocPt x (β x)) := by
  classical
  -- the gap around `β x` at `x`
  obtain ⟨hlo_lt, hlt_hi, -⟩ := hgap x hxW
  have ha : 0 < β x - lo x := by linarith
  have hb : 0 < hi x - β x := by linarith
  set r : ℝ := min (β x - lo x) (hi x - β x) / 2 with hrdef
  have hr : 0 < r := by
    rw [hrdef]
    have h := lt_min ha hb
    linarith
  have ha2 : 2 * r ≤ β x - lo x := by
    rw [hrdef]; have := min_le_left (β x - lo x) (hi x - β x); linarith
  have hb2 : 2 * r ≤ hi x - β x := by
    rw [hrdef]; have := min_le_right (β x - lo x) (hi x - β x); linarith
  -- the base box and the continuity estimates
  obtain ⟨dW, hdW, hdW'⟩ := exists_inBall_subset_of_isOpen hW hxW
  obtain ⟨d1, hd1, hd1'⟩ := continuousOn_deltaG hβ hxW (e := r / 2) (by linarith)
  obtain ⟨d2, hd2, hd2'⟩ := continuousOn_deltaG hlo hxW (e := r / 2) (by linarith)
  obtain ⟨d3, hd3, hd3'⟩ := continuousOn_deltaG hhi hxW (e := r / 2) (by linarith)
  set d : ℝ := min dW (min d1 (min d2 d3)) with hddef
  have hd : 0 < d := lt_min hdW (lt_min hd1 (lt_min hd2 hd3))
  have hdWle : d ≤ dW := min_le_left _ _
  have hd1le : d ≤ d1 := (min_le_right _ _).trans (min_le_left _ _)
  have hd2le : d ≤ d2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd3le : d ≤ d3 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the uniform estimates on the base box
  have key : ∀ y : Space m, inBall y x d → y ∈ W ∧ |β y - β x| < r / 2 ∧
      lo y < β x - r ∧ β x + r < hi y := by
    intro y hy
    have hyW : y ∈ W := hdW' y (hy.mono hdWle)
    have h1 : |β y - β x| < r / 2 := hd1' y hyW (hy.mono hd1le)
    have h2 : |lo y - lo x| < r / 2 := hd2' y hyW (hy.mono hd2le)
    have h3 : |hi y - hi x| < r / 2 := hd3' y hyW (hy.mono hd3le)
    refine ⟨hyW, h1, ?_, ?_⟩
    · have := abs_lt.mp h2
      linarith [this.1, this.2]
    · have := abs_lt.mp h3
      linarith [this.1, this.2]
  -- any fibre point of `y` in the window is `β y`
  have fibre_eq : ∀ y : Space m, inBall y x d → ∀ t : ℝ, |t - β x| < r →
      snocPt y t ∈ A → t = β y := by
    intro y hy t htw htA
    by_contra hne
    obtain ⟨-, -, hsep⟩ := hgap y (key y hy).1
    rcases hsep t htA hne with h | h
    · have := (key y hy).2.2.1
      linarith [abs_lt.mp htw |>.1, abs_lt.mp htw |>.2]
    · have := (key y hy).2.2.2
      linarith [abs_lt.mp htw |>.1, abs_lt.mp htw |>.2]
  have hinit : init (snocPt x (β x)) = x := init_snocPt x (β x)
  by_cases hxA : snocPt x (β x) ∈ A
  · -- the graph case: the fibre over a nearby base is the graph of `β`
    refine Or.inr ⟨hxA, r, r / 2, d, hd, by linarith, by linarith, ?_, ?_, ?_⟩
    · -- (U) existence and uniqueness in the window
      intro y hy
      rw [hinit] at hy
      have hwin : |β y - β x| < r := lt_trans (key y hy).2.1 (by linarith)
      refine ⟨β y, ⟨by rw [lastCoord_snocPt]; exact hwin,
        (htrace y (key y hy).1).mpr hxA⟩, ?_⟩
      intro u hu
      rw [lastCoord_snocPt] at hu
      exact fibre_eq y hy u hu.1 hu.2
    · -- (B) inner bound
      intro y hy u hu huA
      rw [hinit] at hy
      rw [lastCoord_snocPt] at hu
      rw [fibre_eq y hy u hu huA, lastCoord_snocPt]
      exact (key y hy).2.1
    · -- (C) continuity of the section
      intro y hy u hu huA e he
      rw [hinit] at hy
      rw [lastCoord_snocPt] at hu
      have huβ : u = β y := fibre_eq y hy u (lt_trans hu (by linarith)) huA
      obtain ⟨dd, hdd, hdd'⟩ := continuousOn_deltaG hβ (key y hy).1 he
      refine ⟨dd, hdd, fun y' hy' hyy' u' hu' huA' => ?_⟩
      rw [hinit] at hy'
      rw [lastCoord_snocPt] at hu'
      have hu'β : u' = β y' := fibre_eq y' hy' u' (lt_trans hu' (by linarith)) huA'
      rw [huβ, hu'β]
      exact hdd' y' (key y' hy').1 hyy'
  · -- the empty case: a box around `(x, β x)` misses `A`
    refine Or.inl ⟨min d r, lt_min hd hr, fun z hz hzA => hxA ?_⟩
    have hzbase : inBall (init z) x d := fun i => by
      have h := hz (Fin.castSucc i)
      rw [snocPt_castSucc] at h
      exact lt_of_lt_of_le h (min_le_left _ _)
    have hzheight : |lastCoord z - β x| < r := by
      have h := hz (Fin.last m)
      rw [snocPt_last] at h
      exact lt_of_lt_of_le h (min_le_right _ _)
    have hzA' : snocPt (init z) (lastCoord z) ∈ A := by
      rw [snocPt_init_lastCoordG]
      exact hzA
    have hres := fibre_eq (init z) hzbase (lastCoord z) hzheight hzA'
    rw [hres] at hzA'
    exact (htrace (init z) (key (init z) hzbase).1).mp hzA'

end
end GFD
end CountingOMinimal
