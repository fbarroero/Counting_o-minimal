/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Normal points of a definable set, first-order at general base dimension

Follows the argument of `tonysf/lean-OMIN` (v4.30.0-rc1); the Lean code was written for this
repository: see `NOTICE`.
-/
import CountingOMinimal.Section3.GoodLocusDensity.Geo

open Set Function
open scoped Topology

namespace CountingOMinimal
namespace GFD

noncomputable section

variable {m : ℕ}

/-! ## 0. A real-analysis helper -/

theorem abs_sub_le_add (a b c : ℝ) : |a - c| ≤ |a - b| + |b - c| := by
  have h : a - c = (a - b) + (b - c) := by ring
  rw [h]
  exact abs_add_le _ _

/-! ## 1. The two slabs -/

/-- **Empty slab**: a coordinate box around `p` misses `A`.  This is the `empty` disjunct of
lean-OMIN's `normalFiberPoint`. -/
def EmptySlab {m : ℕ} (A : Set (Space (m + 1))) (p : Space (m + 1)) : Prop :=
  ∃ e : ℝ, 0 < e ∧ ∀ z : Space (m + 1), inBall z p e → z ∉ A

/-- **Graph slab**: over a base box around `x`, the vertical window of radius `r` around `t`
meets `A` in exactly one height `u` for each base point `y`; all such heights lie in the
smaller window of radius `s < r` (the inner bound, which is what makes the predicate open);
and the height depends continuously on the base point.

This is lean-OMIN's `normalSlab` with the closure clause replaced by an explicit ε-δ continuity
clause, so that neither `closure A` nor a cell chart is needed. -/
def GraphSlab {m : ℕ} (A : Set (Space (m + 1))) (p : Space (m + 1)) : Prop :=
  p ∈ A ∧ ∃ r s d : ℝ, 0 < d ∧ 0 < s ∧ s < r ∧
    (∀ y : Space m, inBall y (init p) d →
      ∃! u : ℝ, |u - lastCoord p| < r ∧ snocPt y u ∈ A) ∧
    (∀ y : Space m, inBall y (init p) d → ∀ u : ℝ, |u - lastCoord p| < r →
      snocPt y u ∈ A → |u - lastCoord p| < s) ∧
    (∀ y : Space m, inBall y (init p) d → ∀ u : ℝ, |u - lastCoord p| < s →
      snocPt y u ∈ A → ∀ e : ℝ, 0 < e → ∃ dd : ℝ, 0 < dd ∧
        ∀ y' : Space m, inBall y' (init p) d → inBall y' y dd → ∀ u' : ℝ,
          |u' - lastCoord p| < s → snocPt y' u' ∈ A → |u' - u| < e)

/-- **A normal point** of `A ⊆ ℝ^{m+1}`: an empty slab, or a graph slab through it. -/
def NormalPt {m : ℕ} (A : Set (Space (m + 1))) (p : Space (m + 1)) : Prop :=
  EmptySlab A p ∨ GraphSlab A p

/-- **A normal height**: `t` is normal for the fibre of `A` over `x`. -/
def NormalHeightG {m : ℕ} (A : Set (Space (m + 1))) (x : Space m) (t : ℝ) : Prop :=
  NormalPt A (snocPt x t)

theorem normalHeightG_iff {A : Set (Space (m + 1))} {x : Space m} {t : ℝ} :
    NormalHeightG A x t ↔ EmptySlab A (snocPt x t) ∨ GraphSlab A (snocPt x t) := Iff.rfl

/-! ## 2. Topological calculus -/

theorem isOpen_inBall {n : ℕ} (x : Space n) {d : ℝ} (hd : 0 < d) :
    IsOpen {y : Space n | inBall y x d} := by
  have h : {y : Space n | inBall y x d} = Metric.ball x d := by
    ext y
    simp only [mem_setOf_eq, Metric.mem_ball, inBall_iff_dist y x hd]
  rw [h]
  exact Metric.isOpen_ball

theorem exists_inBall_subset_of_isOpen {n : ℕ} {W : Set (Space n)} (hW : IsOpen W)
    {x : Space n} (hx : x ∈ W) : ∃ d : ℝ, 0 < d ∧ ∀ y : Space n, inBall y x d → y ∈ W := by
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp hW x hx
  refine ⟨d, hd, fun y hy => hball ?_⟩
  rw [Metric.mem_ball, ← inBall_iff_dist y x hd]
  exact hy

/-- The ε-δ form of continuity at a point of the domain, in coordinate boxes. -/
theorem continuousOn_deltaG {n : ℕ} {W : Set (Space n)} {f : Space n → ℝ} (hf : ContinuousOn f W)
    {x : Space n} (hx : x ∈ W) {e : ℝ} (he : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ ∀ y ∈ W, inBall y x d → |f y - f x| < e := by
  obtain ⟨d, hd, hd'⟩ := Metric.continuousWithinAt_iff.mp (hf x hx) e he
  refine ⟨d, hd, fun y hy hb => ?_⟩
  have h1 : dist y x < d := by
    rw [← inBall_iff_dist y x hd]
    exact hb
  have h2 := hd' hy h1
  rwa [Real.dist_eq] at h2

/-! ## 3. The normal-point set is open

lean-OMIN, `LeanOMIN.isOpen_normalFiberPoints`.  The inner bound `s < r` of `GraphSlab` is used
exactly for this: passing to a nearby point `q` replaces `(r, s)` by
`(r - (r-s)/4, (s+r)/2)`, which is again a legitimate pair with `s' < r'`. -/

theorem isOpen_normalPt (A : Set (Space (m + 1))) : IsOpen {p : Space (m + 1) | NormalPt A p} := by
  rw [isOpen_iff_forall_mem_open]
  rintro p (⟨e, he, hmiss⟩ | ⟨hpA, r, s, d, hd, hs, hsr, hU, hB, hC⟩)
  · refine ⟨{q : Space (m + 1) | inBall q p (e / 2)}, ?_,
      isOpen_inBall p (by linarith), inBall.self p (by linarith)⟩
    intro q hq
    refine Or.inl ⟨e / 2, by linarith, fun z hz hzA => hmiss z ?_ hzA⟩
    refine (hz.triangle hq).mono (le_of_eq ?_)
    ring
  · -- graph case: `q` close to `p`
    set ρ : ℝ := (r - s) / 4 with hρdef
    have hρ : 0 < ρ := by rw [hρdef]; linarith
    have hρmin : 0 < min (d / 2) ρ := lt_min (by linarith) hρ
    refine ⟨{q : Space (m + 1) | inBall q p (min (d / 2) ρ)}, ?_,
      isOpen_inBall p hρmin, inBall.self p hρmin⟩
    intro q hq
    have hqbase : inBall (init q) (init p) (d / 2) := fun i =>
      lt_of_lt_of_le (hq (Fin.castSucc i)) (min_le_left _ _)
    have hqbase' : inBall (init q) (init p) d := hqbase.mono (by linarith)
    have hqheight : |lastCoord q - lastCoord p| < ρ :=
      lt_of_lt_of_le (hq (Fin.last m)) (min_le_right _ _)
    have hqheight' : |lastCoord q - lastCoord p| < (r - s) / 4 := by
      rw [hρdef] at hqheight; exact hqheight
    -- a base box at `q` is a base box at `p`
    have newbase : ∀ y : Space m, inBall y (init q) (d / 2) → inBall y (init p) d := by
      intro y hy
      have h := hy.triangle hqbase
      rwa [show d / 2 + d / 2 = d by ring] at h
    -- transferring a height from the window at `q` to the window at `p`
    have upwin : ∀ u : ℝ, |u - lastCoord q| < r - (r - s) / 4 → |u - lastCoord p| < r := by
      intro u hu
      have := abs_sub_le_add u (lastCoord q) (lastCoord p)
      linarith
    have upinner : ∀ u : ℝ, |u - lastCoord q| < (s + r) / 2 → |u - lastCoord p| < r := by
      intro u hu
      have := abs_sub_le_add u (lastCoord q) (lastCoord p)
      linarith
    have hqheight'' : |lastCoord p - lastCoord q| < (r - s) / 4 := by
      rwa [abs_sub_comm] at hqheight'
    have downinner : ∀ u : ℝ, |u - lastCoord p| < s → |u - lastCoord q| < (s + r) / 2 := by
      intro u hu
      have := abs_sub_le_add u (lastCoord p) (lastCoord q)
      linarith
    have downwin : ∀ u : ℝ, |u - lastCoord p| < s → |u - lastCoord q| < r - (r - s) / 4 := by
      intro u hu
      have := abs_sub_le_add u (lastCoord p) (lastCoord q)
      linarith
    obtain ⟨u0, ⟨hu0w, hu0A⟩, hu0uniq⟩ := hU (init q) hqbase'
    have hu0s : |u0 - lastCoord p| < s := hB (init q) hqbase' u0 hu0w hu0A
    have hqA_iff : q ∈ A ↔ lastCoord q = u0 := by
      constructor
      · intro hqA
        refine hu0uniq (lastCoord q) ⟨?_, by rwa [snocPt_init_lastCoordG]⟩
        rw [abs_sub_comm]
        linarith [hqheight', abs_sub_comm (lastCoord q) (lastCoord p)]
      · intro h
        rw [← snocPt_init_lastCoordG q, h]
        exact hu0A
    by_cases hqA : q ∈ A
    · -- the section passes through `q`
      refine Or.inr ⟨hqA, r - (r - s) / 4, (s + r) / 2, d / 2, by linarith, by linarith,
        by linarith, ?_, ?_, ?_⟩
      · -- uniqueness in the new window
        intro y hy
        obtain ⟨v, ⟨hvw, hvA⟩, hvuniq⟩ := hU y (newbase y hy)
        have hvs : |v - lastCoord p| < s := hB y (newbase y hy) v hvw hvA
        exact ⟨v, ⟨downwin v hvs, hvA⟩, fun u hu => hvuniq u ⟨upwin u hu.1, hu.2⟩⟩
      · -- inner bound
        intro y hy u hu huA
        have hwin : |u - lastCoord p| < r := upwin u hu
        exact downinner u (hB y (newbase y hy) u hwin huA)
      · -- continuity
        intro y hy u hu huA e he
        have hwin : |u - lastCoord p| < r := upinner u hu
        have hus : |u - lastCoord p| < s := hB y (newbase y hy) u hwin huA
        obtain ⟨dd, hdd, hddp⟩ := hC y (newbase y hy) u hus huA e he
        exact ⟨dd, hdd, fun y' hy' hyy' u' hu' huA' =>
          hddp y' (newbase y' hy') hyy' u' (hB y' (newbase y' hy') u' (upinner u' hu') huA') huA'⟩
    · -- `q ∉ A`: an empty slab around `q`
      have hne : lastCoord q ≠ u0 := fun h => hqA (hqA_iff.mpr h)
      have hgap : 0 < |lastCoord q - u0| := abs_pos.mpr (sub_ne_zero.mpr hne)
      obtain ⟨dd, hdd, hddp⟩ :=
        hC (init q) hqbase' u0 hu0s hu0A (|lastCoord q - u0| / 2) (by linarith)
      refine Or.inl ⟨min (d / 2) (min dd (|lastCoord q - u0| / 2)), ?_, ?_⟩
      · exact lt_min (by linarith) (lt_min hdd (by linarith))
      · intro z hz hzA
        have hzbase : inBall (init z) (init q) (d / 2) := fun i =>
          lt_of_lt_of_le (hz (Fin.castSucc i)) (min_le_left _ _)
        have hzdd : inBall (init z) (init q) dd := fun i => by
          have h1 := lt_of_lt_of_le (hz (Fin.castSucc i)) (min_le_right _ _)
          exact lt_of_lt_of_le h1 (min_le_left _ _)
        have hzheight : |lastCoord z - lastCoord q| < |lastCoord q - u0| / 2 := by
          have h1 := lt_of_lt_of_le (hz (Fin.last m)) (min_le_right _ _)
          have h2 := lt_of_lt_of_le h1 (min_le_right _ _)
          simpa [lastCoord] using h2
        have hzold : inBall (init z) (init p) d := by
          have h := hzbase.triangle hqbase
          rwa [show d / 2 + d / 2 = d by ring] at h
        have hzA' : snocPt (init z) (lastCoord z) ∈ A := by
          rw [snocPt_init_lastCoordG]
          exact hzA
        have hzs : |lastCoord z - lastCoord p| < s := by
          have hwin : |lastCoord z - lastCoord p| < r := by
            have h1 := abs_sub_le_add (lastCoord z) (lastCoord q) (lastCoord p)
            have h2 : |lastCoord q - lastCoord p| < (r - s) / 4 := hqheight'
            have h3 : |lastCoord q - u0| ≤ |lastCoord q - lastCoord p| +
                |lastCoord p - u0| := abs_sub_le_add _ _ _
            have h4 : |lastCoord p - u0| < s := by rwa [abs_sub_comm]
            linarith
          exact hB (init z) hzold (lastCoord z) hwin hzA'
        have hzu0 : |lastCoord z - u0| < |lastCoord q - u0| / 2 :=
          hddp (init z) hzold hzdd (lastCoord z) hzs hzA'
        have h3 : |lastCoord q - u0| ≤ |lastCoord q - lastCoord z| +
            |lastCoord z - u0| := abs_sub_le_add _ _ _
        rw [abs_sub_comm (lastCoord q) (lastCoord z)] at h3
        linarith

end
end GFD
end CountingOMinimal
