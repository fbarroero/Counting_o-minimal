/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# The good locus is dense at every base dimension

lean-OMIN's `OMinStructure.dense_goodFiberLocus` (`Chapter2/GoodFiberDensity.lean` and its five
dependencies) ported to this tree's interface: the normal-point predicate, its openness and
definability, the least non-normal height `beta`, the indicator of the bad locus, and the four
successive open-subset-continuity applications that close the argument.

The parts are kept in one module on purpose: as a chain of ten modules, each importing only the
previous one, `lake build` aborts while generating the module-system setup of any module importing
the chain (a lake/Lean 4.37 pathology; the repository's other modules are flat and unaffected).
-/
import CountingOMinimal.Section3.Continuity
import CountingOMinimal.Section3.FibreExtremaK
import CountingOMinimal.Section3.Monotonicity
import CountingOMinimal.Section3.OpenContinuity
import Mathlib.Topology.Order.Compact

/-! # part: DenseGeo -/
/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Geometry of boxes and slabs on `Space n`: the coordinate ball, openness, nesting

Ported from `tonysf/lean-OMIN` (Apache 2.0) at v4.30.0-rc1; see `docs/plan.md`.
-/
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

/-- A box around `x` of radius `d` sits inside the box of radius `d' ≥ d`. -/
theorem inBall_subset {n : ℕ} {x : Space n} {d d' : ℝ} (h : d ≤ d') :
    {y : Space n | inBall y x d} ⊆ {y : Space n | inBall y x d'} :=
  fun _ hy => hy.mono h

/-! ## 2. `snocPt`, `init`, `lastCoord` -/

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

/-- `snocPt` is injective in a strong form: equal `snocPt`s have equal bases and heights. -/
theorem snocPt_inj {n : ℕ} {x y : Space n} {s t : ℝ} (h : snocPt x s = snocPt y t) :
    x = y ∧ s = t := by
  refine ⟨?_, ?_⟩
  · funext i
    have := congrFun h (Fin.castSucc i)
    rwa [snocPt_castSucc, snocPt_castSucc] at this
  · have := congrFun h (Fin.last n)
    rwa [snocPt_last, snocPt_last] at this

/-- Two points agreeing in base and height are equal. -/
theorem eq_of_init_last {n : ℕ} {p q : Space (n + 1)} (h1 : init p = init q)
    (h2 : lastCoord p = lastCoord q) : p = q := by
  rw [← snocPt_init_lastCoordG p, ← snocPt_init_lastCoordG q, h1, h2]

end

end GFD
end CountingOMinimal

/-! # part: DenseNormalPoint -/
/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Normal points of a definable set, first-order at general base dimension

Ported from `tonysf/lean-OMIN` (Apache 2.0) at v4.30.0-rc1; see `docs/plan.md`.
-/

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

/-! # part: DenseNormalGap -/
/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Normal points from a continuous gap: the last step of the density argument

Ported from `tonysf/lean-OMIN` (Apache 2.0) at v4.30.0-rc1; see `docs/plan.md`.
-/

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

/-! # part: DenseDefinable -/
/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Definability of the normal-point predicate at general base dimension

Ported from `tonysf/lean-OMIN` (Apache 2.0) at v4.30.0-rc1; see `docs/plan.md`.
-/

open Set Function
open scoped Topology

namespace CountingOMinimal
namespace GFD

noncomputable section

variable {m : ℕ}
variable {S : OMinStructure}

/-! ## 1. A point of `Space 1` from a real, and block indices -/

/-- The point `fun _ => t` of `Space 1`. -/
def mk1 (t : ℝ) : Space 1 := fun _ => t

@[simp] theorem mk1_apply (t : ℝ) : mk1 t 0 = t := rfl

@[simp] theorem mk1_eta (e : Space 1) : mk1 (e 0) = e := by
  funext i
  rw [Fin.eq_zero i]
  rfl

/-! ## 2. Atom toolkit: families of coordinate inequalities -/

/-- A finite family of coordinate inequalities `|q (f i) - q (g i)| < q h`. -/
theorem definable_abs_sub_lt_family (S : OMinStructure) {n : ℕ} {κ : ℕ}
    (f g : Fin κ → Fin n) (h : Fin n) :
    S.Definable n {q : Space n | ∀ i : Fin κ, |q (f i) - q (g i)| < q h} := by
  have hb := definable_biInter S (Finset.univ : Finset (Fin κ))
    (fun i => {q : Space n | |q (f i) - q (g i)| < q h})
    (fun i _ => definable_abs_sub_lt S (f i) (g i) h)
  convert hb using 2
  ext q
  simp

/-- The same with a coordinate family of radii. -/
theorem definable_abs_sub_lt_family' (S : OMinStructure) {n : ℕ} {κ : ℕ}
    (f g h : Fin κ → Fin n) :
    S.Definable n {q : Space n | ∀ i : Fin κ, |q (f i) - q (g i)| < q (h i)} := by
  have hb := definable_biInter S (Finset.univ : Finset (Fin κ))
    (fun i => {q : Space n | |q (f i) - q (g i)| < q (h i)})
    (fun i _ => definable_abs_sub_lt S (f i) (g i) (h i))
  convert hb using 2
  ext q
  simp

/-! ## 2b. The `(y, u) ↦ snocPt y u` index map -/

/-- The index map sending `Space (m+1)` to the block consisting of the `y`-block followed by the
single coordinate `u`. -/
def vertIdx {n : ℕ} (yb : Fin m → Fin n) (uIdx : Fin n) : Fin (m + 1) → Fin n :=
  Fin.lastCases uIdx yb

@[simp] theorem vertIdx_castSucc {n : ℕ} (yb : Fin m → Fin n) (uIdx : Fin n) (i : Fin m) :
    vertIdx yb uIdx (Fin.castSucc i) = yb i := by
  simp [vertIdx]

@[simp] theorem vertIdx_last {n : ℕ} (yb : Fin m → Fin n) (uIdx : Fin n) :
    vertIdx yb uIdx (Fin.last m) = uIdx := by
  simp [vertIdx]

/-- Reading the `(y, u)` block of a nested point gives back `snocPt`. -/
theorem coordMap_vertIdx {n : ℕ} (yb : Fin m → Fin n) (uIdx : Fin n) (q : Space n) :
    coordMap (vertIdx yb uIdx) q = snocPt (fun i => q (yb i)) (q uIdx) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [coordMap_apply, vertIdx_last, snocPt_last]
  · rw [coordMap_apply, vertIdx_castSucc, snocPt_castSucc]

/-! ## 3. The empty-slab formula

The probe configuration `(p, e, z)` is the nest `pair (pair p (mk1 e)) z` in
`Space ((m+1)+1+(m+1))`: `p` is the point, `e` the box radius, `z` the probe. -/

/-- `(p, e, z)` lives in `Space ((m+1) + 1 + (m+1))`. -/
abbrev PZ (m : ℕ) : ℕ := ((m + 1) + 1) + (m + 1)

/-- The `p`-coordinate in `(p, e, z)`. -/
def pzP (i : Fin (m + 1)) : Fin (PZ m) := Fin.castAdd (m + 1) (Fin.castAdd 1 i)

/-- The `e`-coordinate in `(p, e, z)`. -/
def pzE : Fin (PZ m) := Fin.castAdd (m + 1) (Fin.natAdd (m + 1) (0 : Fin 1))

/-- The `z`-coordinate in `(p, e, z)`. -/
def pzZ (i : Fin (m + 1)) : Fin (PZ m) := Fin.natAdd ((m + 1) + 1) i

@[simp] theorem pzP_apply {q : Space ((m + 1) + 1)} {z : Space (m + 1)}
    (i : Fin (m + 1)) : pair q z (pzP (m := m) i) = q (Fin.castAdd 1 i) := by
  show Fin.append q z (Fin.castAdd (m + 1) (Fin.castAdd 1 i)) = q (Fin.castAdd 1 i)
  rw [Fin.append_left]

@[simp] theorem pzE_apply {q : Space ((m + 1) + 1)} {z : Space (m + 1)} :
    pair q z (pzE (m := m)) = q (Fin.natAdd (m + 1) (0 : Fin 1)) := by
  show Fin.append q z (Fin.castAdd (m + 1) (Fin.natAdd (m + 1) (0 : Fin 1)))
    = q (Fin.natAdd (m + 1) (0 : Fin 1))
  rw [Fin.append_left]

@[simp] theorem pzZ_apply {q : Space ((m + 1) + 1)} {z : Space (m + 1)}
    (i : Fin (m + 1)) : pair q z (pzZ (m := m) i) = z i := by
  show Fin.append q z (Fin.natAdd ((m + 1) + 1) i) = z i
  rw [Fin.append_right]

@[simp] theorem pe_p_apply {p : Space (m + 1)} {e : Space 1} (i : Fin (m + 1)) :
    pair p e (Fin.castAdd 1 i) = p i := Fin.append_left p e i

@[simp] theorem pe_e_apply {p : Space (m + 1)} {e : Space 1} :
    pair p e (Fin.natAdd (m + 1) (0 : Fin 1)) = e 0 := Fin.append_right p e (0 : Fin 1)

/-- The `z`-block of `(p, e, z)` read off as a point of `Space (m+1)`. -/
@[simp] theorem coordMap_pzZ {q : Space ((m + 1) + 1)} {z : Space (m + 1)} :
    coordMap (pzZ (m := m)) (pair q z) = z := by
  funext i
  simp [coordMap]

/-- The body of the empty-slab formula: the probe point `z` is outside the box or outside `A`. -/
theorem definable_emptySlabBody (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) :
    S.Definable (PZ m) {q : Space (PZ m) |
      ¬ ((∀ i : Fin (m + 1), |q (pzZ (m := m) i) - q (pzP (m := m) i)| < q (pzE (m := m))) ∧
        coordMap (pzZ (m := m)) q ∈ A)} := by
  have h1 : S.Definable (PZ m) {q : Space (PZ m) |
      ∀ i : Fin (m + 1), |q (pzZ (m := m) i) - q (pzP (m := m) i)| < q (pzE (m := m))} :=
    definable_abs_sub_lt_family S (pzZ (m := m)) (pzP (m := m)) (pzE (m := m))
  have h2 : S.Definable (PZ m) {q : Space (PZ m) | coordMap (pzZ (m := m)) q ∈ A} :=
    definable_coordMap_preimage S (pzZ (m := m)) hA
  exact S.definable_compl (PZ m) (lemma_3_1_i_proof S h1 h2)

/-- **The set of empty-slab points is definable**, at every base dimension `m`.

lean-OMIN: the first disjunct of `definableNormalFiberPoints`. -/
theorem definable_emptySlab (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) : S.Definable (m + 1) {p : Space (m + 1) | EmptySlab A p} := by
  have hbody := definable_emptySlabBody (S := S) (m := m) hA
  -- eliminate the probe `z` universally
  have h1 : S.Definable ((m + 1) + 1) {q : Space ((m + 1) + 1) |
      ∀ z : Space (m + 1), ¬ ((∀ i : Fin (m + 1),
          |z i - q (Fin.castAdd 1 i)| < q (Fin.natAdd (m + 1) (0 : Fin 1))) ∧ z ∈ A)} := by
    have h := definable_forallBlock S (m + 1) hbody
    have hset : {q : Space ((m + 1) + 1) | ∀ z : Space (m + 1), pair q z ∈
        {q : Space (PZ m) |
          ¬ ((∀ i : Fin (m + 1), |q (pzZ (m := m) i) - q (pzP (m := m) i)| < q (pzE (m := m))) ∧
            coordMap (pzZ (m := m)) q ∈ A)}}
        = {q : Space ((m + 1) + 1) | ∀ z : Space (m + 1), ¬ ((∀ i : Fin (m + 1),
            |z i - q (Fin.castAdd 1 i)| < q (Fin.natAdd (m + 1) (0 : Fin 1))) ∧ z ∈ A)} := by
      ext q
      constructor
      · intro h z hc
        refine h z ⟨?_, ?_⟩
        · intro i
          simpa using hc.1 i
        · simpa using hc.2
      · intro h z hc
        refine h z ⟨?_, ?_⟩
        · intro i
          simpa using hc.1 i
        · simpa using hc.2
    rw [← hset]
    exact h
  -- add `0 < e` and eliminate `e` existentially
  have h2 : S.Definable ((m + 1) + 1) {q : Space ((m + 1) + 1) |
      0 < q (Fin.natAdd (m + 1) (0 : Fin 1))} :=
    definable_pos_coord (S := S) (Fin.natAdd (m + 1) (0 : Fin 1))
  have h3 : S.Definable ((m + 1) + 1) {q : Space ((m + 1) + 1) |
      0 < q (Fin.natAdd (m + 1) (0 : Fin 1)) ∧
      ∀ z : Space (m + 1), ¬ ((∀ i : Fin (m + 1),
          |z i - q (Fin.castAdd 1 i)| < q (Fin.natAdd (m + 1) (0 : Fin 1))) ∧ z ∈ A)} :=
    lemma_3_1_i_proof S h2 h1
  have h4 := definable_projLast S 1 h3
  have hset : {p : Space (m + 1) | ∃ e : Space 1, pair p e ∈ {q : Space ((m + 1) + 1) |
      0 < q (Fin.natAdd (m + 1) (0 : Fin 1)) ∧
      ∀ z : Space (m + 1), ¬ ((∀ i : Fin (m + 1),
          |z i - q (Fin.castAdd 1 i)| < q (Fin.natAdd (m + 1) (0 : Fin 1))) ∧ z ∈ A)}}
      = {p : Space (m + 1) | EmptySlab A p} := by
    ext p
    constructor
    · rintro ⟨e, he, hz⟩
      refine ⟨e 0, ?_, fun z hzz hzA => ?_⟩
      · simpa using he
      · refine hz z ⟨?_, ?_⟩
        · intro i
          simpa using hzz i
        · simpa using hzA
    · rintro ⟨e, he, hz⟩
      refine ⟨mk1 e, ?_, fun z hzz => ?_⟩
      · simpa using he
      · obtain ⟨h1, h2⟩ := hzz
        exact hz z (fun i => by simpa using h1 i) (by simpa using h2)
  rw [← hset]
  exact h4



section GraphPart

/-! ## 5. The `GraphSlab` formula

The common prefix `(p, r, s, d)` sits in `Space (P4 m)`.  Each of the three clauses of
`GraphSlab` appends its own blocks and has its quantifiers eliminated from the inside out;
the block indices are compositions of `Fin.castAdd` (prefix extension) and `Fin.natAdd`
(appending a block), so that each elimination is a literal `definable_forallBlock` /
`definable_projLast` step. -/

/-- `(p, r, s, d)` in `Space (P4 m)`. -/
abbrev P4 (m : ℕ) : ℕ := ((m + 1) + 1 + 1) + 1

/-- The `p`-block of the prefix. -/
def pP4 (i : Fin (m + 1)) : Fin (P4 m) :=
  Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 i))

/-- The `r`-coordinate of the prefix. -/
def rP4 : Fin (P4 m) := Fin.castAdd 1 (Fin.castAdd 1 (Fin.natAdd (m + 1) (0 : Fin 1)))

/-- The `s`-coordinate of the prefix. -/
def sP4 : Fin (P4 m) := Fin.castAdd 1 (Fin.natAdd ((m + 1) + 1) (0 : Fin 1))

/-- The `d`-coordinate of the prefix. -/
def dP4 : Fin (P4 m) := Fin.natAdd (((m + 1) + 1) + 1) (0 : Fin 1)

/-! ### Generic atoms -/

/-- The base box `∀ i, |y i - x i| < d`. -/
theorem definable_baseball_atom (S : OMinStructure) {n : ℕ} (yb : Fin m → Fin n)
    (pb : Fin (m + 1) → Fin n) (db : Fin n) :
    S.Definable n {q : Space n | ∀ i : Fin m, |q (yb i) - q (pb (Fin.castSucc i))| < q db} :=
  definable_abs_sub_lt_family S yb (fun i => pb (Fin.castSucc i)) db

/-- The base distance `∀ i, |y' i - y i| < dd`. -/
theorem definable_basedist_atom (S : OMinStructure) {n : ℕ} (y'b : Fin m → Fin n)
    (yb : Fin m → Fin n) (db : Fin n) :
    S.Definable n {q : Space n | ∀ i : Fin m, |q (y'b i) - q (yb i)| < q db} :=
  definable_abs_sub_lt_family S y'b yb db

/-- The vertical window `|u - t| < rad`. -/
theorem definable_window_atom (S : OMinStructure) {n : ℕ} (ub : Fin n)
    (pb : Fin (m + 1) → Fin n) (rb : Fin n) :
    S.Definable n {q : Space n | |q ub - q (pb (Fin.last m))| < q rb} :=
  definable_abs_sub_lt S ub (pb (Fin.last m)) rb

/-- The membership `(y, u) ∈ A`. -/
theorem definable_inA_atom (S : OMinStructure) {n : ℕ} (yb : Fin m → Fin n) (ub : Fin n)
    {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A) :
    S.Definable n {q : Space n | coordMap (vertIdx yb ub) q ∈ A} :=
  definable_coordMap_preimage S (vertIdx yb ub) hA

/-- The diagonal `u₂ = u`. -/
theorem definable_diag_atom (S : OMinStructure) {n : ℕ} (a b : Fin n) :
    S.Definable n {q : Space n | q a = q b} := S.definable_eq n a b

/-! ### The base box in the two-block space `(p,r,s,d,y)` -/

/-- `(p,r,s,d,y)`. -/
abbrev NY (m : ℕ) : ℕ := P4 m + m

/-- The base box, as a set of `(p,r,s,d,y)`. -/
def boxOK (m : ℕ) : Set (Space (NY m)) :=
  {q | ∀ i : Fin m,
    |q (Fin.natAdd (P4 m) i) - q (Fin.castAdd m (pP4 (m := m) (Fin.castSucc i)))| <
      q (Fin.castAdd m (dP4 (m := m)))}

/-- The complement of the base box. -/
def boxC (m : ℕ) : Set (Space (NY m)) := (boxOK m)ᶜ

theorem definable_boxOK (S : OMinStructure) : S.Definable (NY m) (boxOK m) :=
  definable_baseball_atom S (fun i => Fin.natAdd (P4 m) i)
    (fun i => Fin.castAdd m (pP4 (m := m) i)) (Fin.castAdd m (dP4 (m := m)))

theorem definable_boxC (S : OMinStructure) : S.Definable (NY m) (boxC m) :=
  S.definable_compl (NY m) (definable_boxOK (S := S) (m := m))

/-! ### The `(U)` clause -/

/-- `(p,r,s,d,y,u,u₂)`. -/
abbrev NU (m : ℕ) : ℕ := (NY m + 1) + 1

/-- The prefix inside `NU`. -/
def embU (i : Fin (P4 m)) : Fin (NU m) := Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd m i))

/-- The `y`-block of `NU`. -/
def yU (i : Fin m) : Fin (NU m) := Fin.castAdd 1 (Fin.castAdd 1 (Fin.natAdd (P4 m) i))

/-- The `u`-coordinate of `NU`. -/
def uU : Fin (NU m) := Fin.castAdd 1 (Fin.natAdd (NY m) (0 : Fin 1))

/-- The `u₂`-coordinate of `NU`. -/
def u2U : Fin (NU m) := Fin.natAdd (NY m + 1) (0 : Fin 1)

/-- The uniqueness body of `(U)`: a second point of the window over the same base is `u`. -/
def uniqBodyM (m : ℕ) (A : Set (Space (m + 1))) : Set (Space (NU m)) :=
  {q | ¬ ((|q (u2U (m := m)) - q (embU (pP4 (m := m) (Fin.last m)))| <
        q (embU (rP4 (m := m)))) ∧
      coordMap (vertIdx (yU (m := m)) (u2U (m := m))) q ∈ A) ∨
    q (u2U (m := m)) = q (uU (m := m))}

theorem definable_uniqBodyM (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) : S.Definable (NU m) (uniqBodyM m A) := by
  have h1 : S.Definable (NU m) {q : Space (NU m) |
      |q (u2U (m := m)) - q (embU (pP4 (m := m) (Fin.last m)))| < q (embU (rP4 (m := m)))} :=
    definable_window_atom S (u2U (m := m)) (fun i => embU (pP4 (m := m) i))
      (embU (rP4 (m := m)))
  have h2 : S.Definable (NU m) {q : Space (NU m) |
      coordMap (vertIdx (yU (m := m)) (u2U (m := m))) q ∈ A} :=
    definable_inA_atom S (yU (m := m)) (u2U (m := m)) hA
  have h3 : S.Definable (NU m) {q : Space (NU m) | q (u2U (m := m)) = q (uU (m := m))} :=
    definable_diag_atom S (u2U (m := m)) (uU (m := m))
  exact S.definable_union (NU m) (S.definable_compl (NU m) (lemma_3_1_i_proof S h1 h2)) h3

/-- `(p,r,s,d,y,u)`. -/
abbrev NU1 (m : ℕ) : ℕ := NY m + 1

/-- The prefix inside `NU1`. -/
def embU1 (i : Fin (P4 m)) : Fin (NU1 m) := Fin.castAdd 1 (Fin.castAdd m i)

/-- The `y`-block of `NU1`. -/
def yU1 (i : Fin m) : Fin (NU1 m) := Fin.castAdd 1 (Fin.natAdd (P4 m) i)

/-- The `u`-coordinate of `NU1`. -/
def uU1 : Fin (NU1 m) := Fin.natAdd (NY m) (0 : Fin 1)

/-- The `∀ u₂` part of `(U)`, as a set of `(p,r,s,d,y,u)`. -/
def uniqU (m : ℕ) (A : Set (Space (m + 1))) : Set (Space (NU1 m)) :=
  {q | ∀ z : Space 1, pair q z ∈ uniqBodyM m A}

theorem definable_uniqU (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) : S.Definable (NU1 m) (uniqU m A) :=
  definable_forallBlock S 1 (definable_uniqBodyM (S := S) (m := m) hA)

/-- The `∃ u` part of `(U)`, as a set of `(p,r,s,d,y)`. -/
def exU (m : ℕ) (A : Set (Space (m + 1))) : Set (Space (NY m)) :=
  {q | ∃ u : Space 1, pair q u ∈
    ({q : Space (NU1 m) |
        |q (uU1 (m := m)) - q (embU1 (pP4 (m := m) (Fin.last m)))| < q (embU1 (rP4 (m := m)))} ∩
      {q : Space (NU1 m) | coordMap (vertIdx (yU1 (m := m)) (uU1 (m := m))) q ∈ A} ∩
      uniqU m A)}

theorem definable_exU (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) : S.Definable (NY m) (exU m A) := by
  have hW : S.Definable (NU1 m) {q : Space (NU1 m) |
      |q (uU1 (m := m)) - q (embU1 (pP4 (m := m) (Fin.last m)))| < q (embU1 (rP4 (m := m)))} :=
    definable_window_atom S (uU1 (m := m)) (fun i => embU1 (pP4 (m := m) i))
      (embU1 (rP4 (m := m)))
  have hA1 : S.Definable (NU1 m) {q : Space (NU1 m) |
      coordMap (vertIdx (yU1 (m := m)) (uU1 (m := m))) q ∈ A} :=
    definable_inA_atom S (yU1 (m := m)) (uU1 (m := m)) hA
  have hex := lemma_3_1_i_proof S (lemma_3_1_i_proof S hW hA1)
    (definable_uniqU (S := S) (m := m) hA)
  exact definable_projLast S 1 hex

/-- The `(U)` clause of `GraphSlab`, as a set of `(p,r,s,d)`. -/
def clauseU (m : ℕ) (A : Set (Space (m + 1))) : Set (Space (P4 m)) :=
  {q | ∀ y : Space m, pair q y ∈ (boxC m ∪ exU m A)}

theorem definable_clauseU (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) : S.Definable (P4 m) (clauseU m A) :=
  definable_forallBlock S m
    (S.definable_union (NY m) (definable_boxC (S := S) (m := m))
      (definable_exU (S := S) (m := m) hA))

/-! ### The `(B)` clause -/

/-- The `(B)` clause of `GraphSlab`, as a set of `(p,r,s,d)`. -/
def clauseB (m : ℕ) (A : Set (Space (m + 1))) : Set (Space (P4 m)) :=
  {q | ∀ y : Space m, pair q y ∈ (boxC m ∪
    {q : Space (NY m) | ∀ u : Space 1, pair q u ∈
      (({q : Space (NU1 m) |
          |q (uU1 (m := m)) - q (embU1 (pP4 (m := m) (Fin.last m)))| <
            q (embU1 (rP4 (m := m)))} ∩
        {q : Space (NU1 m) | coordMap (vertIdx (yU1 (m := m)) (uU1 (m := m))) q ∈ A})ᶜ ∪
        {q : Space (NU1 m) |
          |q (uU1 (m := m)) - q (embU1 (pP4 (m := m) (Fin.last m)))| <
            q (embU1 (sP4 (m := m)))})})}

theorem definable_clauseB (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) : S.Definable (P4 m) (clauseB m A) := by
  have hW : S.Definable (NU1 m) {q : Space (NU1 m) |
      |q (uU1 (m := m)) - q (embU1 (pP4 (m := m) (Fin.last m)))| < q (embU1 (rP4 (m := m)))} :=
    definable_window_atom S (uU1 (m := m)) (fun i => embU1 (pP4 (m := m) i))
      (embU1 (rP4 (m := m)))
  have hA1 : S.Definable (NU1 m) {q : Space (NU1 m) |
      coordMap (vertIdx (yU1 (m := m)) (uU1 (m := m))) q ∈ A} :=
    definable_inA_atom S (yU1 (m := m)) (uU1 (m := m)) hA
  have hS : S.Definable (NU1 m) {q : Space (NU1 m) |
      |q (uU1 (m := m)) - q (embU1 (pP4 (m := m) (Fin.last m)))| <
        q (embU1 (sP4 (m := m)))} :=
    definable_window_atom S (uU1 (m := m)) (fun i => embU1 (pP4 (m := m) i))
      (embU1 (sP4 (m := m)))
  have hbody : S.Definable (NU1 m) (({q : Space (NU1 m) |
      |q (uU1 (m := m)) - q (embU1 (pP4 (m := m) (Fin.last m)))| < q (embU1 (rP4 (m := m)))} ∩
      {q : Space (NU1 m) | coordMap (vertIdx (yU1 (m := m)) (uU1 (m := m))) q ∈ A})ᶜ ∪
      {q : Space (NU1 m) |
        |q (uU1 (m := m)) - q (embU1 (pP4 (m := m) (Fin.last m)))| < q (embU1 (sP4 (m := m)))}) :=
    S.definable_union (NU1 m) (S.definable_compl (NU1 m) (lemma_3_1_i_proof S hW hA1)) hS
  have hEx : S.Definable (NY m) {q : Space (NY m) | ∀ u : Space 1, pair q u ∈
      (({q : Space (NU1 m) |
          |q (uU1 (m := m)) - q (embU1 (pP4 (m := m) (Fin.last m)))| <
            q (embU1 (rP4 (m := m)))} ∩
        {q : Space (NU1 m) | coordMap (vertIdx (yU1 (m := m)) (uU1 (m := m))) q ∈ A})ᶜ ∪
        {q : Space (NU1 m) |
          |q (uU1 (m := m)) - q (embU1 (pP4 (m := m) (Fin.last m)))| <
            q (embU1 (sP4 (m := m)))})} :=
    definable_forallBlock S 1 hbody
  exact definable_forallBlock S m
    (S.definable_union (NY m) (definable_boxC (S := S) (m := m)) hEx)
/-! ### The `(C)` clause: continuity of the section

Blocks, from the prefix out: `y (m) | u | e | dd | y' (m) | u'`.  The quantifiers are eliminated
inside out: `∀ u'`, `∀ y'`, `∃ dd`, `∀ e`, `∀ u`, `∀ y`. -/

/-- `(p,r,s,d,y,u,e,dd,y',u')`. -/
abbrev NC (m : ℕ) : ℕ := (((((NY m + 1) + 1) + 1) + m) + 1)

/-- `(p,r,s,d,y,u,e,dd,y')`. -/
abbrev NC5 (m : ℕ) : ℕ := (((NY m + 1) + 1) + 1) + m

/-- `(p,r,s,d,y,u,e,dd)`. -/
abbrev NC4 (m : ℕ) : ℕ := ((NY m + 1) + 1) + 1

/-- `(p,r,s,d,y,u,e)`. -/
abbrev NC3 (m : ℕ) : ℕ := (NY m + 1) + 1

/-- `(p,r,s,d,y,u)`. -/
abbrev NC2 (m : ℕ) : ℕ := NY m + 1

/-- The prefix inside `NC`. -/
def embC (i : Fin (P4 m)) : Fin (NC m) :=
  Fin.castAdd 1 (Fin.castAdd m (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd m i)))))

/-- The `y`-block of `NC`. -/
def yC (i : Fin m) : Fin (NC m) :=
  Fin.castAdd 1 (Fin.castAdd m (Fin.castAdd 1 (Fin.castAdd 1
    (Fin.castAdd 1 (Fin.natAdd (P4 m) i)))))

/-- The `u`-coordinate of `NC`. -/
def uC : Fin (NC m) :=
  Fin.castAdd 1 (Fin.castAdd m (Fin.castAdd 1 (Fin.castAdd 1 (Fin.natAdd (NY m) (0 : Fin 1)))))

/-- The `e`-coordinate of `NC`. -/
def eC : Fin (NC m) :=
  Fin.castAdd 1 (Fin.castAdd m (Fin.castAdd 1 (Fin.natAdd (NY m + 1) (0 : Fin 1))))

/-- The `dd`-coordinate of `NC`. -/
def ddC : Fin (NC m) := Fin.castAdd 1 (Fin.castAdd m (Fin.natAdd ((NY m + 1) + 1) (0 : Fin 1)))

/-- The `y'`-block of `NC`. -/
def y'C (i : Fin m) : Fin (NC m) := Fin.castAdd 1 (Fin.natAdd (((NY m + 1) + 1) + 1) i)

/-- The `u'`-coordinate of `NC`. -/
def u'C : Fin (NC m) := Fin.natAdd ((((NY m + 1) + 1) + 1) + m) (0 : Fin 1)

/-- The innermost body of `(C)`: the section is continuous in the height. -/
def cBody1 (m : ℕ) (A : Set (Space (m + 1))) : Set (Space (NC m)) :=
  {q | ¬ ((|q (u'C (m := m)) - q (embC (pP4 (m := m) (Fin.last m)))| <
        q (embC (sP4 (m := m)))) ∧
      coordMap (vertIdx (y'C (m := m)) (u'C (m := m))) q ∈ A) ∨
    |q (u'C (m := m)) - q (uC (m := m))| < q (eC (m := m))}

theorem definable_cBody1 (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) : S.Definable (NC m) (cBody1 m A) := by
  have h1 : S.Definable (NC m) {q : Space (NC m) |
      |q (u'C (m := m)) - q (embC (pP4 (m := m) (Fin.last m)))| < q (embC (sP4 (m := m)))} :=
    definable_window_atom S (u'C (m := m)) (fun i => embC (pP4 (m := m) i))
      (embC (sP4 (m := m)))
  have h2 : S.Definable (NC m) {q : Space (NC m) |
      coordMap (vertIdx (y'C (m := m)) (u'C (m := m))) q ∈ A} :=
    definable_inA_atom S (y'C (m := m)) (u'C (m := m)) hA
  have h3 : S.Definable (NC m) {q : Space (NC m) |
      |q (u'C (m := m)) - q (uC (m := m))| < q (eC (m := m))} :=
    definable_abs_sub_lt S (u'C (m := m)) (uC (m := m)) (eC (m := m))
  exact S.definable_union (NC m) (S.definable_compl (NC m) (lemma_3_1_i_proof S h1 h2)) h3

/-- The `y'`-block of `NC5`. -/
def y'C5 (i : Fin m) : Fin (NC5 m) := Fin.natAdd (((NY m + 1) + 1) + 1) i

/-- The `y`-block of `NC5`. -/
def yC5 (i : Fin m) : Fin (NC5 m) :=
  Fin.castAdd m (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (Fin.natAdd (P4 m) i))))

/-- The `dd`-coordinate of `NC5`. -/
def ddC5 : Fin (NC5 m) := Fin.castAdd m (Fin.natAdd ((NY m + 1) + 1) (0 : Fin 1))

/-- The prefix inside `NC5`. -/
def embC5 (i : Fin (P4 m)) : Fin (NC5 m) :=
  Fin.castAdd m (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd m i))))

/-- The state after eliminating `u'`. -/
def cStep1 (m : ℕ) (A : Set (Space (m + 1))) : Set (Space (NC5 m)) :=
  {q | ∀ z : Space 1, pair q z ∈ cBody1 m A}

theorem definable_cStep1 (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) : S.Definable (NC5 m) (cStep1 m A) :=
  definable_forallBlock S 1 (definable_cBody1 (S := S) (m := m) hA)

/-- The body for the `∀ y'` elimination. -/
def cBody2 (m : ℕ) (A : Set (Space (m + 1))) : Set (Space (NC5 m)) :=
  {q | ¬ ((∀ i : Fin m, |q (y'C5 (m := m) i) - q (embC5 (pP4 (m := m) (Fin.castSucc i)))| <
        q (embC5 (dP4 (m := m)))) ∧
      (∀ i : Fin m, |q (y'C5 (m := m) i) - q (yC5 (m := m) i)| < q (ddC5 (m := m)))) ∨
    q ∈ cStep1 m A}

/-- The state after eliminating `y'`. -/
def cStep2 (m : ℕ) (A : Set (Space (m + 1))) : Set (Space (NC4 m)) :=
  {q | ∀ z : Space m, pair q z ∈ cBody2 m A}

theorem definable_cStep2 (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) : S.Definable (NC4 m) (cStep2 m A) := by
  have hbox : S.Definable (NC5 m) {q : Space (NC5 m) |
      ∀ i : Fin m, |q (y'C5 (m := m) i) - q (embC5 (pP4 (m := m) (Fin.castSucc i)))| <
        q (embC5 (dP4 (m := m)))} :=
    definable_baseball_atom S (y'C5 (m := m))
      (fun i => embC5 (pP4 (m := m) i)) (embC5 (dP4 (m := m)))
  have hdist : S.Definable (NC5 m) {q : Space (NC5 m) |
      ∀ i : Fin m, |q (y'C5 (m := m) i) - q (yC5 (m := m) i)| < q (ddC5 (m := m))} :=
    definable_basedist_atom S (y'C5 (m := m)) (yC5 (m := m)) (ddC5 (m := m))
  have hbody : S.Definable (NC5 m) {q : Space (NC5 m) |
      ¬ ((∀ i : Fin m, |q (y'C5 (m := m) i) - q (embC5 (pP4 (m := m) (Fin.castSucc i)))| <
          q (embC5 (dP4 (m := m)))) ∧
        (∀ i : Fin m, |q (y'C5 (m := m) i) - q (yC5 (m := m) i)| < q (ddC5 (m := m)))) ∨
      q ∈ cStep1 m A} :=
    S.definable_union (NC5 m)
      (S.definable_compl (NC5 m) (lemma_3_1_i_proof S hbox hdist))
      (definable_cStep1 (S := S) (m := m) hA)
  exact definable_forallBlock S m hbody

/-- The `dd`-coordinate of `NC4`. -/
def ddC4 : Fin (NC4 m) := Fin.natAdd ((NY m + 1) + 1) (0 : Fin 1)

/-- The state after eliminating `dd`. -/
def cStep3 (m : ℕ) (A : Set (Space (m + 1))) : Set (Space (NC3 m)) :=
  {q | ∃ z : Space 1, pair q z ∈ ({q : Space (NC4 m) | 0 < q (ddC4 (m := m))} ∩ cStep2 m A)}

theorem definable_cStep3 (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) : S.Definable (NC3 m) (cStep3 m A) := by
  have hpos : S.Definable (NC4 m) {q : Space (NC4 m) | 0 < q (ddC4 (m := m))} :=
    definable_pos_coord (S := S) (ddC4 (m := m))
  exact definable_projLast S 1 (lemma_3_1_i_proof S hpos (definable_cStep2 (S := S) (m := m) hA))

/-- The `e`-coordinate of `NC3`. -/
def eC3 : Fin (NC3 m) := Fin.natAdd (NY m + 1) (0 : Fin 1)

/-- The state after eliminating `e`. -/
def cStep4 (m : ℕ) (A : Set (Space (m + 1))) : Set (Space (NC2 m)) :=
  {q | ∀ z : Space 1, pair q z ∈ (({q : Space (NC3 m) | 0 < q (eC3 (m := m))})ᶜ ∪ cStep3 m A)}

theorem definable_cStep4 (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) : S.Definable (NC2 m) (cStep4 m A) := by
  have hpos : S.Definable (NC3 m) {q : Space (NC3 m) | 0 < q (eC3 (m := m))} :=
    definable_pos_coord (S := S) (eC3 (m := m))
  have hbody : S.Definable (NC3 m) (({q : Space (NC3 m) | 0 < q (eC3 (m := m))})ᶜ ∪ cStep3 m A) :=
    S.definable_union (NC3 m) (S.definable_compl (NC3 m) hpos)
      (definable_cStep3 (S := S) (m := m) hA)
  exact definable_forallBlock S 1 hbody

/-- The `u`-coordinate of `NC2`. -/
def uC2 : Fin (NC2 m) := Fin.natAdd (NY m) (0 : Fin 1)

/-- The prefix inside `NC2`. -/
def embC2 (i : Fin (P4 m)) : Fin (NC2 m) := Fin.castAdd 1 (Fin.castAdd m i)

/-- The `y`-block of `NC2`. -/
def yC2 (i : Fin m) : Fin (NC2 m) := Fin.castAdd 1 (Fin.natAdd (P4 m) i)

/-- The state after eliminating `u`. -/
def cStep5 (m : ℕ) (A : Set (Space (m + 1))) : Set (Space (NY m)) :=
  {q | ∀ z : Space 1, pair q z ∈
    (({q : Space (NC2 m) |
        |q (uC2 (m := m)) - q (embC2 (pP4 (m := m) (Fin.last m)))| <
          q (embC2 (sP4 (m := m)))} ∩
      {q : Space (NC2 m) | coordMap (vertIdx (yC2 (m := m)) (uC2 (m := m))) q ∈ A})ᶜ ∪
      cStep4 m A)}

theorem definable_cStep5 (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) : S.Definable (NY m) (cStep5 m A) := by
  have hW : S.Definable (NC2 m) {q : Space (NC2 m) |
      |q (uC2 (m := m)) - q (embC2 (pP4 (m := m) (Fin.last m)))| <
        q (embC2 (sP4 (m := m)))} :=
    definable_window_atom S (uC2 (m := m)) (fun i => embC2 (pP4 (m := m) i))
      (embC2 (sP4 (m := m)))
  have hA1 : S.Definable (NC2 m) {q : Space (NC2 m) |
      coordMap (vertIdx (yC2 (m := m)) (uC2 (m := m))) q ∈ A} :=
    definable_inA_atom S (yC2 (m := m)) (uC2 (m := m)) hA
  have hbody : S.Definable (NC2 m)
      (({q : Space (NC2 m) |
        |q (uC2 (m := m)) - q (embC2 (pP4 (m := m) (Fin.last m)))| <
          q (embC2 (sP4 (m := m)))} ∩
      {q : Space (NC2 m) | coordMap (vertIdx (yC2 (m := m)) (uC2 (m := m))) q ∈ A})ᶜ ∪
      cStep4 m A) :=
    S.definable_union (NC2 m) (S.definable_compl (NC2 m) (lemma_3_1_i_proof S hW hA1))
      (definable_cStep4 (S := S) (m := m) hA)
  exact definable_forallBlock S 1 hbody

/-- The `(C)` clause of `GraphSlab`, as a set of `(p,r,s,d)`. -/
def clauseC (m : ℕ) (A : Set (Space (m + 1))) : Set (Space (P4 m)) :=
  {q | ∀ y : Space m, pair q y ∈ (boxC m ∪ cStep5 m A)}

theorem definable_clauseC (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) : S.Definable (P4 m) (clauseC m A) :=
  definable_forallBlock S m
    (S.definable_union (NY m) (definable_boxC (S := S) (m := m))
      (definable_cStep5 (S := S) (m := m) hA))

/-! ### Assembly -/

/-- The core of the graph slab, before the radii are eliminated. -/
def graphCore (m : ℕ) (A : Set (Space (m + 1))) : Set (Space (P4 m)) :=
  {q : Space (P4 m) | coordMap (pP4 (m := m)) q ∈ A} ∩
    {q : Space (P4 m) | 0 < q (sP4 (m := m))} ∩
    {q : Space (P4 m) | q (sP4 (m := m)) < q (rP4 (m := m))} ∩
    {q : Space (P4 m) | 0 < q (dP4 (m := m))} ∩
    clauseU m A ∩ clauseB m A ∩ clauseC m A

theorem definable_graphCore (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) : S.Definable (P4 m) (graphCore m A) := by
  have h1 : S.Definable (P4 m) {q : Space (P4 m) | coordMap (pP4 (m := m)) q ∈ A} :=
    definable_coordMap_preimage S (pP4 (m := m)) hA
  have h2 : S.Definable (P4 m) {q : Space (P4 m) | 0 < q (sP4 (m := m))} :=
    definable_pos_coord (S := S) (sP4 (m := m))
  have h3 : S.Definable (P4 m) {q : Space (P4 m) | q (sP4 (m := m)) < q (rP4 (m := m))} :=
    def_coord_lt S (sP4 (m := m)) (rP4 (m := m))
  have h4 : S.Definable (P4 m) {q : Space (P4 m) | 0 < q (dP4 (m := m))} :=
    definable_pos_coord (S := S) (dP4 (m := m))
  exact lemma_3_1_i_proof S (lemma_3_1_i_proof S (lemma_3_1_i_proof S (lemma_3_1_i_proof S
    (lemma_3_1_i_proof S (lemma_3_1_i_proof S h1 h2) h3) h4)
    (definable_clauseU (S := S) (m := m) hA)) (definable_clauseB (S := S) (m := m) hA))
    (definable_clauseC (S := S) (m := m) hA)

/-- The block form of the radius existentials. -/
theorem graphSlabBlock_iff {A : Set (Space (m + 1))} {p : Space (m + 1)} :
    (∃ r s d : ℝ,
      pair (pair (pair p (mk1 r)) (mk1 s)) (mk1 d) ∈ graphCore m A) ↔
    (∃ z1 z2 z3 : Space 1,
      pair (pair (pair p z1) z2) z3 ∈ graphCore m A) := by
  constructor
  · rintro ⟨r, s, d, h⟩
    exact ⟨mk1 r, mk1 s, mk1 d, h⟩
  · rintro ⟨z1, z2, z3, h⟩
    exact ⟨z1 0, z2 0, z3 0, by simpa using h⟩

/-- **The graph-slab set is definable**: the three radii are eliminated existentially. -/
theorem definable_graphSlabBlock (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) :
    S.Definable (m + 1) {p : Space (m + 1) | ∃ r s d : ℝ,
      pair (pair (pair p (mk1 r)) (mk1 s)) (mk1 d) ∈ graphCore m A} := by
  have h1 := definable_projLast S 1 (definable_graphCore (S := S) (m := m) hA)
  have h2 := definable_projLast S 1 h1
  have h3 := definable_projLast S 1 h2
  convert h3 using 1
  ext p
  exact graphSlabBlock_iff (m := m) (A := A)
/-! ### The bridge from the block form to `GraphSlab` -/

/-- The nested point `(p, r, s, d)` of the block formula. -/
def nested (p : Space (m + 1)) (r s d : ℝ) : Space (P4 m) :=
  pair (pair (pair p (mk1 r)) (mk1 s)) (mk1 d)

@[simp] theorem nested_pP4 (p : Space (m + 1)) (r s d : ℝ) (i : Fin (m + 1)) :
    nested p r s d (pP4 (m := m) i) = p i := by
  simp [nested, pP4, pair]

@[simp] theorem nested_rP4 (p : Space (m + 1)) (r s d : ℝ) :
    nested p r s d (rP4 (m := m)) = r := by
  simp [nested, rP4, pair, mk1]

@[simp] theorem nested_sP4 (p : Space (m + 1)) (r s d : ℝ) :
    nested p r s d (sP4 (m := m)) = s := by
  simp [nested, sP4, pair, mk1]

@[simp] theorem nested_dP4 (p : Space (m + 1)) (r s d : ℝ) :
    nested p r s d (dP4 (m := m)) = d := by
  simp [nested, dP4, pair, mk1]

@[simp] theorem coordMap_pP4_nested (p : Space (m + 1)) (r s d : ℝ) :
    coordMap (pP4 (m := m)) (nested p r s d) = p := by
  funext i
  simp [coordMap]

@[simp] theorem nested_y_pIdx {p : Space (m + 1)} {r s d : ℝ} {y : Space m}
    (i : Fin (m + 1)) : pair (nested p r s d) y (Fin.castAdd m (pP4 (m := m) i)) = p i := by
  show Fin.append (nested p r s d) y (Fin.castAdd m (pP4 (m := m) i)) = p i
  rw [Fin.append_left]
  exact nested_pP4 p r s d i

@[simp] theorem nested_y_yIdx {p : Space (m + 1)} {r s d : ℝ} {y : Space m}
    (i : Fin m) : pair (nested p r s d) y (Fin.natAdd (P4 m) i) = y i := by
  show Fin.append (nested p r s d) y (Fin.natAdd (P4 m) i) = y i
  rw [Fin.append_right]

/-- `boxOK` for the nested point is the base box of `inBall`. -/
theorem boxOK_nested {p : Space (m + 1)} {r s d : ℝ} {y : Space m} :
    pair (nested p r s d) y ∈ boxOK m ↔ inBall y (init p) d := by
  simp [boxOK, inBall, init]

/-- The nested point over `(y, u)` in the `NU1` space. -/
abbrev nestedU (p : Space (m + 1)) (r s d : ℝ) (y : Space m) (u : Space 1) : Space (NU1 m) :=
  pair (pair (nested p r s d) y) u

@[simp] theorem nestedU_uU1 (p : Space (m + 1)) (r s d : ℝ) (y : Space m) (u : Space 1) :
    nestedU p r s d y u (uU1 (m := m)) = u 0 := by
  show Fin.append (pair (nested p r s d) y) u (Fin.natAdd (NY m) (0 : Fin 1)) = u 0
  rw [Fin.append_right]

@[simp] theorem nestedU_pLast (p : Space (m + 1)) (r s d : ℝ) (y : Space m) (u : Space 1) :
    nestedU p r s d y u (embU1 (pP4 (m := m) (Fin.last m))) = lastCoord p := by
  show Fin.append (pair (nested p r s d) y) u
    (Fin.castAdd 1 (Fin.castAdd m (pP4 (m := m) (Fin.last m)))) = lastCoord p
  rw [Fin.append_left]
  show Fin.append (nested p r s d) y (Fin.castAdd m (pP4 (m := m) (Fin.last m))) = lastCoord p
  rw [Fin.append_left]
  exact nested_pP4 p r s d (Fin.last m)

@[simp] theorem nestedU_r (p : Space (m + 1)) (r s d : ℝ) (y : Space m) (u : Space 1) :
    nestedU p r s d y u (embU1 (rP4 (m := m))) = r := by
  show Fin.append (pair (nested p r s d) y) u (Fin.castAdd 1 (Fin.castAdd m (rP4 (m := m)))) = r
  rw [Fin.append_left]
  show Fin.append (nested p r s d) y (Fin.castAdd m (rP4 (m := m))) = r
  rw [Fin.append_left]
  exact nested_rP4 p r s d

@[simp] theorem nestedU_s (p : Space (m + 1)) (r s d : ℝ) (y : Space m) (u : Space 1) :
    nestedU p r s d y u (embU1 (sP4 (m := m))) = s := by
  show Fin.append (pair (nested p r s d) y) u (Fin.castAdd 1 (Fin.castAdd m (sP4 (m := m)))) = s
  rw [Fin.append_left]
  show Fin.append (nested p r s d) y (Fin.castAdd m (sP4 (m := m))) = s
  rw [Fin.append_left]
  exact nested_sP4 p r s d

/-- The vertical coordinate map on the nested point is the `snocPt` of the base and the height. -/
theorem nestedU_vert (p : Space (m + 1)) (r s d : ℝ) (y : Space m) (u : Space 1) :
    coordMap (vertIdx (yU1 (m := m)) (uU1 (m := m))) (nestedU p r s d y u) = snocPt y (u 0) := by
  rw [coordMap_vertIdx, nestedU_uU1]
  congr 1
  funext i
  simp [nestedU, yU1, pair, Fin.append_left]

/-- The `(B)` clause for the nested point. -/
theorem clauseB_nested {A : Set (Space (m + 1))} {p : Space (m + 1)} {r s d : ℝ} :
    nested p r s d ∈ clauseB m A ↔
      ∀ y : Space m, inBall y (init p) d → ∀ u : ℝ,
        |u - lastCoord p| < r → snocPt y u ∈ A → |u - lastCoord p| < s := by
  simp only [clauseB, mem_ofPred_eq, mem_union, mem_compl_iff, boxC, boxOK_nested,
    mem_inter_iff, nestedU_uU1, nestedU_pLast, nestedU_r, nestedU_s, nestedU_vert]
  constructor
  · intro h y hy u hur huA
    rcases h y with hbox | hbody
    · exact absurd hy hbox
    · rcases hbody (mk1 u) with h | h
      · exact absurd ⟨by simpa using hur, by simpa using huA⟩ h
      · simpa using h
  · intro h y
    by_cases hy : inBall y (init p) d
    · refine Or.inr fun u => ?_
      by_cases hwin : |u 0 - lastCoord p| < r ∧ snocPt y (u 0) ∈ A
      · exact Or.inr (by simpa using h y hy (u 0) hwin.1 hwin.2)
      · exact Or.inl fun hc => hwin ⟨hc.1, hc.2⟩
    · exact Or.inl hy

/-- The nested point over `(y, u, u₂)` in `NU`. -/
abbrev nestedUU (p : Space (m + 1)) (r s d : ℝ) (y : Space m) (u u2 : Space 1) : Space (NU m) :=
  pair (nestedU p r s d y u) u2

@[simp] theorem nestedUU_u2 (p : Space (m + 1)) (r s d : ℝ) (y : Space m) (u u2 : Space 1) :
    nestedUU p r s d y u u2 (u2U (m := m)) = u2 0 := by
  show Fin.append (nestedU p r s d y u) u2 (Fin.natAdd (NY m + 1) (0 : Fin 1)) = u2 0
  rw [Fin.append_right]

@[simp] theorem nestedUU_pLast (p : Space (m + 1)) (r s d : ℝ) (y : Space m) (u u2 : Space 1) :
    nestedUU p r s d y u u2 (embU (pP4 (m := m) (Fin.last m))) = lastCoord p := by
  show Fin.append (nestedU p r s d y u) u2
    (Fin.castAdd 1 (embU1 (pP4 (m := m) (Fin.last m)))) = lastCoord p
  rw [Fin.append_left]
  exact nestedU_pLast p r s d y u

@[simp] theorem nestedUU_r (p : Space (m + 1)) (r s d : ℝ) (y : Space m) (u u2 : Space 1) :
    nestedUU p r s d y u u2 (embU (rP4 (m := m))) = r := by
  show Fin.append (nestedU p r s d y u) u2
    (Fin.castAdd 1 (embU1 (rP4 (m := m)))) = r
  rw [Fin.append_left]
  exact nestedU_r p r s d y u

@[simp] theorem nestedUU_u (p : Space (m + 1)) (r s d : ℝ) (y : Space m) (u u2 : Space 1) :
    nestedUU p r s d y u u2 (uU (m := m)) = u 0 := by
  show Fin.append (nestedU p r s d y u) u2
    (Fin.castAdd 1 (Fin.natAdd (NY m) (0 : Fin 1))) = u 0
  rw [Fin.append_left]
  exact nestedU_uU1 p r s d y u

/-- The vertical coordinate map on the `(y,u,u₂)` point. -/
theorem nestedUU_vert (p : Space (m + 1)) (r s d : ℝ) (y : Space m) (u u2 : Space 1) :
    coordMap (vertIdx (yU (m := m)) (u2U (m := m))) (nestedUU p r s d y u u2)
      = snocPt y (u2 0) := by
  rw [coordMap_vertIdx, nestedUU_u2]
  congr 1
  funext i
  simp [nestedUU, nestedU, yU, pair, Fin.append_left]

/-- The `(U)` clause for the nested point: existence and uniqueness of the section value. -/
theorem clauseU_nested {A : Set (Space (m + 1))} {p : Space (m + 1)} {r s d : ℝ} :
    nested p r s d ∈ clauseU m A ↔
      ∀ y : Space m, inBall y (init p) d →
        ∃! u : ℝ, |u - lastCoord p| < r ∧ snocPt y u ∈ A := by
  simp only [clauseU, exU, uniqU, uniqBodyM, mem_ofPred_eq, mem_union, mem_compl_iff, boxC,
    boxOK_nested, mem_inter_iff, nestedU_uU1, nestedU_pLast, nestedU_r, nestedU_vert,
    nestedUU_u2, nestedUU_u, nestedUU_pLast, nestedUU_r, nestedUU_vert]
  constructor
  · intro h y hy
    rcases h y with hbox | ⟨u, ⟨hw, hA⟩, huniq⟩
    · exact absurd hy hbox
    · refine ⟨u 0, ⟨hw, hA⟩, ?_⟩
      intro v hv
      have h1 := huniq (mk1 v)
      rcases h1 with h1 | h1
      · exact absurd ⟨by simpa using hv.1, by simpa using hv.2⟩ h1
      · simpa using h1
  · rintro h y
    by_cases hy : inBall y (init p) d
    · obtain ⟨u, ⟨huw, huA⟩, huniq⟩ := h y hy
      refine Or.inr ⟨mk1 u, ⟨by simpa using huw, by simpa using huA⟩, fun v => ?_⟩
      by_cases hv : |v 0 - lastCoord p| < r ∧ snocPt y (v 0) ∈ A
      · exact Or.inr (by simpa using huniq (v 0) hv)
      · exact Or.inl fun hc => hv ⟨hc.1, hc.2⟩
    · exact Or.inl hy
/-- The nested point `(p,r,s,d,y,u,e,dd,y',u')` of the `(C)` clause. -/
abbrev nestedC (p : Space (m + 1)) (r s d : ℝ) (y : Space m) (u : Space 1) (e : Space 1)
    (dd : Space 1) (y' : Space m) (u' : Space 1) : Space (NC m) :=
  pair (pair (pair (pair (pair (pair (nested p r s d) y) u) e) dd) y') u'

/-- The same nested point without `u'`. -/
abbrev nestedC5 (p : Space (m + 1)) (r s d : ℝ) (y : Space m) (u : Space 1) (e : Space 1)
    (dd : Space 1) (y' : Space m) : Space (NC5 m) :=
  pair (pair (pair (pair (pair (nested p r s d) y) u) e) dd) y'

/-- The same nested point without `y'`, `u'`. -/
abbrev nestedC4 (p : Space (m + 1)) (r s d : ℝ) (y : Space m) (u : Space 1) (e : Space 1)
    (dd : Space 1) : Space (NC4 m) := pair (pair (pair (pair (nested p r s d) y) u) e) dd

/-- The same nested point without `dd`, `y'`, `u'`. -/
abbrev nestedC3 (p : Space (m + 1)) (r s d : ℝ) (y : Space m) (u : Space 1) (e : Space 1) :
    Space (NC3 m) := pair (pair (pair (nested p r s d) y) u) e

/-- The vertical coordinate map at the deepest level is `snocPt`. -/
theorem nestedC_vert (p : Space (m + 1)) (r s d : ℝ) (y : Space m) (u e dd : Space 1)
    (y' : Space m) (u' : Space 1) :
    coordMap (vertIdx (y'C (m := m)) (u'C (m := m))) (nestedC p r s d y u e dd y' u')
      = snocPt y' (u' 0) := by
  rw [coordMap_vertIdx]
  congr 1
  · funext i
    simp only [nested, nestedC, nestedC5, nestedC4, nestedC3, nestedU, pair, uC, eC, ddC, u'C, y'C, yC, embC, embC5, embC2, yC5, yC2, y'C5, uC2, eC3, ddC4, ddC5, uU1, yU1, embU1, pP4, dP4, sP4, rP4, lastCoord, mk1, init, Fin.append_left, Fin.append_right]
  · simp only [nested, nestedC, nestedC5, nestedC4, nestedC3, nestedU, pair, uC, eC, ddC, u'C, y'C, yC, embC, embC5, embC2, yC5, yC2, y'C5, uC2, eC3, ddC4, ddC5, uU1, yU1, embU1, pP4, dP4, sP4, rP4, lastCoord, mk1, init, Fin.append_left, Fin.append_right]

/-- The vertical coordinate map at the `(p,r,s,d,y,u)` level is `snocPt`. -/
theorem vert_pair_near (p : Space (m + 1)) (r s d : ℝ) (y : Space m) (u : Space 1) :
    coordMap (vertIdx (yC2 (m := m)) (uC2 (m := m)))
      (pair (pair (nested p r s d) y) u) = snocPt y (u 0) := by
  rw [coordMap_vertIdx]
  congr 1
  · funext i
    simp only [pair, uC, eC, ddC, u'C, y'C, yC, embC, embC5, embC2, yC5, yC2, y'C5, uC2, eC3, ddC4, ddC5, lastCoord, mk1, Fin.append_left, Fin.append_right]
  · simp only [pair, uC, eC, ddC, u'C, y'C, yC, embC, embC5, embC2, yC5, yC2, y'C5, uC2, eC3, ddC4, ddC5, lastCoord, mk1, Fin.append_left, Fin.append_right]

/-- The vertical coordinate map at the deepest level, in pair form. -/
theorem vert_pair_deep (p : Space (m + 1)) (r s d : ℝ) (y : Space m) (u e dd : Space 1)
    (y' : Space m) (u' : Space 1) :
    coordMap (vertIdx (y'C (m := m)) (u'C (m := m)))
      (pair (pair (pair (pair (pair (pair (nested p r s d) y) u) e) dd) y') u')
      = snocPt y' (u' 0) := by
  rw [coordMap_vertIdx]
  congr 1
  · funext i
    simp only [pair, uC, eC, ddC, u'C, y'C, yC, embC, embC5, embC2, yC5, yC2, y'C5, uC2, eC3, ddC4, ddC5, lastCoord, mk1, Fin.append_left, Fin.append_right]
  · simp only [pair, uC, eC, ddC, u'C, y'C, yC, embC, embC5, embC2, yC5, yC2, y'C5, uC2, eC3, ddC4, ddC5, lastCoord, mk1, Fin.append_left, Fin.append_right]

/-- The `(C)` clause for the nested point: continuity of the section. -/
theorem clauseC_nested {A : Set (Space (m + 1))} {p : Space (m + 1)} {r s d : ℝ} :
    nested p r s d ∈ clauseC m A ↔
      (∀ y : Space m, inBall y (init p) d → ∀ u : ℝ,
        |u - lastCoord p| < s → snocPt y u ∈ A → ∀ e : ℝ, 0 < e → ∃ dd : ℝ, 0 < dd ∧
          ∀ y' : Space m, inBall y' (init p) d → inBall y' y dd → ∀ u' : ℝ,
            |u' - lastCoord p| < s → snocPt y' u' ∈ A → |u' - u| < e) := by
  simp only [clauseC, cStep5, cStep4, cStep3, cStep2, cBody2, cStep1, cBody1, mem_ofPred_eq,
    mem_union, mem_compl_iff, mem_inter_iff, boxC, boxOK_nested]
  simp only [vert_pair_deep, vert_pair_near]
  simp only [inBall, init, lastCoord, nested_pP4, nested_rP4, nested_sP4, nested_dP4, pair, uC,
    eC, ddC, u'C, y'C, yC, embC, embC5, embC2, yC5, yC2, y'C5, uC2, eC3, ddC4, ddC5, mk1,
    Fin.append_left, Fin.append_right]
  constructor
  · intro h y hy u hus huA e he
    rcases h y with hbox | hbody
    · exact absurd hy hbox
    rcases hbody (mk1 u) with h1 | h1
    · exact absurd ⟨by simpa using hus, by simpa using huA⟩ h1
    rcases h1 (mk1 e) with h2 | h2
    · exact absurd (by simpa using he) h2
    rcases h2 with ⟨dd, hdd, hrest⟩
    refine ⟨dd 0, by simpa using hdd, fun y' hy' hyy' u' hu' huA' => ?_⟩
    rcases hrest y' with h3 | h3
    · exact absurd ⟨by simpa using hy', by simpa using hyy'⟩ h3
    rcases h3 (mk1 u') with h4 | h4
    · exact absurd ⟨by simpa using hu', by simpa using huA'⟩ h4
    simpa using h4
  · intro h y
    by_cases hy : inBall y (init p) d
    · refine Or.inr fun u => ?_
      by_cases h1 : |u 0 - lastCoord p| < s ∧ snocPt y (u 0) ∈ A
      · refine Or.inr fun e => ?_
        by_cases h2 : 0 < e 0
        · obtain ⟨dd, hdd, hdd'⟩ := h y hy (u 0) h1.1 h1.2 (e 0) h2
          refine Or.inr ⟨mk1 dd, by simpa using hdd, fun y' => ?_⟩
          by_cases h3 : inBall y' (init p) d ∧ inBall y' y dd
          · refine Or.inr fun u' => ?_
            by_cases h4 : |u' 0 - lastCoord p| < s ∧ snocPt y' (u' 0) ∈ A
            · exact Or.inr (by simpa using hdd' y' h3.1 h3.2 (u' 0) h4.1 h4.2)
            · exact Or.inl fun hc => h4 ⟨hc.1, hc.2⟩
          · exact Or.inl fun hc => h3 ⟨hc.1, hc.2⟩
        · exact Or.inl fun hc => h2 hc
      · exact Or.inl fun hc => h1 ⟨hc.1, hc.2⟩
    · exact Or.inl hy

/-- **The bridge**: `GraphSlab` is exactly the block formula. -/
theorem graphSlab_iff {A : Set (Space (m + 1))} {p : Space (m + 1)} :
    GraphSlab A p ↔ ∃ r s d : ℝ, nested p r s d ∈ graphCore m A := by
  constructor
  · rintro ⟨hpA, r, s, d, hd, hs, hsr, hU, hB, hC⟩
    refine ⟨r, s, d, ?_⟩
    simp only [graphCore, mem_ofPred_eq, mem_inter_iff, and_assoc, nested_pP4, nested_rP4,
      nested_sP4, nested_dP4, coordMap_pP4_nested]
    exact ⟨hpA, hs, hsr, hd, clauseU_nested.mpr hU, clauseB_nested.mpr hB,
      clauseC_nested.mpr hC⟩
  · rintro ⟨r, s, d, h⟩
    simp only [graphCore, mem_ofPred_eq, mem_inter_iff, and_assoc, nested_pP4, nested_rP4,
      nested_sP4, nested_dP4, coordMap_pP4_nested] at h
    obtain ⟨hpA, hs, hsr, hd, hU, hB, hC⟩ := h
    exact ⟨hpA, r, s, d, hd, hs, hsr, clauseU_nested.mp hU, clauseB_nested.mp hB,
      clauseC_nested.mp hC⟩

/-- **The set of graph-slab points is definable at every base dimension `m`.**

lean-OMIN, `definableNormalFiberPoints` (the graph disjunct), at general `m`. -/
theorem definable_graphSlab (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) : S.Definable (m + 1) {p : Space (m + 1) | GraphSlab A p} := by
  convert definable_graphSlabBlock (S := S) (m := m) hA using 1
  ext p
  exact graphSlab_iff

/-- **The set of normal points is definable at every base dimension `m`.**

lean-OMIN, `definableNormalFiberPoints`, in the `NormalPt` form of `NormalPoint.lean`. -/
theorem definable_normalPt (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) : S.Definable (m + 1) {p : Space (m + 1) | NormalPt A p} :=
  S.definable_union (m + 1) (definable_emptySlab (S := S) (m := m) hA)
    (definable_graphSlab (S := S) (m := m) hA)

/-- **The set of non-normal heights is definable**, in the pair form needed for `β`. -/
theorem definable_normalHeightPair (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) :
    S.Definable (m + 1) {p : Space (m + 1) | NormalPt A p} :=
  definable_normalPt (S := S) (m := m) hA

end GraphPart
end
end GFD
end CountingOMinimal

/-! # part: DenseDensity -/
/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# The non-normal-height function and the bad locus at general base dimension

Ported from `tonysf/lean-OMIN` (Apache 2.0) at v4.30.0-rc1; see `docs/plan.md`.
-/

open Set Function
open scoped Topology

namespace CountingOMinimal
namespace GFD

noncomputable section

variable {m : ℕ}
variable {S : OMinStructure}

/-! ## 1. The vertical read-off of a point of `Space (m+1)` -/

/-- The index map `Fin (m+1) → Fin ((m+1)+1)` picking the point `(init p, u)` out of `(p, u)`. -/
def initU : Fin (m + 1) → Fin ((m + 1) + 1) :=
  Fin.lastCases (Fin.natAdd (m + 1) (0 : Fin 1)) (fun j => Fin.castAdd 1 (Fin.castSucc j))

theorem coordMap_initU {p : Space (m + 1)} {u : Space 1} :
    coordMap (initU (m := m)) (pair p u) = snocPt (init p) (u 0) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [coordMap, initU, snocPt_last]
  · simp only [coordMap, initU, Fin.lastCases_castSucc, pair, Fin.append_left, snocPt_castSucc,
      init]

/-! ## 2. The heights in `[-1,1]` and the non-normal heights -/

/-- `{p : Space (m+1) | lastCoord p ∈ Icc (-1) 1}`. -/
def heightIcc (m : ℕ) : Set (Space (m + 1)) := {p | lastCoord p ∈ Icc (-1 : ℝ) 1}

theorem definable_heightIcc (S : OMinStructure) : S.Definable (m + 1) (heightIcc m) := by
  have h1 : S.Definable (m + 1) {p : Space (m + 1) | p (Fin.last m) < -1} := by
    have h := def_coord_lt_const (S := S) (Fin.last m) (-1 : ℝ)
    simpa using h
  have h2 : S.Definable (m + 1) {p : Space (m + 1) | 1 < p (Fin.last m)} := by
    have h := definable_lt_coord_const (S := S) (1 : ℝ) (Fin.last m)
    simpa using h
  have hset : heightIcc m
      = ({p : Space (m + 1) | p (Fin.last m) < -1})ᶜ ∩
        ({p : Space (m + 1) | 1 < p (Fin.last m)})ᶜ := by
    ext p
    simp only [heightIcc, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_Icc, lastCoord,
      not_lt]
  rw [hset]
  exact lemma_3_1_i_proof S (S.definable_compl _ h1) (S.definable_compl _ h2)

/-- The definable relation "the height `lastCoord p` is non-normal over `init p`". -/
def nonNormalRel (A : Set (Space (m + 1))) : Set (Space (m + 1)) :=
  {p | p ∈ heightIcc m ∧ ¬ NormalPt A p}

theorem definable_nonNormalRel (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) : S.Definable (m + 1) (nonNormalRel A) :=
  lemma_3_1_i_proof S (definable_heightIcc (S := S) (m := m))
    (S.definable_compl _ (definable_normalPt (S := S) (m := m) hA))

/-- The non-normal heights of `A` over `x`. -/
def nonNormalHeights (A : Set (Space (m + 1))) (x : Space m) : Set ℝ :=
  {t : ℝ | snocPt x t ∈ nonNormalRel A}

theorem mem_nonNormalHeights {A : Set (Space (m + 1))} {x : Space m} {t : ℝ} :
    t ∈ nonNormalHeights A x ↔ t ∈ Icc (-1 : ℝ) 1 ∧ ¬ NormalHeightG A x t := by
  simp [nonNormalHeights, nonNormalRel, heightIcc, NormalHeightG, init_snocPt]

/-- The set of base points carrying a non-normal height in `[-1,1]`. -/
def badLocus (A : Set (Space (m + 1))) : Set (Space m) :=
  {x | ∃ t : ℝ, snocPt x t ∈ nonNormalRel A}

theorem mem_badLocus {A : Set (Space (m + 1))} {x : Space m} :
    x ∈ badLocus A ↔ (nonNormalHeights A x).Nonempty := Iff.rfl

theorem definable_badLocus (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) : S.Definable m (badLocus A) := by
  have h := definable_projLast S 1 (definable_nonNormalRel (S := S) (m := m) hA)
  have hset : {x : Space m | ∃ z : Space 1, pair x z ∈ nonNormalRel A} = badLocus A := by
    ext x
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨z 0, ?_⟩
      rw [← pair_one_snocPt, show (fun _ : Fin 1 => z 0) = z from mk1_eta z]
      exact hz
    · rintro ⟨t, ht⟩
      refine ⟨mk1 t, ?_⟩
      have hpe : pair x (mk1 t) = snocPt x t := by simpa [mk1] using pair_one_snocPt x t
      rwa [hpe]
  rw [hset] at h
  exact h

/-- The complement of the bad locus is the good locus. -/
theorem not_bad_iff {A : Set (Space (m + 1))} {x : Space m} :
    x ∉ badLocus A ↔ ∀ t ∈ Icc (-1 : ℝ) 1, NormalHeightG A x t := by
  simp only [mem_badLocus, Set.Nonempty, not_exists, mem_nonNormalHeights, not_and]
  constructor
  · intro h t ht
    by_contra hn
    exact h t ht hn
  · intro h t ht hn
    exact hn (h t ht)

/-! ## 3. `β`, the least non-normal height -/

theorem isCompact_nonNormalHeights {A : Set (Space (m + 1))} (x : Space m) :
    IsCompact (nonNormalHeights A x) := by
  have hopen : IsOpen {p : Space (m + 1) | NormalPt A p} := isOpen_normalPt (m := m) A
  have hcont : Continuous (fun t : ℝ => snocPt x t) := by
    refine continuous_pi fun i => ?_
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have h : (fun t : ℝ => snocPt x t (Fin.last m)) = fun t => t := by
        funext t; rw [snocPt_last]
      rw [h]; exact continuous_id
    · have h : (fun t : ℝ => snocPt x t (Fin.castSucc j)) = fun _ => x j := by
        funext t; rw [snocPt_castSucc]
      rw [h]; exact continuous_const
  have hclosed : IsClosed {t : ℝ | snocPt x t ∈ {p : Space (m + 1) | ¬ NormalPt A p}} :=
    hopen.isClosed_compl.preimage hcont
  have hset : nonNormalHeights A x
      = Icc (-1 : ℝ) 1 ∩ {t : ℝ | snocPt x t ∈ {p : Space (m + 1) | ¬ NormalPt A p}} := by
    ext t
    simp only [nonNormalHeights, nonNormalRel, heightIcc, mem_ofPred_eq, mem_inter_iff, mem_Icc,
      mem_setOf_eq, lastCoord_snocPt]
  rw [hset]
  exact isCompact_Icc.inter_right hclosed

/-- **`β x`**: the least non-normal height of the fibre over `x`. -/
noncomputable def beta (A : Set (Space (m + 1))) (x : Space m) : ℝ :=
  sInf (nonNormalHeights A x)

theorem beta_isLeast {A : Set (Space (m + 1))} {x : Space m} (hx : x ∈ badLocus A) :
    IsLeast (nonNormalHeights A x) (beta A x) :=
  (isCompact_nonNormalHeights (A := A) x).isLeast_sInf hx

theorem beta_mem {A : Set (Space (m + 1))} {x : Space m} (hx : x ∈ badLocus A) :
    beta A x ∈ Icc (-1 : ℝ) 1 ∧ ¬ NormalHeightG A x (beta A x) :=
  mem_nonNormalHeights.mp (beta_isLeast hx).1

/-! ## 4. Definability of `β` on the bad locus -/

/-- The graph of `β` as a set of `(x,t)`: `t` is non-normal and no smaller height is. -/
def betaGraph (A : Set (Space (m + 1))) : Set (Space (m + 1)) :=
  {p | p ∈ nonNormalRel A ∧
    ¬ ∃ u : Space 1, pair p u ∈ {q : Space ((m + 1) + 1) |
      coordMap (initU (m := m)) q ∈ nonNormalRel A ∧
        q (Fin.natAdd (m + 1) (0 : Fin 1)) < q (Fin.castAdd 1 (Fin.last m))}}

theorem definable_betaGraph (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) : S.Definable (m + 1) (betaGraph A) := by
  have h1 : S.Definable ((m + 1) + 1) {q : Space ((m + 1) + 1) |
      coordMap (initU (m := m)) q ∈ nonNormalRel A} :=
    definable_coordMap_preimage S (initU (m := m)) (definable_nonNormalRel (S := S) (m := m) hA)
  have h2 : S.Definable ((m + 1) + 1) {q : Space ((m + 1) + 1) |
      q (Fin.natAdd (m + 1) (0 : Fin 1)) < q (Fin.castAdd 1 (Fin.last m))} :=
    def_coord_lt S (Fin.natAdd (m + 1) (0 : Fin 1)) (Fin.castAdd 1 (Fin.last m))
  have h3 : S.Definable (m + 1) {p : Space (m + 1) | ∃ u : Space 1, pair p u ∈
      {q : Space ((m + 1) + 1) |
        coordMap (initU (m := m)) q ∈ nonNormalRel A ∧
          q (Fin.natAdd (m + 1) (0 : Fin 1)) < q (Fin.castAdd 1 (Fin.last m))}} :=
    definable_projLast S 1 (lemma_3_1_i_proof S h1 h2)
  exact lemma_3_1_i_proof S (definable_nonNormalRel (S := S) (m := m) hA)
    (S.definable_compl _ h3)

/-- **`betaGraph` is exactly the graph of `β` over the bad locus.** -/
theorem betaGraph_eq (A : Set (Space (m + 1))) :
    betaGraph A = {p : Space (m + 1) | init p ∈ badLocus A ∧ beta A (init p) = lastCoord p} := by
  ext p
  constructor
  · rintro ⟨hpNN, hmin⟩
    have hp' : snocPt (init p) (lastCoord p) ∈ nonNormalRel A := by
      rwa [snocPt_init_lastCoordG]
    have hbase : init p ∈ badLocus A := ⟨lastCoord p, hp'⟩
    have hleast := beta_isLeast hbase
    have hpNNmem : beta A (init p) ∈ nonNormalHeights A (init p) := hleast.1
    have hpEq : beta A (init p) = lastCoord p := by
      refine le_antisymm (hleast.2 hp') ?_
      by_contra hlt
      push_neg at hlt
      refine hmin ⟨mk1 (beta A (init p)), ⟨?_, ?_⟩⟩
      · rw [coordMap_initU]
        exact hpNNmem
      · simp only [pair, Fin.append_right, mk1_apply, Fin.append_left]
        exact hlt
    exact ⟨hbase, hpEq⟩
  · rintro ⟨hbase, hval⟩
    have hpNNmem : beta A (init p) ∈ nonNormalHeights A (init p) := (beta_isLeast hbase).1
    have hpNN : p ∈ nonNormalRel A := by
      have h2 : snocPt (init p) (lastCoord p) ∈ nonNormalRel A := by
        rw [← hval]
        exact hpNNmem
      rwa [snocPt_init_lastCoordG] at h2
    refine ⟨hpNN, ?_⟩
    rintro ⟨u, hu1, hu2⟩
    have hu1' : u 0 ∈ nonNormalHeights A (init p) := by
      have h := hu1
      rw [coordMap_initU] at h
      exact h
    have hle := (beta_isLeast hbase).2 hu1'
    have hlt : u 0 < lastCoord p := by
      simpa [pair, lastCoord] using hu2
    rw [hval] at hle
    exact absurd hle (not_le.mpr hlt)

end
end GFD
end CountingOMinimal

/-! # part: DenseInterior -/
/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Interior of the bad locus and the least non-normal height

Ported from `tonysf/lean-OMIN` (Apache 2.0) at v4.30.0-rc1; see `docs/plan.md`.
-/

open Set Function
open scoped Topology

namespace CountingOMinimal
namespace GFD

noncomputable section

variable {m : ℕ}
variable {S : OMinStructure}

/-! ## 1. `x ∈ interior A` in terms of coordinate boxes

The tree has no `definableInterior`; this file provides it.  `interior A` is the first-order
condition `∃ d > 0, ∀ y, |y - x| < d → y ∈ A`, which the block calculus of `Definable.lean`
expresses directly. -/

theorem mem_interior_iff_inBall {A : Set (Space m)} {x : Space m} :
    x ∈ interior A ↔ ∃ d : ℝ, 0 < d ∧ ∀ y : Space m, inBall y x d → y ∈ A := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  constructor
  · rintro ⟨e, he, hsub⟩
    refine ⟨e, he, fun y hy => hsub ?_⟩
    show y ∈ Metric.ball x e
    rw [Metric.mem_ball]
    rwa [← inBall_iff_dist y x he]
  · rintro ⟨e, he, hsub⟩
    refine ⟨e, he, fun y hy => hsub y ?_⟩
    rw [inBall_iff_dist y x he]
    exact hy

/-! ## 2. The block coordinates of `(x, d, y)` and `(q, z)` -/

@[simp] theorem xd_x (x : Space m) (d : Space 1) (i : Fin m) :
    pair x d (Fin.castAdd 1 i) = x i := Fin.append_left x d i

@[simp] theorem xd_d (x : Space m) (d : Space 1) :
    pair x d (Fin.natAdd m (0 : Fin 1)) = d 0 := Fin.append_right x d (0 : Fin 1)

@[simp] theorem qz_y (q : Space (m + 1)) (z : Space m) (i : Fin m) :
    pair q z (Fin.natAdd (m + 1) i) = z i := by
  show Fin.append q z (Fin.natAdd (m + 1) i) = z i
  rw [Fin.append_right]

@[simp] theorem qz_x (q : Space (m + 1)) (z : Space m) (i : Fin m) :
    pair q z (Fin.castAdd m (Fin.castAdd 1 i)) = q (Fin.castAdd 1 i) := by
  show Fin.append q z (Fin.castAdd m (Fin.castAdd 1 i)) = q (Fin.castAdd 1 i)
  rw [Fin.append_left]

@[simp] theorem qz_d (q : Space (m + 1)) (z : Space m) :
    pair q z (Fin.castAdd m (Fin.natAdd m (0 : Fin 1))) = q (Fin.natAdd m (0 : Fin 1)) := by
  show Fin.append q z (Fin.castAdd m (Fin.natAdd m (0 : Fin 1))) = q (Fin.natAdd m (0 : Fin 1))
  rw [Fin.append_left]

@[simp] theorem qz_coordMap (q : Space (m + 1)) (z : Space m) :
    coordMap (fun i : Fin m => Fin.natAdd (m + 1) i) (pair q z) = z := by
  funext i
  simp [coordMap]

/-! ## 3. Definability of the interior -/

theorem definable_interior (S : OMinStructure) {A : Set (Space m)} (hA : S.Definable m A) :
    S.Definable m (interior A) := by
  have hball : S.Definable ((m + 1) + m) {q : Space ((m + 1) + m) |
      ∀ i : Fin m, |q (Fin.natAdd (m + 1) i) - q (Fin.castAdd m (Fin.castAdd 1 i))| <
        q (Fin.castAdd m (Fin.natAdd m (0 : Fin 1)))} :=
    definable_abs_sub_lt_family S (fun i => Fin.natAdd (m + 1) i)
      (fun i => Fin.castAdd m (Fin.castAdd 1 i)) (Fin.castAdd m (Fin.natAdd m (0 : Fin 1)))
  have hyA : S.Definable ((m + 1) + m) {q : Space ((m + 1) + m) |
      coordMap (fun i : Fin m => Fin.natAdd (m + 1) i) q ∈ A} :=
    definable_coordMap_preimage S (fun i : Fin m => Fin.natAdd (m + 1) i) hA
  have hbody : S.Definable ((m + 1) + m) {q : Space ((m + 1) + m) |
      ¬ ((∀ i : Fin m, |q (Fin.natAdd (m + 1) i) - q (Fin.castAdd m (Fin.castAdd 1 i))| <
          q (Fin.castAdd m (Fin.natAdd m (0 : Fin 1)))) ∧
        coordMap (fun i : Fin m => Fin.natAdd (m + 1) i) q ∉ A)} :=
    S.definable_compl _ (lemma_3_1_i_proof S hball (S.definable_compl _ hyA))
  have h1 : S.Definable (m + 1) {q : Space (m + 1) |
      ∀ z : Space m, ¬ ((∀ i : Fin m,
          |z i - q (Fin.castAdd 1 i)| < q (Fin.natAdd m (0 : Fin 1))) ∧ z ∉ A)} := by
    have h := definable_forallBlock S m hbody
    convert h using 1
    ext q
    constructor <;> · intro hz z; simpa using hz z
  have h2 : S.Definable (m + 1) {q : Space (m + 1) | 0 < q (Fin.natAdd m (0 : Fin 1))} :=
    definable_pos_coord (S := S) (Fin.natAdd m (0 : Fin 1))
  have h3 : S.Definable m {x : Space m | ∃ d : Space 1, (pair x d) ∈
      ({q : Space (m + 1) | 0 < q (Fin.natAdd m (0 : Fin 1))} ∩
        {q : Space (m + 1) | ∀ z : Space m, ¬ ((∀ i : Fin m,
          |z i - q (Fin.castAdd 1 i)| < q (Fin.natAdd m (0 : Fin 1))) ∧ z ∉ A)})} :=
    definable_projLast S 1 (lemma_3_1_i_proof S h2 h1)
  have hset : {x : Space m | ∃ d : Space 1, (pair x d) ∈
      ({q : Space (m + 1) | 0 < q (Fin.natAdd m (0 : Fin 1))} ∩
        {q : Space (m + 1) | ∀ z : Space m, ¬ ((∀ i : Fin m,
          |z i - q (Fin.castAdd 1 i)| < q (Fin.natAdd m (0 : Fin 1))) ∧ z ∉ A)})}
      = interior A := by
    ext x
    rw [mem_interior_iff_inBall]
    constructor
    · rintro ⟨d, hd, hz⟩
      refine ⟨d 0, by simpa using hd, fun z hzz => ?_⟩
      by_contra hzA
      exact hz z ⟨fun i => by simpa using hzz i, hzA⟩
    · rintro ⟨d, hd, hsub⟩
      refine ⟨mk1 d, by simpa using hd, fun z hz => ?_⟩
      exact hz.2 (hsub z (fun i => by simpa using hz.1 i))
  rw [← hset]
  exact h3

end
end GFD
end CountingOMinimal

/-! # part: DenseAssembly -/
/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# `beta` and the good-height set: the assembly of the density argument

Ported from `tonysf/lean-OMIN` (Apache 2.0) at v4.30.0-rc1; see `docs/plan.md`.
-/

open Set Function
open scoped Topology

namespace CountingOMinimal
namespace GFD

noncomputable section

variable {m : ℕ}
variable {S : OMinStructure}

/-! ## 1. `β` is definable on the bad locus -/

theorem dRealOn_beta (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) : DRealOn S m (badLocus A) (beta A) := by
  have h := definable_betaGraph (S := S) (m := m) hA
  rw [betaGraph_eq] at h
  exact h

/-! ## 2. The set where `β x` is a fibre height, and its indicator -/

/-- `{x | β x` is a height of the fibre of `A` over `x`}. -/
def goodHeightSet (A : Set (Space (m + 1))) : Set (Space m) :=
  {x | snocPt x (beta A x) ∈ A}

@[simp] theorem init_pair_one (x : Space m) (z : Space 1) : init (pair x z) = x := by
  funext i
  exact Fin.append_left x z i

@[simp] theorem lastCoord_pair_one (x : Space m) (z : Space 1) :
    lastCoord (pair x z) = z 0 := Fin.append_right x z (0 : Fin 1)

theorem definable_goodHeightSet (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) :
    S.Definable m (goodHeightSet A ∩ badLocus A) := by
  have h1 : S.Definable (m + 1) {p : Space (m + 1) | p ∈ betaGraph A ∧ p ∈ A} :=
    lemma_3_1_i_proof S (definable_betaGraph (S := S) (m := m) hA) hA
  have h2 := definable_projLast S 1 h1
  have hset : {x : Space m | ∃ z : Space 1,
      pair x z ∈ {p : Space (m + 1) | p ∈ betaGraph A ∧ p ∈ A}} = goodHeightSet A ∩ badLocus A := by
    ext x
    constructor
    · rintro ⟨z, hz1, hz2⟩
      have hbad : x ∈ badLocus A := by
        have h := hz1
        rw [betaGraph_eq, mem_ofPred_eq, init_pair_one] at h
        exact h.1
      refine ⟨?_, hbad⟩
      show snocPt x (beta A x) ∈ A
      have hval : beta A x = z 0 := by
        have h := hz1
        rw [betaGraph_eq, mem_ofPred_eq] at h
        have h3 := h.2
        rwa [init_pair_one, lastCoord_pair_one] at h3
      have hz2' : snocPt x (z 0) ∈ A := by
        have hpe : pair x z = snocPt x (z 0) := by
          rw [← pair_one_snocPt, show (fun _ : Fin 1 => z 0) = z from mk1_eta z]
        rwa [hpe] at hz2
      rwa [hval]
    · rintro ⟨hxA, hxbad⟩
      refine ⟨mk1 (beta A x), ?_, ?_⟩
      · rw [betaGraph_eq, mem_ofPred_eq]
        exact ⟨by rw [init_pair_one]; exact hxbad,
          by rw [init_pair_one, lastCoord_pair_one, mk1_apply]⟩
      · have hpe : pair x (mk1 (beta A x)) = snocPt x (beta A x) := by
          simpa [mk1] using pair_one_snocPt x (beta A x)
        rwa [hpe]
  rw [← hset]
  exact h2

end
end GFD
end CountingOMinimal

/-! # part: DenseChi -/
/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# The indicator of the bad locus, and its definability

Ported from `tonysf/lean-OMIN` (Apache 2.0) at v4.30.0-rc1; see `docs/plan.md`.
-/

open Set Function
open Classical
open scoped Topology

namespace CountingOMinimal
namespace GFD

noncomputable section

variable {m : ℕ}
variable {S : OMinStructure}

/-! ## 1. The indicator of "`β x` is a fibre height" -/

/-- `1` on the bad points where `β x` is a fibre height, `0` elsewhere.

This is an `abbrev`, not a `def`: a `noncomputable def` whose body is a classical `if` on a
`β`-dependent proposition makes this module's compiled interface unusable for downstream imports
(lake aborts while generating `.setup.json` for any module importing it).  As an abbreviation it is
a term of the ambient context, so nothing is compiled for it, while every statement below is
unchanged. -/
abbrev chi (A : Set (Space (m + 1))) : Space m → ℝ :=
  (goodHeightSet A ∩ badLocus A).indicator (fun _ => (1 : ℝ))

theorem chi_one_iff {A : Set (Space (m + 1))} {x : Space m} :
    chi A x = 1 ↔ x ∈ goodHeightSet A ∩ badLocus A := by
  by_cases h : x ∈ goodHeightSet A ∩ badLocus A
  · rw [chi, Set.indicator_of_mem h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [chi, Set.indicator_of_notMem h]
    exact ⟨fun h1 => absurd h1 zero_ne_one, fun h1 => absurd h1 h⟩

theorem chi_zero_iff {A : Set (Space (m + 1))} {x : Space m} :
    chi A x = 0 ↔ x ∉ goodHeightSet A ∩ badLocus A := by
  by_cases h : x ∈ goodHeightSet A ∩ badLocus A
  · rw [chi, Set.indicator_of_mem h]
    exact ⟨fun h1 => absurd h1 one_ne_zero, fun h1 => absurd h h1⟩
  · rw [chi, Set.indicator_of_notMem h]
    exact ⟨fun _ => h, fun _ => rfl⟩

theorem chi_val {A : Set (Space (m + 1))} (x : Space m) : chi A x = 0 ∨ chi A x = 1 := by
  by_cases h : x ∈ goodHeightSet A ∩ badLocus A
  · exact Or.inr (chi_one_iff.mpr h)
  · exact Or.inl (chi_zero_iff.mpr h)

/-- On the bad locus, `chi` is the indicator of `β x ∈ A`. -/
theorem chi_eq_one_iff {A : Set (Space (m + 1))} {x : Space m} (hx : x ∈ badLocus A) :
    chi A x = 1 ↔ snocPt x (beta A x) ∈ A := by
  rw [chi_one_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩

/-! ## 2. Definability of `chi` on the bad locus -/

theorem definable_chiGraph (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) :
    S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ badLocus A ∧ chi A (init p) = lastCoord p} := by
  have hbad : S.Definable (m + 1) {p : Space (m + 1) | init p ∈ badLocus A} :=
    S.definable_cons m (definable_badLocus (S := S) (m := m) hA)
  have hE : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ goodHeightSet A ∩ badLocus A} :=
    S.definable_cons m (definable_goodHeightSet (S := S) (m := m) hA)
  have h1 : S.Definable (m + 1) {p : Space (m + 1) | lastCoord p = 1} := by
    have hlt1 : S.Definable (m + 1) {p : Space (m + 1) | lastCoord p < 1} := by
      have h := def_coord_lt_const (S := S) (Fin.last m) (1 : ℝ)
      simpa [lastCoord] using h
    have hlt2 : S.Definable (m + 1) {p : Space (m + 1) | 1 < lastCoord p} := by
      have h := definable_lt_coord_const (S := S) (1 : ℝ) (Fin.last m)
      simpa [lastCoord] using h
    have hset : {p : Space (m + 1) | lastCoord p = 1}
        = ({p : Space (m + 1) | lastCoord p < 1})ᶜ ∩
          ({p : Space (m + 1) | 1 < lastCoord p})ᶜ := by
      ext p
      simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, not_lt]
      constructor
      · intro h; constructor <;> linarith
      · rintro ⟨h1, h2⟩; linarith
    rw [hset]
    exact lemma_3_1_i_proof S (S.definable_compl _ hlt1) (S.definable_compl _ hlt2)
  have h0 : S.Definable (m + 1) {p : Space (m + 1) | lastCoord p = 0} := by
    have hlt1 : S.Definable (m + 1) {p : Space (m + 1) | lastCoord p < 0} := by
      have h := def_coord_lt_const (S := S) (Fin.last m) (0 : ℝ)
      simpa [lastCoord] using h
    have hlt2 : S.Definable (m + 1) {p : Space (m + 1) | 0 < lastCoord p} := by
      have h := definable_lt_coord_const (S := S) (0 : ℝ) (Fin.last m)
      simpa [lastCoord] using h
    have hset : {p : Space (m + 1) | lastCoord p = 0}
        = ({p : Space (m + 1) | lastCoord p < 0})ᶜ ∩
          ({p : Space (m + 1) | 0 < lastCoord p})ᶜ := by
      ext p
      simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, not_lt]
      constructor
      · intro h; constructor <;> linarith
      · rintro ⟨h1, h2⟩; linarith
    rw [hset]
    exact lemma_3_1_i_proof S (S.definable_compl _ hlt1) (S.definable_compl _ hlt2)
  have hpos : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ goodHeightSet A ∩ badLocus A ∧ lastCoord p = 1} :=
    lemma_3_1_i_proof S hE h1
  have hneg : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ badLocus A ∧ init p ∉ goodHeightSet A ∩ badLocus A ∧ lastCoord p = 0} := by
    convert lemma_3_1_i_proof S (lemma_3_1_i_proof S hbad (S.definable_compl _ hE)) h0 using 1
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
    tauto
  have hunion : S.Definable (m + 1)
      ({p : Space (m + 1) | init p ∈ goodHeightSet A ∩ badLocus A ∧ lastCoord p = 1} ∪
        {p : Space (m + 1) |
          init p ∈ badLocus A ∧ init p ∉ goodHeightSet A ∩ badLocus A ∧ lastCoord p = 0}) :=
    S.definable_union _ hpos hneg
  convert hunion using 1
  ext p
  constructor
  · rintro ⟨hbad_p, hchi⟩
    rcases chi_val (A := A) (init p) with h0' | h1'
    · exact Or.inr ⟨hbad_p, chi_zero_iff.mp h0', by rw [← hchi]; exact h0'⟩
    · exact Or.inl ⟨chi_one_iff.mp h1', by rw [← hchi]; exact h1'⟩
  · rintro (⟨hmem, h1'⟩ | ⟨hbad_p, hnotmem, h0'⟩)
    · refine ⟨hmem.2, ?_⟩
      rw [chi_one_iff.mpr hmem, h1']
    · refine ⟨hbad_p, ?_⟩
      rw [chi_zero_iff.mpr hnotmem, h0']

theorem dRealOn_chi (S : OMinStructure) {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A) :
    DRealOn S m (badLocus A) (chi A) :=
  definable_chiGraph (S := S) (m := m) hA

end
end GFD
end CountingOMinimal

/-! # part: DenseMain -/
/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# The good-height density theorem at general base dimension, assembled

Ported from `tonysf/lean-OMIN` (Apache 2.0) at v4.30.0-rc1; see `docs/plan.md`.
-/

open Set Function
open Classical
open scoped Topology

namespace CountingOMinimal
namespace GFD

noncomputable section

variable {m : ℕ}
variable {S : OMinStructure}

/-- **The density of the good locus at general base dimension `m`.**

This is the port of lean-OMIN's `OMinStructure.dense_goodFiberLocus` (`GoodFiberDensity.lean`) to
this tree's interface, in the reduction form: the two fibre-neighbour functions `lo` and `hi`
(lean-OMIN's `definableFiberNeighbors`) enter as hypotheses together with their gap property.
Everything else — the normal-point predicate, its openness and definability, `β` and its
definability, the indicator `χ` and `definableInterior` — is proved here. -/
theorem dense_normalHeight (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A)
    (hpc : OpenSubsetContinuityOC S m)
    {lo hi : Space m → ℝ}
    (hlodef : DRealOn S m (badLocus A) lo)
    (hhidef : DRealOn S m (badLocus A) hi)
    (hgap : ∀ x ∈ badLocus A, lo x < beta A x ∧ beta A x < hi x ∧
      ∀ t : ℝ, snocPt x t ∈ A → t ≠ beta A x → t ≤ lo x ∨ hi x ≤ t) :
    Dense {x : Space m | ∀ t ∈ Icc (-1 : ℝ) 1, NormalHeightG A x t} := by
  classical
  have hgood : {x : Space m | ∀ t ∈ Icc (-1 : ℝ) 1, NormalHeightG A x t} = (badLocus A)ᶜ := by
    ext x
    exact not_bad_iff.symm
  rw [hgood]
  by_contra hD
  -- if the bad locus is not dense, some open set sits inside it, and `interior` is nonempty
  have hex : ∃ U : Set (Space m), IsOpen U ∧ U.Nonempty ∧ U ⊆ badLocus A := by
    by_contra h
    apply hD
    rw [dense_iff_inter_open]
    intro U hU hUne
    by_contra hc
    exact h ⟨U, hU, hUne, fun u hu => by
      by_contra hcon
      exact hc ⟨u, hu, hcon⟩⟩
  obtain ⟨U, hUopen, hUne, hUsub⟩ := hex
  have hne : (interior (badLocus A)).Nonempty :=
    hUne.mono (hUopen.subset_interior_iff.mpr hUsub)
  have hB_def : S.Definable m (interior (badLocus A)) :=
    definable_interior (S := S) (definable_badLocus (S := S) (m := m) hA)
  have hB_sub : interior (badLocus A) ⊆ badLocus A := interior_subset
  have hβB : DRealOn S m (interior (badLocus A)) (beta A) :=
    DRealOn.restrict (dRealOn_beta (S := S) (m := m) hA) hB_def hB_sub
  -- four applications of open-subset continuity
  obtain ⟨B₁, hB₁B, hB₁def, hB₁open, hB₁ne, hβcont⟩ :=
    hpc (U := interior (badLocus A)) (f := beta A) hB_def hβB isOpen_interior hne
  have hB₁bad : B₁ ⊆ badLocus A := hB₁B.trans hB_sub
  obtain ⟨B₂, hB₂B₁, hB₂def, hB₂open, hB₂ne, hlocont⟩ :=
    hpc (U := B₁) (f := lo) hB₁def
      (DRealOn.restrict (S := S) hlodef hB₁def hB₁bad) hB₁open hB₁ne
  have hB₂bad : B₂ ⊆ badLocus A := hB₂B₁.trans hB₁bad
  obtain ⟨B₃, hB₃B₂, hB₃def, hB₃open, hB₃ne, hhicont⟩ :=
    hpc (U := B₂) (f := hi) hB₂def
      (DRealOn.restrict (S := S) hhidef hB₂def hB₂bad) hB₂open hB₂ne
  have hB₃bad : B₃ ⊆ badLocus A := hB₃B₂.trans hB₂bad
  obtain ⟨V, hVB₃, hVdef, hVopen, hVne, hχcont⟩ :=
    hpc (U := B₃) (f := chi A) hB₃def
      (DRealOn.restrict (S := S) (dRealOn_chi (S := S) (m := m) hA) hB₃def hB₃bad) hB₃open hB₃ne
  have hVbad : V ⊆ badLocus A := hVB₃.trans hB₃bad
  obtain ⟨x, hxV⟩ := hVne
  -- the neighbourhood on which `χ` is constant
  set W : Set (Space m) := V ∩ chi A ⁻¹' Metric.ball (chi A x) (1 / 2) with hWdef
  have hWopen : IsOpen W := hχcont.isOpen_inter_preimage hVopen Metric.isOpen_ball
  have hxW : x ∈ W := ⟨hxV, by
    show chi A x ∈ Metric.ball (chi A x) (1 / 2)
    exact Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)⟩
  have hWV : W ⊆ V := inter_subset_left
  have hWbad : W ⊆ badLocus A := hWV.trans hVbad
  have hχeq : ∀ y ∈ W, chi A y = chi A x := by
    intro y hy
    have hv := chi_val (A := A) y
    have hx := chi_val (A := A) x
    have hball := hy.2
    simp only [mem_preimage, Metric.mem_ball, Real.dist_eq] at hball
    rcases hv with h0 | h1 <;> rcases hx with h0' | h1'
    · rw [h0, h0']
    · rw [h0, h1'] at hball; norm_num at hball
    · rw [h1, h0'] at hball; norm_num at hball
    · rw [h1, h1']
  -- the trace condition
  have htrace : ∀ y ∈ W, (snocPt y (beta A y) ∈ A ↔ snocPt x (beta A x) ∈ A) := by
    intro y hy
    rw [← chi_eq_one_iff (hWbad hy), ← chi_eq_one_iff (hWbad hxW), hχeq y hy]
  -- apply the gap lemma
  have hcontβ : ContinuousOn (beta A) W :=
    hβcont.mono (hWV.trans (hVB₃.trans (hB₃B₂.trans hB₂B₁)))
  have hcontlo : ContinuousOn lo W := hlocont.mono (hWV.trans (hVB₃.trans hB₃B₂))
  have hconthi : ContinuousOn hi W := hhicont.mono (hWV.trans hVB₃)
  have hgapW : ∀ y ∈ W, lo y < beta A y ∧ beta A y < hi y ∧
      ∀ t : ℝ, snocPt y t ∈ A → t ≠ beta A y → t ≤ lo y ∨ hi y ≤ t :=
    fun y hy => hgap y (hWbad hy)
  have hnorm := normalPt_of_continuous_gap (A := A) hWopen hxW hcontβ hcontlo hconthi hgapW htrace
  exact (beta_mem (hWbad hxW)).2 (by simpa [NormalHeightG] using hnorm)

end
end GFD
end CountingOMinimal

/-! # part: GoodDenseM -/
/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# The good locus is dense at every base dimension: `dense_goodFiberLocus`

Ported from `tonysf/lean-OMIN` (Apache 2.0) at v4.30.0-rc1; see `docs/plan.md`.
-/

open Set Function
open Classical
open scoped Topology

namespace CountingOMinimal
namespace GFD

noncomputable section

variable {m : ℕ}
variable {S : OMinStructure}

/-! ## 1. `β` is globally definable

Outside the bad locus the set of non-normal heights is empty, so `β = sInf ∅ = 0` there; hence
the *unrestricted* graph of `β` is definable.  This is the hypothesis shape that
`definableFiberNeighborsK` (member m5, `.ultramath/smxd8mulu/m5/FibreExtremaK.lean`) asks for. -/

theorem beta_of_not_bad {A : Set (Space (m + 1))} {x : Space m} (hx : x ∉ badLocus A) :
    beta A x = 0 := by
  have hempty : nonNormalHeights A x = ∅ := by
    ext t
    simp only [mem_nonNormalHeights, mem_empty_iff_false, iff_false, not_and]
    intro ht hn
    refine hx (mem_badLocus.mpr ⟨t, ?_, hn⟩)
    simpa [heightIcc] using ht
  rw [beta, hempty, Real.sInf_empty]

theorem definable_beta_global (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) :
    S.Definable (m + 1) {p : Space (m + 1) | lastCoord p = beta A (init p)} := by
  have hbad : S.Definable (m + 1) {p : Space (m + 1) | init p ∈ badLocus A} :=
    S.definable_cons m (definable_badLocus (S := S) (m := m) hA)
  have h1 : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ badLocus A ∧ lastCoord p = beta A (init p)} := by
    have h := definable_betaGraph (S := S) (m := m) hA
    rw [betaGraph_eq] at h
    convert h using 1
    ext p
    simp only [mem_ofPred_eq]
    tauto
  have hzero : S.Definable (m + 1) {p : Space (m + 1) | lastCoord p = 0} := by
    have hlt1 : S.Definable (m + 1) {p : Space (m + 1) | lastCoord p < 0} := by
      have h := def_coord_lt_const (S := S) (Fin.last m) (0 : ℝ)
      simpa [lastCoord] using h
    have hlt2 : S.Definable (m + 1) {p : Space (m + 1) | 0 < lastCoord p} := by
      have h := definable_lt_coord_const (S := S) (0 : ℝ) (Fin.last m)
      simpa [lastCoord] using h
    have hset : {p : Space (m + 1) | lastCoord p = 0}
        = ({p : Space (m + 1) | lastCoord p < 0})ᶜ ∩
          ({p : Space (m + 1) | 0 < lastCoord p})ᶜ := by
      ext p
      simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, not_lt]
      constructor
      · intro h; constructor <;> linarith
      · rintro ⟨h1, h2⟩; linarith
    rw [hset]
    exact lemma_3_1_i_proof S (S.definable_compl _ hlt1) (S.definable_compl _ hlt2)
  have h2 : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∉ badLocus A ∧ lastCoord p = 0} :=
    lemma_3_1_i_proof S (S.definable_compl _ hbad) hzero
  have hunion : S.Definable (m + 1)
      ({p : Space (m + 1) | init p ∈ badLocus A ∧ lastCoord p = beta A (init p)} ∪
        {p : Space (m + 1) | init p ∉ badLocus A ∧ lastCoord p = 0}) :=
    S.definable_union _ h1 h2
  have hset : ({p : Space (m + 1) | init p ∈ badLocus A ∧ lastCoord p = beta A (init p)} ∪
        {p : Space (m + 1) | init p ∉ badLocus A ∧ lastCoord p = 0})
      = {p : Space (m + 1) | lastCoord p = beta A (init p)} := by
    ext p
    simp only [mem_ofPred_eq, mem_union]
    constructor
    · rintro (⟨hb, he⟩ | ⟨hnb, hz⟩)
      · exact he
      · rw [hz, beta_of_not_bad hnb]
    · intro h
      by_cases hb : init p ∈ badLocus A
      · exact Or.inl ⟨hb, h⟩
      · exact Or.inr ⟨hb, by rw [h, beta_of_not_bad hb]⟩
  rw [← hset]
  exact hunion

/-! ## 2. The vertical fibres of `vfibK` are finite -/

theorem finite_vfibK {A : Set (Space (m + 1))} (hfin : ∀ y : Space m, (fiber A y).Finite)
    (x : Space m) : (vfibK A x).Finite := by
  haveI : Finite (fiber A x) := hfin x
  have hpair : ∀ t : ℝ, pair x (mk1 t) = snocPt x t := by
    intro t
    simpa [mk1] using pair_one_snocPt x t
  have hinj : Function.Injective (fun (t : vfibK A x) =>
      (⟨mk1 (t : ℝ), by rw [mem_fiber, hpair]; exact t.2⟩ : fiber A x)) := by
    intro a b hab
    exact Subtype.ext (by simpa [mk1] using congrFun (congrArg Subtype.val hab) 0)
  exact Finite.of_injective _ hinj

/-! ## 3. The target -/

/-- **The good locus is dense at general base dimension `m`** — lean-OMIN's
`OMinStructure.dense_goodFiberLocus` (`LeanOMIN/Chapter2/GoodFiberDensity.lean`), at this tree's
interface.

The composite: `dense_normalHeight` (`Main.lean`, this directory) supplies the whole density
argument with the fibre neighbours as hypotheses; `definableFiberNeighborsK` (member m5,
`.ultramath/smxd8mulu/m5/FibreExtremaK.lean`, copied here as `FibreExtremaK.lean`) supplies the
neighbours `lo`, `hi` and their gap property at general `m`. -/
theorem dense_goodFiberLocus (S : OMinStructure) (m : ℕ)
    (hpc : OpenSubsetContinuityOC S m)
    {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A)
    (hfin : ∀ y : Space m, (fiber A y).Finite)
    (hbounded : ∀ ⦃y : Space m⦄ ⦃t : ℝ⦄, pair y (mk1 t) ∈ A → t ∈ Set.Icc (-1 : ℝ) 1) :
    Dense {x : Space m | ∀ t ∈ Set.Icc (-1 : ℝ) 1, NormalHeightG A x t} := by
  obtain ⟨lo, hi, hlodef, hhidef, hgap⟩ :=
    definableFiberNeighborsK (S := S) (K := m) hA (definable_badLocus (S := S) (m := m) hA)
      (definable_beta_global (S := S) (m := m) hA) (finite_vfibK hfin)
  have hlodef' : DRealOn S m (badLocus A) lo := by
    rw [dRealOn_iff]
    have h := hlodef
    rw [graphOnB] at h
    exact h
  have hhidef' : DRealOn S m (badLocus A) hi := by
    rw [dRealOn_iff]
    have h := hhidef
    rw [graphOnB] at h
    exact h
  exact dense_normalHeight (S := S) (m := m) hA hpc hlodef' hhidef' hgap

end
end GFD
end CountingOMinimal
