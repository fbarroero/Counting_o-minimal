/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# The window gap lemma: a continuous least bad height with fibre neighbours makes a whole
vertical window normal

Member m7 of swarm `smxd8mulu`, direction `d10` (extension: the crux step of the density
argument, in the reference's own vocabulary).

The reference (`lean-OMIN`, `Chapter2/GoodFiberDensity.lean`) uses

```
normalFiberPoint_of_continuous_gap : ContinuousOn β U → ContinuousOn lo U → ContinuousOn hi U →
  (∀ y ∈ U, lo y < β y ∧ β y < hi y ∧ ∀ t ∈ fibre y, t ≠ β y → t ≤ lo y ∨ hi y ≤ t) →
  (∀ y ∈ U, β y ∈ fibre y ↔ β x ∈ fibre x) → normalFiberPoint A x (β x)
```

This file proves the **window form**: the same hypotheses give `NFiber A x t` for **every**
`t` in an interval around `β x`, not just at `β x`.  That is what a *least* bad height needs:
the contradiction with "`β x` is a limit of bad heights" is then immediate, and the openness of
the global normal locus (the reference's `NormalSlab.lean`, the hardest of the five files) is
never used.

No `sorry`, no `axiom`, no `native_decide`; nothing from the statement layer.
-/
import CountingOMinimal.Section3.ChartFree

open Set Function
open scoped Topology

namespace CountingOMinimal
noncomputable section

variable {m : ℕ}

/-- The reference's `normalFiberPoint`: over an open set of the base and a radius `r`, the
family is empty or the graph of one continuous section inside the vertical ball. -/
def NFiber (A : Set (Space (m + 1))) (x : Space m) (t : ℝ) : Prop :=
  ∃ (U : Set (Space m)) (r : ℝ), IsOpen U ∧ x ∈ U ∧ 0 < r ∧
    ((∀ y ∈ U, ∀ s ∈ Metric.ball t r, snocPt y s ∉ A) ∨
      ∃ f : Space m → ℝ, ContinuousOn f U ∧ MapsTo f U (Metric.ball t r) ∧
        ∀ y ∈ U, ∀ s ∈ Metric.ball t r, (snocPt y s ∈ A ↔ s = f y))

/-- The fibre of `A` over `x` as a set of heights. -/
def fibH (A : Set (Space (m + 1))) (x : Space m) : Set ℝ := {t | snocPt x t ∈ A}

theorem mem_fibH {A : Set (Space (m + 1))} {x : Space m} {t : ℝ} :
    t ∈ fibH A x ↔ snocPt x t ∈ A := Iff.rfl

/-- **The window gap lemma.**  If `β` is a continuous height selector on an open `U`, `lo` and
`hi` are continuous fibre neighbours of `β`, the fibre over each point of `U` misses `(lo, hi)`
outside `β`, and "`β` is in the fibre" is constant on `U`, then *every* height of a window
around `β x` is normal at `x`. -/
theorem normalWindow_of_continuous_gap {A : Set (Space (m + 1))} {U : Set (Space m)}
    {β lo hi : Space m → ℝ} {x : Space m}
    (hU : IsOpen U) (hx : x ∈ U) (hβ : ContinuousOn β U) (hlo : ContinuousOn lo U)
    (hhi : ContinuousOn hi U)
    (hgap : ∀ y ∈ U, lo y < β y ∧ β y < hi y ∧
      ∀ t ∈ fibH A y, t ≠ β y → t ≤ lo y ∨ hi y ≤ t)
    (htrace : ∀ y ∈ U, β y ∈ fibH A y ↔ β x ∈ fibH A x) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Metric.ball (β x) r, NFiber A x t := by
  classical
  -- the radius separating `β x` from its neighbours
  set r : ℝ := min (β x - lo x) (hi x - β x) / 4 with hr
  have hminpos : 0 < min (β x - lo x) (hi x - β x) :=
    lt_min (sub_pos.mpr (hgap x hx).1) (sub_pos.mpr (hgap x hx).2.1)
  have hrpos : 0 < r := by rw [hr]; linarith
  have hlo' : lo x < β x - 2 * r := by
    have := min_le_left (β x - lo x) (hi x - β x); rw [hr]; linarith
  have hhi' : β x + 2 * r < hi x := by
    have := min_le_right (β x - lo x) (hi x - β x); rw [hr]; linarith
  -- the open set on which `β` is trapped near `β x` and `lo`/`hi` stay outside
  set W : Set (Space m) :=
    (U ∩ β ⁻¹' Metric.ball (β x) (2 * r)) ∩ ((U ∩ lo ⁻¹' Iio (β x - 2 * r)) ∩
      (U ∩ hi ⁻¹' Ioi (β x + 2 * r))) with hW
  have hWopen : IsOpen W :=
    (hβ.isOpen_inter_preimage hU Metric.isOpen_ball).inter
      ((hlo.isOpen_inter_preimage hU isOpen_Iio).inter
        (hhi.isOpen_inter_preimage hU isOpen_Ioi))
  have hWU : W ⊆ U := fun y hy => hy.1.1
  have hxW : x ∈ W :=
    ⟨⟨hx, by rw [mem_preimage, Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith⟩,
      ⟨hx, hlo'⟩, hx, hhi'⟩
  -- on `W` the fibre inside the ball of radius `2r` is exactly `β`
  have key : ∀ y ∈ W, ∀ s ∈ Metric.ball (β x) (2 * r), snocPt y s ∈ A → s = β y := by
    intro y hy s hs hmem
    rw [Real.ball_eq_Ioo] at hs
    by_contra hne
    have hleft : lo y < β x - 2 * r := hy.2.1.2
    have hright : β x + 2 * r < hi y := hy.2.2.2
    rcases (hgap y (hWU hy)).2.2 s hmem hne with hle | hge
    · exact absurd (hleft.trans hs.1) (not_lt.mpr hle)
    · exact absurd (hs.2.trans hright) (not_lt.mpr hge)
  refine ⟨r, hrpos, ?_⟩
  intro t ht
  have ht_lt : |t - β x| < r := by
    rw [Metric.mem_ball, Real.dist_eq] at ht; exact ht
  -- the base neighbourhood of `x` on which the section stays in the window of `t`
  set W' : Set (Space m) := W ∩ β ⁻¹' Metric.ball t r with hW'
  have hW'open : IsOpen W' :=
    (hβ.mono hWU).isOpen_inter_preimage hWopen Metric.isOpen_ball
  have hW'W : W' ⊆ W := inter_subset_left
  have hW'U : W' ⊆ U := fun y hy => hWU (hW'W hy)
  have hxW' : x ∈ W' := ⟨hxW, by
    rw [mem_preimage, Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [abs_lt.mp ht_lt]⟩
  have hβclose : ∀ y ∈ W', |β y - t| < r := fun y hy => by
    have h := hy.2
    rwa [mem_preimage, Metric.mem_ball, Real.dist_eq] at h
  by_cases hxmem : β x ∈ fibH A x
  · -- the section case
    refine ⟨W', r, hW'open, hxW', hrpos, Or.inr ⟨β, hβ.mono hW'U, ?_, ?_⟩⟩
    · intro y hy
      rw [Metric.mem_ball, Real.dist_eq]
      exact hβclose y hy
    · intro y hy s hs
      constructor
      · intro hmem
        refine key y (hW'W hy) s ?_ hmem
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs ⊢
        have h2 := hβclose y hy
        rw [abs_lt] at h2
        constructor <;> linarith [hs.1, hs.2, h2.1, h2.2, abs_lt.mp ht_lt]
      · rintro rfl
        exact (htrace y (hW'U hy)).mpr hxmem
  · -- the empty case
    refine ⟨W', r, hW'open, hxW', hrpos, Or.inl ?_⟩
    intro y hy s hs hmem
    have hs2 : s ∈ Metric.ball (β x) (2 * r) := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs ⊢
      have h2 := hβclose y hy
      rw [abs_lt] at h2
      constructor <;> linarith [hs.1, hs.2, h2.1, h2.2, abs_lt.mp ht_lt]
    have hEq : s = β y := key y (hW'W hy) s hs2 hmem
    exact hxmem ((htrace y (hW'U hy)).mp (by rw [← hEq]; exact hmem))

/-- **Contradiction form.**  A height that is a limit of heights at which `A` is not normal
cannot also satisfy the gap hypotheses: the gap makes a whole window normal, so heights
arbitrarily close to `β x` are normal, contradicting the limit property. -/
theorem false_of_continuous_gap_of_lim {A : Set (Space (m + 1))} {U : Set (Space m)}
    {β lo hi : Space m → ℝ} {x : Space m}
    (hU : IsOpen U) (hx : x ∈ U) (hβ : ContinuousOn β U) (hlo : ContinuousOn lo U)
    (hhi : ContinuousOn hi U)
    (hgap : ∀ y ∈ U, lo y < β y ∧ β y < hi y ∧
      ∀ t ∈ fibH A y, t ≠ β y → t ≤ lo y ∨ hi y ≤ t)
    (htrace : ∀ y ∈ U, β y ∈ fibH A y ↔ β x ∈ fibH A x)
    (hlim : ∀ ρ : ℝ, 0 < ρ → ∃ u : ℝ, |u - β x| < ρ ∧ ¬ NFiber A x u) :
    False := by
  obtain ⟨r, hr, hwin⟩ := normalWindow_of_continuous_gap hU hx hβ hlo hhi hgap htrace
  obtain ⟨u, hu, hnu⟩ := hlim r hr
  exact hnu (hwin u (by rwa [Metric.mem_ball, Real.dist_eq]))

end
end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.normalWindow_of_continuous_gap
#print axioms CountingOMinimal.false_of_continuous_gap_of_lim
