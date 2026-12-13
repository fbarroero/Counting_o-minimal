/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# The window gap lemma: a continuous least bad height with fibre neighbours makes a whole
vertical window normal

Member m7 of swarm `smxd8mulu`, direction `d10` (extension: the crux step of the density
argument, in the reference's own vocabulary).

The reference (`lean-OMIN`, `Chapter2/GoodFiberDensity.lean`) proves that, under the gap
hypotheses below (`β`, `lo`, `hi` continuous on an open `U ∋ x`, `lo < β < hi` on `U`, no other
fibre point strictly between `lo` and `hi`, and membership of `β y` in the fibre independent of
`y`), the family is normal at the single height `β x`.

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

/-- The fibre of `A` over `x` as a set of heights. -/
def fibH (A : Set (Space (m + 1))) (x : Space m) : Set ℝ := {t | snocPt x t ∈ A}

/-- `A` is *normal* at the height `t` over `x` (Coste's notion; the reference calls it
`normalFiberPoint`): over some open neighbourhood `U` of `x` and inside some vertical window
`B(t, r)`, the fibre of `A` is either empty over every point of `U`, or a single height depending
continuously on the base point. -/
def NFiber (A : Set (Space (m + 1))) (x : Space m) (t : ℝ) : Prop :=
  ∃ (U : Set (Space m)) (r : ℝ), IsOpen U ∧ x ∈ U ∧ 0 < r ∧
    ((∀ y ∈ U, fibH A y ∩ Metric.ball t r = ∅) ∨
      ∃ f : Space m → ℝ, ContinuousOn f U ∧ ∀ y ∈ U, fibH A y ∩ Metric.ball t r = {f y})

theorem normalWindow_of_continuous_gap {A : Set (Space (m + 1))} {U : Set (Space m)}
    {β lo hi : Space m → ℝ} {x : Space m}
    (hU : IsOpen U) (hx : x ∈ U) (hβ : ContinuousOn β U) (hlo : ContinuousOn lo U)
    (hhi : ContinuousOn hi U)
    (hgap : ∀ y ∈ U, lo y < β y ∧ β y < hi y ∧
      ∀ t ∈ fibH A y, t ≠ β y → t ≤ lo y ∨ hi y ≤ t)
    (htrace : ∀ y ∈ U, β y ∈ fibH A y ↔ β x ∈ fibH A x) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Metric.ball (β x) r, NFiber A x t := by
  obtain ⟨hlox, hhix, -⟩ := hgap x hx
  -- `g` is the smaller of the two gaps at `x`
  set g := min (β x - lo x) (hi x - β x) with hg
  have hg0 : 0 < g := lt_min (by linarith) (by linarith)
  have hg1 : g ≤ β x - lo x := min_le_left _ _
  have hg2 : g ≤ hi x - β x := min_le_right _ _
  -- near `x`: `β` stays within `g/4` of `β x`, while `lo` and `hi` stay `3g/4` away from it
  have hUn : U ∈ 𝓝 x := hU.mem_nhds hx
  have hnear : ∀ᶠ y in 𝓝 x, y ∈ U ∧ β y ∈ Metric.ball (β x) (g / 4) ∧
      lo y < β x - 3 * g / 4 ∧ β x + 3 * g / 4 < hi y := by
    filter_upwards [hUn,
      (hβ.continuousAt hUn).eventually (Metric.ball_mem_nhds (β x) (show (0 : ℝ) < g / 4 by positivity)),
      (hlo.continuousAt hUn).eventually (gt_mem_nhds (show lo x < β x - 3 * g / 4 by linarith)),
      (hhi.continuousAt hUn).eventually (lt_mem_nhds (show β x + 3 * g / 4 < hi x by linarith))]
      with y h₁ h₂ h₃ h₄
    exact ⟨h₁, h₂, h₃, h₄⟩
  obtain ⟨V, hVsub, hVo, hxV⟩ := mem_nhds_iff.mp hnear
  refine ⟨g / 4, by positivity, fun t ht => ⟨V, g / 2, hVo, hxV, by positivity, ?_⟩⟩
  rw [Metric.mem_ball, Real.dist_eq] at ht
  -- over `V`, the window `B(t, g/2)` lies strictly between `lo` and `hi`, so the only fibre
  -- point it can contain is `β y`, and it does contain the height `β y`
  have honly : ∀ y ∈ V, ∀ s ∈ fibH A y ∩ Metric.ball t (g / 2), s = β y := by
    rintro y hy s ⟨hsA, hs⟩
    obtain ⟨hyU, -, hloy, hhiy⟩ := hVsub hy
    rw [Metric.mem_ball, Real.dist_eq] at hs
    by_contra hne
    rcases (hgap y hyU).2.2 s hsA hne with h | h <;> linarith [abs_lt.mp hs, abs_lt.mp ht]
  have hβin : ∀ y ∈ V, β y ∈ Metric.ball t (g / 2) := by
    intro y hy
    obtain ⟨-, hβy, -, -⟩ := hVsub hy
    rw [Metric.mem_ball, Real.dist_eq] at hβy ⊢
    rw [abs_lt] at hβy ht ⊢
    constructor <;> linarith [hβy.1, hβy.2, ht.1, ht.2]
  by_cases hxA : β x ∈ fibH A x
  · -- `β y` is a fibre point for every `y`: the fibre in the window is the graph of `β`
    refine Or.inr ⟨β, hβ.mono fun y hy => (hVsub hy).1, fun y hy => ?_⟩
    ext s
    refine ⟨fun hs => honly y hy s hs, ?_⟩
    rintro rfl
    exact ⟨(htrace y (hVsub hy).1).mpr hxA, hβin y hy⟩
  · -- `β y` is never a fibre point: the window meets no fibre over `V`
    refine Or.inl fun y hy => ?_
    ext s
    simp only [mem_empty_iff_false, iff_false]
    intro hs
    have hsβ : s = β y := honly y hy s hs
    exact hxA ((htrace y (hVsub hy).1).mp (hsβ ▸ hs.1))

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
