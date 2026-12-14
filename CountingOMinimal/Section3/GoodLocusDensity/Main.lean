/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# The good-height density theorem at general base dimension, assembled

Follows the argument of `tonysf/lean-OMIN` (v4.30.0-rc1); the Lean code was written for this
repository: see `NOTICE`.
-/
import CountingOMinimal.Section3.GoodLocusDensity.Chi

open Set Function
open Classical
open scoped Topology

namespace CountingOMinimal
namespace GFD

noncomputable section

variable {m : ℕ}
variable {S : OMinStructure}

/-- **The density of the good locus at general base dimension `m`.**

This is the counterpart of lean-OMIN's `OMinStructure.dense_goodFiberLocus` (`GoodFiberDensity.lean`) to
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
