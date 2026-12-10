/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: slice monotonicity without order-connectedness — openness suffices

Paper context: §5, Proposition 5.6, and `Section5/FinitenessTwo.lean`.  The landed finiteness theorem
for coordinate-monotone functions assumed the base's **horizontal and vertical slices to be
order-connected**.  This file removes both assumptions:

* `injOn_heightFirst_large_of_horizontalMono_open`, `injOn_sideFirst_large_of_verticalMono_open` —
  injectivity of the corresponding projection on the large-partial locus follows from slice
  monotonicity alone when the slices are *open* in the line (a one-sided neighbourhood suffices,
  replacing the earlier `eq_zero_of_…` argument);
* `H_graphOn_ne_top_of_coordinateMono_open` — the graph of a `C¹` function over an open bounded base
  with bounded image and monotone/antitone behaviour on every horizontal and vertical slice has
  finite `H²` — with no order-connectedness hypothesis.

Provenance: swarm `smxena9sl`, member m6; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.FinitenessTwo

namespace CountingOMinimal.FinitenessTwo

open MeasureTheory Set Function Bornology Filter Topology
open scoped ENNReal NNReal MeasureTheory

noncomputable section

/-- Equal endpoint values on a monotone **open** real slice force the lower endpoint's
derivative to vanish. No order-connectedness of the whole slice is needed: only a one-sided
neighbourhood of the lower endpoint enters the argument. -/
lemma eq_zero_of_monotoneOn_eq_of_lt_of_isOpen {S : Set ℝ} (hS : IsOpen S)
    {g : ℝ → ℝ} (hg : MonotoneOn g S) {a b d : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) (heq : g a = g b)
    (hd : HasDerivAt g d a) : d = 0 := by
  apply FinitenessTwo.eq_zero_of_hasDerivAt_of_eventuallyEq_right hd
  have hIio : ∀ᶠ t in nhdsWithin a (Ioi a), t < b := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds hab] with t ht _
    exact ht
  have hSa : ∀ᶠ t in nhdsWithin a (Ioi a), t ∈ S :=
    mem_nhdsWithin_of_mem_nhds (hS.mem_nhds ha)
  filter_upwards [self_mem_nhdsWithin, hIio, hSa] with t hat htb ht
  have hlower := hg ha ht hat.le
  have hupper := hg ht hb htb.le
  apply le_antisymm
  · rw [heq]
    exact hupper
  · exact hlower

lemma isOpen_horizontalSlice {B : Set Plane} (hB : IsOpen B) (y : ℝ) :
    IsOpen {x | ![x, y] ∈ B} := by
  apply hB.preimage
  fun_prop

lemma isOpen_verticalSlice {B : Set Plane} (hB : IsOpen B) (x : ℝ) :
    IsOpen {y | ![x, y] ∈ B} := by
  apply hB.preimage
  fun_prop

/-- Horizontal monotonicity on an open base suffices; the old
`OrdConnectedHorizontal B` hypothesis is redundant. -/
theorem injOn_heightFirst_large_of_horizontalMono_open {f : Plane → ℝ} {B : Set Plane}
    (hB : IsOpen B) (hf : ContDiffOn ℝ 1 f B) (hmono : HorizontalMonoOn f B) :
    InjOn (heightFirst f) (B ∩ {p | 1 < ‖(fderiv ℝ f p) ![1, 0]‖}) := by
  have heta (p : Plane) : ![p 0, p 1] = p := by
    funext i
    fin_cases i <;> simp
  rintro p ⟨hpB, hpx⟩ q ⟨hqB, hqx⟩ heq
  change 1 < ‖(fderiv ℝ f p) ![1, 0]‖ at hpx
  change 1 < ‖(fderiv ℝ f q) ![1, 0]‖ at hqx
  have hyRaw := congrArg (fun r : Plane => r 1) heq
  change p 1 = q 1 at hyRaw
  have hy : p 1 = q 1 := hyRaw
  have hffRaw := congrArg (fun r : Plane => r 0) heq
  change f p = f q at hffRaw
  have hff : f p = f q := hffRaw
  have hfd (r : Plane) (hr : r ∈ B) : DifferentiableAt ℝ f r :=
    (hf.contDiffAt (hB.mem_nhds hr)).differentiableAt one_ne_zero
  have hx : p 0 = q 0 := by
    rcases lt_trichotomy (p 0) (q 0) with hlt | heq | hgt
    · exfalso
      have hpS : p 0 ∈ {x | ![x, p 1] ∈ B} := by
        change ![p 0, p 1] ∈ B
        rw [heta]
        exact hpB
      have hqS : q 0 ∈ {x | ![x, p 1] ∈ B} := by
        change ![q 0, p 1] ∈ B
        rw [hy, heta]
        exact hqB
      have hend : f ![p 0, p 1] = f ![q 0, p 1] := by
        calc
          f ![p 0, p 1] = f p := by rw [heta]
          _ = f q := hff
          _ = f ![q 0, p 1] := by rw [hy, heta]
      have hzero := eq_zero_of_monotoneOn_eq_of_lt_of_isOpen
        (isOpen_horizontalSlice hB (p 1)) (hmono (p 1)) hpS hqS hlt hend
        (hasDerivAt_horizontalSlice (hfd p hpB))
      rw [hzero, norm_zero] at hpx
      linarith
    · exact heq
    · exfalso
      have hpS : q 0 ∈ {x | ![x, q 1] ∈ B} := by
        change ![q 0, q 1] ∈ B
        rw [heta]
        exact hqB
      have hqS : p 0 ∈ {x | ![x, q 1] ∈ B} := by
        change ![p 0, q 1] ∈ B
        rw [← hy, heta]
        exact hpB
      have hend : f ![q 0, q 1] = f ![p 0, q 1] := by
        calc
          f ![q 0, q 1] = f q := by rw [heta]
          _ = f p := hff.symm
          _ = f ![p 0, q 1] := by rw [← hy, heta]
      have hzero := eq_zero_of_monotoneOn_eq_of_lt_of_isOpen
        (isOpen_horizontalSlice hB (q 1)) (hmono (q 1)) hpS hqS hgt hend
        (hasDerivAt_horizontalSlice (hfd q hqB))
      rw [hzero, norm_zero] at hqx
      linarith
  funext i
  fin_cases i
  · exact hx
  · exact hy

/-- Vertical monotonicity on an open base likewise needs no order-connectedness. -/
theorem injOn_sideFirst_large_of_verticalMono_open {f : Plane → ℝ} {B : Set Plane}
    (hB : IsOpen B) (hf : ContDiffOn ℝ 1 f B) (hmono : VerticalMonoOn f B) :
    InjOn (sideFirst f) (B ∩ {p | 1 < ‖(fderiv ℝ f p) ![0, 1]‖}) := by
  have heta (p : Plane) : ![p 0, p 1] = p := by
    funext i
    fin_cases i <;> simp
  rintro p ⟨hpB, hpy⟩ q ⟨hqB, hqy⟩ heq
  change 1 < ‖(fderiv ℝ f p) ![0, 1]‖ at hpy
  change 1 < ‖(fderiv ℝ f q) ![0, 1]‖ at hqy
  have hxRaw := congrArg (fun r : Plane => r 0) heq
  change p 0 = q 0 at hxRaw
  have hx : p 0 = q 0 := hxRaw
  have hffRaw := congrArg (fun r : Plane => r 1) heq
  change f p = f q at hffRaw
  have hff : f p = f q := hffRaw
  have hfd (r : Plane) (hr : r ∈ B) : DifferentiableAt ℝ f r :=
    (hf.contDiffAt (hB.mem_nhds hr)).differentiableAt one_ne_zero
  have hy : p 1 = q 1 := by
    rcases lt_trichotomy (p 1) (q 1) with hlt | heq | hgt
    · exfalso
      have hpS : p 1 ∈ {y | ![p 0, y] ∈ B} := by
        change ![p 0, p 1] ∈ B
        rw [heta]
        exact hpB
      have hqS : q 1 ∈ {y | ![p 0, y] ∈ B} := by
        change ![p 0, q 1] ∈ B
        rw [hx, heta]
        exact hqB
      have hend : f ![p 0, p 1] = f ![p 0, q 1] := by
        calc
          f ![p 0, p 1] = f p := by rw [heta]
          _ = f q := hff
          _ = f ![p 0, q 1] := by rw [hx, heta]
      have hzero := eq_zero_of_monotoneOn_eq_of_lt_of_isOpen
        (isOpen_verticalSlice hB (p 0)) (hmono (p 0)) hpS hqS hlt hend
        (hasDerivAt_verticalSlice (hfd p hpB))
      rw [hzero, norm_zero] at hpy
      linarith
    · exact heq
    · exfalso
      have hpS : q 1 ∈ {y | ![q 0, y] ∈ B} := by
        change ![q 0, q 1] ∈ B
        rw [heta]
        exact hqB
      have hqS : p 1 ∈ {y | ![q 0, y] ∈ B} := by
        change ![q 0, p 1] ∈ B
        rw [← hx, heta]
        exact hpB
      have hend : f ![q 0, q 1] = f ![q 0, p 1] := by
        calc
          f ![q 0, q 1] = f q := by rw [heta]
          _ = f p := hff.symm
          _ = f ![q 0, p 1] := by rw [← hx, heta]
      have hzero := eq_zero_of_monotoneOn_eq_of_lt_of_isOpen
        (isOpen_verticalSlice hB (q 0)) (hmono (q 0)) hpS hqS hgt hend
        (hasDerivAt_verticalSlice (hfd q hqB))
      rw [hzero, norm_zero] at hqy
      linarith
  funext i
  fin_cases i
  · exact hx
  · exact hy

/-- The coordinate-monotone finiteness theorem without its two redundant order-connectedness
hypotheses. -/
theorem H_graphOn_ne_top_of_coordinateMono_open {f : Plane → ℝ} {B : Set Plane}
    (hB : IsOpen B) (hBbdd : Bornology.IsBounded B) (hf : ContDiffOn ℝ 1 f B)
    (hfbbdd : Bornology.IsBounded (f '' B))
    (hmonoX : HorizontalMonoOn f B) (hmonoY : VerticalMonoOn f B) :
    H 3 2 (graphOn f ∩ {p | init p ∈ B}) ≠ ⊤ := by
  rw [← surfaceParam_image_eq_graphOn]
  exact H_surface_ne_top_of_large_injective_coordinate_projections
    hB hBbdd hf hfbbdd
    (injOn_heightFirst_large_of_horizontalMono_open hB hf hmonoX)
    (injOn_sideFirst_large_of_verticalMono_open hB hf hmonoY)

#print axioms CountingOMinimal.FinitenessTwo.injOn_heightFirst_large_of_horizontalMono_open
#print axioms CountingOMinimal.FinitenessTwo.injOn_sideFirst_large_of_verticalMono_open
#print axioms CountingOMinimal.FinitenessTwo.H_graphOn_ne_top_of_coordinateMono_open

end
end CountingOMinimal.FinitenessTwo
