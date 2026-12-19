/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Almost everywhere finite fibres of a Lipschitz self-map

Extend the map to the ambient space. An infinite fibre has an accumulation point
in the compact closure of the domain. At this point the extension either fails to
be differentiable or has singular derivative. Rademacher's theorem, preservation
of null sets and the zero-Jacobian case of change of variables finish the proof.
-/

namespace CountingOMinimal.CroftonFiniteness

open MeasureTheory Set Function Bornology Filter Topology
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- A Lipschitz map on a bounded set has finite fibres almost everywhere.
Neither the set nor the map needs a measurability hypothesis. -/
theorem addHaar_infinite_fiber_eq_zero_of_lipschitzOnWith
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {K : ℝ≥0} {B : Set E} {f : E → E}
    (hB : IsBounded B) (hf : LipschitzOnWith K f B) :
    μ {y | (B ∩ f ⁻¹' {y}).Infinite} = 0 := by
  let := FiniteDimensional.proper ℝ E
  obtain ⟨g, hg, hgf⟩ := hf.extend_finite_dimension
  have hfiber (y : E) : B ∩ f ⁻¹' {y} = B ∩ g ⁻¹' {y} := by
    ext x
    by_cases hx : x ∈ B
    · simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
      rw [hgf hx]
    · simp [hx]
  simp_rw [hfiber]
  let N : Set (E) := {x | ¬ DifferentiableAt ℝ g x}
  let Z : Set (E) := {x | DifferentiableAt ℝ g x ∧ (fderiv ℝ g x).det = 0}
  have hN : μ N = 0 := by
    rw [show N = {x | ¬ DifferentiableAt ℝ g x} from rfl, ← ae_iff]
    exact hg.ae_differentiableAt
  have hNimg : μ (g '' N) = 0 := by
    let ν : Measure E := μH[Module.finrank ℝ E]
    have hn : ν N = 0 := Measure.absolutelyContinuous_isAddHaarMeasure ν μ hN
    apply Measure.absolutelyContinuous_isAddHaarMeasure μ ν
    apply nonpos_iff_eq_zero.mp
    exact (hg.hausdorffMeasure_image_le (Nat.cast_nonneg (Module.finrank ℝ E)) N).trans
      (by rw [show μH[Module.finrank ℝ E] N = 0 from hn, mul_zero])
  have hZimg : μ (g '' Z) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (f' := fun x => fderiv ℝ g x)
    · intro x hx
      exact hx.1.hasFDerivAt.hasFDerivWithinAt
    · intro x hx
      exact hx.2
  have hsubset : {y | (B ∩ g ⁻¹' {y}).Infinite} ⊆ g '' Z ∪ g '' N := by
    intro y hy
    let F : Set (E) := B ∩ g ⁻¹' {y}
    have hFsub : F ⊆ closure B := inter_subset_left.trans subset_closure
    obtain ⟨x, -, hacc⟩ := hy.exists_accPt_of_subset_isCompact
      hB.isCompact_closure hFsub
    have hxclF : x ∈ closure F := by
      rw [mem_closure_iff_frequently]
      exact (accPt_iff_frequently_nhdsNE.1 hacc).filter_mono nhdsWithin_le_nhds
    have hfximage : g x ∈ closure (g '' F) :=
      mem_closure_image hg.continuous.continuousAt hxclF
    have hFimage : g '' F ⊆ {y} := by
      rintro z ⟨w, hw, rfl⟩
      exact hw.2
    have hfx : g x = y := by
      have : g x ∈ {y} := (closure_minimal hFimage isClosed_singleton) hfximage
      exact this
    by_cases hxg : DifferentiableAt ℝ g x
    · have hxZ : x ∈ Z := by
        refine ⟨hxg, ?_⟩
        by_contra hdet
        have hker : (fderiv ℝ g x).toLinearMap.ker = ⊥ := by
          by_contra hk
          exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.2 hk)
        obtain ⟨C, -, hC⟩ := LinearMap.exists_antilipschitzWith
          (fderiv ℝ g x).toLinearMap hker
        have hev : ∀ᶠ z in 𝓝[≠] x, g z ≠ y :=
          hxg.hasFDerivAt.eventually_ne (c := y) ⟨C, hC⟩
        have hfreq : ∃ᶠ z in 𝓝[≠] x, z ∈ F :=
          accPt_iff_frequently_nhdsNE.1 hacc
        have hfalse : ∃ᶠ z in 𝓝[≠] x, False :=
          (hfreq.and_eventually hev).mono fun z hz => hz.2 hz.1.2
        simp at hfalse
      exact Or.inl ⟨x, hxZ, hfx⟩
    · exact Or.inr ⟨x, hxg, hfx⟩
  exact measure_mono_null hsubset (measure_union_null hZimg hNimg)

end
end CountingOMinimal.CroftonFiniteness
