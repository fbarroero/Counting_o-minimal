/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section5.GeneralCrofton

/-!
# §5: uniform point-fibre bounds, and a third route to Lemma 5.8

* `exists_fiberCount_ae_bound_parameterized` — **one natural number `M`, independent of the family
  parameter**, bounds the genuine *point* multiplicity of every coordinate projection almost
  everywhere (from o-minimal uniform finiteness for the component multiplicity, plus the a.e.
  equality of point and component multiplicity at `dim ≤ |I|`).  Infinite exceptional fibres are
  harmless: they occur only on a volume-null parameter set.
* `exists_fiberCount_lintegral_le_nat_mul_volume_parameterized` — hence the untruncated estimate
  `∫⁻ N(π_I|Z_T, y) dy ≤ M · Vol(π_I (Z_T))` for every `T`, **with no boundedness hypothesis**.
* `lemma_5_8_via_uniform_point_fibres` — Lemma 5.8 verbatim again, combining that estimate with the
  scaled cell-chart bound.

So the coordinate Crofton inequality now has three independent routes: the dominant-minor atlas
(`Section5/GeneralCrofton.lean`), the bounded-shell exhaustion (`Extras/Supplements/Section5/UnboundedCrofton.lean`) and
the uniform point-fibre bound here.
-/

namespace CountingOMinimal.CroftonFiniteness

open MeasureTheory Set Function Bornology Filter Topology
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- On the ordered-coordinate parameter space, o-minimal uniform finiteness
bounds the actual point multiplicity almost everywhere, uniformly in the family
parameter.  Infinite exceptional fibres are harmless because they occur only
on a volume-null parameter set. -/
theorem exists_fiberCount_ae_bound_parameterized (S : OMinStructure)
    {m n : ℕ} (hn : 0 < n) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (I : Finset (Fin n))
    (hdim : ∀ T : Space m, dim S n (fiber Z T) ≤ (I.card : WithBot ℕ)) :
    ∃ M : ℕ, ∀ T : Space m, ∀ᵐ y : Space I.card,
      (fiberCount I (fiber Z T) (restrictReindexEquiv I y) : ℝ≥0∞) ≤ M := by
  obtain ⟨M, hM⟩ := exists_finsetComponentMultiplicity_bound_parameterized S hn Z hZ I
  refine ⟨M, fun T => ?_⟩
  filter_upwards [finsetComponentMultiplicity_eq_fiberCount_ae_of_definable_dim_le
    S hn (lemma_3_1_vi_proof S hZ T) I (hdim T)] with y hy
  rw [← hy]
  exact hM T y

/-- **Uniform point-fibre estimate, untruncated.**  For each coordinate set `I`
there is a natural number `M`, independent of the family parameter, such that
the integral of the genuine point multiplicity is at most `M` times the volume
of the projected image.  No boundedness hypothesis is required. -/
theorem exists_fiberCount_lintegral_le_nat_mul_volume_parameterized
    (S : OMinStructure) {m n : ℕ} (hn : 0 < n) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (I : Finset (Fin n))
    (hdim : ∀ T : Space m, dim S n (fiber Z T) ≤ (I.card : WithBot ℕ)) :
    ∃ M : ℕ, ∀ T : Space m,
      (∫⁻ y : I → ℝ, (fiberCount I (fiber Z T) y : ℝ≥0∞)) ≤
        (M : ℝ≥0∞) * volume (I.restrict '' fiber Z T) := by
  obtain ⟨M, hM⟩ := lintegral_finsetComponentMultiplicity_le_parameterized S hn Z hZ I
  refine ⟨M, fun T => ?_⟩
  have hcomp : (∫⁻ y : Space I.card, finsetComponentMultiplicity (fiber Z T) I y) =
      ∫⁻ y : Space I.card,
        (fiberCount I (fiber Z T) (restrictReindexEquiv I y) : ℝ≥0∞) := by
    apply lintegral_congr_ae
    exact finsetComponentMultiplicity_eq_fiberCount_ae_of_definable_dim_le
      S hn (lemma_3_1_vi_proof S hZ T) I (hdim T)
  have hle := hM T
  rw [hcomp] at hle
  rw [← lintegral_fiberCount_eq_reindex (fiber Z T) I,
    ← volume_finsetCoordinateProjection_image I (fiber Z T)] at hle
  exact hle

/-- Lemma 5.8 in every dimension, obtained by combining the scaled cell-chart
estimate directly with the uniform point-fibre/volume bound above. -/
theorem lemma_5_8_via_uniform_point_fibres {m n : ℕ} (S : OMinStructure)
    (Z : Set (Space (m + n))) (hZ : S.IsDefinableFamily Z)
    (j : ℕ) (hj : 1 ≤ j) (hbdd : ∀ T : Space m, Bornology.IsBounded (fiber Z T))
    (hdim : ∀ T : Space m, dim S n (fiber Z T) ≤ (j : WithBot ℕ)) :
    ∃ E : Finset (Fin n) → ℝ, ∀ T : Space m,
      (H n j).real (fiber Z T) ≤
        ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          E I * volume.real (I.restrict '' fiber Z T) := by
  classical
  by_cases hjn : n ≤ j
  · exact lemma_5_8_of_le S Z hZ (j := j) hj hbdd hdim hjn
  have hjn' : j < n := Nat.lt_of_not_ge hjn
  have hn : 0 < n := by omega
  let K : ℝ≥0∞ := GeneralCrofton.regularAreaConst j n
  let P := Finset.powersetCard j (Finset.univ : Finset (Fin n))
  have hchoice : ∀ I : Finset (Fin n), ∃ M : ℕ, I ∈ P → ∀ T : Space m,
      (∫⁻ y : I → ℝ, (fiberCount I (fiber Z T) y : ℝ≥0∞)) ≤
        (M : ℝ≥0∞) * volume (I.restrict '' fiber Z T) := by
    intro I
    by_cases hI : I ∈ P
    · have hcard : I.card = j := (Finset.mem_powersetCard.mp hI).2
      obtain ⟨M, hM⟩ := exists_fiberCount_lintegral_le_nat_mul_volume_parameterized
        S hn Z hZ I (fun T => by rw [hcard]; exact hdim T)
      exact ⟨M, fun _ => hM⟩
    · exact ⟨0, fun h => (hI h).elim⟩
  choose M hM using hchoice
  refine ⟨fun I => K.toReal * (M I : ℝ), fun T => ?_⟩
  have hscaled : H n j (fiber Z T) ≤ K * ∑ I ∈ P,
      ∫⁻ y : I → ℝ, (fiberCount I (fiber Z T) y : ℝ≥0∞) := by
    simpa only [K, P, GeneralCrofton.ScaledFiberCrofton,
      GeneralCrofton.coordinateFiberSum] using
      GeneralCrofton.scaledFiberCrofton_definable_dim_le S hn (by omega) hjn'
        (lemma_3_1_vi_proof S hZ T) (hbdd T) (hdim T)
  have hupper : H n j (fiber Z T) ≤ K * ∑ I ∈ P,
      (M I : ℝ≥0∞) * volume (I.restrict '' fiber Z T) := by
    apply hscaled.trans
    apply mul_le_mul_right
    exact Finset.sum_le_sum fun I hI => hM I hI T
  have hterm_top (I : Finset (Fin n)) (hI : I ∈ P) :
      (M I : ℝ≥0∞) * volume (I.restrict '' fiber Z T) ≠ ⊤ := by
    exact ENNReal.mul_ne_top (by simp) (volume_restrict_image_lt_top (hbdd T) I).ne
  have hsum_top : (∑ I ∈ P, (M I : ℝ≥0∞) *
      volume (I.restrict '' fiber Z T)) ≠ ⊤ := ENNReal.sum_ne_top.mpr hterm_top
  have hKtop : K ≠ ⊤ := GeneralCrofton.regularAreaConst_ne_top j n
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hKtop hsum_top) hupper
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum hterm_top] at hreal
  calc
    (H n j).real (fiber Z T) ≤ K.toReal * ∑ I ∈ P,
        (M I : ℝ) * volume.real (I.restrict '' fiber Z T) := by
      simpa only [Measure.real_def, ENNReal.toReal_mul, ENNReal.toReal_natCast] using hreal
    _ = ∑ I ∈ P, (K.toReal * (M I : ℝ)) *
        volume.real (I.restrict '' fiber Z T) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro I _hI
      ring

#print axioms exists_fiberCount_ae_bound_parameterized
#print axioms exists_fiberCount_lintegral_le_nat_mul_volume_parameterized
#print axioms lemma_5_8_via_uniform_point_fibres

end
end CountingOMinimal.CroftonFiniteness
