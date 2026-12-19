/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section5.FiberNotation
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import toMathlib.IntegralEuclideanNorm.FiniteSums

/-!
# Real/ENNReal normalization for the lower half of Federer 3.2.27

This file proves the final coercion step for the real-valued theorem.  It also
derives all required finiteness facts from the ENNReal lower bound and the
finite-measure clause of `IsHJRctifiable`; the already-proved upper half is not
used.  The geometric/analytic ENNReal lower bound itself is an explicit
hypothesis of the interface theorems, and is not proved in this file.
-/

namespace CountingOMinimal.Federer.Lower

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- The raw `ℝ≥0∞` integral whose `toReal` is the paper's `a_I(A)`. -/
noncomputable def fiberIntegralENNReal {n : ℕ} (I : Finset (Fin n))
    (A : Set (Space n)) : ℝ≥0∞ :=
  ∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞) ∂volume

@[simp] lemma fiberIntegral_eq_toReal {n : ℕ} (I : Finset (Fin n))
    (A : Set (Space n)) :
    fiberIntegral I A = (fiberIntegralENNReal I A).toReal := rfl

/-- The exact real-valued lower half of Federer 3.2.27 follows from its natural
ENNReal `ℓ²`-norm formulation.  The lower bound itself also supplies the
finiteness necessary to remove all `toReal` coercions. -/
theorem lower_half_real_of_ennreal {n j : ℕ} {A : Set (Space n)}
    (hrect : IsHJRctifiable A j)
    (hlower :
      (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        (fiberIntegralENNReal I A) ^ 2) ^ (1 / 2 : ℝ) ≤ H n j A) :
    Real.sqrt (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
      (fiberIntegral I A) ^ 2) ≤ (H n j).real A := by
  rcases hrect with ⟨T, hTcount, hTrect, hAnull, hUnull, hfin⟩
  simp only [fiberIntegral_eq_toReal]
  exact real_sqrt_sum_toReal_sq_le _ _ hfin hlower

/-- An ENNReal lower bound, together with rectifiability's finite-measure clause,
makes each raw fiber integral finite. -/
lemma fiberIntegralENNReal_ne_top_of_ennreal {n j : ℕ} {A : Set (Space n)}
    (hrect : IsHJRctifiable A j)
    (hlower :
      (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        (fiberIntegralENNReal I A) ^ 2) ^ (1 / 2 : ℝ) ≤ H n j A)
    {I : Finset (Fin n)}
    (hI : I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n))) :
    fiberIntegralENNReal I A ≠ ⊤ := by
  rcases hrect with ⟨T, hTcount, hTrect, hAnull, hUnull, hfin⟩
  have hsum := sum_sq_ne_top_of_rpow_half_le _ _ hfin hlower
  exact summand_ne_top_of_sum_sq_ne_top hsum hI

/-- Under the same lower-bound hypothesis, `ofReal` undoes the `toReal` in
`fiberIntegral`. -/
lemma ofReal_fiberIntegral_of_ennreal {n j : ℕ} {A : Set (Space n)}
    (hrect : IsHJRctifiable A j)
    (hlower :
      (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        (fiberIntegralENNReal I A) ^ 2) ^ (1 / 2 : ℝ) ≤ H n j A)
    {I : Finset (Fin n)}
    (hI : I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n))) :
    ENNReal.ofReal (fiberIntegral I A) = fiberIntegralENNReal I A := by
  rw [fiberIntegral_eq_toReal, ENNReal.ofReal_toReal
    (fiberIntegralENNReal_ne_top_of_ennreal hrect hlower hI)]

/-- The finite sum of the raw coordinate fiber integrals is finite. -/
lemma sum_fiberIntegralENNReal_ne_top_of_ennreal {n j : ℕ} {A : Set (Space n)}
    (hrect : IsHJRctifiable A j)
    (hlower :
      (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        (fiberIntegralENNReal I A) ^ 2) ^ (1 / 2 : ℝ) ≤ H n j A) :
    (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
      fiberIntegralENNReal I A) ≠ ⊤ :=
  ENNReal.sum_ne_top.mpr fun _I hI =>
    fiberIntegralENNReal_ne_top_of_ennreal hrect hlower hI

/-- Squared-ENNReal interface to the exact real-valued lower half. -/
theorem lower_half_real_of_ennreal_sq {n j : ℕ} {A : Set (Space n)}
    (hrect : IsHJRctifiable A j)
    (hlower :
      (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        (fiberIntegralENNReal I A) ^ 2) ≤ (H n j A) ^ 2) :
    Real.sqrt (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
      (fiberIntegral I A) ^ 2) ≤ (H n j).real A := by
  rcases hrect with ⟨T, hTcount, hTrect, hAnull, hUnull, hfin⟩
  simp only [fiberIntegral_eq_toReal]
  exact real_sqrt_sum_toReal_sq_le_of_sum_sq_le_sq _ _ hfin hlower

/-- `ofReal` interface to the exact real-valued lower half. -/
theorem lower_half_real_of_ofReal {n j : ℕ} {A : Set (Space n)}
    (hrect : IsHJRctifiable A j)
    (hlower : ENNReal.ofReal
      (Real.sqrt (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        (fiberIntegral I A) ^ 2)) ≤ H n j A) :
    Real.sqrt (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
      (fiberIntegral I A) ^ 2) ≤ (H n j).real A := by
  rcases hrect with ⟨T, hTcount, hTrect, hAnull, hUnull, hfin⟩
  have h := ENNReal.toReal_mono hfin hlower
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at h
  exact h

/-- The same interface with the corrected measurable rectifiability hypothesis. -/
theorem lower_half_real_of_ennreal_meas {n j : ℕ} {A : Set (Space n)}
    (hA : IsHJRctifiableMeas A j)
    (hlower :
      (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        (fiberIntegralENNReal I A) ^ 2) ^ (1 / 2 : ℝ) ≤ H n j A) :
    Real.sqrt (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
      (fiberIntegral I A) ^ 2) ≤ (H n j).real A :=
  lower_half_real_of_ennreal hA.2 hlower

#print axioms real_sqrt_sum_toReal_sq
#print axioms fiberIntegralENNReal_ne_top_of_ennreal
#print axioms ofReal_fiberIntegral_of_ennreal
#print axioms sum_fiberIntegralENNReal_ne_top_of_ennreal
#print axioms ofReal_real_sqrt_sum_toReal_sq
#print axioms lower_half_real_of_ennreal
#print axioms lower_half_real_of_ennreal_sq
#print axioms lower_half_real_of_ofReal
#print axioms lower_half_real_of_ennreal_meas

end
end CountingOMinimal.Federer.Lower
