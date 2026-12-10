/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section5.FiberNotation
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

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

/-- If a nonnegative square root is bounded by a finite extended nonnegative real,
then the original finite sum of squares is finite. -/
lemma sum_sq_ne_top_of_rpow_half_le {ι : Type*} (s : Finset ι)
    (a : ι → ℝ≥0∞) {x : ℝ≥0∞} (hx : x ≠ ⊤)
    (h : (∑ i ∈ s, a i ^ 2) ^ (1 / 2 : ℝ) ≤ x) :
    ∑ i ∈ s, a i ^ 2 ≠ ⊤ := by
  have hroot : (∑ i ∈ s, a i ^ 2) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ne_top_of_le_ne_top hx h
  exact ne_of_lt ((ENNReal.rpow_lt_top_iff_of_pos
    (by norm_num : (0 : ℝ) < 1 / 2)).mp (lt_top_iff_ne_top.mpr hroot))

lemma summand_ne_top_of_sum_sq_ne_top {ι : Type*} {s : Finset ι}
    {a : ι → ℝ≥0∞} (h : ∑ i ∈ s, a i ^ 2 ≠ ⊤) {i : ι} (hi : i ∈ s) :
    a i ≠ ⊤ := by
  have hsq : a i ^ 2 ≠ ⊤ := (ENNReal.sum_ne_top.mp h) i hi
  intro hai
  apply hsq
  simp [hai]

/-- `ENNReal.toReal` turns an ENNReal `ℓ²` norm of a finite family into the
ordinary real square root of the sum of squares, provided all entries are finite. -/
lemma real_sqrt_sum_toReal_sq {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞)
    (ha : ∀ i ∈ s, a i ≠ ⊤) :
    Real.sqrt (∑ i ∈ s, (a i).toReal ^ 2) =
      ((∑ i ∈ s, a i ^ 2) ^ (1 / 2 : ℝ)).toReal := by
  rw [Real.sqrt_eq_rpow, ← ENNReal.toReal_rpow]
  congr 1
  have hsum := ENNReal.toReal_sum (s := s) (f := fun i => a i ^ 2)
    (fun i hi => by simp [ha i hi])
  simp only [ENNReal.toReal_pow] at hsum
  exact hsum.symm

/-- Real-valued form of an ENNReal lower bound for the `ℓ²` norm. -/
lemma real_sqrt_sum_toReal_sq_le {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞)
    {x : ℝ≥0∞} (hx : x ≠ ⊤)
    (h : (∑ i ∈ s, a i ^ 2) ^ (1 / 2 : ℝ) ≤ x) :
    Real.sqrt (∑ i ∈ s, (a i).toReal ^ 2) ≤ x.toReal := by
  have hsum := sum_sq_ne_top_of_rpow_half_le s a hx h
  have ha : ∀ i ∈ s, a i ≠ ⊤ := fun i hi =>
    summand_ne_top_of_sum_sq_ne_top hsum hi
  rw [real_sqrt_sum_toReal_sq s a ha]
  exact ENNReal.toReal_mono hx h

/-- `ENNReal.ofReal` of the real `ℓ²` norm is the corresponding ENNReal
half-power, for a finite family of finite entries. -/
lemma ofReal_real_sqrt_sum_toReal_sq {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞)
    (ha : ∀ i ∈ s, a i ≠ ⊤) :
    ENNReal.ofReal (Real.sqrt (∑ i ∈ s, (a i).toReal ^ 2)) =
      (∑ i ∈ s, a i ^ 2) ^ (1 / 2 : ℝ) := by
  rw [real_sqrt_sum_toReal_sq s a ha]
  apply ENNReal.ofReal_toReal
  apply ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
  exact ENNReal.sum_ne_top.mpr (fun i hi => by simp [ha i hi])

/-- Real-valued form of a squared ENNReal lower bound. -/
lemma real_sqrt_sum_toReal_sq_le_of_sum_sq_le_sq {ι : Type*}
    (s : Finset ι) (a : ι → ℝ≥0∞) {x : ℝ≥0∞} (hx : x ≠ ⊤)
    (h : ∑ i ∈ s, a i ^ 2 ≤ x ^ 2) :
    Real.sqrt (∑ i ∈ s, (a i).toReal ^ 2) ≤ x.toReal := by
  have hxsq : x ^ 2 ≠ ⊤ := by simp [hx]
  have hsum : ∑ i ∈ s, a i ^ 2 ≠ ⊤ := ne_top_of_le_ne_top hxsq h
  have ha : ∀ i ∈ s, a i ≠ ⊤ := fun i hi =>
    summand_ne_top_of_sum_sq_ne_top hsum hi
  have hreal : (∑ i ∈ s, (a i).toReal ^ 2) ≤ x.toReal ^ 2 := by
    have hsumreal := ENNReal.toReal_sum (s := s) (f := fun i => a i ^ 2)
      (fun i hi => by simp [ha i hi])
    simp only [ENNReal.toReal_pow] at hsumreal
    rw [← hsumreal, ← ENNReal.toReal_pow]
    exact ENNReal.toReal_mono hxsq h
  calc
    Real.sqrt (∑ i ∈ s, (a i).toReal ^ 2) ≤ Real.sqrt (x.toReal ^ 2) :=
      Real.sqrt_le_sqrt hreal
    _ = x.toReal := Real.sqrt_sq ENNReal.toReal_nonneg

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
