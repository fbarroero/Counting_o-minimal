/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: Lemma 5.8 for `j ≥ n`, and the reduction to proper codimension

* `lemma_5_8_of_gt` — for `n < j` both sides vanish: `H^j = 0` by top-dimensional rectifiability
  and boundedness, and the coordinate sum is empty;
* `lemma_5_8_of_eq` — for `j = n`, `H^n = volume` and the unique full coordinate set carries
  constant `1`;
* `lemma_5_8_of_le` — Lemma 5.8 verbatim for every `j ≥ n`; `lemma_5_8_space_le_one` — the whole
  statement in ambient dimension `n ≤ 1`;
* `ProperCodimLemma58` — the remaining case `1 ≤ j < n`, stated as one `Prop`;
  `lemma_5_8_of_properCodim` — **that case implies Lemma 5.8 in full**.

So after this file the coordinate Crofton inequality is open only in proper codimension, at indices
`1 ≤ j < n`.
-/import CountingOMinimal.Section5.MeasureNormalization
import CountingOMinimal.Section5.Measure
import CountingOMinimal.Section3.Elementary

namespace CountingOMinimal

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- Reindexing all coordinates is a measurable equivalence onto the subtype of `univ`. -/
def univRestrictMeasurableEquiv (n : ℕ) :
    Space n ≃ᵐ (↥(Finset.univ : Finset (Fin n)) → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : ↥(Finset.univ : Finset (Fin n)) => ℝ)
    (Equiv.subtypeUnivEquiv (fun i : Fin n => Finset.mem_univ i)).symm

@[simp] theorem univRestrictMeasurableEquiv_apply (n : ℕ) (x : Space n) :
    univRestrictMeasurableEquiv n x = (Finset.univ : Finset (Fin n)).restrict x := by
  funext i
  simp [univRestrictMeasurableEquiv, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft,
    Equiv.piCongrLeft', Equiv.subtypeUnivEquiv, Finset.restrict]

/-- The full coordinate projection preserves Lebesgue outer measure on every set. -/
theorem volume_univ_restrict_image_any {n : ℕ} (A : Set (Space n)) :
    volume ((Finset.univ : Finset (Fin n)).restrict '' A) = volume A := by
  let e := univRestrictMeasurableEquiv n
  have hmp : MeasurePreserving e :=
    MeasureTheory.volume_measurePreserving_piCongrLeft
      (fun _ : ↥(Finset.univ : Finset (Fin n)) => ℝ)
      (Equiv.subtypeUnivEquiv (fun i : Fin n => Finset.mem_univ i)).symm
  have he : (e : Space n → (↥(Finset.univ : Finset (Fin n)) → ℝ)) =
      (Finset.univ : Finset (Fin n)).restrict := by
    funext x
    exact univRestrictMeasurableEquiv_apply n x
  rw [← he]
  calc
    volume (e '' A) = (Measure.map e volume) (e '' A) := by rw [hmp.map_eq]
    _ = volume (e ⁻¹' (e '' A)) := e.map_apply _
    _ = volume A := by rw [Set.preimage_image_eq _ e.injective]

/-- Lemma 5.8 when `n < j`: both sides vanish. -/
theorem lemma_5_8_of_gt {m n j : ℕ} (S : OMinStructure) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (hj : 1 ≤ j)
    (hbdd : ∀ T : Space m, Bornology.IsBounded (fiber Z T))
    (hdim : ∀ T : Space m, dim S n (fiber Z T) ≤ (j : WithBot ℕ))
    (hjn : n < j) :
    ∃ E : Finset (Fin n) → ℝ, ∀ T : Space m,
      (H n j).real (fiber Z T) ≤
        ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          E I * volume.real (I.restrict '' fiber Z T) := by
  refine ⟨fun _ => 0, fun T => ?_⟩
  have hnull : H n j (fiber Z T) = 0 :=
    (isHJRctifiable_top_of_isBounded (hbdd T)).higher_measure_eq_zero hjn
  have hempty : Finset.powersetCard j (Finset.univ : Finset (Fin n)) = ∅ := by
    apply Finset.powersetCard_eq_empty.2
    simpa using hjn
  simp [Measure.real, hnull, hempty]

/-- Lemma 5.8 when `j = n`, with constant one on the unique full coordinate set. -/
theorem lemma_5_8_of_eq {m n j : ℕ} (S : OMinStructure) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (hj : 1 ≤ j)
    (hbdd : ∀ T : Space m, Bornology.IsBounded (fiber Z T))
    (hdim : ∀ T : Space m, dim S n (fiber Z T) ≤ (j : WithBot ℕ))
    (hjn : j = n) :
    ∃ E : Finset (Fin n) → ℝ, ∀ T : Space m,
      (H n j).real (fiber Z T) ≤
        ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          E I * volume.real (I.restrict '' fiber Z T) := by
  subst j
  refine ⟨fun I => if I = Finset.univ then 1 else 0, fun T => ?_⟩
  have hpow : Finset.powersetCard n (Finset.univ : Finset (Fin n)) = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  rw [hpow]
  simp only [Finset.sum_singleton, if_pos, one_mul, H_card_real_any]
  rw [Measure.real_def, Measure.real_def, volume_univ_restrict_image_any]

/-- Lemma 5.8 for every `j ≥ n`. -/
theorem lemma_5_8_of_le {m n j : ℕ} (S : OMinStructure) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (hj : 1 ≤ j)
    (hbdd : ∀ T : Space m, Bornology.IsBounded (fiber Z T))
    (hdim : ∀ T : Space m, dim S n (fiber Z T) ≤ (j : WithBot ℕ))
    (hjn : n ≤ j) :
    ∃ E : Finset (Fin n) → ℝ, ∀ T : Space m,
      (H n j).real (fiber Z T) ≤
        ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          E I * volume.real (I.restrict '' fiber Z T) := by
  rcases hjn.eq_or_lt with heq | hlt
  · exact lemma_5_8_of_eq S Z hZ hj hbdd hdim heq.symm
  · exact lemma_5_8_of_gt S Z hZ hj hbdd hdim hlt

/-- Lemma 5.8 in ambient dimension at most one, with no extra index hypothesis. -/
theorem lemma_5_8_space_le_one {m n : ℕ} (hn : n ≤ 1) (S : OMinStructure)
    (Z : Set (Space (m + n))) (hZ : S.IsDefinableFamily Z)
    (j : ℕ) (hj : 1 ≤ j)
    (hbdd : ∀ T : Space m, Bornology.IsBounded (fiber Z T))
    (hdim : ∀ T : Space m, dim S n (fiber Z T) ≤ (j : WithBot ℕ)) :
    ∃ E : Finset (Fin n) → ℝ, ∀ T : Space m,
      (H n j).real (fiber Z T) ≤
        ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          E I * volume.real (I.restrict '' fiber Z T) :=
  lemma_5_8_of_le S Z hZ hj hbdd hdim (hn.trans hj)

/-- The remaining, proper-codimension part of Lemma 5.8. -/
def ProperCodimLemma58 (S : OMinStructure) : Prop :=
  ∀ {m n : ℕ} (Z : Set (Space (m + n))), S.IsDefinableFamily Z →
    ∀ (j : ℕ), 1 ≤ j → j < n →
      (∀ T : Space m, Bornology.IsBounded (fiber Z T)) →
      (∀ T : Space m, dim S n (fiber Z T) ≤ (j : WithBot ℕ)) →
      ∃ E : Finset (Fin n) → ℝ, ∀ T : Space m,
        (H n j).real (fiber Z T) ≤
          ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
            E I * volume.real (I.restrict '' fiber Z T)

/-- Proper-codimension Lemma 5.8 implies the full statement. -/
theorem lemma_5_8_of_properCodim {m n : ℕ} (S : OMinStructure)
    (hproper : ProperCodimLemma58 S) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (j : ℕ) (hj : 1 ≤ j)
    (hbdd : ∀ T : Space m, Bornology.IsBounded (fiber Z T))
    (hdim : ∀ T : Space m, dim S n (fiber Z T) ≤ (j : WithBot ℕ)) :
    ∃ E : Finset (Fin n) → ℝ, ∀ T : Space m,
      (H n j).real (fiber Z T) ≤
        ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          E I * volume.real (I.restrict '' fiber Z T) := by
  by_cases hjn : j < n
  · exact hproper Z hZ j hj hjn hbdd hdim
  · exact lemma_5_8_of_le S Z hZ hj hbdd hdim (Nat.le_of_not_gt hjn)

#print axioms univRestrictMeasurableEquiv_apply
#print axioms volume_univ_restrict_image_any
#print axioms lemma_5_8_of_gt
#print axioms lemma_5_8_of_eq
#print axioms lemma_5_8_of_le
#print axioms lemma_5_8_space_le_one
#print axioms lemma_5_8_of_properCodim

end
end CountingOMinimal
