/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section6.Geometry
import CountingOMinimal.Section3.Lemma315
import CountingOMinimal.Section6.Defs

/-!
# Proposition 6.1 from Lemma 6.2, Lemma 5.8 (the `E_I`) and the equality half of Lemma 5.4.

This is the paper's §6 argument after Lemma 6.2: bound `orthSupH` termwise by Lemma 5.8 and then
by `V_j` of the enclosing fibre, with the constant `B = ∑_I max (E_I, 0)`, chosen before `T`;
`j = 0` is handled separately.
-/

namespace CountingOMinimal

open MeasureTheory Set Function
open scoped ENNReal NNReal

noncomputable section

/-- The fibres of `clFamily` are literally the pointwise closures. -/
theorem prop61_fiber_clFamily {m n : ℕ} (Z : Set (Space (m + n))) (T : Space m) :
    fiber (clFamily Z) T = closure (fiber Z T) := by
  ext x
  simp [fiber, clFamily]

/-- Nonnegativity of the Davenport projection sum, including the convention at `j = 0`. -/
theorem prop61_V_nonneg (n j : ℕ) (D : Set (Space n)) : 0 ≤ V n D j := by
  unfold V Davenport.projVolume
  split_ifs
  · exact zero_le_one
  · positivity

/-- Every summand in `Davenport.projVolume` is bounded by the whole sum. -/
theorem prop61_coordinateVolume_le_V {n j : ℕ} (hj : j ≠ 0)
    {I : Finset (Fin n)} (hI : I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)))
    (D : Set (Space n)) : volume.real (I.restrict '' D) ≤ V n D j := by
  rw [V, if_neg hj, Davenport.projVolume]
  exact Finset.single_le_sum (fun J _ => measureReal_nonneg) hI

/-- Coordinate restriction is `1`-Lipschitz for the product (supremum) metrics. -/
theorem prop61_restrict_lipschitz {n : ℕ} (I : Finset (Fin n)) :
    LipschitzWith 1 (I.restrict : Space n → (I → ℝ)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [NNReal.coe_one, one_mul]
  rw [dist_pi_le_iff dist_nonneg]
  intro i
  exact dist_le_pi_dist x y i

/-- Monotonicity of real coordinate-projection volumes, with the finiteness side
condition obtained from boundedness of the larger set. -/
theorem prop61_volumeReal_restrict_mono {n : ℕ} {A B : Set (Space n)}
    (hAB : A ⊆ B) (hB : Bornology.IsBounded B) (I : Finset (Fin n)) :
    volume.real (I.restrict '' A) ≤ volume.real (I.restrict '' B) := by
  have hIb : Bornology.IsBounded (I.restrict '' B) :=
    (prop61_restrict_lipschitz I).isBounded_image hB
  exact measureReal_mono (image_mono hAB) hIb.measure_lt_top.ne

/-- The algebraic estimate which turns Lemma 5.8's constants into one nonnegative
constant multiplying `V`.  Negative constants are harmlessly replaced by zero. -/
theorem prop61_weighted_sum_le {n j : ℕ} (hj : 1 ≤ j) {A B : Set (Space n)}
    (hAB : A ⊆ B) (hB : Bornology.IsBounded B) (E : Finset (Fin n) → ℝ) :
    (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        E I * volume.real (I.restrict '' A)) ≤
      (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), max (E I) 0) *
        V n B j := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun I hI => ?_
  calc
    E I * volume.real (I.restrict '' A)
        ≤ max (E I) 0 * volume.real (I.restrict '' A) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) measureReal_nonneg
    _ ≤ max (E I) 0 * volume.real (I.restrict '' B) :=
      mul_le_mul_of_nonneg_left (prop61_volumeReal_restrict_mono hAB hB I)
        (le_max_right _ _)
    _ ≤ max (E I) 0 * V n B j :=
      mul_le_mul_of_nonneg_left
        (prop61_coordinateVolume_le_V (Nat.ne_of_gt hj) hI B) (le_max_right _ _)

/-- The positive-dimensional part of Proposition 6.1, starting with the conclusion
of Lemma 6.2 for the fibre-wise closure family.  Lemma 5.8 and the equality part of
Lemma 5.4 are explicit arguments. -/
theorem proposition_6_1_positive_of_closure_data
    (S : OMinStructure) (m n j : ℕ) (Z : Set (Space (m + n)))
    (hb : BoundedFibers Z) (hj : 1 ≤ j)
    (h62 : ∃ Z' : Set (Space (n * n + m + n)),
      S.Definable (n * n + m + n) Z' ∧
      (∀ (φ : End n) (T : Space m), dim S n (fiber Z' (pair φ T)) ≤ (j : WithBot ℕ)) ∧
      (∀ (φ : End n) (T : Space m), fiber Z' (pair φ T) ⊆ fiber (clFamily Z) T) ∧
      (∀ T : Space m, V' n (fiber (clFamily Z) T) j ≤ orthSupH Z' j T))
    (h58 : ∀ {p q : ℕ} (W : Set (Space (p + q))), S.IsDefinableFamily W →
      ∀ (k : ℕ), 1 ≤ k → (∀ T : Space p, Bornology.IsBounded (fiber W T)) →
      (∀ T : Space p, dim S q (fiber W T) ≤ (k : WithBot ℕ)) →
      ∃ E : Finset (Fin q) → ℝ, ∀ T : Space p,
        (H q k).real (fiber W T) ≤
          ∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin q)),
            E I * volume.real (I.restrict '' fiber W T))
    (h54 : ∀ T : Space m, V n (fiber Z T) j = V n (closure (fiber Z T)) j) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T : Space m,
      V' n (closure (fiber Z T)) j ≤ B * V n (fiber Z T) j := by
  obtain ⟨Z', hZ'def, hdim, hsub, h63⟩ := h62
  have hb' : ∀ q : Space (n * n + m), Bornology.IsBounded (fiber Z' q) := by
    intro q
    rw [← pair_fst_snd (p := q)]
    have hs : fiber Z' (pair (fst q) (snd q)) ⊆ closure (fiber Z (snd q)) := by
      rw [← prop61_fiber_clFamily]
      exact hsub (fst q) (snd q)
    exact (hb (snd q)).closure.subset hs
  have hdim' : ∀ q : Space (n * n + m), dim S n (fiber Z' q) ≤ (j : WithBot ℕ) := by
    intro q
    rw [← pair_fst_snd (p := q)]
    exact hdim (fst q) (snd q)
  obtain ⟨E, hE⟩ := h58 Z' hZ'def j hj hb' hdim'
  let B : ℝ := ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), max (E I) 0
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  refine ⟨B, hB, fun T => ?_⟩
  have h63T : V' n (closure (fiber Z T)) j ≤ orthSupH Z' j T := by
    rw [← prop61_fiber_clFamily]
    exact h63 T
  have hsubT : ∀ φ : End n, fiber Z' (pair φ T) ⊆ closure (fiber Z T) := by
    intro φ
    rw [← prop61_fiber_clFamily]
    exact hsub φ T
  have hsup : orthSupH Z' j T ≤ B * V n (closure (fiber Z T)) j := by
    rw [orthSupH]
    refine Real.sSup_le ?_ (mul_nonneg hB (prop61_V_nonneg n j _))
    rintro t ⟨φ, _hφ, rfl⟩
    exact (hE (pair φ T)).trans
      (prop61_weighted_sum_le hj (hsubT φ) (hb T).closure E)
  exact h63T.trans (hsup.trans_eq (congrArg (B * ·) (h54 T).symm))

/-- Proposition 6.1 with its three external inputs made explicit: Lemma 6.2 for an
arbitrary definable family, Lemma 5.8, and the equality assertion of Lemma 5.4 for `Z`.
No unproved statement-layer theorem is used. -/
theorem proposition_6_1_of_explicit_hypotheses
    (S : OMinStructure) (m n j : ℕ) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (hb : BoundedFibers Z) (hjn : j ≤ n - 1)
    (h62 : ∀ W : Set (Space (m + n)), S.IsDefinableFamily W → 1 ≤ j →
      ∃ Z' : Set (Space (n * n + m + n)),
        S.Definable (n * n + m + n) Z' ∧
        (∀ (φ : End n) (T : Space m), dim S n (fiber Z' (pair φ T)) ≤ (j : WithBot ℕ)) ∧
        (∀ (φ : End n) (T : Space m), fiber Z' (pair φ T) ⊆ fiber W T) ∧
        (∀ T : Space m, V' n (fiber W T) j ≤ orthSupH Z' j T))
    (h58 : ∀ {p q : ℕ} (W : Set (Space (p + q))), S.IsDefinableFamily W →
      ∀ (k : ℕ), 1 ≤ k → (∀ T : Space p, Bornology.IsBounded (fiber W T)) →
      (∀ T : Space p, dim S q (fiber W T) ≤ (k : WithBot ℕ)) →
      ∃ E : Finset (Fin q) → ℝ, ∀ T : Space p,
        (H q k).real (fiber W T) ≤
          ∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin q)),
            E I * volume.real (I.restrict '' fiber W T))
    (h54 : ∀ T : Space m, V n (fiber Z T) j = V n (closure (fiber Z T)) j) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T : Space m,
      V' n (closure (fiber Z T)) j ≤ B * V n (fiber Z T) j := by
  by_cases hj0 : j = 0
  · subst j
    refine ⟨1, zero_le_one, fun T => ?_⟩
    simp [V, V']
  · exact proposition_6_1_positive_of_closure_data S m n j Z hb
      (Nat.one_le_iff_ne_zero.mpr hj0) (h62 (clFamily Z) (definable_clFamily S hZ)
        (Nat.one_le_iff_ne_zero.mpr hj0)) h58 h54

end

end CountingOMinimal

#print axioms CountingOMinimal.proposition_6_1_positive_of_closure_data
#print axioms CountingOMinimal.proposition_6_1_of_explicit_hypotheses
