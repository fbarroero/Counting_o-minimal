/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section6.Bounded
import CountingOMinimal.Section5.FrontierNull
import CountingOMinimal.Section6.OrthogonalReduction
import CountingOMinimal.Section6.CellMeasureReduction

/-!
# Proposition 6.1, in the paper's exact quantifier order, from the two residuals of `Core.lean` and Lemmas 5.8 / 5.4.  It applies `lemma_6_2_bounded` to the closure family `clFamily Z` (whose

fibres are closures of bounded sets) and then `Reduction.lean`'s estimate.
-/

namespace CountingOMinimal

open MeasureTheory Set Function
open scoped ENNReal

noncomputable section

/-- **Proposition 6.1 from the named residuals.**  Apply the bounded Lemma 6.2
to the fibre-wise closure family, then use the explicit Lemma 5.8 and the
equality assertion of Lemma 5.4. -/
theorem proposition_6_1_of_dim_iso
    (S : OMinStructure) (m n j : ℕ) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (hb : BoundedFibers Z) (hjn : j ≤ n - 1)
    (h_iso : OrthogonalDimensionReflection S n j)
    (h58 : ∀ {p q : ℕ} (W : Set (Space (p + q))), S.IsDefinableFamily W →
      ∀ (k : ℕ), 1 ≤ k → (∀ T : Space p, Bornology.IsBounded (fiber W T)) →
      (∀ T : Space p, dim S q (fiber W T) ≤ (k : WithBot ℕ)) →
      ∃ E : Finset (Fin q) → ℝ, ∀ T : Space p,
        (H q k).real (fiber W T) ≤
          ∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin q)),
            E I * volume.real (I.restrict '' fiber W T))
    (h54 : ∀ T : Space m, V n (fiber Z T) j = V n (closure (fiber Z T)) j)
    (hH : BoundedDefinableHFinite S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T : Space m,
      V' n (closure (fiber Z T)) j ≤ B * V n (fiber Z T) j := by
  by_cases hj0 : j = 0
  · subst j
    exact ⟨1, zero_le_one, fun T => by simp [V, V']⟩
  · have hj : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
    have hbcl : BoundedFibers (clFamily Z) := by
      intro T
      rw [prop61_fiber_clFamily]
      exact (hb T).closure
    exact proposition_6_1_positive_of_closure_data S m n j Z hb hj
      (lemma_6_2_bounded S m n j (clFamily Z) (definable_clFamily S hZ)
        hbcl hj hjn h_iso h58 hH) h58 h54

/-- **Proposition 6.1 with Lemma 5.4 discharged.**  `lemma_5_4_closure`
(`Section5/FrontierNull.lean`) is the equality clause of Lemma 5.4, so the Lemma 5.4 hypothesis of
`proposition_6_1_of_dim_iso` is no longer an input: what remains is Lemma 5.8 and the two §6
residuals. -/
theorem proposition_6_1_of_lemma58
    (S : OMinStructure) (m n j : ℕ) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (hb : BoundedFibers Z) (hjn : j ≤ n - 1)
    (h_iso : OrthogonalDimensionReflection S n j)
    (h58 : ∀ {p q : ℕ} (W : Set (Space (p + q))), S.IsDefinableFamily W →
      ∀ (k : ℕ), 1 ≤ k → (∀ T : Space p, Bornology.IsBounded (fiber W T)) →
      (∀ T : Space p, dim S q (fiber W T) ≤ (k : WithBot ℕ)) →
      ∃ E : Finset (Fin q) → ℝ, ∀ T : Space p,
        (H q k).real (fiber W T) ≤
          ∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin q)),
            E I * volume.real (I.restrict '' fiber W T))
    (hH : BoundedDefinableHFinite S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T : Space m,
      V' n (closure (fiber Z T)) j ≤ B * V n (fiber Z T) j := by
  by_cases hj0 : j = 0
  · subst j
    exact ⟨1, zero_le_one, fun T => by simp [V, V']⟩
  · have hj : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
    exact proposition_6_1_of_dim_iso S m n j Z hZ hb hjn h_iso h58
      (fun T => (lemma_5_4_closure S hZ hb hj hjn).2 T) hH

/-- **Proposition 6.1 from the three remaining inputs**, in the form the rest of the campaign
targets: Lemma 5.8, the positive-target cell-image lower bound `DimImageLowerBoundPos` (which gives
the orthogonal residual), and §5's graph/band finiteness package `BoundedGraphBandMeasureFinite`
(which gives `BoundedDefinableHFinite`).  Each of the three is a statement about geometry alone. -/
theorem proposition_6_1_of_inputs
    (S : OMinStructure) (m n j : ℕ) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (hb : BoundedFibers Z) (hjn : j ≤ n - 1)
    (h_dim : DimImageLowerBoundPos S)
    (h58 : ∀ {p q : ℕ} (W : Set (Space (p + q))), S.IsDefinableFamily W →
      ∀ (k : ℕ), 1 ≤ k → (∀ T : Space p, Bornology.IsBounded (fiber W T)) →
      (∀ T : Space p, dim S q (fiber W T) ≤ (k : WithBot ℕ)) →
      ∃ E : Finset (Fin q) → ℝ, ∀ T : Space p,
        (H q k).real (fiber W T) ≤
          ∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin q)),
            E I * volume.real (I.restrict '' fiber W T))
    (hGB : BoundedGraphBandMeasureFinite S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T : Space m,
      V' n (closure (fiber Z T)) j ≤ B * V n (fiber Z T) j :=
  proposition_6_1_of_lemma58 S m n j Z hZ hb hjn
    (orthogonalDimensionReflection_of_dimImageLowerBoundPos S h_dim n j) h58
    (boundedDefinableHFinite_of_graphBand S hGB)

end

end CountingOMinimal

#print axioms CountingOMinimal.proposition_6_1_of_inputs


#print axioms CountingOMinimal.proposition_6_1_of_dim_iso
#print axioms CountingOMinimal.proposition_6_1_of_lemma58
