/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section6.DimImageFull
import CountingOMinimal.Section6.CellMeasureReduction
import CountingOMinimal.Section6.Proposition

/-!
# §6: the dimension input is discharged — the orthogonal residual, and Lemma 6.2 / Proposition 6.1

`DimImageLowerBoundPos` is proved (`Section6/DimImageFull.lean`), and
`orthogonalDimensionReflection_of_dimImageLowerBoundPos` turns it into the §6 dimension residual.

* `orthogonalDimensionReflection` — `OrthogonalDimensionReflection S n j` for **every** `n`, `j`,
  unconditionally;
* `lemma_6_2_of_lemma58` — Lemma 6.2 (bounded fibres) from Lemma 5.8 and the finiteness residual;
* `proposition_6_1_of_lemma58` — Proposition 6.1 from Lemma 5.8 and the finiteness residual;
* `proposition_6_1_of_lemma58_and_graphFinite` — Proposition 6.1 from Lemma 5.8 and §5's graph
  finiteness case `(G)` alone.

So **§6's input list is now two statements**: Lemma 5.8 and the finiteness residual (equivalently
`(G)`).
-/

namespace CountingOMinimal

open MeasureTheory Set Function
open scoped ENNReal

noncomputable section

/-- The §6 orthogonal dimension residual, unconditionally. -/
theorem orthogonalDimensionReflection (S : OMinStructure) (n j : ℕ) :
    OrthogonalDimensionReflection S n j :=
  orthogonalDimensionReflection_of_dimImageLowerBoundPos S (dimImageLowerBoundPos S) n j

/-- **Lemma 6.2 (bounded fibres)**, from Lemma 5.8 and the finiteness residual. -/
theorem lemma_6_2_of_lemma58
    (S : OMinStructure) (m n j : ℕ) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (hb : BoundedFibers Z)
    (hj : 1 ≤ j) (hjn : j ≤ n - 1)
    (h58 : ∀ {p q : ℕ} (W : Set (Space (p + q))), S.IsDefinableFamily W →
      ∀ (k : ℕ), 1 ≤ k → (∀ T : Space p, Bornology.IsBounded (fiber W T)) →
      (∀ T : Space p, dim S q (fiber W T) ≤ (k : WithBot ℕ)) →
      ∃ E : Finset (Fin q) → ℝ, ∀ T : Space p,
        (H q k).real (fiber W T) ≤
          ∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin q)),
            E I * volume.real (I.restrict '' fiber W T))
    (hH : BoundedDefinableHFinite S) :
    ∃ Z' : Set (Space (n * n + m + n)),
      S.Definable (n * n + m + n) Z' ∧
      (∀ (φ : End n) (T : Space m), dim S n (fiber Z' (pair φ T)) ≤ (j : WithBot ℕ)) ∧
      (∀ (φ : End n) (T : Space m), fiber Z' (pair φ T) ⊆ fiber Z T) ∧
      (∀ T : Space m, V' n (fiber Z T) j ≤ orthSupH Z' j T) :=
  lemma_6_2_bounded S m n j Z hZ hb hj hjn (orthogonalDimensionReflection S n j) h58 hH

/-- **Proposition 6.1**, from Lemma 5.8 and the finiteness residual. -/
theorem proposition_6_1_of_lemma58'
    (S : OMinStructure) (m n j : ℕ) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (hb : BoundedFibers Z) (hjn : j ≤ n - 1)
    (h58 : ∀ {p q : ℕ} (W : Set (Space (p + q))), S.IsDefinableFamily W →
      ∀ (k : ℕ), 1 ≤ k → (∀ T : Space p, Bornology.IsBounded (fiber W T)) →
      (∀ T : Space p, dim S q (fiber W T) ≤ (k : WithBot ℕ)) →
      ∃ E : Finset (Fin q) → ℝ, ∀ T : Space p,
        (H q k).real (fiber W T) ≤
          ∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin q)),
            E I * volume.real (I.restrict '' fiber W T))
    (hH : BoundedDefinableHFinite S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T : Space m,
      V' n (closure (fiber Z T)) j ≤ B * V n (fiber Z T) j :=
  proposition_6_1_of_lemma58 S m n j Z hZ hb hjn (orthogonalDimensionReflection S n j) h58 hH

/-- **Proposition 6.1 from Lemma 5.8 and §5's graph finiteness case `(G)` alone.** -/
theorem proposition_6_1_of_lemma58_and_graphFinite
    (S : OMinStructure) (m n j : ℕ) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (hb : BoundedFibers Z) (hjn : j ≤ n - 1)
    (h58 : ∀ {p q : ℕ} (W : Set (Space (p + q))), S.IsDefinableFamily W →
      ∀ (k : ℕ), 1 ≤ k → (∀ T : Space p, Bornology.IsBounded (fiber W T)) →
      (∀ T : Space p, dim S q (fiber W T) ≤ (k : WithBot ℕ)) →
      ∃ E : Finset (Fin q) → ℝ, ∀ T : Space p,
        (H q k).real (fiber W T) ≤
          ∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin q)),
            E I * volume.real (I.restrict '' fiber W T))
    (hG : ∀ d, BoundedGraphMeasureFiniteAt S d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T : Space m,
      V' n (closure (fiber Z T)) j ≤ B * V n (fiber Z T) j :=
  proposition_6_1_of_lemma58' S m n j Z hZ hb hjn h58
    (boundedDefinableHFinite_of_graphMeasureFinite S hG)

end

end CountingOMinimal

#print axioms CountingOMinimal.orthogonalDimensionReflection
#print axioms CountingOMinimal.lemma_6_2_of_lemma58
#print axioms CountingOMinimal.proposition_6_1_of_lemma58'
#print axioms CountingOMinimal.proposition_6_1_of_lemma58_and_graphFinite
