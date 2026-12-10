/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section6.CellMeasureReduction
import CountingOMinimal.Section5.CompleteFinitenessGeneral
import CountingOMinimal.Section6.OrthogonalResolved

/-!
# §6: the finiteness residual is discharged — every bounded `d`-cell has finite `H^d`

`Section5/CompleteFinitenessGeneral.lean`'s `proposition_5_6_unconditional` gives, for every bounded
definable `A` of dimension `d` and every `j` with `d ≤ j ≤ n`, `IsHJRctifiable A j` — and
`IsHJRctifiable` **contains the finiteness clause** `H n j A ≠ ⊤`.

Applying it at `j = d` to a bounded cell of index `d > 0` (whose dimension *is* `d`) gives
`BoundedCellExactMeasureFinite S` unconditionally; the `d = 0` case is a point.  The cell-to-set
assembly of `Section6/CellMeasureReduction.lean` then gives `BoundedDefinableHFinite S`.

Consequences, with the dimension residual already closed (`Section6/OrthogonalResolved.lean`):

* `lemma_6_2_of_lemma58_only` — **Lemma 6.2 (bounded fibres) from Lemma 5.8 alone**;
* `proposition_6_1_of_lemma58_only` — **Proposition 6.1 from Lemma 5.8 alone**.

So §6's input list is **one statement**: Lemma 5.8 (coordinate Crofton), proved at `j = 1`, `j = 2`
and `j ≥ n`, open for `3 ≤ j ≤ n - 2`.
-/

namespace CountingOMinimal

open MeasureTheory Set Function
open scoped ENNReal

noncomputable section

/-- §5's cell measure finiteness, unconditionally: a bounded cell of index `d` has `H^d ≠ ⊤`. -/
theorem boundedCellExactMeasureFinite_unconditional (S : OMinStructure) :
    BoundedCellExactMeasureFinite S := by
  intro n C d hC hbdd
  by_cases hd : d = 0
  · subst hd
    exact hC.isHJRctifiable_zero.measure_ne_top'
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    have hdn : d ≤ n := hC.index_le
    have hdim : dim S n C = (d : WithBot ℕ) := dim_cell hC
    have hrect := MaximalRank.proposition_5_6_unconditional S (IsCell.definable S hC) hbdd hdim d le_rfl hdn
    obtain ⟨T, _, _, _, _, hfin⟩ := hrect
    exact hfin

/-- **§6's finiteness residual, unconditionally.** -/
theorem boundedDefinableHFinite_unconditional (S : OMinStructure) :
    BoundedDefinableHFinite S :=
  boundedDefinableHFinite_of_cellExactMeasureFinite_allC1 S
    (boundedCellExactMeasureFinite_unconditional S)

/-- **Lemma 6.2 (bounded fibres) from Lemma 5.8 alone.** -/
theorem lemma_6_2_of_lemma58_only
    (S : OMinStructure) (m n j : ℕ) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (hb : BoundedFibers Z)
    (hj : 1 ≤ j) (hjn : j ≤ n - 1)
    (h58 : ∀ {p q : ℕ} (W : Set (Space (p + q))), S.IsDefinableFamily W →
      ∀ (k : ℕ), 1 ≤ k → (∀ T : Space p, Bornology.IsBounded (fiber W T)) →
      (∀ T : Space p, dim S q (fiber W T) ≤ (k : WithBot ℕ)) →
      ∃ E : Finset (Fin q) → ℝ, ∀ T : Space p,
        (H q k).real (fiber W T) ≤
          ∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin q)),
            E I * volume.real (I.restrict '' fiber W T)) :
    ∃ Z' : Set (Space (n * n + m + n)),
      S.Definable (n * n + m + n) Z' ∧
      (∀ (φ : End n) (T : Space m), dim S n (fiber Z' (pair φ T)) ≤ (j : WithBot ℕ)) ∧
      (∀ (φ : End n) (T : Space m), fiber Z' (pair φ T) ⊆ fiber Z T) ∧
      (∀ T : Space m, V' n (fiber Z T) j ≤ orthSupH Z' j T) :=
  lemma_6_2_of_lemma58 S m n j Z hZ hb hj hjn h58 (boundedDefinableHFinite_unconditional S)

/-- **Proposition 6.1 from Lemma 5.8 alone.** -/
theorem proposition_6_1_of_lemma58_only
    (S : OMinStructure) (m n j : ℕ) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (hb : BoundedFibers Z) (hjn : j ≤ n - 1)
    (h58 : ∀ {p q : ℕ} (W : Set (Space (p + q))), S.IsDefinableFamily W →
      ∀ (k : ℕ), 1 ≤ k → (∀ T : Space p, Bornology.IsBounded (fiber W T)) →
      (∀ T : Space p, dim S q (fiber W T) ≤ (k : WithBot ℕ)) →
      ∃ E : Finset (Fin q) → ℝ, ∀ T : Space p,
        (H q k).real (fiber W T) ≤
          ∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin q)),
            E I * volume.real (I.restrict '' fiber W T)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T : Space m,
      V' n (closure (fiber Z T)) j ≤ B * V n (fiber Z T) j :=
  proposition_6_1_of_lemma58' S m n j Z hZ hb hjn h58
    (boundedDefinableHFinite_unconditional S)

end

end CountingOMinimal

#print axioms CountingOMinimal.boundedCellExactMeasureFinite_unconditional
#print axioms CountingOMinimal.boundedDefinableHFinite_unconditional
#print axioms CountingOMinimal.lemma_6_2_of_lemma58_only
#print axioms CountingOMinimal.proposition_6_1_of_lemma58_only
