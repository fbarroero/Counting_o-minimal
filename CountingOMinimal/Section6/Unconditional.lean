/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section5.GeneralCrofton
import CountingOMinimal.Section6.FinitenessResolved

/-!
# §6: Lemma 6.2 and Proposition 6.1, unconditionally

Every input of §6 is now a theorem:

* the **dimension** residual, from `DimImageLowerBoundPos` (`Section6/OrthogonalResolved.lean`);
* the **finiteness** residual, from Proposition 5.6 (`Section6/FinitenessResolved.lean`);
* **Lemma 5.8**, the coordinate Crofton inequality (`Section5/GeneralCrofton.lean`).

So the two numbered items of §6 follow with no hypotheses at all; `Section6.lean` imports this module
and states them without `sorry`.
-/

namespace CountingOMinimal

open MeasureTheory Set Function
open scoped ENNReal

noncomputable section

/-- **Lemma 6.2** (Barroero–Widmer), unconditionally: there is a definable `Z'` with (6.1), (6.2) and
(6.3). -/
theorem lemma_6_2_unconditional
    (S : OMinStructure) (m n j : ℕ) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (hb : BoundedFibers Z) (hj : 1 ≤ j) (hjn : j ≤ n - 1) :
    ∃ Z' : Set (Space (n * n + m + n)),
      S.Definable (n * n + m + n) Z' ∧
      (∀ (φ : End n) (T : Space m), dim S n (fiber Z' (pair φ T)) ≤ (j : WithBot ℕ)) ∧
      (∀ (φ : End n) (T : Space m), fiber Z' (pair φ T) ⊆ fiber Z T) ∧
      (∀ T : Space m, V' n (fiber Z T) j ≤ orthSupH Z' j T) :=
  lemma_6_2_of_lemma58_only S m n j Z hZ hb hj hjn (fun {_p _q} W hW k hk hb hd => GeneralCrofton.lemma_5_8_unconditional S W hW k hk hb hd)

/-- **Proposition 6.1** (Barroero–Widmer), unconditionally: a constant `B_Z`, uniform in `T`, with
`V'_j(cl Z_T) ≤ B_Z · V_j(Z_T)`. -/
theorem proposition_6_1_unconditional
    (S : OMinStructure) (m n j : ℕ) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (hb : BoundedFibers Z) (hjn : j ≤ n - 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T : Space m,
      V' n (closure (fiber Z T)) j ≤ B * V n (fiber Z T) j :=
  proposition_6_1_of_lemma58_only S m n j Z hZ hb hjn (fun {_p _q} W hW k hk hb hd => GeneralCrofton.lemma_5_8_unconditional S W hW k hk hb hd)

end

end CountingOMinimal

#print axioms CountingOMinimal.lemma_6_2_unconditional
#print axioms CountingOMinimal.proposition_6_1_unconditional
