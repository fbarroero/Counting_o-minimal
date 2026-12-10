/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section5.GeneralCrofton

/-!
# §5: an independent statement-and-axiom audit of the general coordinate Crofton proof

The load-bearing theorem of §6 is `Section5/GeneralCrofton.lean`'s `lemma_5_8_unconditional`.  This
module audited it the way `Section2/Minkowski.audit.md` audited Minkowski II: restate the verbatim
statement, recompile from a module that imports only the proof (not the `sorry`-ed statement files
`Section5Area.lean`/`Section5Sets.lean`), and print the axioms.

* `lemma_5_8_all_j_audited` — Lemma 5.8, verbatim, for every `j`, constants independent of `T`;
* `lemma_5_8_intermediate_j_audited` — the formerly open range `3 ≤ j ≤ n - 2`, exactly.

Both print `[propext, Classical.choice, Quot.sound]`, so the proof of the coordinate Crofton
inequality — hence §6 — rests on no unproved statement.
-/

namespace CountingOMinimal

open MeasureTheory Set
open scoped ENNReal

/-- Lemma 5.8, verbatim, for every `j`.  The constants do not depend on `T`. -/
theorem lemma_5_8_all_j_audited {m n : ℕ} (S : OMinStructure)
    (Z : Set (Space (m + n))) (hZ : S.IsDefinableFamily Z)
    (j : ℕ) (hj : 1 ≤ j) (hbdd : ∀ T : Space m, Bornology.IsBounded (fiber Z T))
    (hdim : ∀ T : Space m, dim S n (fiber Z T) ≤ (j : WithBot ℕ)) :
    ∃ E : Finset (Fin n) → ℝ, ∀ T : Space m,
      (H n j).real (fiber Z T) ≤
        ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          E I * volume.real (I.restrict '' fiber Z T) :=
  GeneralCrofton.lemma_5_8_unconditional S Z hZ j hj hbdd hdim

/-- The exact dimensional case left open before the general proof. -/
theorem lemma_5_8_intermediate_j_audited {m n : ℕ} (S : OMinStructure)
    (Z : Set (Space (m + n))) (hZ : S.IsDefinableFamily Z)
    (j : ℕ) (hj : 3 ≤ j) (_hjn : j ≤ n - 2)
    (hbdd : ∀ T : Space m, Bornology.IsBounded (fiber Z T))
    (hdim : ∀ T : Space m, dim S n (fiber Z T) ≤ (j : WithBot ℕ)) :
    ∃ E : Finset (Fin n) → ℝ, ∀ T : Space m,
      (H n j).real (fiber Z T) ≤
        ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          E I * volume.real (I.restrict '' fiber Z T) :=
  GeneralCrofton.lemma_5_8_unconditional S Z hZ j (by omega) hbdd hdim

#print axioms CountingOMinimal.lemma_5_8_all_j_audited
#print axioms CountingOMinimal.lemma_5_8_intermediate_j_audited

end CountingOMinimal
