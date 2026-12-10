/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: Lemma 5.8, unconditionally

Lemma 5.8 of Barroero–Widmer: a definable family with bounded fibres of dimension at most `j ≥ 1`
satisfies `H^j(Z_T) ≤ ∑_{|I| = j} E_I · Vol_j(π_I Z_T)` with constants `E_I` independent of the
parameter `T`.

This module composes the two halves that met here: the corrected upper half of Federer 3.2.27 for
measurable rectifiable sets with the sharp constant `1` (`Section5/FedererSharp.lean`), Proposition 5.6
(`MaximalRank.proposition_5_6_unconditional`), and equation (5.2) (`eq_5_2_proved`), through
`CroftonFiniteness.lemma_5_8_of_pointCroftonUpperENNConst`.

* `lemma_5_8_unconditional` — the paper's Lemma 5.8, with no hypothesis beyond definability,
  boundedness of the fibres and the dimension bound.
-/
import CountingOMinimal.Section5.FedererSharp
import CountingOMinimal.Section5.FedererCrofton

namespace CountingOMinimal
namespace CroftonFiniteness

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- **Lemma 5.8 of the paper**, unconditionally: for a definable family with bounded fibres of
dimension at most `j ≥ 1` there are constants `E_I`, independent of the parameter, with
`H^j(Z_T) ≤ ∑_{|I| = j} E_I · Vol_j(π_I Z_T)` for every `T`. -/
theorem lemma_5_8_unconditional {m n : ℕ} (S : OMinStructure) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (j : ℕ) (hj : 1 ≤ j)
    (hbdd : ∀ T : Space m, Bornology.IsBounded (fiber Z T))
    (hdim : ∀ T : Space m, dim S n (fiber Z T) ≤ (j : WithBot ℕ)) :
    ∃ E : Finset (Fin n) → ℝ, ∀ T : Space m, (H n j).real (fiber Z T) ≤
      ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        E I * volume.real (I.restrict '' fiber Z T) := by
  obtain ⟨C, _hC0, hCtop, hC⟩ :=
    CountingOMinimal.Federer.measurable_rectifiable_pointCroftonUpperENN_one
  exact lemma_5_8_of_pointCroftonUpperENNConst C hCtop
    (fun hj hjn A hA hrect => hC hj hjn hA hrect) S Z hZ j hj hbdd hdim

#print axioms lemma_5_8_unconditional

end
end CroftonFiniteness
end CountingOMinimal
