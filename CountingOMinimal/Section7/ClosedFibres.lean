/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section7.Bound
import CountingOMinimal.Section2.Chain
import CountingOMinimal.Section4
import CountingOMinimal.Section6

/-!
# Theorem 1.3 for compact fibres

Lemma 4.1 controls all linear images of the fibres. Proposition 6.1 gives a
projection bound for each dimension. Taking a common nonnegative upper bound
for this finite set lets us use `Statement.exists_section2_bound` once for the whole family.
-/

noncomputable section

open MeasureTheory Set

namespace CountingOMinimal

variable {m n : ℕ}

/-- Proposition 6.1 with a single constant for all dimensions in the error term. -/
theorem exists_uniform_projection_bound (S : OMinStructure)
    {Z : Set (Space (m + n))} (hZ : S.IsDefinableFamily Z) (hb : BoundedFibers Z) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (T : Space m) (j : ℕ), j < n →
      V' n (closure (fiber Z T)) j ≤ B * V n (fiber Z T) j := by
  choose b _ hb' using fun j : Fin n =>
    proposition_6_1 S m n j.val Z hZ hb (Nat.le_sub_one_of_lt j.isLt)
  -- Bounding the range also covers the empty index type when n = 0.
  obtain ⟨B, hB, hle⟩ := (bddAbove_iff_exists_ge 0).mp (finite_range b).bddAbove
  refine ⟨B, hB, fun T j hj => ?_⟩
  exact (hb' ⟨j, hj⟩ T).trans
    (mul_le_mul_of_nonneg_right (hle (b ⟨j, hj⟩) ⟨⟨j, hj⟩, rfl⟩) (V_nonneg _ _))

/-- The compact case of §7, including zero-dimensional spaces. -/
theorem exists_countingBound_compact (S : OMinStructure)
    (Z : Set (Space (m + n))) (hZ : S.IsDefinableFamily Z)
    (hc : ∀ T : Space m, IsCompact (fiber Z T)) :
    ∃ c : ℝ, 0 ≤ c ∧ HasCountingBound Z c := by
  obtain ⟨M, hM⟩ := Statement.lemma_4_1 S Z hZ
  obtain ⟨B, hB, hproj⟩ := exists_uniform_projection_bound S hZ (fun T => (hc T).isBounded)
  obtain ⟨C, hC, bound⟩ := Statement.exists_section2_bound n M B hB
  refine ⟨C, hC, fun Λ T => ?_⟩
  obtain ⟨b, hb, hCass⟩ := Statement.exists_cassels_basis Λ
  apply bound (fiber Z T) Λ b hb hCass (hc T) (hM T b.equivFun.toLinearMap)
  simpa only [(hc T).isClosed.closure_eq] using hproj T

set_option linter.unusedVariables false in
/-- The closed and bounded formulation used in the paper. -/
theorem theorem_1_3_closed_fibres_ominimal (hm : 0 < m) (hn : 0 < n)
    (S : OMinStructure) (Z : Set (Space (m + n))) (hZ : S.IsDefinableFamily Z)
    (hbdd : BoundedFibers Z) (hcl : ∀ T : Space m, closure (fiber Z T) = fiber Z T) :
    ∃ c : ℝ, ∀ (Λ : Lattice n) (T : Space m),
      |(Λ.count (fiber Z T) : ℝ) - volume.real (fiber Z T) / Λ.covol| ≤
        c * mainSum Λ (fiber Z T) := by
  obtain ⟨c, _, h⟩ := exists_countingBound_compact S Z hZ fun T =>
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨closure_eq_iff_isClosed.mp (hcl T), hbdd T⟩
  exact ⟨c, h⟩

end CountingOMinimal
