/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import Mathlib
import CountingOMinimal.Davenport.Defs
import CountingOMinimal.Basic
import CountingOMinimal.Section5Sets

/-!
# An independent audit of Proposition 5.2

`Section5Sets.lean`'s `proposition_5_2` is proved in `Section5/DimH.lean` through
`H_cell_ne_zero` and `le_dimH_of_H_ne_zero`.  This file is an independent audit of that theorem: it

* reproduces the four conjuncts verbatim, with both boundedness guards and both index side
  conditions;
* proves the lower bound `(d : ℝ≥0∞) ≤ dimH A` by a **different route**: `dim A = d` supplies a
  `d`-cell `C ⊆ A` (`exists_isCell_subset_of_dim_eq`), such a cell has an injective coordinate
  projection onto an *open* subset of `Space d` (`exists_open_coordinate_projection`), so the image
  has nonempty interior and `dimH = d` (`Real.dimH_of_nonempty_interior`), and the projection is
  1-Lipschitz, so `dimH (π C) ≤ dimH C ≤ dimH A`;
* machine-checks the exact interfaces of the two inputs the landed proof relies on —
  `CroftonFiniteness.isJRectifiableModuloNull_definable_of_dim_le` (no boundedness hypothesis) and
  `boundedDefinableHFinite_unconditional` (definability, boundedness and `dim A ≤ d` only).

Provenance: swarm `smxg9uxjw`, member m7 (`Proposition52Audit.lean`); recompiled and checked by the
coordinator.  Axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace CountingOMinimal

open MeasureTheory MeasureTheory.Measure Set Function
open scoped ENNReal NNReal Topology MeasureTheory

noncomputable section

/-! ## Machine-checked interface audit -/

/-- The modulo-null rectification input needs only positive ambient dimension,
definability, and `dim A ≤ d`; in particular it needs no boundedness hypothesis. -/
theorem rectification_input_signature_audit (S : OMinStructure) {n d : ℕ}
    (hn : 0 < n) {A : Set (Space n)} (hdef : S.IsDefinable n A)
    (hdim : dim S n A ≤ (d : WithBot ℕ)) : IsJRectifiableModuloNull A d :=
  CroftonFiniteness.isJRectifiableModuloNull_definable_of_dim_le S hn hdef hdim

/-- The bounded finiteness input has exactly the paper's hypotheses: definability,
boundedness, and `dim A ≤ d`.  No positivity or exact-dimension premise occurs. -/
theorem bounded_finiteness_input_signature_audit (S : OMinStructure) {n d : ℕ}
    (A : Set (Space n)) (hdef : S.IsDefinable n A) (hbdd : Bornology.IsBounded A)
    (hdim : dim S n A ≤ (d : WithBot ℕ)) : H n d A ≠ ⊤ :=
  boundedDefinableHFinite_unconditional S A hdef hbdd hdim

#check @CroftonFiniteness.isJRectifiableModuloNull_definable_of_dim_le
#check @boundedDefinableHFinite_unconditional
#print axioms CroftonFiniteness.isJRectifiableModuloNull_definable_of_dim_le
#print axioms boundedDefinableHFinite_unconditional

/-! ## Independent lower bound: open coordinate charts -/

/-- A coordinate selection is 1-Lipschitz for the supremum metrics on the two
coordinate spaces. -/
theorem lipschitz_coordMap_audit {n d : ℕ} (I : Fin d → Fin n) :
    LipschitzWith 1 (coordMap I : Space n → Space d) := by
  apply LipschitzWith.mk_one
  intro x y
  rw [dist_pi_le_iff dist_nonneg]
  intro i
  exact dist_le_pi_dist x y (I i)

/-- The lower half of `dim = dimH`, proved independently of the landed proof's
`H_cell_ne_zero`/`le_dimH_of_H_ne_zero` route.

The dimension equation supplies a contained `d`-cell.  Such a cell has an
injective coordinate projection onto an open subset of `Space d`.  Its image
has positive `d`-volume and nonempty interior, hence Hausdorff dimension `d`.
The projection is 1-Lipschitz, and inclusion in `A` finishes the argument. -/
theorem dimH_lower_coordinate_projection_audit (S : OMinStructure) {n d : ℕ}
    {A : Set (Space n)} (hdim : dim S n A = (d : WithBot ℕ)) :
    (d : ℝ≥0∞) ≤ dimH A := by
  obtain ⟨C, hC, hCA⟩ := exists_isCell_subset_of_dim_eq S hdim
  obtain ⟨I, U, hI, hU, himage, _hinj⟩ := exists_open_coordinate_projection S hC
  have hUne : U.Nonempty := by
    rw [← himage]
    exact hC.nonempty.image (coordMap I)
  have _hpositive : 0 < volume (coordMap I '' C) := by
    rw [himage]
    exact hU.measure_pos volume hUne
  have hinterior : (interior (coordMap I '' C)).Nonempty := by
    rw [himage, hU.interior_eq]
    exact hUne
  have hprojection_dim : dimH (coordMap I '' C) = (d : ℝ≥0∞) := by
    simpa using Real.dimH_of_nonempty_interior hinterior
  calc
    (d : ℝ≥0∞) = dimH (coordMap I '' C) := hprojection_dim.symm
    _ ≤ dimH C := (lipschitz_coordMap_audit I).dimH_image_le C
    _ ≤ dimH A := dimH_mono hCA

/-! ## Verbatim four-conjunct paper statement -/

/-- Paper Proposition 5.2, with the statement-layer conjunctions reproduced
verbatim.  The upper dimension bound is the already audited modulo-null route;
the lower dimension bound is the new coordinate-projection proof above.

The boundedness guards on measurability and finiteness, the side conditions
`d ≤ j → j ≤ n` and `d < j → j ≤ n`, and strict finiteness `H n d A < ⊤`
are all exactly as in `Section5Sets.lean`. -/
theorem proposition_5_2_independent_audit (S : OMinStructure) {n : ℕ} {A : Set (Space n)}
    (hne : A.Nonempty) (hdef : S.IsDefinable n A) {d : ℕ}
    (hdim : dim S n A = (d : WithBot ℕ)) :
    dimH A = (d : ℝ≥0∞) ∧
      (Bornology.IsBounded A → ∀ j : ℕ, d ≤ j → j ≤ n → HausdorffMeasurable j A) ∧
      (Bornology.IsBounded A → H n d A < ⊤) ∧
      (∀ j : ℕ, d < j → j ≤ n → H n j A = 0) := by
  refine ⟨le_antisymm (dimH_le_of_definable_dim_eq S hdef hdim)
    (dimH_lower_coordinate_projection_audit S hdim), ?_, ?_, ?_⟩
  · intro _hbdd j _hdj _hjn B
    exact measure_inter_add_sdiff B (S.measurableSet_of_definable hdef)
  · intro hbdd
    exact lt_top_iff_ne_top.mpr
      (bounded_finiteness_input_signature_audit S A hdef hbdd (le_of_eq hdim))
  · intro j hdj hjn
    apply H_eq_zero_of_dim_lt S hdef (by omega) hjn
    rw [hdim]
    exact_mod_cast hdj

#print axioms rectification_input_signature_audit
#print axioms bounded_finiteness_input_signature_audit
#print axioms lipschitz_coordMap_audit
#print axioms dimH_lower_coordinate_projection_audit
#print axioms proposition_5_2_independent_audit

end
end CountingOMinimal
