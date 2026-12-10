/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import Mathlib
import CountingOMinimal.Davenport.Defs
import CountingOMinimal.Basic
import CountingOMinimal.Section5.Equation52
import CountingOMinimal.Section6.OrthogonalMeasure
import CountingOMinimal.Section6.FinitenessResolved

/-!
# §5 of Barroero--Widmer: Proposition 5.2 (`dim = Hausdorff dimension`)

`proposition_5_2_unconditional` is the paper's Proposition 5.2 verbatim: for a nonempty definable
`A ⊆ ℝⁿ` of o-minimal dimension `d`,

* the Hausdorff dimension of `A` is `d`;
* if `A` is bounded it is `j`-Hausdorff measurable for every `j ≥ d`, and `H^d(A) < ⊤`;
* `H^j(A) = 0` for every `j > d`.

The two dimension bounds are the content.  `dimH A ≤ d`: `A` is `d`-rectifiable modulo null sets
(`CroftonFiniteness.isJRectifiableModuloNull_definable_of_dim_le`), the rectifying pieces are
bounded so `dimH ≤ d` on each by the finiteness of `H^d`, and `dimH` is countably stable.
`d ≤ dimH A`: `dim A = d` forces a `d`-cell inside `A` (`exists_isCell_subset_of_dim_eq`, by
contradiction from `dim_le_of_cells`), a cell of index `d` has `H^d ≠ 0` (`H_cell_ne_zero`), and a
nonzero `d`-dimensional Hausdorff measure gives `d ≤ dimH` (`le_dimH_of_hausdorffMeasure_ne_zero`,
transported along `WithLp.toLp`, which is the identity map between the sup-normed coordinate space
and its `L²` copy, both carrying the same `dimH`).  The measurability conjunct needs only that
definable sets are measurable, and the vanishing conjunct is `H_eq_zero_of_dim_lt`.

Provenance: swarm `smxg9uxjw`, member m5; verified and recompiled by the coordinator.
(`Section5/DimH.lean` is the only copy: member m7 submitted a byte-identical file, which is
therefore not an independent proof.)  `HausdorffMeasurable` was moved to `Basic.lean` so that this
file does not import the statement layer.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Set Function
open scoped ENNReal NNReal Topology MeasureTheory

namespace CountingOMinimal

open MeasureTheory MeasureTheory.Measure Set Function
open scoped ENNReal NNReal Topology MeasureTheory

noncomputable section

/-- Hausdorff dimension is unchanged by the identity map from the sup-normed
coordinate space to its Euclidean (`L²`) copy. -/
theorem dimH_toLp_image {n : ℕ} (A : Set (Space n)) :
    dimH (WithLp.toLp 2 '' A : Set (EuclideanSpace ℝ (Fin n))) = dimH A := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  change dimH (e.symm '' A) = dimH A
  exact e.symm.dimH_image A

/-- Nonzero Euclidean exact-dimensional measure gives a lower bound for the
sup-metric Hausdorff dimension. -/
theorem le_dimH_of_H_ne_zero {n d : ℕ} {A : Set (Space n)}
    (hA : H n d A ≠ 0) : (d : ℝ≥0∞) ≤ dimH A := by
  have hnorm : (μH[(d : ℝ)] : Measure (EuclideanSpace ℝ (Fin n)))
      (WithLp.toLp 2 '' A) ≠ 0 := by
    intro hzero
    apply hA
    rw [H_apply, Measure.euclideanHausdorffMeasure_def, smul_apply, hzero]
    simp
  rw [← dimH_toLp_image A]
  exact le_dimH_of_hausdorffMeasure_ne_zero hnorm

/-- Finite Euclidean exact-dimensional measure gives an upper bound for the
sup-metric Hausdorff dimension. -/
theorem dimH_le_of_H_ne_top {n d : ℕ} {A : Set (Space n)}
    (hA : H n d A ≠ ⊤) : dimH A ≤ (d : ℝ≥0∞) := by
  rw [← dimH_toLp_image A]
  apply dimH_le_of_hausdorffMeasure_ne_top
  intro htop
  apply hA
  rw [H_apply, Measure.euclideanHausdorffMeasure_def, smul_apply,
    ENNReal.smul_def]
  exact ENNReal.mul_eq_top.mpr (Or.inl
    ⟨by exact_mod_cast Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero d, htop⟩)

/-- A set which is `d`-rectifiable modulo null sets has Hausdorff dimension at
most `d`.  Boundedness is unnecessary: the rectifying pieces are bounded, and
countable stability handles their union. -/
theorem dimH_le_of_isJRectifiableModuloNull {n d : ℕ} {A : Set (Space n)}
    (hA : IsJRectifiableModuloNull A d) : dimH A ≤ (d : ℝ≥0∞) := by
  obtain ⟨T, hTc, hTrect, hAT, _hTA⟩ := hA
  have hT : dimH (⋃₀ T) ≤ (d : ℝ≥0∞) := by
    rw [dimH_sUnion hTc]
    exact iSup_le fun B => iSup_le fun hB =>
      dimH_le_of_H_ne_top (hTrect B hB).measure_ne_top
  have hdiff : dimH (A \ ⋃₀ T) ≤ (d : ℝ≥0∞) := by
    apply dimH_le_of_H_ne_top
    simp [hAT]
  have hsub : A ⊆ (A \ ⋃₀ T) ∪ ⋃₀ T := by
    intro x hx
    by_cases hxT : x ∈ ⋃₀ T
    · exact Or.inr hxT
    · exact Or.inl ⟨hx, hxT⟩
  calc
    dimH A ≤ dimH ((A \ ⋃₀ T) ∪ ⋃₀ T) := dimH_mono hsub
    _ = max (dimH (A \ ⋃₀ T)) (dimH (⋃₀ T)) := dimH_union _ _
    _ ≤ (d : ℝ≥0∞) := max_le hdiff hT

/-- Exact dimension `d` in Definition 3.7 forces a `d`-cell inside the set.
If no such cell existed, every contained cell would have smaller index; in the
positive case this bounds `dim` by `d - 1`, and at zero it bounds it by `⊥`. -/
theorem exists_isCell_subset_of_dim_eq (S : OMinStructure) {n d : ℕ}
    {A : Set (Space n)} (hdim : dim S n A = (d : WithBot ℕ)) :
    ∃ C : Set (Space n), IsCell S n C d ∧ C ⊆ A := by
  by_contra hn
  have hnone : ∀ C : Set (Space n), IsCell S n C d → ¬ C ⊆ A := by
    intro C hC hCA
    exact hn ⟨C, hC, hCA⟩
  have hle : ∀ (C : Set (Space n)) (k : ℕ), IsCell S n C k → C ⊆ A → k ≤ d := by
    intro C k hC hCA
    exact (dim_le_iff.mp (le_of_eq hdim)) C k hC hCA
  have hlt : ∀ (C : Set (Space n)) (k : ℕ), IsCell S n C k → C ⊆ A → k < d := by
    intro C k hC hCA
    refine Nat.lt_of_le_of_ne (hle C k hC hCA) ?_
    intro hkd
    subst k
    exact hnone C hC hCA
  cases d with
  | zero =>
      have hbot : dim S n A ≤ (⊥ : WithBot ℕ) := by
        apply dim_le_of_cells
        intro C k hC hCA
        have hk0 : k < 0 := hlt C k hC hCA
        omega
      rw [hdim] at hbot
      simp at hbot
  | succ e =>
      have hprev : dim S n A ≤ (e : WithBot ℕ) := by
        apply dim_le_of_cells
        intro C k hC hCA
        exact_mod_cast Nat.le_of_lt_succ (hlt C k hC hCA)
      rw [hdim] at hprev
      have : e + 1 ≤ e := by exact_mod_cast hprev
      omega

/-- The lower Hausdorff-dimension bound in Proposition 5.2. -/
theorem dimH_ge_of_definable_dim_eq (S : OMinStructure) {n d : ℕ}
    {A : Set (Space n)} (hdim : dim S n A = (d : WithBot ℕ)) :
    (d : ℝ≥0∞) ≤ dimH A := by
  obtain ⟨C, hC, hCA⟩ := exists_isCell_subset_of_dim_eq S hdim
  apply le_dimH_of_H_ne_zero
  intro hzero
  exact H_cell_ne_zero hC (measure_mono_null hCA hzero)

/-- The upper Hausdorff-dimension bound in Proposition 5.2. -/
theorem dimH_le_of_definable_dim_eq (S : OMinStructure) {n d : ℕ}
    {A : Set (Space n)} (hdef : S.IsDefinable n A)
    (hdim : dim S n A = (d : WithBot ℕ)) : dimH A ≤ (d : ℝ≥0∞) := by
  by_cases hn : n = 0
  · subst n
    rw [dim_space_zero] at hdim
    simp at hdim
  · apply dimH_le_of_isJRectifiableModuloNull
    exact CroftonFiniteness.isJRectifiableModuloNull_definable_of_dim_le S
      (Nat.pos_of_ne_zero hn) hdef (le_of_eq hdim)

/-- Proposition 5.2, verbatim apart from the declaration name. -/
theorem proposition_5_2_unconditional (S : OMinStructure) {n : ℕ} {A : Set (Space n)}
    (hne : A.Nonempty) (hdef : S.IsDefinable n A) {d : ℕ}
    (hdim : dim S n A = (d : WithBot ℕ)) :
    dimH A = (d : ℝ≥0∞) ∧
      (Bornology.IsBounded A → ∀ j : ℕ, d ≤ j → j ≤ n → HausdorffMeasurable j A) ∧
      (Bornology.IsBounded A → H n d A < ⊤) ∧
      (∀ j : ℕ, d < j → j ≤ n → H n j A = 0) := by
  refine ⟨le_antisymm (dimH_le_of_definable_dim_eq S hdef hdim)
      (dimH_ge_of_definable_dim_eq S hdim), ?_, ?_, ?_⟩
  · intro _hbdd j _hdj _hjn B
    exact measure_inter_add_sdiff B (S.measurableSet_of_definable hdef)
  · intro hbdd
    exact lt_top_iff_ne_top.mpr
      (boundedDefinableHFinite_unconditional S A hdef hbdd (le_of_eq hdim))
  · intro j hdj hjn
    apply H_eq_zero_of_dim_lt S hdef (by omega) hjn
    rw [hdim]
    exact_mod_cast hdj

end

end CountingOMinimal

#print axioms CountingOMinimal.dimH_toLp_image
#print axioms CountingOMinimal.le_dimH_of_H_ne_zero
#print axioms CountingOMinimal.dimH_le_of_H_ne_top
#print axioms CountingOMinimal.dimH_le_of_isJRectifiableModuloNull
#print axioms CountingOMinimal.exists_isCell_subset_of_dim_eq
#print axioms CountingOMinimal.dimH_ge_of_definable_dim_eq
#print axioms CountingOMinimal.dimH_le_of_definable_dim_eq
#print axioms CountingOMinimal.proposition_5_2_unconditional
