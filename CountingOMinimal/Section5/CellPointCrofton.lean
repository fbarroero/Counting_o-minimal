/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section5.Equation52
import CountingOMinimal.Section5.HigherNullity
import CountingOMinimal.Section5.Lemma58Degenerate

/-!
# §5: Lemma 5.8 from the cell-level point-Crofton upper bound

* `PointCroftonUpperENN j A` — the upper half of Theorem 5.7 in untruncated `ℝ≥0∞` form:
  `H^j(A) ≤ ∑_{|I| = j} ∫⁻ N(π_I|A, y) dy`.  Being an `ℝ≥0∞` inequality it is *stronger* than the
  paper's `(H n j).real` form and it sidesteps the `toReal ⊤ = 0` trap.
* `CellPointCroftonUpperENN S` — **the analytic residual**: that inequality, only for a cell of
  exactly positive proper index `1 ≤ j < n`, with no boundedness, rectifiability or truncation
  hypothesis.
* `pointCroftonUpperENN_definable_of_dim_le` — cells give it for every definable set of dimension
  `≤ j` (adapted cell decomposition, higher nullity for lower-index cells, finite sums);
* `properCodimLemma58_of_cellPointCroftonUpperENN`, `lemma_5_8_of_cellPointCroftonUpperENN` —
  **Lemma 5.8 verbatim, with `E` independent of `T`, from the cell-level statement.**
-/


namespace CountingOMinimal
namespace CroftonFiniteness

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- The untruncated upper point-Crofton inequality in one ambient dimension. -/
def PointCroftonUpperENN {n : ℕ} (j : ℕ) (A : Set (Space n)) : Prop :=
  H n j A ≤ ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
    ∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞)

/-- The analytic residual: the upper inequality only on a cell of exactly the
same positive proper index. There is no rectifiability, boundedness, or
real-truncation hypothesis. -/
def CellPointCroftonUpperENN (S : OMinStructure) : Prop :=
  ∀ {n j : ℕ} {C : Set (Space n)}, IsCell S n C j →
    1 ≤ j → j < n → PointCroftonUpperENN j C

/-- Point multiplicity adds exactly on a disjoint union. -/
lemma fiberCount_union {n : ℕ} {A B : Set (Space n)} (hAB : Disjoint A B)
    (I : Finset (Fin n)) (y : I → ℝ) :
    (fiberCount I (A ∪ B) y : ℝ≥0∞) =
      (fiberCount I A y : ℝ≥0∞) + (fiberCount I B y : ℝ≥0∞) := by
  have hset : (A ∪ B) ∩ {x | I.restrict x = y} =
      (A ∩ {x | I.restrict x = y}) ∪ (B ∩ {x | I.restrict x = y}) := by
    ext x
    simp only [mem_union, mem_inter_iff, mem_setOf_eq]
    tauto
  have hdisj : Disjoint (A ∩ {x | I.restrict x = y}) (B ∩ {x | I.restrict x = y}) :=
    hAB.mono inter_subset_left inter_subset_left
  simp only [fiberCount, hset, Set.encard_union_eq hdisj, ENat.toENNReal_add]

/-- Upper point Crofton assembles over two disjoint sets. -/
lemma pointCroftonUpperENN_union {n j : ℕ} {A B : Set (Space n)}
    (hAB : Disjoint A B) (hA : PointCroftonUpperENN j A)
    (hB : PointCroftonUpperENN j B) : PointCroftonUpperENN j (A ∪ B) := by
  unfold PointCroftonUpperENN at hA hB ⊢
  calc
    H n j (A ∪ B) ≤ H n j A + H n j B := measure_union_le _ _
    _ ≤ (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          ∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞)) +
        ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          ∫⁻ y : I → ℝ, (fiberCount I B y : ℝ≥0∞) := add_le_add hA hB
    _ = ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ((∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞)) +
          ∫⁻ y : I → ℝ, (fiberCount I B y : ℝ≥0∞)) := by
      rw [Finset.sum_add_distrib]
    _ ≤ ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ∫⁻ y : I → ℝ, (fiberCount I (A ∪ B) y : ℝ≥0∞) := by
      apply Finset.sum_le_sum
      intro I _hI
      calc
        (∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞)) +
            ∫⁻ y : I → ℝ, (fiberCount I B y : ℝ≥0∞) ≤
            ∫⁻ y : I → ℝ, ((fiberCount I A y : ℝ≥0∞) +
              (fiberCount I B y : ℝ≥0∞)) := le_lintegral_add _ _
        _ = ∫⁻ y : I → ℝ, (fiberCount I (A ∪ B) y : ℝ≥0∞) := by
          apply lintegral_congr
          intro y
          rw [fiberCount_union hAB]

/-- Upper point Crofton assembles over a finite pairwise-disjoint family. -/
lemma pointCroftonUpperENN_sUnion_finset {n j : ℕ}
    (D : Finset (Set (Space n)))
    (hdisj : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → Disjoint A B)
    (hpiece : ∀ A ∈ D, PointCroftonUpperENN j A) :
    PointCroftonUpperENN j (⋃₀ (D : Set (Set (Space n)))) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [PointCroftonUpperENN]
  | @insert A D hAD ih =>
      have hAunion : Disjoint A (⋃₀ (D : Set (Set (Space n)))) := by
        rw [Set.disjoint_left]
        intro x hxA hx
        obtain ⟨B, hBD, hxB⟩ := hx
        exact Set.disjoint_left.1 (hdisj A (Finset.mem_insert_self A D)
          B (Finset.mem_insert_of_mem hBD) (by intro h; subst B; exact hAD hBD)) hxA hxB
      have hdisj' : ∀ B ∈ D, ∀ C ∈ D, B ≠ C → Disjoint B C := by
        intro B hB C hC hBC
        exact hdisj B (Finset.mem_insert_of_mem hB) C (Finset.mem_insert_of_mem hC) hBC
      have hpiece' : ∀ B ∈ D, PointCroftonUpperENN j B := by
        intro B hB
        exact hpiece B (Finset.mem_insert_of_mem hB)
      rw [Finset.coe_insert, sUnion_insert]
      exact pointCroftonUpperENN_union hAunion
        (hpiece A (Finset.mem_insert_self A D)) (ih hdisj' hpiece')

/-- A definable set of dimension at most a positive proper index `j` satisfies
upper point Crofton if every cell of index exactly `j` does. -/
theorem pointCroftonUpperENN_definable_of_dim_le (S : OMinStructure)
    (hcell : CellPointCroftonUpperENN S) {n j : ℕ} (hn : 0 < n)
    (hj : 1 ≤ j) (hjn : j < n) {A : Set (Space n)} (hA : S.Definable n A)
    (hdim : dim S n A ≤ (j : WithBot ℕ)) : PointCroftonUpperENN j A := by
  classical
  obtain ⟨D, hDcell, hDdisj, hDcover, hDadapted⟩ :=
    theorem36Hypothesis_unconditional (S := S) n hn A hA
  let E : Finset (Set (Space n)) := D.filter (fun C => C ⊆ A)
  have hAE : A = ⋃₀ (E : Set (Set (Space n))) := by
    apply Subset.antisymm
    · intro x hxA
      obtain ⟨C, hCD, hxC⟩ := hDcover x
      have hCA : C ⊆ A := by
        rcases hDadapted C hCD with hCA | hdisj
        · exact hCA
        · exact False.elim (Set.disjoint_left.1 hdisj hxC hxA)
      exact ⟨C, by simp [E, hCD, hCA], hxC⟩
    · intro x hx
      obtain ⟨C, hCE, hxC⟩ := hx
      exact ((Finset.mem_filter.1 hCE).2) hxC
  rw [hAE]
  apply pointCroftonUpperENN_sUnion_finset
  · intro C hCE C' hCE' hne
    exact hDdisj C ((Finset.mem_filter.1 hCE).1)
      C' ((Finset.mem_filter.1 hCE').1) hne
  · intro C hCE
    have hdata : C ∈ D ∧ C ⊆ A := Finset.mem_filter.1 hCE
    obtain ⟨e, hC⟩ := hDcell C hdata.1
    have hej : e ≤ j := by
      exact_mod_cast (le_dim_of_cell hC hdata.2).trans hdim
    by_cases he : e = j
    · subst e
      exact hcell hC hj hjn
    · have hnull : H n j C = 0 :=
        (isJRectifiableModuloNull_cell_all S hC).higher_measure_eq_zero (by omega)
      rw [PointCroftonUpperENN, hnull]
      exact bot_le

/-- Finiteness of one coordinate point-multiplicity integral for bounded
fibres of a definable family. This is the `ℝ≥0∞` bound underlying (5.2). -/
lemma fiberLintegral_ne_top_of_bounded_dim_le (S : OMinStructure)
    {m n : ℕ} (hn : 0 < n) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (I : Finset (Fin n))
    (hbdd : ∀ T : Space m, IsBounded (fiber Z T))
    (hdim : ∀ T : Space m, dim S n (fiber Z T) ≤ (I.card : WithBot ℕ))
    (T : Space m) :
    (∫⁻ y : I → ℝ, (fiberCount I (fiber Z T) y : ℝ≥0∞)) ≠ ⊤ := by
  obtain ⟨M, hM⟩ := lintegral_finsetComponentMultiplicity_le_parameterized S hn Z hZ I
  have hdef : S.Definable n (fiber Z T) := lemma_3_1_vi_proof S hZ T
  have hcomp : (∫⁻ y : Space I.card, finsetComponentMultiplicity (fiber Z T) I y) =
      ∫⁻ y : Space I.card, (fiberCount I (fiber Z T) (restrictReindexEquiv I y) : ℝ≥0∞) := by
    apply lintegral_congr_ae
    exact finsetComponentMultiplicity_eq_fiberCount_ae_of_definable_dim_le
      S hn hdef I (hdim T)
  have hle := hM T
  rw [hcomp] at hle
  rw [← lintegral_fiberCount_eq_reindex (fiber Z T) I,
    ← volume_finsetCoordinateProjection_image I (fiber Z T)] at hle
  have hvol : volume (I.restrict '' fiber Z T) ≠ ⊤ :=
    (volume_restrict_image_lt_top (hbdd T) I).ne
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hvol) hle

#print axioms PointCroftonUpperENN
#print axioms CellPointCroftonUpperENN
#print axioms fiberCount_union
#print axioms pointCroftonUpperENN_union
#print axioms pointCroftonUpperENN_sUnion_finset
#print axioms pointCroftonUpperENN_definable_of_dim_le
#print axioms fiberLintegral_ne_top_of_bounded_dim_le

end
end CroftonFiniteness
end CountingOMinimal


namespace CountingOMinimal
namespace CroftonFiniteness

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- Proper-codimension Lemma 5.8 from upper point Crofton on exact-index cells. -/
theorem properCodimLemma58_of_cellPointCroftonUpperENN (S : OMinStructure)
    (hcell : CellPointCroftonUpperENN S) : ProperCodimLemma58 S := by
  intro m n Z hZ j hj hjn hbdd hdim
  apply lemma_5_8_of_pointCrofton S Z hZ j hj hbdd hdim
  intro T
  have hn : 0 < n := by omega
  have hupper := pointCroftonUpperENN_definable_of_dim_le S hcell hn hj hjn
    (lemma_3_1_vi_proof S hZ T) (hdim T)
  unfold PointCroftonUpperENN at hupper
  let P := Finset.powersetCard j (Finset.univ : Finset (Fin n))
  have hItop (I : Finset (Fin n)) (hI : I ∈ P) :
      (∫⁻ y : I → ℝ, (fiberCount I (fiber Z T) y : ℝ≥0∞)) ≠ ⊤ := by
    have hcard : I.card = j := (Finset.mem_powersetCard.1 hI).2
    apply fiberLintegral_ne_top_of_bounded_dim_le S hn Z hZ I hbdd _ T
    intro U
    rw [hcard]
    exact hdim U
  have htop : (∑ I ∈ P, ∫⁻ y : I → ℝ,
      (fiberCount I (fiber Z T) y : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr hItop
  simp only [Measure.real_def, fiberIntegral]
  calc
    (H n j (fiber Z T)).toReal ≤
        (∑ I ∈ P, ∫⁻ y : I → ℝ,
          (fiberCount I (fiber Z T) y : ℝ≥0∞)).toReal :=
      ENNReal.toReal_mono htop (by simpa only [P] using hupper)
    _ = ∑ I ∈ P, (∫⁻ y : I → ℝ,
        (fiberCount I (fiber Z T) y : ℝ≥0∞)).toReal := by
      rw [ENNReal.toReal_sum]
      exact hItop

/-- **Full Lemma 5.8**, with the same statement and family-independent
constants, from upper point Crofton only on exact-index cells. -/
theorem lemma_5_8_of_cellPointCroftonUpperENN {m n : ℕ} (S : OMinStructure)
    (hcell : CellPointCroftonUpperENN S) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (j : ℕ) (hj : 1 ≤ j)
    (hbdd : ∀ T, Bornology.IsBounded (fiber Z T))
    (hdim : ∀ T, dim S n (fiber Z T) ≤ (j : WithBot ℕ)) :
    ∃ E : Finset (Fin n) → ℝ, ∀ T : Space m, (H n j).real (fiber Z T) ≤
      ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        E I * volume.real (I.restrict '' fiber Z T) :=
  lemma_5_8_of_properCodim S (properCodimLemma58_of_cellPointCroftonUpperENN S hcell)
    Z hZ j hj hbdd hdim

#print axioms properCodimLemma58_of_cellPointCroftonUpperENN
#print axioms lemma_5_8_of_cellPointCroftonUpperENN

end
end CroftonFiniteness
end CountingOMinimal
