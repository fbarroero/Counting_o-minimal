/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# The indicator of the bad locus, and its definability

Follows the argument of `tonysf/lean-OMIN` (v4.30.0-rc1); the Lean code was written for this
repository: see `NOTICE`.
-/
import CountingOMinimal.Section3.GoodLocusDensity.Assembly

open Set Function
open Classical
open scoped Topology

namespace CountingOMinimal
namespace GFD

noncomputable section

variable {m : ℕ}
variable {S : OMinStructure}

/-! ## 1. The indicator of "`β x` is a fibre height" -/

/-- `1` on the bad points where `β x` is a fibre height, `0` elsewhere.

This is an `abbrev`, not a `def`: a `noncomputable def` whose body is a classical `if` on a
`β`-dependent proposition makes this module's compiled interface unusable for downstream imports
(lake aborts while generating `.setup.json` for any module importing it).  As an abbreviation it is
a term of the ambient context, so nothing is compiled for it, while every statement below is
unchanged. -/
abbrev chi (A : Set (Space (m + 1))) : Space m → ℝ :=
  (goodHeightSet A ∩ badLocus A).indicator (fun _ => (1 : ℝ))

theorem chi_one_iff {A : Set (Space (m + 1))} {x : Space m} :
    chi A x = 1 ↔ x ∈ goodHeightSet A ∩ badLocus A := by
  by_cases h : x ∈ goodHeightSet A ∩ badLocus A
  · rw [chi, Set.indicator_of_mem h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [chi, Set.indicator_of_notMem h]
    exact ⟨fun h1 => absurd h1 zero_ne_one, fun h1 => absurd h1 h⟩

theorem chi_zero_iff {A : Set (Space (m + 1))} {x : Space m} :
    chi A x = 0 ↔ x ∉ goodHeightSet A ∩ badLocus A := by
  by_cases h : x ∈ goodHeightSet A ∩ badLocus A
  · rw [chi, Set.indicator_of_mem h]
    exact ⟨fun h1 => absurd h1 one_ne_zero, fun h1 => absurd h h1⟩
  · rw [chi, Set.indicator_of_notMem h]
    exact ⟨fun _ => h, fun _ => rfl⟩

theorem chi_val {A : Set (Space (m + 1))} (x : Space m) : chi A x = 0 ∨ chi A x = 1 := by
  by_cases h : x ∈ goodHeightSet A ∩ badLocus A
  · exact Or.inr (chi_one_iff.mpr h)
  · exact Or.inl (chi_zero_iff.mpr h)

/-- On the bad locus, `chi` is the indicator of `β x ∈ A`. -/
theorem chi_eq_one_iff {A : Set (Space (m + 1))} {x : Space m} (hx : x ∈ badLocus A) :
    chi A x = 1 ↔ snocPt x (beta A x) ∈ A := by
  rw [chi_one_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩

/-! ## 2. Definability of `chi` on the bad locus -/

theorem definable_chiGraph (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) :
    S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ badLocus A ∧ chi A (init p) = lastCoord p} := by
  have hbad : S.Definable (m + 1) {p : Space (m + 1) | init p ∈ badLocus A} :=
    S.definable_cons m (definable_badLocus (S := S) (m := m) hA)
  have hE : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ goodHeightSet A ∩ badLocus A} :=
    S.definable_cons m (definable_goodHeightSet (S := S) (m := m) hA)
  have h1 : S.Definable (m + 1) {p : Space (m + 1) | lastCoord p = 1} := by
    have hlt1 : S.Definable (m + 1) {p : Space (m + 1) | lastCoord p < 1} := by
      have h := def_coord_lt_const (S := S) (Fin.last m) (1 : ℝ)
      simpa [lastCoord] using h
    have hlt2 : S.Definable (m + 1) {p : Space (m + 1) | 1 < lastCoord p} := by
      have h := definable_lt_coord_const (S := S) (1 : ℝ) (Fin.last m)
      simpa [lastCoord] using h
    have hset : {p : Space (m + 1) | lastCoord p = 1}
        = ({p : Space (m + 1) | lastCoord p < 1})ᶜ ∩
          ({p : Space (m + 1) | 1 < lastCoord p})ᶜ := by
      ext p
      simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, not_lt]
      constructor
      · intro h; constructor <;> linarith
      · rintro ⟨h1, h2⟩; linarith
    rw [hset]
    exact lemma_3_1_i_proof S (S.definable_compl _ hlt1) (S.definable_compl _ hlt2)
  have h0 : S.Definable (m + 1) {p : Space (m + 1) | lastCoord p = 0} := by
    have hlt1 : S.Definable (m + 1) {p : Space (m + 1) | lastCoord p < 0} := by
      have h := def_coord_lt_const (S := S) (Fin.last m) (0 : ℝ)
      simpa [lastCoord] using h
    have hlt2 : S.Definable (m + 1) {p : Space (m + 1) | 0 < lastCoord p} := by
      have h := definable_lt_coord_const (S := S) (0 : ℝ) (Fin.last m)
      simpa [lastCoord] using h
    have hset : {p : Space (m + 1) | lastCoord p = 0}
        = ({p : Space (m + 1) | lastCoord p < 0})ᶜ ∩
          ({p : Space (m + 1) | 0 < lastCoord p})ᶜ := by
      ext p
      simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, not_lt]
      constructor
      · intro h; constructor <;> linarith
      · rintro ⟨h1, h2⟩; linarith
    rw [hset]
    exact lemma_3_1_i_proof S (S.definable_compl _ hlt1) (S.definable_compl _ hlt2)
  have hpos : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ goodHeightSet A ∩ badLocus A ∧ lastCoord p = 1} :=
    lemma_3_1_i_proof S hE h1
  have hneg : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ badLocus A ∧ init p ∉ goodHeightSet A ∩ badLocus A ∧ lastCoord p = 0} := by
    convert lemma_3_1_i_proof S (lemma_3_1_i_proof S hbad (S.definable_compl _ hE)) h0 using 1
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
    tauto
  have hunion : S.Definable (m + 1)
      ({p : Space (m + 1) | init p ∈ goodHeightSet A ∩ badLocus A ∧ lastCoord p = 1} ∪
        {p : Space (m + 1) |
          init p ∈ badLocus A ∧ init p ∉ goodHeightSet A ∩ badLocus A ∧ lastCoord p = 0}) :=
    S.definable_union _ hpos hneg
  convert hunion using 1
  ext p
  constructor
  · rintro ⟨hbad_p, hchi⟩
    rcases chi_val (A := A) (init p) with h0' | h1'
    · exact Or.inr ⟨hbad_p, chi_zero_iff.mp h0', by rw [← hchi]; exact h0'⟩
    · exact Or.inl ⟨chi_one_iff.mp h1', by rw [← hchi]; exact h1'⟩
  · rintro (⟨hmem, h1'⟩ | ⟨hbad_p, hnotmem, h0'⟩)
    · refine ⟨hmem.2, ?_⟩
      rw [chi_one_iff.mpr hmem, h1']
    · refine ⟨hbad_p, ?_⟩
      rw [chi_zero_iff.mpr hnotmem, h0']

theorem dRealOn_chi (S : OMinStructure) {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A) :
    DRealOn S m (badLocus A) (chi A) :=
  definable_chiGraph (S := S) (m := m) hA

end
end GFD
end CountingOMinimal
