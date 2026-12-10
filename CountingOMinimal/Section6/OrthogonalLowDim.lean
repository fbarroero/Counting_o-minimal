/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section6.OrthogonalReduction
import CountingOMinimal.Section3.CellFibre
import CountingOMinimal.Section3.CR.Main
import CountingOMinimal.Section3.ChartFree
import CountingOMinimal.Section5.Reduction

/-!
# §6: the orthogonal dimension residual — unconditional base cases

The residual `OrthogonalDimensionReflection S n j` (dimension is not lost when a set is moved by an
orthogonal map) is unconditional in these cases, with **no** restriction on the set `A`:

* `orthogonalDimensionReflection_zero_index` — every ambient dimension, `j = 0`: the orthogonal
  image of a cell is definable, so `dim ≤ 0` makes it finite, and injectivity reflects finiteness
  back to the cell, forcing its index to be `0`;
* `orthogonalDimensionReflection_pred` — every ambient dimension, `j = n - 1`: a full-index cell is
  open, an orthogonal map is an open map, and a nonempty definable open set has full dimension;
* `orthogonalDimensionReflection_of_dim_le` — `n ≤ j`, where `dim ≤ n ≤ j` is `dim_le_rank`;
* hence `orthogonalDimensionReflection_two` and `orthogonalDimensionReflection_ambient_le_two`:
  the residual holds in every ambient dimension `n ≤ 2`, for every `j`.

Reusable: `IsCell.index_eq_zero_of_finite`, `finite_of_dim_le_zero` (a definable set of dimension
`≤ 0` is finite, via the unconditional cell decomposition), `dim_of_isOpen_definable` (a nonempty
definable open set has full dimension) and `isOpen_endApply_image`.

The first case not covered is `n = 3`, `j = 1`.
-/

open Set Function

namespace CountingOMinimal

noncomputable section

/-!
# Elementary boundary cases of orthogonal dimension reflection

This file proves the exact §6 residual at `j = 0`, at `j = n - 1`, and when
`n ≤ j`, without any definability assumption on the ambient set.  In particular
it proves the residual in every ambient dimension at most two.  The first case
not covered is `n = 3`, `j = 1`.

The zero-dimensional argument decomposes the definable image of each cell, not
the arbitrary ambient set.  The codimension-one argument uses that full-index
cells are open and that orthogonal maps are homeomorphisms.
-/

/-- A cell contained in a finite set has index zero. -/
theorem IsCell.index_eq_zero_of_finite (S : OMinStructure) {n d : ℕ}
    {C : Set (Space n)} (hC : IsCell S n C d) (hfin : C.Finite) : d = 0 := by
  induction hC with
  | point r => rfl
  | interval a b hab =>
      exfalso
      have himg : (fun x : Space 1 => x 0) ''
          {x : Space 1 | a < (x 0 : EReal) ∧ (x 0 : EReal) < b} =
          {t : ℝ | a < (t : EReal) ∧ (t : EReal) < b} := by
        ext t
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact hx
        · intro ht
          exact ⟨fun _ => t, ht, rfl⟩
      have hfin' := hfin.image (fun x : Space 1 => x 0)
      rw [himg] at hfin'
      exact infinite_fiber_EReal hab hfin'
  | graph hX hf hd ih =>
      apply ih
      have himage := hfin.image (init : Space (_ + 1) → Space _)
      rwa [init_image_graph] at himage
  | @ivl m X dX f g hX hf hg hfd hgd hfg ih =>
      exfalso
      obtain ⟨x, hx⟩ := IsCell.nonempty hX
      apply fiber_ivl_infinite hx hfg
      have hsub : (fun u : Space 1 => pair x u) '' fiber (ivlSet X f g) x ⊆
          ivlSet X f g := by
        rintro p ⟨u, hu, rfl⟩
        exact hu
      have himageFinite : ((fun u : Space 1 => pair x u) ''
          fiber (ivlSet X f g) x).Finite := hfin.subset hsub
      apply Set.Finite.of_finite_image himageFinite
      intro u hu v hv huv
      have hs : snd (m := m) (n := 1) (pair x u) = snd (m := m) (n := 1) (pair x v) :=
        congrArg (snd (m := m) (n := 1)) huv
      simpa only [snd_pair] using hs

/-- A definable set of dimension at most zero is finite. -/
theorem finite_of_dim_le_zero (S : OMinStructure) {n : ℕ} (hn : 0 < n)
    {A : Set (Space n)} (hA : S.Definable n A) (hdim : dim S n A ≤ (0 : WithBot ℕ)) :
    A.Finite := by
  classical
  obtain ⟨D, hcell, hdisj, hcov, hpart⟩ :=
    cellDecomposition_pos_unconditional (S := S) n hn A hA
  let D' := D.filter (fun C => C ⊆ A)
  have hD'finite : (D' : Set (Set (Space n))).Finite := D'.finite_toSet
  have hCfinite : ∀ C ∈ (D' : Set (Set (Space n))), C.Finite := by
    intro C hCD'
    change C ∈ D' at hCD'
    obtain ⟨hCD, hCA⟩ := Finset.mem_filter.mp hCD'
    obtain ⟨d, hC⟩ := hcell C hCD
    have hdle : (d : WithBot ℕ) ≤ (0 : WithBot ℕ) :=
      (le_dim_of_cell hC hCA).trans hdim
    have hd0 : d = 0 := by
      have : d ≤ 0 := by exact_mod_cast hdle
      omega
    have hC0 : IsCell S n C 0 := by rwa [← hd0]
    exact (IsCell.subsingleton_of_index_zero hC0).finite
  have hUnion : (⋃ C ∈ (D' : Set (Set (Space n))), C).Finite :=
    hD'finite.biUnion hCfinite
  apply hUnion.subset
  intro x hxA
  obtain ⟨C, hCD, hxC⟩ := hcov x
  have hCA : C ⊆ A := by
    rcases hpart C hCD with h | h
    · exact h
    · exact absurd hxA (Set.disjoint_left.mp h hxC)
  have hCD' : C ∈ D' := Finset.mem_filter.mpr ⟨hCD, hCA⟩
  exact mem_iUnion.mpr ⟨C, mem_iUnion.mpr ⟨hCD', hxC⟩⟩

/-- Every nonempty definable open set has full ambient dimension. -/
theorem dim_of_isOpen_definable (S : OMinStructure) {n : ℕ} (hn : 0 < n)
    {A : Set (Space n)} (hA : S.Definable n A) (hopen : IsOpen A) (hne : A.Nonempty) :
    dim S n A = (n : WithBot ℕ) := by
  classical
  obtain ⟨D, hcell, hdisj, hcov, hpart⟩ :=
    cellDecomposition_pos_unconditional (S := S) n hn A hA
  obtain ⟨x, hxA, C, hCD, hxC, d, hC, hdn, hCopen⟩ :=
    exists_mem_open_of_fullCellSet S D hcell hcov hopen hne
  have hCA : C ⊆ A := by
    rcases hpart C hCD with h | h
    · exact h
    · exact absurd hxA (Set.disjoint_left.mp h hxC)
  apply le_antisymm (dim_le_rank n A)
  simpa only [hdn] using (le_dim_of_cell hC hCA)

/-- Matrix-vector multiplication is continuous on the finite product space. -/
theorem continuous_matrix_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun x : Space n => M.mulVec x) := by
  apply continuous_pi
  intro i
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

/-- An orthogonal matrix action is an open map. -/
theorem isOpen_endApply_image {n : ℕ} {φ : End n} (hφ : φ ∈ orthogonalGroup n)
    {A : Set (Space n)} (hopen : IsOpen A) : IsOpen (endApply φ '' A) := by
  have hcont : Continuous (fun x : Space n => (toMatrix φ).transpose.mulVec x) :=
    continuous_matrix_mulVec _
  have hset : endApply φ '' A = (fun x : Space n => (toMatrix φ).transpose.mulVec x) ⁻¹' A := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change (toMatrix φ).transpose.mulVec (endApply φ x) ∈ A
      have heq : (toMatrix φ).transpose.mulVec (endApply φ x) = x := by
        apply injective_endApply_of_mem_orthogonalGroup hφ
        exact endApply_transpose_rightInverse hφ (endApply φ x)
      rwa [heq]
    · intro hy
      exact ⟨(toMatrix φ).transpose.mulVec y, hy, endApply_transpose_rightInverse hφ y⟩
  rw [hset]
  exact hopen.preimage hcont

/-- The exact orthogonal dimension-reflection residual at target dimension zero,
in every ambient dimension and for arbitrary (not necessarily definable) `A`. -/
theorem orthogonalDimensionReflection_zero_index (S : OMinStructure) (n : ℕ) :
    OrthogonalDimensionReflection S n 0 := by
  intro A φ hφ hdim
  rw [dim_le_iff]
  intro C e hC hCA
  have hn : 0 < n := by
    by_contra hn
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    exact isCell_zero_false (S := S) hC
  have hCdefOn : S.IsDefinableOn C (endApply φ) :=
    lemma_3_8_ii_proof S (isDefinableOn_endApply S φ) (IsCell.nonempty hC)
      (IsCell.definable S hC) (Set.subset_univ C)
  have himageDef : S.Definable n (endApply φ '' C) :=
    (lemma_3_8_i_proof S hCdefOn).2
  have himageDim : dim S n (endApply φ '' C) ≤ (0 : WithBot ℕ) :=
    (dim_mono (image_mono hCA)).trans hdim
  have himageFinite : (endApply φ '' C).Finite :=
    finite_of_dim_le_zero S hn himageDef himageDim
  have hCfinite : C.Finite := Set.Finite.of_finite_image himageFinite
    (injective_endApply_of_mem_orthogonalGroup hφ).injOn
  have he0 : e = 0 := IsCell.index_eq_zero_of_finite S hC hCfinite
  omega

/-- Reflection holds one step below the top dimension: a full-index cell is open,
hence so is its orthogonal image, which therefore has full dimension. -/
theorem orthogonalDimensionReflection_pred (S : OMinStructure) (n : ℕ) :
    OrthogonalDimensionReflection S n (n - 1) := by
  intro A φ hφ hdim
  rw [dim_le_iff]
  intro C e hC hCA
  have heBound : e ≤ n := IsCell.index_le hC
  by_contra he
  have hen : e = n := by omega
  have hn : 0 < n := by omega
  have hCopen : IsOpen C := (isCell_isOpen_iff S hC).mpr hen
  have himageOpen : IsOpen (endApply φ '' C) := isOpen_endApply_image hφ hCopen
  have hCdefOn : S.IsDefinableOn C (endApply φ) :=
    lemma_3_8_ii_proof S (isDefinableOn_endApply S φ) (IsCell.nonempty hC)
      (IsCell.definable S hC) (Set.subset_univ C)
  have himageDef : S.Definable n (endApply φ '' C) :=
    (lemma_3_8_i_proof S hCdefOn).2
  have himageDimOpen : dim S n (endApply φ '' C) = (n : WithBot ℕ) :=
    dim_of_isOpen_definable S hn himageDef himageOpen ((IsCell.nonempty hC).image _)
  have himageDim : dim S n (endApply φ '' C) ≤ ((n - 1 : ℕ) : WithBot ℕ) :=
    (dim_mono (image_mono hCA)).trans hdim
  rw [himageDimOpen] at himageDim
  have hnle : n ≤ n - 1 := by exact_mod_cast himageDim
  omega

/-- The residual is also immediate when the ambient dimension is at most `j`. -/
theorem orthogonalDimensionReflection_of_dim_le (S : OMinStructure) {n j : ℕ}
    (hnj : n ≤ j) : OrthogonalDimensionReflection S n j := by
  intro A φ hφ hdim
  exact (dim_le_rank n A).trans (by exact_mod_cast hnj)

/-- The full residual in ambient dimension two. -/
theorem orthogonalDimensionReflection_two (S : OMinStructure) (j : ℕ) :
    OrthogonalDimensionReflection S 2 j := by
  rcases lt_or_ge j 2 with hj | hj
  · have hj01 : j = 0 ∨ j = 1 := by omega
    rcases hj01 with rfl | rfl
    · exact orthogonalDimensionReflection_zero_index S 2
    · simpa using orthogonalDimensionReflection_pred S 2
  · exact orthogonalDimensionReflection_of_dim_le S hj

/-- The exact residual in every ambient dimension at most two. -/
theorem orthogonalDimensionReflection_ambient_le_two (S : OMinStructure) {n : ℕ}
    (hn : n ≤ 2) (j : ℕ) : OrthogonalDimensionReflection S n j := by
  have hn012 : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases hn012 with rfl | rfl | rfl
  · exact orthogonalDimensionReflection_of_dim_le S (Nat.zero_le j)
  · by_cases hj : j = 0
    · subst j
      exact orthogonalDimensionReflection_zero_index S 1
    · exact orthogonalDimensionReflection_of_dim_le S (Nat.one_le_iff_ne_zero.mpr hj)
  · exact orthogonalDimensionReflection_two S j

end
end CountingOMinimal

#print axioms CountingOMinimal.IsCell.index_eq_zero_of_finite
#print axioms CountingOMinimal.finite_of_dim_le_zero
#print axioms CountingOMinimal.dim_of_isOpen_definable
#print axioms CountingOMinimal.orthogonalDimensionReflection_zero_index
#print axioms CountingOMinimal.orthogonalDimensionReflection_pred
#print axioms CountingOMinimal.orthogonalDimensionReflection_of_dim_le
#print axioms CountingOMinimal.orthogonalDimensionReflection_two
#print axioms CountingOMinimal.orthogonalDimensionReflection_ambient_le_two
