/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section6.OrthogonalLowDim

/-!
# §6/§3: the cell-image lower bound at low index and in ambient dimension one

`DimImageLowerBoundPos` (the positive-target "cells cannot be compressed" statement) holds
outright in these cases, for every source dimension and every positive target dimension:

* `dimImageLowerBoundPos_index_one` — cells of index `1`: if the image had dimension `0` it would be
  finite, hence so would the cell (injectivity), contradicting index `1`;
* `dimImageLowerBoundPos_index_le_one` — indices `≤ 1` (index `0` is
  `dimImageLowerBoundPos_index_zero` of `Section3/DimImagePos.lean`);
* `dimImageLowerBoundPos_source_one` — every index in source ambient dimension `1` (where the index
  is at most one), `dimImageLowerBoundPos_source_zero` — vacuously, since `Space 0` has no cells.
* Reusable: `finite_of_not_one_le_dim`.

Still open: index `≥ 2` in source dimension `≥ 2`.
-/

namespace CountingOMinimal

open Set Function

noncomputable section

/-- A definable set of dimension `< 1` in a positive-dimensional space is finite.
This is the contrapositive form of `finite_of_dim_le_zero` used below. -/
theorem finite_of_not_one_le_dim (S : OMinStructure) {k : ℕ} (hk : 0 < k)
    {A : Set (Space k)} (hA : S.Definable k A)
    (hdim : ¬ (1 : WithBot ℕ) ≤ dim S k A) : A.Finite := by
  apply finite_of_dim_le_zero S hk hA
  change dim S k A ≤ ((0 : ℕ) : WithBot ℕ)
  rw [dim_le_iff]
  intro C e hC hCA
  by_contra he
  have he' : 1 ≤ e := by omega
  apply hdim
  have he'' : (1 : WithBot ℕ) ≤ (e : WithBot ℕ) := by exact_mod_cast he'
  exact he''.trans (le_dim_of_cell hC hCA)

/-- **Cell images cannot be compressed below dimension one.**
This is the index-one case of `DimImageLowerBoundPos`, in every source ambient
dimension and every positive target dimension. -/
theorem dimImageLowerBoundPos_index_one (S : OMinStructure) {n k : ℕ}
    (hk : 0 < k) (C : Set (Space n)) (hC : IsCell S n C 1)
    (g : Space n → Space k) (hg : S.IsDefinableOn C g) (hinj : InjOn g C) :
    (1 : WithBot ℕ) ≤ dim S k (g '' C) := by
  by_contra hdim
  have himageDef : S.Definable k (g '' C) := (lemma_3_8_i_proof S hg).2
  have himageFinite : (g '' C).Finite := finite_of_not_one_le_dim S hk himageDef hdim
  have hCfinite : C.Finite := Set.Finite.of_finite_image himageFinite hinj
  have hcontra : 1 = 0 := IsCell.index_eq_zero_of_finite S hC hCfinite
  omega

/-- The corrected positive-target cell-image lower bound for indices at most one. -/
theorem dimImageLowerBoundPos_index_le_one (S : OMinStructure) {n k : ℕ}
    (hk : 0 < k) (C : Set (Space n)) (e : ℕ) (he : e ≤ 1) (hC : IsCell S n C e)
    (g : Space n → Space k) (hg : S.IsDefinableOn C g) (hinj : InjOn g C) :
    (e : WithBot ℕ) ≤ dim S k (g '' C) := by
  have he' : e = 0 ∨ e = 1 := by omega
  rcases he' with rfl | rfl
  · exact dimImageLowerBoundPos_index_zero S hk C hC g hg hinj
  · exact dimImageLowerBoundPos_index_one S hk C hC g hg hinj

/-- Target B for an arbitrary cell in `Space 0` (vacuously: there are no such cells). -/
theorem dimImageLowerBoundPos_source_zero (S : OMinStructure) {k : ℕ}
    (hk : 0 < k) (C : Set (Space 0)) (e : ℕ) (hC : IsCell S 0 C e)
    (g : Space 0 → Space k) (hg : S.IsDefinableOn C g) (hinj : InjOn g C) :
    (e : WithBot ℕ) ≤ dim S k (g '' C) :=
  (isCell_zero_false (S := S) hC).elim

/-- **Full Target B in source ambient dimension one**, for every cell index. -/
theorem dimImageLowerBoundPos_source_one (S : OMinStructure) {k : ℕ}
    (hk : 0 < k) (C : Set (Space 1)) (e : ℕ) (hC : IsCell S 1 C e)
    (g : Space 1 → Space k) (hg : S.IsDefinableOn C g) (hinj : InjOn g C) :
    (e : WithBot ℕ) ≤ dim S k (g '' C) :=
  dimImageLowerBoundPos_index_le_one S hk C e (IsCell.index_le hC) hC g hg hinj

end
end CountingOMinimal

#print axioms CountingOMinimal.finite_of_not_one_le_dim
#print axioms CountingOMinimal.dimImageLowerBoundPos_index_one
#print axioms CountingOMinimal.dimImageLowerBoundPos_index_le_one
#print axioms CountingOMinimal.dimImageLowerBoundPos_source_zero
#print axioms CountingOMinimal.dimImageLowerBoundPos_source_one
