/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section3.DimCell


/-!
# §3: the positive-target cell-image lower bound

`DimImageLowerBound` (`Section3/DimCell.lean`) omits the paper's convention that the target
dimension be positive, and is false as declared (`Extras/Counterexamples/Section3/DimImageRefutation.lean`).  This file
states the corrected form and its zero-index case:

* `DimImageLowerBoundPos S` — `0 < k` and then the image of an index-`e` cell under a definable
  injection has dimension at least `e`;
* `dimImageLowerBoundPos_index_zero` — the `e = 0` case, which the false `k = 0` boundary hid.

The usable consumers are `lemma_3_8_iv_of_dimImageLowerBound` (which already assumes `0 < k`) and
`Section6/OrthogonalReduction.lean`'s
`orthogonalDimensionReflection_of_dimImageLowerBoundPos`.
-/

namespace CountingOMinimal

open Set Function

noncomputable section

def DimImageLowerBoundPos (S : OMinStructure) : Prop :=
  ∀ {n k : ℕ}, 0 < k → ∀ (C : Set (Space n)) (e : ℕ), IsCell S n C e →
    ∀ (g : Space n → Space k), S.IsDefinableOn C g → InjOn g C →
      (e : WithBot ℕ) ≤ dim S k (g '' C)

/-- The zero-index case of the corrected cell-image statement. -/
theorem dimImageLowerBoundPos_index_zero (S : OMinStructure) {n k : ℕ}
    (hk : 0 < k) (C : Set (Space n)) (hC : IsCell S n C 0)
    (g : Space n → Space k) (_hg : S.IsDefinableOn C g) (_hinj : InjOn g C) :
    (0 : WithBot ℕ) ≤ dim S k (g '' C) := by
  obtain ⟨x, hx⟩ := IsCell.nonempty hC
  have hsingleton : IsCell S k ({g x} : Set (Space k)) 0 :=
    IsCell.singleton (g x) hk
  apply le_dim_of_cell hsingleton
  intro y hy
  rw [mem_singleton_iff] at hy
  subst y
  exact ⟨x, hx, rfl⟩

end
end CountingOMinimal

#print axioms CountingOMinimal.dimImageLowerBoundPos_index_zero
