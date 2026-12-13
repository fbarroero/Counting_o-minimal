/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section3.DimCell

/-!
# §3: `DimImageLowerBound` is false as declared — the target dimension must be positive

`Section3/DimCell.lean` states the missing half of Lemma 3.8 (iv) as

  `DimImageLowerBound S = ∀ {n k} (C) (e), IsCell S n C e → ∀ (g : Space n → Space k),
     S.IsDefinableOn C g → InjOn g C → (e : WithBot ℕ) ≤ dim S k (g '' C)`

with **no** hypothesis on the target dimension `k`.  That literal form is false: there are no
cells in `Space 0`, so `dim S 0 A = ⊥` for every `A`, while a point of `Space 1` is a cell of
index `0` that maps definably and injectively to `Space 0`.

* `dimImageLowerBound_false` — `¬ DimImageLowerBound S`, for every o-minimal structure.

This is the same `0 < k` convention that `lemma_3_8_iv` itself needs
(`Section3/DimCell.lean`'s `lemma_3_8_iv_false`): the paper's Lemma 3.8 is stated for positive
dimensions.  The usable form of the cell-image lower bound therefore has to carry `0 < k`; the
consumers in the tree either already assume it (`lemma_3_8_iv_of_dimImageLowerBound` takes
`hk : 0 < k`) or only need a positive target dimension.
-/

open Set Function

namespace CountingOMinimal

noncomputable section

/-- The nondegenerate unit interval, as a `Space 1` cell of index one. -/
def unitIntervalCell : Set (Space 1) :=
  {x | (0 : EReal) < (x 0 : EReal) ∧ (x 0 : EReal) < (1 : EReal)}

theorem isCell_unitIntervalCell (S : OMinStructure) : IsCell S 1 unitIntervalCell 1 := by
  exact IsCell.interval 0 1 (by norm_num)

/-- The graph over a subset of `Space 1` of the unique map to `Space 0`
is the subset itself. -/
theorem graphOnSet_toSpaceZero_eq {A : Set (Space 1)} :
    graphOnSet toSpaceZero A = A := by
  ext p
  constructor
  · intro hp
    exact hp.1
  · intro hp
    refine ⟨hp, Subsingleton.elim _ _⟩

theorem isDefinableOn_toSpaceZero_of_definable {S : OMinStructure}
    {A : Set (Space 1)} (hA : S.Definable 1 A) :
    S.IsDefinableOn A toSpaceZero := by
  show S.Definable (1 + 0) (graphOnSet toSpaceZero A)
  rw [graphOnSet_toSpaceZero_eq]
  exact hA

theorem dimImageLowerBound_false (S : OMinStructure) : ¬ DimImageLowerBound S := by
  intro h
  let C : Set (Space 1) := {x | x 0 = 0}
  have hC : IsCell S 1 C 0 := IsCell.point 0
  have hg : S.IsDefinableOn C toSpaceZero := isDefinableOn_toSpaceZero S
  have hinj : InjOn toSpaceZero C := bijOn_toSpaceZero.injOn
  have hbound := h C 0 hC toSpaceZero hg hinj
  rw [dim_space_zero] at hbound
  norm_num at hbound

end
end CountingOMinimal

#print axioms CountingOMinimal.dimImageLowerBound_false
