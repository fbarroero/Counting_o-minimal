/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section6.Twisted
import CountingOMinimal.Section3.DimImagePos
import CountingOMinimal.Section6.Core

/-!
# §6: the orthogonal dimension residual, reduced to the cell-image lower bound

`OrthogonalDimensionReflection S n j` (dimension is not lost when a set is moved by an orthogonal
map) is the first of the two residuals named in `Core.lean`.  It is not an independent input:
`Section3/DimCell.lean`'s `DimImageLowerBound S` — "the image of a cell under a definable injection
has dimension at least the index of the cell", the single missing statement of the corrected
Lemma 3.8 (iv) — implies it.

* `orthogonalDimensionReflection_of_dimImageLowerBound` — the reduction, for every `n` and `j`
  (`n = 0` included: `dim_le_iff` is vacuous there);
* `definable_graphOf_endApply`, `isDefinableOn_endApply` — the graph of a fixed matrix action
  `x ↦ toMatrix φ *ᵥ x` is definable in every o-minimal structure, by the explicit polynomial
  equations in `fixedEndPoly`.  This is the only new infrastructure; it is what lets the cell
  formulation be applied to `endApply φ`.

So §6's dimension input is `DimImageLowerBound S`, not a §6-specific isometry statement, and one
proof of that lemma disposes of this residual together with Lemma 3.8 (iv).
-/

open Set Function

namespace CountingOMinimal

noncomputable section

/-- The polynomial equation saying that the `j`-th output coordinate of the
linear map with matrix `toMatrix φ` is correct.  Coordinates are ordered as
`(input, output)`. -/
def fixedEndPoly {n : ℕ} (φ : End n) (j : Fin n) :
    MvPolynomial (Fin (n + n)) ℝ :=
  (∑ i : Fin n, MvPolynomial.C (toMatrix φ j i) *
      MvPolynomial.X (Fin.castAdd n i)) -
    MvPolynomial.X (Fin.natAdd n j)

@[simp] theorem eval_fixedEndPoly {n : ℕ} (φ : End n) (j : Fin n)
    (p : Space (n + n)) :
    MvPolynomial.eval p (fixedEndPoly φ j) = endApply φ (fst p) j - snd p j := by
  simp [fixedEndPoly, endApply, Matrix.mulVec, dotProduct, fst, snd]

/-- The total graph of a fixed matrix action is semialgebraic, hence definable
in every o-minimal structure. -/
theorem definable_graphOf_endApply (S : OMinStructure) {n : ℕ} (φ : End n) :
    S.Definable (n + n) (graphOf (endApply φ)) := by
  have h := definable_biInter S (Finset.univ : Finset (Fin n))
    (fun j => {p : Space (n + n) | MvPolynomial.eval p (fixedEndPoly φ j) = 0})
    (fun j _ => S.semialgebraic _ (IsSemialgebraic.zero (fixedEndPoly φ j)))
  have hset : graphOf (endApply φ) = ⋂ j ∈ (Finset.univ : Finset (Fin n)),
      {p : Space (n + n) | MvPolynomial.eval p (fixedEndPoly φ j) = 0} := by
    ext p
    simp only [graphOf, mem_ofPred_eq, mem_iInter, Finset.mem_univ, true_implies,
      eval_fixedEndPoly, sub_eq_zero]
    exact ⟨fun hp j => congrFun hp j, fun hp => funext hp⟩
  rw [hset]
  exact h

/-- A fixed matrix action is definable on the whole space. -/
theorem isDefinableOn_endApply (S : OMinStructure) {n : ℕ} (φ : End n) :
    S.IsDefinableOn (Set.univ : Set (Space n)) (endApply φ) := by
  rw [OMinStructure.IsDefinableOn, graphOnSet_univ]
  exact definable_graphOf_endApply S φ

/-- **The §6 orthogonal residual follows from the cell-image lower bound.**
No positive-dimension hypothesis is needed: the cell formulation also handles
`Space 0`, where the conclusion is vacuous. -/
theorem orthogonalDimensionReflection_of_dimImageLowerBound
    (S : OMinStructure) (h : DimImageLowerBound S) (n j : ℕ) :
    OrthogonalDimensionReflection S n j := by
  intro A φ hφ hdim
  rw [dim_le_iff]
  intro C e hC hCA
  have hCdef : S.IsDefinableOn C (endApply φ) :=
    lemma_3_8_ii_proof S (isDefinableOn_endApply S φ) (IsCell.nonempty hC)
      (IsCell.definable S hC) (Set.subset_univ C)
  have hinj : InjOn (endApply φ) C :=
    (injective_endApply_of_mem_orthogonalGroup hφ).injOn
  have hlower : (e : WithBot ℕ) ≤ dim S n (endApply φ '' C) :=
    h C e hC (endApply φ) hCdef hinj
  have himage : endApply φ '' C ⊆ endApply φ '' A := Set.image_mono hCA
  exact_mod_cast hlower.trans ((dim_mono himage).trans hdim)

/-- **The orthogonal residual from the corrected cell-image lower bound.**

`DimImageLowerBound` (the literal all-`k` form) is false at `k = 0` — see
`Extras/Counterexamples/Section3/DimImageRefutation.lean` — so the honest reduction uses the positive-target form
`DimImageLowerBoundPos`.  The case `n = 0` is trivial because `dim S 0 A = ⊥`. -/
theorem orthogonalDimensionReflection_of_dimImageLowerBoundPos
    (S : OMinStructure) (h : DimImageLowerBoundPos S) (n j : ℕ) :
    OrthogonalDimensionReflection S n j := by
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0
    intro A φ _hφ _hdim
    rw [dim_space_zero]
    exact bot_le
  · intro A φ hφ hdim
    rw [dim_le_iff]
    intro C e hC hCA
    have hCdef : S.IsDefinableOn C (endApply φ) :=
      lemma_3_8_ii_proof S (isDefinableOn_endApply S φ) (IsCell.nonempty hC)
        (IsCell.definable S hC) (Set.subset_univ C)
    have hinj : InjOn (endApply φ) C :=
      (injective_endApply_of_mem_orthogonalGroup hφ).injOn
    have hlower : (e : WithBot ℕ) ≤ dim S n (endApply φ '' C) :=
      h hn C e hC (endApply φ) hCdef hinj
    exact_mod_cast hlower.trans ((dim_mono (image_mono hCA)).trans hdim)

end
end CountingOMinimal

#print axioms CountingOMinimal.definable_graphOf_endApply
#print axioms CountingOMinimal.orthogonalDimensionReflection_of_dimImageLowerBoundPos
