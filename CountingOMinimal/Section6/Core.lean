/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section6.BoundedFibers

/-!
# The two named residuals of §6, stated as plain propositions about `S`, plus the cover identity of (6.3).


* `OrthogonalDimensionReflection S n j` — `dim` cannot decrease under an orthogonal bijection
  which already has `dim ≤ j`.  This is the lower-bound half of Lemma 3.8(iv), for isometries.
* `BoundedDefinableHFinite S` — a bounded definable set of dimension `≤ j` has finite `H^j`.  This
  is the finiteness clause of Proposition 5.2.
* `firstCoords_twisted_cover` — `π̃(φ(Z'_{(φ,T)})) = π̃(φ(Z_T))` for orthogonal `φ`, the identity
  (6.6) the paper uses to pass from `V'` to the graph.
-/

namespace CountingOMinimal
open MeasureTheory Set Function
open scoped ENNReal
noncomputable section

/-- Dimension reflection along orthogonal images; the only dimensional input
still needed by the bounded Lemma 6.2 assembly. -/
def OrthogonalDimensionReflection (S : OMinStructure) (n j : ℕ) : Prop :=
  ∀ (A : Set (Space n)) (φ : End n), φ ∈ orthogonalGroup n →
    dim S n (endApply φ '' A) ≤ (j : WithBot ℕ) → dim S n A ≤ (j : WithBot ℕ)

/-- Lower-dimensional Hausdorff finiteness for bounded definable sets.  This is
the remaining rectifiability input, not an assumption over Skolem functions. -/
def BoundedDefinableHFinite (S : OMinStructure) : Prop :=
  ∀ {n j : ℕ} (A : Set (Space n)), S.Definable n A → Bornology.IsBounded A →
    dim S n A ≤ (j : WithBot ℕ) → H n j A ≠ ⊤

end
end CountingOMinimal

namespace CountingOMinimal
open MeasureTheory Set Function
open scoped ENNReal
open Section6Coord
open Section6Construction
noncomputable section

/-- Reindexing along an equality of natural numbers preserves `dim`; this is
only dependent-type transport, not coordinate-permutation invariance. -/
theorem dim_castSpace_image (S : OMinStructure) {n k : ℕ} (h : n = k)
    (A : Set (Space n)) : dim S k (Section6Coord.castSpace h '' A) = dim S n A := by
  subst k
  simp

/-- The fibre of `graphRight` is literally a graph in the ordinary
left-associated `(input, output)` coordinates. -/
theorem fiber_graphRight_eq_graphOnSet {a b c : ℕ}
    (f : Space (a + b) → Space c) (P : Set (Space (a + b))) (p : Space a) :
    fiber (Section6Coord.graphRight f P) p =
      graphOnSet (fun q : Space b => f (pair p q)) (fiber P p) := by
  rw [Section6Coord.fiber_graphRight]
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩
    simp only [graphOnSet, mem_ofPred_eq]
    rw [show fst (m := b) (n := c) (pair q (f (pair p q))) = q from fst_pair _ _,
      show snd (m := b) (n := c) (pair q (f (pair p q))) = f (pair p q) from snd_pair _ _]
    exact ⟨hq, rfl⟩
  · intro hy
    refine ⟨fst y, hy.1, ?_⟩
    have hy' : snd (m := b) (n := c) y = f (pair p (fst y)) := hy.2
    change pair (fst y) (f (pair p (fst y))) = y
    rw [← hy', pair_fst_snd]

/-- Every original-coordinate Skolem graph fibre has dimension at most its
number of free coordinates. -/
theorem dim_fiber_originalSkolemGraph_le (S : OMinStructure)
    {a n j r : ℕ} (h : n = j + r) (hj : 1 ≤ j)
    (f : Space (a + j) → Space r) (P : Set (Space (a + j))) (p : Space a) :
    dim S n (fiber (Section6Construction.originalSkolemGraph h f P) p) ≤
      (j : WithBot ℕ) := by
  rw [Section6Construction.fiber_originalSkolemGraph, dim_castSpace_image,
    fiber_graphRight_eq_graphOnSet]
  exact (dim_graphOnSet_le (S := S) hj _ _).trans (dim_le_rank j _)

/-- The retained coordinates of a split point in original coordinates. -/
theorem Section6Construction.firstCoords_castSpace_symm_pair {n j r : ℕ} (h : n = j + r)
    (hjn : j ≤ n) (q : Space j) (z : Space r) :
    Section6Geometry.firstCoords hjn (Section6Coord.castSpace h.symm (pair q z)) = q := by
  funext k
  simp [Section6Geometry.firstCoords, Section6Coord.castSpace, pair]

/-- Projecting the original-coordinate Skolem graph fibre to its retained
coordinates recovers exactly the projection-domain fibre. -/
theorem Section6Construction.firstCoords_originalSkolemGraph_fiber {a n j r : ℕ} (h : n = j + r)
    (hjn : j ≤ n) (f : Space (a + j) → Space r) (P : Set (Space (a + j))) (p : Space a) :
    Section6Geometry.firstCoords hjn '' fiber (originalSkolemGraph h f P) p = fiber P p := by
  rw [fiber_originalSkolemGraph, Set.image_image]
  change (fun x : Space (j + r) =>
    Section6Geometry.firstCoords hjn (Section6Coord.castSpace h.symm x)) '' _ = _
  have heq : (fun x : Space (j + r) =>
      Section6Geometry.firstCoords hjn (Section6Coord.castSpace h.symm x)) =
      (fun x => fst (m := j) (n := r) x) := by
    funext x
    calc
      Section6Geometry.firstCoords hjn (Section6Coord.castSpace h.symm x) =
          Section6Geometry.firstCoords hjn (Section6Coord.castSpace h.symm (pair (fst x) (snd x))) := by
        rw [pair_fst_snd]
      _ = fst x := Section6Construction.firstCoords_castSpace_symm_pair h hjn _ _
  rw [heq]
  exact Section6Coord.fst_image_graph_fiber f P p

/-- Retained coordinates agree with the left block after splitting. -/
theorem Section6Construction.firstCoords_eq_fst_castSpace {n j r : ℕ} (h : n = j + r)
    (hjn : j ≤ n) (y : Space n) :
    Section6Geometry.firstCoords hjn y = fst (Section6Coord.castSpace h y) := by
  funext k
  simp [Section6Geometry.firstCoords, Section6Coord.castSpace, fst]
  exact congrArg y (Fin.ext rfl)

/-- The actual twisted family satisfies the graph-covering identity used in
(6.3), for every orthogonal `φ`. -/
theorem Section6Construction.firstCoords_twisted_cover {m n j : ℕ} (h : n = j + (n - j))
    (hjn : j ≤ n) (Z : Set (Space (m + n)))
    (f : Space (n * n + m + j) → Space (n - j))
    (φ : End n) (T : Space m) (hφ : φ ∈ orthogonalGroup n) :
    Section6Geometry.firstCoords hjn ''
        (endApply φ '' fiber (section6Twisted (originalSkolemGraph h f
          (Section6Coord.skolemProjection h (section6Rotated Z)))) (pair φ T)) =
      Section6Geometry.firstCoords hjn '' (endApply φ '' fiber Z T) := by
  rw [image_fiber_section6Twisted _ _ _ hφ]
  rw [Section6Construction.firstCoords_originalSkolemGraph_fiber h hjn]
  rw [Section6Coord.fiber_skolemProjection]
  rw [fiber_section6Rotated Z φ T hφ]
  rw [Set.image_image]
  apply Set.image_congr
  intro x hx
  exact (Section6Construction.firstCoords_eq_fst_castSpace h hjn x).symm


end
end CountingOMinimal

#print axioms CountingOMinimal.Section6Construction.firstCoords_twisted_cover
