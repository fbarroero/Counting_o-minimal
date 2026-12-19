/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import Mathlib
import CountingOMinimal.Basic.Lattice

/-!
# Euclidean geometry and rectifiability

Coordinate tuples carry the sup norm. We use Euclidean lengths for the operator norm
and transport Mathlib’s Euclidean Hausdorff measure to the same tuples.
-/

namespace CountingOMinimal

open MeasureTheory Set Function

open scoped ENNReal

noncomputable section

/-! ## Endomorphisms and the orthogonal group (§3, §6) -/

/-- The space of endomorphisms of `ℝⁿ`, identified with `ℝ^{n²}` as in §3 (an endomorphism is
identified with the vector of images of the standard basis). -/
abbrev End (n : ℕ) : Type := Space (n * n)

/-- The matrix attached to a point of `ℝ^{n²}`: `toMatrix p i j = p_{ij}`. -/
def toMatrix {n : ℕ} (p : End n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => p (finProdFinEquiv (i, j))

/-- The point of `ℝ^{n²}` attached to a matrix. -/
def ofMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : End n :=
  fun k => A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

@[simp]
theorem toMatrix_ofMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : toMatrix (ofMatrix A) = A := by
  funext i j
  simp [toMatrix, ofMatrix]

/-- The action `(φ, x) ↦ φ(x)` of an endomorphism on a point, as a map `ℝⁿ → ℝⁿ`. -/
def endApply {n : ℕ} (p : End n) (x : Space n) : Space n := (toMatrix p).mulVec x

/-- The graph `{(φ, x, y) : y = φ(x)}` of the action of endomorphisms, the set (3.1) of the
paper: a subset of `ℝ^{n² + 2n}`. -/
def endGraph (n : ℕ) : Set (Space (n * n + (n + n))) :=
  {p | endApply (fst (m := n * n) (n := n + n) p) (fst (m := n) (n := n) (snd (m := n * n) (n := n + n) p))
      = snd (m := n) (n := n) (snd (m := n * n) (n := n + n) p)}

/-- The Euclidean operator norm `‖φ‖_op` of an endomorphism (paper Lemma 5.1): the least `c`
with `|φ x| ≤ c |x|` for the Euclidean norm `|·| = eucNorm`. -/
def eucOpNorm {n : ℕ} (p : End n) : ℝ :=
  sInf {c : ℝ | ∀ x : Space n, eucNorm (endApply p x) ≤ c * eucNorm x}

/-- `φ : End n` is an orthogonal projection (paper Lemma 5.1, second claim): its matrix is
symmetric and idempotent, i.e. it is the orthogonal projection onto its range for the Euclidean
inner product. -/
def IsOrthogonalProjection {n : ℕ} (p : End n) : Prop :=
  Matrix.transpose (toMatrix p) = toMatrix p ∧ toMatrix p * toMatrix p = toMatrix p

/-- `O_n(ℝ) ⊆ ℝ^{n²}`, the orthogonal group, identified with a subset of `ℝ^{n²}` as in §6;
it is a semialgebraic set, defined by polynomial equalities. -/
def orthogonalGroup (n : ℕ) : Set (End n) :=
  {p | toMatrix p ∈ (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ))}

/-! ## Hausdorff measure and its normalisation (§5) -/

/-- The paper's `H^j`: the `j`-dimensional Hausdorff measure on `ℝⁿ` for the Euclidean metric,
transported along the identity `EuclideanSpace ℝ (Fin n) ≃ Space n` (so that it applies to
subsets of `Space n`). -/
def H (n j : ℕ) : Measure (Space n) :=
  (MeasureTheory.Measure.euclideanHausdorffMeasure j : Measure (EuclideanSpace ℝ (Fin n))).map
    WithLp.ofLp

/-- The normalisation constant between the paper's Euclidean `n`-dimensional Hausdorff measure
and Lebesgue measure on `ℝⁿ`: `H n n = hconst n • volume`.  The paper writes `Hⁿ = Vol` on `ℝⁿ`
(and `H^j = Vol^j` on a `j`-plane).  The definition does not presuppose the value;
`hconst_eq_one` (`Section5/MeasureNormalization.lean`) proves `hconst n = 1`, since Mathlib's
`euclideanHausdorffMeasure` is normalised to agree with `volume`. -/
def hconst (n : ℕ) : ℝ :=
  (H n n {x : Space n | eucNorm x ≤ 1}).toReal / (volume {x : Space n | eucNorm x ≤ 1}).toReal

/-! ## Rectifiability (Definition 5.5) -/

/-- **Definition 5.5**, first part.  `A ⊆ ℝⁿ` is `j`-rectifiable if it is the image `f '' B` of a
bounded set `B ⊆ ℝ^j` under a Lipschitz map `f`. -/
def IsJRectifiable {n : ℕ} (A : Set (Space n)) (j : ℕ) : Prop :=
  ∃ (B : Set (Space j)) (L : NNReal) (f : Space j → Space n),
    Bornology.IsBounded B ∧ LipschitzOnWith L f B ∧ f '' B = A

/-- **Definition 5.5**, second part.  `A ⊆ ℝⁿ` is `(H^j, j)`-rectifiable if countably many
`j`-rectifiable sets cover `A` up to an `H^j`-null set (both differences null), and
`H^j(A) < ∞`. -/
def IsHJRctifiable {n : ℕ} (A : Set (Space n)) (j : ℕ) : Prop :=
  ∃ T : Set (Set (Space n)), T.Countable ∧ (∀ A' ∈ T, IsJRectifiable A' j) ∧
    H n j (A \ ⋃₀ T) = 0 ∧ H n j (⋃₀ T \ A) = 0 ∧ H n j A ≠ ⊤

/-- The paper's “`A` is `j`-Hausdorff measurable”: `A` is Carathéodory measurable for `H n j`
(§5, the measurability hypothesis of Lemma 5.1 and of the repaired Theorem 5.7). -/
def HausdorffMeasurable {n : ℕ} (j : ℕ) (A : Set (Space n)) : Prop :=
  ∀ B : Set (Space n), H n j (B ∩ A) + H n j (B \ A) = H n j B

/-- **Definition 5.5**, in Federer's form: `A` is `(H^j, j)`-rectifiable if it is
`j`-Hausdorff measurable, countably many `j`-rectifiable sets cover it up to an `H^j`-null set
(both differences null), and `H^j(A) < ∞`.

The measurability clause is Federer's (`Geometric Measure Theory`, 3.2.14) and it is **not**
redundant.  `IsHJRctifiable` above is the paper's paraphrase, which drops it; without it the upper
half of Theorem 5.7 is false: for a Vitali set `V ⊆ ℝ`, the diagonal `{(t,t) : t ∈ V}` is
`1`-rectifiable, has `H^1 > 0`, and both coordinate multiplicity integrals vanish, because Lean's
`∫⁻` of a non-measurable function is its *inner* integral.  This is the notion the paper's
Theorem 5.7 has to use. -/
def IsHJRctifiableMeas {n : ℕ} (A : Set (Space n)) (j : ℕ) : Prop :=
  HausdorffMeasurable j A ∧ IsHJRctifiable A j

end

end CountingOMinimal
