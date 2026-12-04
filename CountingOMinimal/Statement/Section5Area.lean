import Mathlib
import CountingOMinimal.Davenport.Defs
import CountingOMinimal.Statement.Basic

/-!
# Barroero–Widmer §5: Hausdorff measure, rectifiability and the area formula

Statement layer for §5 of

* F. Barroero and M. Widmer, *Counting Lattice Points and O-Minimal Structures*,
  International Mathematics Research Notices 2014 (18), 4932–4957,

namely Definition 5.5, the normalisation of the Hausdorff measure (p. 4948), Theorem 5.7
([14, 3.2.27 Theorem]), equation (5.2), and Lemma 5.8, with the notation (5.1) of the paper.
There are no proofs: every paper statement is a `:= by sorry` declaration whose docstring starts
with the paper's numbering.

## The Hausdorff normalisation of §5

The paper's `H^j` is Federer's `j`-dimensional Hausdorff measure, normalised so that it agrees
with the `j`-dimensional Lebesgue measure on every `j`-dimensional plane (the paper quotes this
at the top dimension, `Hⁿ = Vol` on `ℝⁿ`, on p. 4948, from [21, 2.8. Corollary]).  Mathlib's raw
`MeasureTheory.Measure.hausdorffMeasure` is *unnormalised*; the normalisation is carried here by
one explicit constant, `hconst`, defined at the head of the §5 part: the paper's `H^j` is
`hconst j • μH[j]`.  Its value is never used, and every statement whose printed form uses
`H^j = Vol^j` on a `j`-plane is marked as such and goes through `paperHausdorff`, so that no
identification of `H^j` with a volume is made silently.

## The Hausdorff normalisation, settled

The paper's `H^j` is the `j`-dimensional Hausdorff measure for the **Euclidean** metric, normalised
so that it agrees with `j`-dimensional Lebesgue measure on every `j`-plane. `Statement/Basic.lean`
defines `H n j` as `Measure.euclideanHausdorffMeasure j` on `EuclideanSpace ℝ (Fin n)` transported
along `WithLp.ofLp`, which is exactly that: `euclideanHausdorffMeasure` is defined as
`addHaarScalarFactor volume μH[j] • μH[j]`, the normalisation chosen for this purpose. So no
correction constant is needed anywhere in this file, and the interface's `hconst` is the ratio to
the *raw* `μH` — provably `1`.

-/

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory

namespace CountingOMinimal

/-! ## §5: the statements -/

-- `H n j` of the interface is the paper's `H^j`; see the module docstring.
/-! ## §5: multiplicities (5.1), rectifiability (Definition 5.5) -/

-- MERGE: interface — new definition of this file (§5, (5.1)): candidate for
-- `Statement/Basic.lean`.
/-- **(5.1)**: for `A ⊆ ℝⁿ`, `I ⊆ {1, …, n}` and `y ∈ ℝ^I`, the multiplicity
`N(π_I | A, y) = |{x ∈ A : π_I(x) = y}| = |π_I⁻¹(y) ∩ A|` of the coordinate projection `π_I`
over `y`, as a cardinal number in `ℕ∞` — the paper's `N` is allowed to be infinite, and
`Set.encard` is its honest value (`0` for the empty fiber, `⊤` for an infinite one).  For the
`(H^j, j)`-rectifiable sets of Theorem 5.7, `y ↦ N(π_I|A, y)` is finite almost everywhere
(Federer's theorem, of which Theorem 5.7 is the quantitative form). -/
noncomputable def fiberCount {n : ℕ} (I : Finset (Fin n)) (A : Set (Space n)) (y : I → ℝ) : ℕ∞ :=
  (A ∩ {x | I.restrict x = y}).encard

-- MERGE: interface — new definition of this file (§5, the paper's `a_I`): candidate for
-- `Statement/Basic.lean`.
/-- The paper's `a_I(A) = ∫ N(π_I | A, y) dL^j y`: the integral of the multiplicity (5.1) of the
coordinate projection `π_I` against `j`-dimensional Lebesgue measure `L^j`, `j = #I`.  The
integral is taken over `I → ℝ`, which is `ℝ^j`, and is written as a real number exactly as
`volume.real` is: as the `.toReal` of its `ℝ≥0∞` integral.  It is finite for the
`(H^j, j)`-rectifiable sets of Theorem 5.7, so `.toReal` does not lose information there. -/
noncomputable def fiberIntegral {n : ℕ} (I : Finset (Fin n)) (A : Set (Space n)) : ℝ :=
  (∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞) ∂volume).toReal

/-! ## §5: the statements -/

/-- §5, p. 4948 (unnumbered), at dimension `j`: on a `j`-dimensional coordinate subspace the
paper's `H^j` *is* the `j`-dimensional Lebesgue measure, `H^j = Vol^j`.  Here
`{x : x = 0 outside I}` is the coordinate subspace spanned by the coordinates in `I` and
`I.restrict` is the isometry from it onto `ℝ^I`; the statement is that `H^{#I}` of the image of a
measurable set is its volume.  (The same identity holds on every `j`-dimensional linear subspace;
only the coordinate case is used in §§5–6.)

This is the statement that calibrates `hconst`: it fails by the factor `hconst j` if
`paperHausdorff` is replaced by `μH[j]`. -/
theorem H_coord_subspace {n : ℕ} (I : Finset (Fin n)) {s : Set (I → ℝ)}
    (hs : MeasurableSet s) :
    H n I.card {x : Space n | I.restrict x ∈ s ∧ ∀ i : Fin n, i ∉ I → x i = 0} =
      volume s := by
  sorry

/-- §5, p. 4948 (unnumbered): on `ℝⁿ` the `n`-Hausdorff measure coincides with the Lebesgue
measure, `Hⁿ = Vol` ([21, 2.8. Corollary]).  The special case `j = n` of
`H_coord_subspace`, in the form in which the paper quotes it. -/
theorem H_card_eq_volume {n : ℕ} :
    H n n = (volume : Measure (Space n)) := by
  sorry

/-- **Theorem 5.7** ([14, 3.2.27 Theorem], Federer).  If `1 ≤ j ≤ n`, and if `A` is a
`(H^j, j)`-rectifiable subset of `ℝⁿ`, then

`(∑_{|I|=j} a_I(A)²)^{1/2} ≤ H^j(A) ≤ ∑_{|I|=j} a_I(A)`,

where `a_I(A) = ∫ N(π_I|A, y) dL^j y` (`fiberIntegral`) and the sums run over the subsets
`I ⊆ {1, …, n}` of cardinality `j`.

Both sides are the paper's real-valued quantities: `H^j(A)` is finite under the hypothesis, so
`Measure.real` of `paperHausdorff` is its value.  This is the statement in which the
normalisation of the Hausdorff measure is load-bearing — it compares `H^j` with the `L^j`
integrals `a_I(A)` — and the one in which the ambient metric must be the Euclidean one: see the
counterexample in the module docstring. -/
theorem theorem_5_7 {n : ℕ} (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) {A : Set (Space n)}
    (hA : IsHJRctifiable A j) :
    Real.sqrt (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        (fiberIntegral I A) ^ 2) ≤ (H n j).real A ∧
      (H n j).real A ≤
        ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), fiberIntegral I A := by
  sorry

/-- **(5.2)**, in the proof of Lemma 5.8: for every `I ⊆ {1, …, n}` of cardinality `j` there is a
real constant `E_I = E_I(Z)`, depending only on the family `Z` and on `I`, such that

`∫ N(π_I|Z_T, y) dL^j y ≤ E_I Vol_j(π_I(Z_T))` for every `T ∈ ℝ^m`.

The bound is uniform in the parameter: the constant is chosen before `T`, from the uniform bound
on the number of connected components of the fibers of the family
`R = {(T, y, x) : (T, x) ∈ Z, y = π_I(x)}` given by Corollary 3.13. -/
theorem eq_5_2 {m n : ℕ} (S : OMinStructure) (Z : Set (Space (m + n))) (hZ : S.IsDefinableFamily Z)
    (j : ℕ) (hj : 1 ≤ j) (hbdd : ∀ T : Space m, Bornology.IsBounded (fiber Z T))
    (hdim : ∀ T : Space m, dim S n (fiber Z T) ≤ (j : WithBot ℕ)) :
    ∀ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
      ∃ E : ℝ, ∀ T : Space m,
        fiberIntegral I (fiber Z T) ≤ E * volume.real (I.restrict '' fiber Z T) := by
  sorry

/-- **Lemma 5.8**.  Let `Z ⊆ ℝ^{m+n}` be a definable family whose fibers `Z_T ⊆ ℝⁿ` are bounded
and of dimension at most `j ≥ 1`.  Then there exists a real constant `E_I = E_I(Z)` (the paper
writes `S` for this family and `E_I(S)` for the constant; `S` is the o-minimal structure here)
such that

`H^j(Z_T) ≤ ∑_{|I|=j} E_I Vol_j(π_I(Z_T))`

for every `T ∈ ℝ^m`.

As in the paper, the constant may depend on the family `Z` and on `I` but not on the parameter
`T`; the sum runs over the subsets `I ⊆ {1, …, n}` of cardinality `j`, and `π_I` is the
corresponding coordinate projection, so `Vol_j(π_I(Z_T))` is the `j`-dimensional volume of that
projection.  The paper imposes no relation between `j` and `n` here: for `j > n` the sum is empty
and the inequality says `H^j(Z_T) = 0`, which is what `dim Z_T ≤ j` gives. -/
theorem lemma_5_8 {m n : ℕ} (S : OMinStructure) (Z : Set (Space (m + n))) (hZ : S.IsDefinableFamily Z)
    (j : ℕ) (hj : 1 ≤ j) (hbdd : ∀ T : Space m, Bornology.IsBounded (fiber Z T))
    (hdim : ∀ T : Space m, dim S n (fiber Z T) ≤ (j : WithBot ℕ)) :
    ∃ E : Finset (Fin n) → ℝ, ∀ T : Space m,
      (H n j).real (fiber Z T) ≤
        ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          E I * volume.real (I.restrict '' fiber Z T) := by
  sorry

end CountingOMinimal
