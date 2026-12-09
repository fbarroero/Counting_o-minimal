import Mathlib
import CountingOMinimal.Davenport.Defs
import CountingOMinimal.Basic
import CountingOMinimal.Section3.Section6Definability

/-!
# Barroero–Widmer, §6 "A Geometric Inequality": statement layer

Lean 4 **statement layer** for §6 of

* F. Barroero and M. Widmer, *Counting Lattice Points and O-Minimal Structures*,
  International Mathematics Research Notices 2014 (18), 4932–4957.

§6 contains two numbered items — Lemma 6.2 and Proposition 6.1 — and two unnumbered facts that
the section states and uses: the orthogonal group `O_n(ℝ) ⊆ ℝ^{n²}` is semialgebraic, and the
set `S = {(φ,T,y) : φ ∈ O_n(ℝ), y ∈ φ(Z_T)}` is definable. All four are stated below, with the
paper's numbering opening each docstring. The two unnumbered facts are **proved**: they are
`orthogonalGroup_isDefinable_proof` and `definableSet_6_2_proof` in
`CountingOMinimal/Section3/Section6Definability.lean`, which this file imports (the statement file
sits upstream of §6's own proofs, so it can only import the §3 proof module). The two numbered
items below are still `by sorry`; their proofs are `Section6/Bounded.lean`'s
`lemma_6_2_bounded` and `Section6/Proposition.lean`'s `proposition_6_1_of_dim_iso`, which are
conditional on the two residuals of `Section6/Core.lean` and on §5's Lemmas 5.4 and 5.8.

Everything here is stated against `CountingOMinimal/Basic.lean` (the single
paper-literal interface): `Space n = Fin n → ℝ`, `pair T x = Fin.append T x`,
`fiber Z T = {x | pair T x ∈ Z}`, `V n D j` (the `V_j` of Theorem 1.1, with `V_0 = 1`),
`V' n D j` (Definition 2.3, with `V'_0 = 1`), `dim S n A : WithBot ℕ` (Definition 3.7),
`End n = Space (n * n)` with `toMatrix`, `endApply`, `orthogonalGroup n` (the paper's
`O_n(ℝ) ⊆ ℝ^{n²}`) and `H n j` (the paper's `H^j`, the Euclidean Hausdorff measure); `hconst j`
is the ratio `H n j / volume`, provably `1`, and nothing below depends on it. This file invents
no definitions beyond §6's own `orthSupH` (an abbreviation for the supremum in (6.3)).

## Why §6 matters (paper, p. 4938 and Abstract)

> For each `1 ≤ j ≤ n-1` and any `j`-dimensional subspace `Σ`, we construct a `j`-dimensional
> definable subset of `Z_T` that projects to `Σ` with maximal volume. […] o-minimality provides a
> bound for the number of pre-images of each such projection, which is uniform in `T` and `Σ`.

The Abstract states the conclusion: *"for any subspace `Σ ⊆ ℝⁿ` of dimension `j > 0` the
`j`-volume of the orthogonal projection of `Z_T` to `Σ` is, up to a constant depending only on
the family `Z`, bounded by the maximal `j`-dimensional volume of the orthogonal projections to
the `j`-dimensional coordinate subspaces."* That is Proposition 6.1; it is what replaces `V'_j`
by `V_j` in the error term (1.2) of Theorem 1.3.

## The Hausdorff measure: no normalisation factor is needed

The paper's `H^j` is normalised so that on a `j`-plane it *is* `j`-dimensional Lebesgue volume,
and both the statement (6.3) and its proof use that. `Basic.lean`'s `H n j` is exactly that
measure: Mathlib's Euclidean Hausdorff measure `μHE[j]` on `EuclideanSpace ℝ (Fin n)`,
transported along the identity `EuclideanSpace ℝ (Fin n) ≃ Space n` (`WithLp.ofLp`). It is
therefore the `j`-dimensional Hausdorff measure for the **Euclidean** metric, not for the sup
metric that `Space n = Fin n → ℝ` carries.

Mathlib's `μHE[j]` is, by definition, `addHaarScalarFactor volume μH[j] • μH[j]`
(`MeasureTheory.Measure.euclideanHausdorffMeasure_def`), i.e. the normalisation that makes it
agree with Lebesgue measure on `ℝ^j`
(`EuclideanSpace.euclideanHausdorffMeasure_eq_volume`); it is preserved by isometries
(`Isometry.euclideanHausdorffMeasure_image`), so on every `j`-plane it *is* `j`-dimensional
Lebesgue volume (`AffineSubspace.euclideanHausdorffMeasure_coe_image`). Hence `H n j` is the
paper's `H^j`, and (6.3) is stated below with no factor at all.

(Provable remark, on which nothing below depends: `hconst n = 1`, since `H n n` is `volume` on
`Space n` by `EuclideanSpace.euclideanHausdorffMeasure_eq_volume`.)

## What is proved, and where

The proofs of §6 are in `CountingOMinimal/Section6/`:

* `Core.lean` — the two residuals the argument needs, stated as plain `Prop`s on `S`:
  `OrthogonalDimensionReflection` (dimension cannot decrease under an orthogonal bijection, the
  lower-bound half of Lemma 3.8(iv) restricted to isometries) and `BoundedDefinableHFinite`
  (a bounded definable set of dimension `≤ j` has finite `H^j`, the finiteness clause of
  Proposition 5.2) — plus the cover identity `firstCoords_twisted_cover`;
* `GraphDim.lean` — the graph case of van den Dries 4.1.3(iv), `dim_graphOnSet_le`, which the
  tree's dimension calculus did not have;
* `Bounded.lean` — `lemma_6_2_bounded`: Lemma 6.2 **with `BoundedFibers Z`**, all four clauses,
  from the two residuals above and Lemma 5.8;
* `Proposition.lean` — `proposition_6_1_of_dim_iso`: Proposition 6.1 in the paper's quantifier
  order, from the same inputs plus the equality half of Lemma 5.4;
* `Counterexample.lean` — a machine-checked witness that the *unbounded* form of `lemma_6_2` is
  false for the paper's construction.  On `badCurve = {0 < x < 1, xy = 1}`, `V'_1 = 1`, while every
  orthogonal graph cover of `φ(badCurve)` has `H¹ = ⊤`; since `orthSupH` takes `.toReal` and
  `toReal ⊤ = 0`, (6.3) reads `1 ≤ 0`.

**So `lemma_6_2` below carries `BoundedFibers Z`.**  The paper states Lemma 6.2 inside §6, after
Proposition 6.1 has introduced boundedness of the fibres, and every application of it has bounded
fibres; the unbounded form is not proved here and, for the paper's `Z'`, is refuted by
`Counterexample.lean`.  The hypothesis is therefore faithful rather than a weakening.
Proposition 6.1 below is unaffected: it carried `hb : BoundedFibers Z` already.
-/


namespace CountingOMinimal

open MeasureTheory Set Function

noncomputable section

/-! ## The supremum in (6.3) -/

/-- The right-hand side of Lemma 6.2 (6.3): `sup_{φ ∈ O_n(ℝ)} H^j(Z'_{(φ,T)})`, as a real
number, the supremum being taken over the points `φ` of the **definable** family `Z'` that
happen to lie in `O_n(ℝ)`.

This is the whole uniformity point of §6: `φ` is never chosen outside the definable family, so
the bound obtained from `Z'` is independent of `T` and of the subspace `Σ` that `V'_j`
supremises over. `Z'` depends only on `Z` (and on the fixed `j`). -/
def orthSupH {m n : ℕ} (Z' : Set (Space (n * n + m + n))) (j : ℕ) (T : Space m) : ℝ :=
  sSup {t : ℝ | ∃ φ : End n, φ ∈ orthogonalGroup n ∧ t = (H n j (fiber Z' (pair φ T))).toReal}

/-! ## §6, unnumbered: `O_n(ℝ)` is semialgebraic, hence definable -/

/-- §6, unnumbered paragraph (p. 4950): the orthogonal group `O_n(ℝ)`, read as a subset of
`ℝ^{n²}`, is semialgebraic — "it is defined by polynomial equalities" — and is therefore
definable in `S`, since an o-minimal structure contains the semialgebraic sets (the field
`OMinStructure.semialgebraic`).

Not numbered in the paper; it is the first step of the proof of Lemma 6.2, whose set `S` below
is `{(φ,T,y) : φ ∈ O_n(ℝ), y ∈ φ(Z_T)}`. -/
theorem orthogonalGroup_isDefinable (S : OMinStructure) (n : ℕ) :
    S.Definable (n * n) (orthogonalGroup n) :=
  orthogonalGroup_isDefinable_proof S n

/-- §6, unnumbered (used in the proof of Lemma 6.2): the set
`S = {(φ, T, y) ∈ ℝ^{n²+m+n} : φ ∈ O_n(ℝ), y ∈ φ(Z_T)}` is definable.

The paper: "This set is nothing but the set `W` in (4.1) intersected with `O_n(ℝ) × ℝ^{m+n}` and
is therefore definable." Its fibres are `S_{(φ,T)} = φ(Z_T)` (6.4). -/
theorem definableSet_6_2 (S : OMinStructure) (m n : ℕ) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) :
    S.Definable (n * n + m + n)
      {p : Space (n * n + m + n) |
        ∃ (φ : End n) (T : Space m) (y : Space n),
          p = pair (pair φ T) y ∧ φ ∈ orthogonalGroup n ∧ y ∈ endApply φ '' fiber Z T} :=
  definableSet_6_2_proof S m n hZ

/-! ## §6, numbered -/

/-- **Lemma 6.2** (Barroero–Widmer, §6): there exists a definable set `Z' ⊆ ℝ^{n²+m+n}`
depending only on `Z` such that, for every `(φ, T) ∈ ℝ^{n²+m}`,

`dim Z'_{(φ,T)} ≤ j`  (6.1),   `Z'_{(φ,T)} ⊆ Z_T`  (6.2),

and, for every `T ∈ ℝᵐ`,

`V'_j(Z_T) ≤ sup_{φ ∈ O_n(ℝ)} H^j(Z'_{(φ,T)})`  (6.3).

Fidelity notes.
* The hypotheses `1 ≤ j` and `j ≤ n - 1` are the paper's standing assumptions for the rest of
  §6 ("we assume that `Z` is nonempty, and we fix an integer `j` satisfying `1 ≤ j ≤ n - 1`").
  `1 ≤ j` is essential: for `j = 0`, (6.3) fails as soon as some fibre `Z_T` is empty, since
  then the right-hand side is `H^0(∅) = 0` while `V'_0 = 1`.
* The paper's other standing assumption, `cl(Z_T) = Z_T` (in force for the rest of §6 after
  Proposition 6.1 has been stated), is **dropped** here: with Lemma 5.4 it is a reduction used
  only for the proof of Proposition 6.1, and the proof of Lemma 6.2 uses (6.2) and the
  definability of `S`, not closedness. Dropping it strengthens the lemma to all definable
  families, with the paper's proof intact; for the literal reading add the hypothesis
  `(hcl : ∀ T, closure (fiber Z T) = fiber Z T)`. `Z` nonempty is likewise used only to dismiss
  the trivial cases of Proposition 6.1.
* **`BoundedFibers Z` is a hypothesis of this lemma.**  It is Proposition 6.1's hypothesis,
  stated once at the top of §6 and in force when Lemma 6.2 is stated, and every use of Lemma 6.2
  has it.  It is not bookkeeping: `orthSupH` is `ℝ`-valued through `·.toReal`, so an infinite
  `H^j` contributes `0` to the supremum, and without boundedness (6.3) fails for the paper's
  construction.  On `badCurve = {0 < x < 1, xy = 1}` the two sides of (6.3) are `1` and `0`;
  `Section6/Counterexample.lean` machine-checks that *every* `Z'` carrying the paper's graph and
  cover identities fails (6.3) there (which refutes that construction, not the existential
  `∃ Z'`).  The bounded form is proved in `Section6/Bounded.lean`
  (`lemma_6_2_bounded`), modulo the two residuals named in `Section6/Core.lean`, and consumed by
  `Section6/Proposition.lean`'s `proposition_6_1_of_dim_iso`.
* (6.1) and (6.2) hold for **all** `(φ, T) ∈ ℝ^{n²+m}`, in particular for `φ ∉ O_n(ℝ)`, where
  the paper's construction gives `Z'_{(φ,T)} = ∅` ("Moreover, if `φ ∈ ℝ^{n²} \ O_n(ℝ)`, we have
  `Z'_{(φ,T)} = ∅` and (6.1), (6.2) are satisfied").
* `dim` is `WithBot ℕ`-valued (Definition 3.7), so (6.1) holds for the empty fibre, exactly as
  the paper's `dim ∅ = -∞` does.
* Quantifier structure: `∃ Z', (∀ φ T, (6.1)) ∧ (∀ φ T, (6.2)) ∧ (∀ T, (6.3))`. `Z'` may depend
  on `Z` and on `j` (both fixed before the existential), never on `φ` or on `T`.
* No normalisation constant appears in (6.3), and none is needed: `Basic.lean`'s `H n j` is the
  paper's Euclidean `j`-dimensional Hausdorff measure, which on a `j`-plane *is* `j`-dimensional
  Lebesgue volume — the identification the paper's proof uses in (6.11) — so (6.3) is literally
  the paper's inequality (see the module docstring). -/
theorem lemma_6_2 (S : OMinStructure) (m n j : ℕ) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (hb : BoundedFibers Z) (hj : 1 ≤ j) (hjn : j ≤ n - 1) :
    ∃ Z' : Set (Space (n * n + m + n)),
      S.Definable (n * n + m + n) Z' ∧
      (∀ (φ : End n) (T : Space m), dim S n (fiber Z' (pair φ T)) ≤ (j : WithBot ℕ)) ∧
      (∀ (φ : End n) (T : Space m), fiber Z' (pair φ T) ⊆ fiber Z T) ∧
      (∀ T : Space m, V' n (fiber Z T) j ≤ orthSupH Z' j T) := by
  sorry

/-- **Proposition 6.1** (Barroero–Widmer, §6): let `Z ⊆ ℝ^{m+n}` be a definable family such
that the fibres `Z_T` are bounded, and let `j` be an integer with `0 ≤ j ≤ n - 1`. Then there
exists a constant `B_Z`, depending only on the family and on `j`, such that

`V'_j(cl(Z_T)) ≤ B_Z · V_j(Z_T)`   for every `T ∈ ℝᵐ`.

Fidelity notes.
* Quantifier order: `∃ B_Z, ∀ T` — with `Z` and `j` fixed before the existential and `T` after
  it, `B_Z` is uniform in `T` (and in the lattice: it depends only on `Z` and `j`; the paper's
  proof gives `B_Z = max_j max_I E_I`, the constants of Lemma 5.8 applied to the family `Z'` of
  Lemma 6.2). Never `∀ T, ∃ B_Z`.
* The left side is `V'_j` of the **closure** of `Z_T`, the right side `V_j` of `Z_T` itself —
  not symmetric: the passage between them is Lemma 5.4 (`V_j(Z_T) = V_j(cl(Z_T))`).
* `0 ≤ B_Z` is not in the paper's wording (which asks only for existence); it is included
  because it is harmless (the conclusion then reads "the bound is a nonnegative multiple") and
  is what the paper's `B_Z = max_j max_I E_I` produces.
* `j = 0` is included (`0 ≤ j` is automatic for `j : ℕ`): then `V'_0 = V_0 = 1` and `B_Z = 1`
  works; `Z = ∅` is included, as the paper notes ("If `Z = ∅` or `j = 0`, the inequality is
  trivially true").
* No `H^j` occurs: both `V` and `V'` are Lebesgue-based, so no `hconst` question arises here. -/
theorem proposition_6_1 (S : OMinStructure) (m n j : ℕ) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (hb : BoundedFibers Z) (hjn : j ≤ n - 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T : Space m, V' n (closure (fiber Z T)) j ≤ B * V n (fiber Z T) j := by
  sorry

end

end CountingOMinimal
