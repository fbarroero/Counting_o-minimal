/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
/-
# Statement layer: Barroero–Widmer, §5 (Hausdorff measure, sets and measure)

Paper: F. Barroero and M. Widmer, *Counting Lattice Points and O-Minimal Structures*,
International Mathematics Research Notices 2014 (18), 4932–4957.

This file states the first half of §5, “Hausdorff Measure and Rectifiability”:

* `lemma_5_1`        — Lemma 5.1 (an endomorphism scales `H^j` by `‖φ‖_op ^ j`; an orthogonal
                       projection does not increase `H^j`; an orthogonal map preserves it),
* `proposition_5_2`  — Proposition 5.2 (`dim = Hausdorff dimension`; measurability; `H^d(A) < ∞`
                       and `H^j(A) = 0` for `j > d`),
* `lemma_5_3`        — Lemma 5.3 (`Vol (bd A) = 0`, and `Vol (int A) = Vol A = Vol (cl A)`),
* `lemma_5_4`        — Lemma 5.4 (the coordinate projections of the fibers `Z_T` have finite
                       `j`-volume, and `V_j (Z_T) = V_j (cl (Z_T))`),
* `proposition_5_6`  — Proposition 5.6 (a bounded definable set of dimension `d > 0` is
                       `(H^j, j)`-rectifiable for `d ≤ j ≤ n`).

Definition 5.5 (`j`-rectifiable, `(H^j,j)`-rectifiable) is part of the definition layer, not of
this file: it is `IsJRectifiable` / `IsHJRctifiable` in `CountingOMinimal/Basic.lean`,
and `proposition_5_6` below is stated with them.

The other half of §5 — the multiplicity notation (5.1), Theorem 5.7 (Federer 3.2.27) and
Lemma 5.8 — is *not* here (it is `Section5Area.lean`).

## Status

**Every item of this file is proved.**  `lemma_5_1` is `Section5/Lemma51.lean`, `lemma_5_3` and
`lemma_5_4` are `Section5/FrontierNull.lean`, `proposition_5_2` is `Section5/DimH.lean` and
`proposition_5_6` is `Section5/CompleteFinitenessGeneral.lean`; each prints exactly
`[propext, Classical.choice, Quot.sound]`.

`lemma_5_1` needed a repair first: the statement was **false** until 2026-12-09, because
`eucOpNorm` was defined as the `sSup` of an upward-closed set of Lipschitz bounds and was therefore
identically `0`.  It is now the `sInf` (the operator norm, `Section5/LinearImageBound.lean`); with
that, `Section5/Lemma51.lean` proves all three conjuncts.  See `docs/plan.md` §5ap and §5at.

## The Hausdorff normalisation: `hconst`

The paper identifies `H^j` with the `j`-dimensional Lebesgue volume `Vol^j` on a `j`-plane (the
paragraph after Proposition 5.2, Lemma 5.4's “`j`-dimensional volumes”, Lemma 5.8). This
identification is never made silently: the constant is carried once, in the definition layer,
as `hconst n : ℝ`, the scalar with

  `H n n = hconst n • volume`   (`H n j` is the paper's `H^j`, `Basic.lean`).

The two items of this file whose paper form uses that identification are marked
`FIDELITY (hconst)` below: `lemma_5_3` (via `H^n = Vol`, from `dim (bd A) < n`) and `lemma_5_4`
(via `H^j = Vol^j` on the `j`-dimensional coordinate space of `s : Finset (Fin n)`). Nothing in
this file divides by, or otherwise identifies, `H n n` and `volume`.

## Fidelity notes

1. **Ambient space, and what `H` is.** `Space n = Fin n → ℝ`, the space of the definition layer
   and of `Davenport` (so that the coordinate subspaces are `Finset (Fin n)` and `V n D j` is
   Davenport's `projVolume` sum). `H n j` *is* the paper's `H^j`: the `j`-dimensional Hausdorff
   measure for the **Euclidean** metric, transported from `EuclideanSpace ℝ (Fin n)` to `Space n`
   along `WithLp.ofLp`. `volume` on `Space n` is the product Lebesgue measure, which is the
   Lebesgue measure of `ℝⁿ` under the coordinate identification — so the only normalisation
   between `H^n` and `Vol` is the constant `hconst n` (`H n n = hconst n • volume`), and that is
   the only constant carried below. (The sup metric that Mathlib also puts on `Fin n → ℝ` plays
   no role in any statement of this file: `H` does not use it.)
2. **Lemma 5.1 is stated over `End n`.** The paper's endomorphisms of `ℝⁿ` are the interface's
   `End n = ℝ^{n²}` (§3: an endomorphism is identified with the vector of images of the standard
   basis), acting by `endApply p`. The operator norm is the paper's Euclidean operator norm
   `eucOpNorm p` (`inf {c | |p x| ≤ c |x|}` for the Euclidean norm `eucNorm` — the *least*
   admissible constant, which is the operator norm; see `Section5/LinearImageBound.lean` and
   `docs/plan.md` §5ap for the repaired definition), *not* the operator
   norm for the sup metric of `Space n`, and `p` is an orthogonal projection exactly when its
   matrix is symmetric and idempotent (`IsOrthogonalProjection`), `p ∈ Oₙ(ℝ)` exactly when its
   matrix is orthogonal (`orthogonalGroup`). With these readings all three claims of the paper
   are stated as printed, with the paper's constants: `eucOpNorm p ^ j`, the constant `1` for
   orthogonal projections, and equality for orthogonal maps (an orthogonal matrix is a Euclidean
   isometry, so `H` is preserved exactly).
3. **`HausdorffMeasurable j A`** below is the paper's “`A` is `j`-Hausdorff measurable”, i.e.
   Carathéodory measurability for `H n j`. It is a definition of this file (the paper defines
   the term by reference to [14] in Lemma 5.1, without a number of its own).
4. **Quantifier order and index ranges.** Each item keeps the paper's hypotheses as explicit
   arguments, in the paper's order: `1 ≤ j ≤ n` in Lemma 5.1, `1 ≤ j ≤ n - 1` in Lemma 5.4,
   `d ≤ j ≤ n` resp. `j > d` in Proposition 5.2, `d ≤ j ≤ n` and `0 < d` in Proposition 5.6.
   `Z_T` is `fiber Z T`, the boundedness hypothesis of Lemma 5.4 is uniform in `T`
   (`BoundedFibers Z`), and `V_j` is `V n (fiber Z T) j`, with `V n D 0 = 1` by construction.
-/
import CountingOMinimal.Basic
import CountingOMinimal.Section5.FrontierNull
import CountingOMinimal.Section5.CompleteFinitenessGeneral
import CountingOMinimal.Section5.DimH
import CountingOMinimal.Section5.Lemma51

namespace CountingOMinimal

open MeasureTheory MeasureTheory.Measure Set Function

open scoped ENNReal NNReal Topology

/-! ## The paper's “`j`-Hausdorff measurable” -/

-- `HausdorffMeasurable` — the paper's “`A` is `j`-Hausdorff measurable”, i.e. Carathéodory
-- measurable for `H n j` — lives in `Basic.lean`, next to `H` and `IsHJRctifiable`, so that the
-- proof of Proposition 5.2 (`Section5/DimH.lean`) can state it.

/-! ## The numbered items of §5 -/

/-- **Lemma 5.1** (paper, §5). Suppose `1 ≤ j ≤ n`, `A ⊆ ℝⁿ` is `j`-Hausdorff measurable, and
`φ : ℝⁿ → ℝⁿ` is an endomorphism. Then `H^j (φ(A)) ≤ ‖φ‖_op ^ j · H^j (A)`. Moreover, if `φ` is
an orthogonal projection, then `H^j (φ(A)) ≤ H^j (A)`; if `φ` is in `Oₙ(ℝ)`, then
`H^j (φ(A)) = H^j (A)`.

FIDELITY: the endomorphism is a point `p : End n = ℝ^{n²}` (the paper's identification of §3),
acting by `endApply p`; `‖φ‖_op` is the paper's Euclidean operator norm `eucOpNorm p`; “`φ` is an
orthogonal projection” is `IsOrthogonalProjection p` (symmetric and idempotent matrix) and
“`φ ∈ Oₙ(ℝ)`” is `p ∈ orthogonalGroup n`. The three claims are the three conjuncts, in the
paper's order, with the paper's constants (`eucOpNorm p ^ j`, then `1`, then equality); the
hypotheses `1 ≤ j ≤ n` and the `j`-Hausdorff measurability of `A` are the paper's. -/
theorem lemma_5_1 {n j : ℕ} {A : Set (Space n)}
    (hj : 1 ≤ j) (hjn : j ≤ n) (hA : HausdorffMeasurable j A)
    (p : End n) :
    H n j (endApply p '' A) ≤ ENNReal.ofReal (eucOpNorm p ^ j) * H n j A ∧
      (IsOrthogonalProjection p → H n j (endApply p '' A) ≤ H n j A) ∧
      (p ∈ orthogonalGroup n → H n j (endApply p '' A) = H n j A) :=
  lemma_5_1_proof hj hjn hA p

/-- **Proposition 5.2** (paper, §5). Suppose `A ⊆ ℝⁿ` is nonempty and definable. Then `dim A`
coincides with the Hausdorff dimension. Moreover, if `dim A = d` and `A` is bounded, then `A` is
`j`-Hausdorff measurable for every `j` with `d ≤ j ≤ n` and `H^d (A) < ∞`. Finally `H^j (A) = 0`
for `j > d`.

FIDELITY: the finiteness `H^d (A) < ∞` is stated **under the boundedness hypothesis**, where the
paper states it. It cannot be unconditional: for `A = ℝ × {0} ⊆ ℝ²` (semialgebraic, `dim A = 1`)
one has `H^1 (A) = ∞` because `A` is an unbounded line.

FIDELITY: `dim S n A` is the paper's `dim` (Definition 3.7 in `Basic.lean`, with `dim ∅ = ⊥`,
the paper's `-∞`); the nonemptiness, definability and boundedness hypotheses are the paper's; the
three claims are the three conjuncts, in the paper's order, with `j` ranging over `ℕ` subject to
the paper's bounds. The Hausdorff dimension is Mathlib's `dimH`, computed with the sup metric that
Mathlib puts on `Space n`; the Hausdorff dimension does not depend on the choice of norm on `ℝⁿ`,
so this is the paper's value all the same. -/
theorem proposition_5_2 (S : OMinStructure) {n : ℕ} {A : Set (Space n)}
    (hne : A.Nonempty) (hdef : S.IsDefinable n A) {d : ℕ}
    (hdim : dim S n A = (d : WithBot ℕ)) :
    dimH A = (d : ℝ≥0∞) ∧
      (Bornology.IsBounded A → ∀ j : ℕ, d ≤ j → j ≤ n → HausdorffMeasurable j A) ∧
      (Bornology.IsBounded A → H n d A < ⊤) ∧
      (∀ j : ℕ, d < j → j ≤ n → H n j A = 0) :=
  proposition_5_2_unconditional S hne hdef hdim

/-- **Lemma 5.3** (paper, §5). Let `A ⊆ ℝⁿ` be a bounded definable set. Then `Vol (bd A) = 0`. In
particular `A` is measurable and `Vol (int A) = Vol (A) = Vol (cl A)`.

FIDELITY (hconst): the paper derives `Vol (bd A) = 0` from `dim (bd A) < n` together with
`H^n = Vol`; that identification is the constant `hconst n` of the definition layer
(`H n n = hconst n • volume`), never made silently — see the file header. `bd`, `int`, `cl` are
`frontier`, `interior`, `closure`; `Vol` is `volume`; “`A` is measurable” is `MeasurableSet A`. -/
theorem lemma_5_3 (S : OMinStructure) {n : ℕ} {A : Set (Space n)}
    (hdef : S.IsDefinable n A) (hbdd : Bornology.IsBounded A) :
    volume (frontier A) = 0 ∧ MeasurableSet A ∧ volume (interior A) = volume A ∧
      volume A = volume (closure A) :=
  lemma_5_3_proved S hdef hbdd

/-- **Lemma 5.4** (paper, §5). Let `Z ⊆ ℝ^{m+n}` be a definable family and suppose that the
fibers `Z_T` are bounded. Then for `1 ≤ j ≤ n - 1` the `j`-dimensional volumes of the orthogonal
projections of `Z_T` on every `j`-dimensional coordinate subspace of `ℝⁿ` exist and are finite.
Moreover `V_j (Z_T) = V_j (cl (Z_T))`.

FIDELITY (hconst): “the `j`-dimensional volumes … exist and are finite” is
`MeasurableSet (s.restrict '' Z_T)` (the projection onto the coordinate subspace of
`s : Finset (Fin n)` is `s.restrict '' ·`, the projection used in `V n D j` and in Davenport's
`projVolume`) together with `volume (s.restrict '' Z_T) < ⊤`; the paper's `Vol_j` on that
coordinate space is `volume` there, whose normalisation relative to `H^j` is `hconst #s`
(`H n n = hconst n • volume` in the definition layer; on the coordinate space of `s` the same
identification is `hconst #s`). The boundedness hypothesis is on all fibers, uniformly in `T`
(`BoundedFibers Z`). `V_j` is the `Finset.powersetCard` sum over the `j`-dimensional coordinate
subspaces, with `V n D 0 = 1`; the item is stated for `1 ≤ j ≤ n - 1`, where the convention plays
no role. -/
theorem lemma_5_4 (S : OMinStructure) {m n j : ℕ} {Z : Set (Space (m + n))}
    (hZ : S.IsDefinableFamily Z) (hb : BoundedFibers Z) (hj : 1 ≤ j) (hjn : j ≤ n - 1) :
    (∀ T : Space m, ∀ s : Finset (Fin n), s.card = j →
        MeasurableSet (s.restrict '' fiber Z T) ∧ volume (s.restrict '' fiber Z T) < ⊤) ∧
      ∀ T : Space m, V n (fiber Z T) j = V n (closure (fiber Z T)) j :=
  lemma_5_4_closure S hZ hb hj hjn

/-- **Proposition 5.6** (paper, §5). Let `A ⊆ ℝⁿ` be bounded and definable, and suppose
`dim A = d > 0`. Then `A` is `(H^j, j)`-rectifiable for every `j` such that `d ≤ j ≤ n`.

FIDELITY: `IsHJRctifiable` is Definition 5.5's second notion, from the definition layer (it asks
that countably many `j`-rectifiable sets cover `A` both ways up to `H^j`-null sets, and that
`H^j (A) < ∞`); `dim A = d > 0` is `hdim` together with `hd`. The paper's proof uses only
Corollary 3.11 (Lipschitz parameterizations) — Lipschitz maps are the same class for any two
equivalent norms, so the choice of norm on `ℝⁿ` is immaterial here — and the finiteness of
`H^j (A)`, which is `H n j A ≠ ⊤` with the interface's Euclidean `H`. -/
theorem proposition_5_6 (S : OMinStructure) {n : ℕ} {A : Set (Space n)}
    (hdef : S.IsDefinable n A) (hbdd : Bornology.IsBounded A) {d : ℕ}
    (hdim : dim S n A = (d : WithBot ℕ)) (hd : 0 < d) :
    ∀ j : ℕ, d ≤ j → j ≤ n → IsHJRctifiable A j :=
  MaximalRank.proposition_5_6_unconditional S hdef hbdd hdim

end CountingOMinimal
