# Minkowski's second theorem in this repository

Companion to `CountingOMinimal/Section2/`. This file has been a target,
then a blueprint, then a record of a port; it is now the account of the theorem as it stands, with
both bounds, after the 2026-12-07 consolidation.

## The theorem

For a lattice `Λ` and a convex symmetric body `K` with `0` in its interior, let `λᵢ(K)` be the
successive minima measured by the gauge of `K`. Then

    2ⁿ/n! · det Λ  ≤  λ₀⋯λₙ₋₁(K) · vol K  ≤  2ⁿ · det Λ.

`Extras/Supplements/Section2/MinkowskiSecondBoth.lean` proves both inequalities at one statement
(`minkowski_second_both_bounds`), and its ball case (`minkowski_second_both_bounds_ball`) gives them
for the paper's `Lattice.successiveMin`, which is `eucNorm`-defined. The forms §2 consumes:

| statement | where |
|---|---|
| `MinkowskiSharp`: `∏ λᵢ ≤ (2ⁿ/Bₙ) · det Λ` | `Section2/MinkowskiSharp.lean` (42 lines — a corollary) |
| `exists_minkowski_second_unconditional`: the `∃ N₀` form | `Section2/MinkowskiCorollaries.lean` |
| Minkowski's first theorem `λ₁ⁿ · Bₙ ≤ 2ⁿ · det Λ` | `Extras/Supplements/Section2/MinkowskiFirst.lean` |
| `2ⁿ ≤ vol K → ∏ λᵢ ≤ det Λ` | `Section2/MinkowskiGeneralCorollaries.lean` |

## The upper bound: folding

[MinkowskiFolding](../toMathlib/MinkowskiFolding/Folding.lean) — Davenport's argument for the integer lattice. For a measurable convex
`C`, positive monotone `g`, and the separation hypothesis that two points of `g j • C` differing by
an integer vector agree in coordinate `j`:

    prod_mul_volume_le_one :  (∏ i < n, g i) · volume C ≤ 1

Three volume estimates chained: *folding* modulo `ℤⁿ` into the unit cube (volume ≤ 1), *unfolding*
(below `g j` the translates of the `j`-fold by the `j`-th coordinate vector are disjoint, so folding
that coordinate loses nothing), and *dilation* (a `ρ ≥ 1` dilate of a convex set has `ρ^(n-m)` times
the `m`-folded volume, fibrewise). No Brunn–Minkowski, no convex-body section theory.

[AdaptedBasis](../toMathlib/AdaptedBasis/Flag.lean) supplies a `ℤ`-basis of the lattice with the same real flag as given
lattice vectors, which is what moves the coordinate statement to an arbitrary lattice.
`Section2/SuccMinGen.lean` supplies the minima themselves: `successiveMinGen Λ K i`, its attainment,
the gap lemma, a basis realising them, and the bridge `successiveMinGen_unitBall` to the paper's
`eucNorm`-defined minima. [MinkowskiSecond](../toMathlib/MinkowskiSecond/Upper.lean)
combines folding and the adapted basis for a full lattice given by a submodule.
`Section2/MinkowskiSecondUpper.lean` specializes the result to `Lattice n`.

## The lower bound: the weighted cross-polytope

`Extras/Supplements/Section2/MinkowskiSecondLower.lean`. For a lattice basis `b` with `b i ∈ a i • K` and `a i > 0`,
`K` contains `conv {± b i / a i}`, whose volume is `2ⁿ/(n! ∏ a i)` times `|det b| ≥ covol`, giving
`2ⁿ/n! · det Λ ≤ (∏ a i) · vol K`. Applied at the basis realising the minima it is the lower bound
in the successive minima. The `sInf` definition of `Lattice.successiveMin` is handled by an
ε-approximation from above, not by assuming attainment.

## What was tried and dropped

The repository originally proved only an `∃ N₀` form, by induction on the dimension, one successive
minimum at a time, through the rounding lemma `λ_{j+1}(L) ≤ (4/3)·λ_j(π L)`; that gives
`minkConst n = (4/3)^(n(n-1)/2)`. Four developments then existed in parallel — that induction, a
second assembly of it, a ball-specific folding assembly, and a general-body form — because Lemma 2.2
needed the sharp constant and no one had a sharp proof.

Three measurements retired them, and are worth keeping because they are the reason the tree is now
one third smaller:

* the crude constant is **provably not** the sharp one: `minkConst 2 = 4/3 > 4/π = 2²/B₂`, machine
  checked (`Section2/BallVolume.lean`);
* the induction **cannot be sharpened**: its constant has `log = Θ(n² log C)` against
  `log(2ⁿ/Bₙ) = O(n log n)`, and even the optimal per-step factor `2/√3` reaches `j = 8` and fails
  at `j = 9` (`Section2/Lemma22LowDimension.lean` proved the cases it did reach before it was
  retired as superseded, deleted in `aa6e02c`);
* every statement the crude path exported was an `∃ N₀` with `N₀` unspecified, hence a three-line
  corollary of the sharp theorem with its hypotheses unused — which is why the whole path (11 files,
  4 192 lines) could go rather than be kept as an "independent proof". Redundancy requires a
  different conclusion, and there was none.

The one thing in that cluster that was *not* about Minkowski's theorem is
`Extras/Supplements/Section2/Transfer.lean` — the `Lattice n` ↔ `Submodule ℤ E` dictionary — and it survives.

## Practical notes

* `lake env lean <file>` must be run **from the repository root**; from a subdirectory it resolves
  the system Mathlib and fails with `incompatible header`.
* `CountingOMinimal/Section2.lean` states §2's items and is *proved*; it imports the proofs it
  needs. `Extras/Checks/Section2/StatementCheck.lean` re-verifies its seven exported statements on every build.
* The sharp proof is a port of TauCeti's argument
  (`NumberTheory/GeometryOfNumbers/MinkowskiSecond.lean` and `SuccessiveMinima.lean`, Apache 2.0,
  Lean `v4.37.0-rc1`). The argument is TauCeti's; the code is ours, written for
  `Space n = Fin n → ℝ` with Lebesgue measure. TauCeti is not a dependency. Since 2026-12-13 the
  repository carries a copy of its Tarski–Seidenberg
  files in `TauCeti/`, but its geometry-of-numbers files are not among them.
