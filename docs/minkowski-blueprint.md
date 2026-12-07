# Minkowski's second theorem — how it is proved here, and what is left

Companion to [plan.md](plan.md) and to `CountingOMinimal/Section2/`. This file was a *blueprint*
until 2026-12-07, when the theorem was proved; it now records the two proofs in the tree, why the
sharper one was unavoidable, and the one half that is still missing.

## The two forms

```
-- crude, any constant depending only on n: Section2/MinkowskiFinal.lean
exists_minkowski_second_unconditional (n : ℕ) (hn : 0 < n) :
    ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ Λ : Lattice n, (∏ i : Fin n, Λ.successiveMin i) ≤ N₀ * Λ.covol

-- sharp, the paper's constant: Section2/MinkowskiSharp.lean
MinkowskiSharp : ∀ (j : ℕ), 0 < j → ∀ L : Lattice j,
    (∏ i : Fin j, L.successiveMin i) ≤ ((2 : ℝ) ^ j / unitBallVolume j) * L.covol
```

§2's Lemma 2.2 used to be stated with an arbitrary `N_j` in place of `2^j/B_j`
(`Section2/Glue.lean`'s `lemma_2_2_crude`), and that was enough for the paper's error term. The
paper states the sharp form, and `Section2/Lemma22Reduction.lean` settles that it is not a
convenience:

```
lemma_2_2_iff_prod_bound :   (Lemma 2.2 with 2^j/B_j)  ↔  (∏_{i<j} λ_i ≤ (2^j/B_j)·√det (gram b I))
```

— for each fixed `(Λ, b, j)`, the paper's constant is *exactly* the sharp product bound on the
sublattice `Λ_I`. So `Statement.lemma_2_2` could only be proved by proving Minkowski's second
theorem sharply.

## The sharp proof: folding

`Section2/MinkowskiSharp.lean`, from three inputs.

1. **`Section2/FoldingCore.lean`** — Davenport's folding argument for `ℤⁿ ⊆ ℝⁿ`. For `C` measurable
   and convex, `g` positive and monotone, and the separation hypothesis that two points of
   `g j • C` whose difference is an integer vector agree in coordinate `j`:

   ```
   prod_mul_volume_le_one :  ENNReal.ofReal (∏ i ∈ range n, g i) * volume C ≤ 1
   ```

   Three volume estimates, chained: *folding* modulo `ℤⁿ` into the unit cube has volume at most 1
   (`volume_fold_le_one`); *unfolding* — below `g j` the translates of the `j`-fold by the `j`-th
   coordinate vector are disjoint, so folding that coordinate loses nothing
   (`volume_fold_le_fold_succ`); *dilation* — a `ρ ≥ 1` dilate of a convex set has `ρ^(n-m)` times
   the `m`-folded volume, fibrewise (`ofReal_pow_mul_volume_fold_le_volume_fold_smul`). No
   Brunn–Minkowski, no convex-body section theory.
2. **`Section2/AdaptedBasis.lean`** — a `ℤ`-basis `b` of the lattice with the same real flag as
   given lattice vectors `e 0, …, e (n-1)`:
   `span ℝ (b 0..b (k-1)) = span ℝ (e 0..e (k-1))`. This is what moves the coordinate statement to
   an arbitrary lattice; `exists_repr_generator` supplies, for each `j`, a lattice vector whose
   coordinates above `j` vanish and whose `j`-th coordinate generates the `j`-th step of the flag.
3. **The successive-minima bridge** (`Section2/MinkowskiSharp.lean`, interface `SuccMinBridge`) —
   the minima are attained by independent lattice vectors `a`, and a lattice vector shorter than
   `λ_j` lies in `span (a 0, …, a (j-1))`. That is the gap hypothesis the folding core consumes,
   with `g = λ` and `C` the unit ball.

`Section2/MinkowskiGeneralBody.lean` repeats the last step for an **arbitrary convex symmetric
body**, with the gauge in place of the norm:
`prod_mul_volumeReal_interior_le_two_pow_mul_covol : (∏ i, g i) · volume.real (interior K) ≤ 2^n · covol`.

## The crude proof, kept

`Section2/MinkowskiTransport.lean` and `Section2/MinkowskiFinal.lean` prove the `∃ N₀` form by
induction on the dimension, one successive minimum at a time, through the rounding lemma
`succMin_projLat_le : succMin L (j+1) ≤ (4/3) · succMin (projLat L x) j`; that gives
`minkConst n = (4/3)^(n(n-1)/2)`. The three facts it once assumed about the projected lattice —
`hdiscP` (discreteness), `hspanP` (spanning) and `hcovol` (`det L = ‖y‖·det(π L)`) — are themselves
proved now (`hcovol_unconditional`, from the primitive-vector extension lemma), so this route is
unconditional too. It is kept as an independent proof and because `Section2/Blichfeldt.lean`
(Minkowski's *first* theorem, sharp) is built beside it.

## Why the crude route cannot be tuned to the sharp one

The constant this induction produces is `C^(n(n-1)/2)`, with `C` the loss in the per-step
rounding; its logarithm is `Θ(n² log C)`, while `log(2^n/B_n) = O(n log n)`. So no improvement of
`C` reaches the paper's constant for all `n`. Quantitatively (`Section2/Lemma22LowDimension.lean`):

* the slack `‖x‖ ≤ 11/10 · λ₁` in the rounding hypothesis can be removed by taking an *exact*
  shortest vector, which improves `4/3` to `6/5`, and `6/5 = 1.2 < 1.2732 = 4/π` — enough for
  Lemma 2.2 at `j ≤ 4`, hence in full for `n ≤ 5`;
* with the optimal `2/√3` the same argument reaches `j = 8` and fails from `j = 9`;
* and `minkConst 2 = 4/3 > 4/π = 2^2/B_2` is machine-checked (`Section2/BallVolume.lean`), so
  the tree's constant is provably not the paper's already in dimension two.

## What is not proved: the lower bound

`2^n / n! · covol L ≤ λ_0 ⋯ λ_{n-1} · volume.real K` (the other half of the classical two-sided
statement) is **not** in the tree, and nothing in the paper needs it. The route is the weighted
cross-polytope: for a lattice basis `b` with `gauge K (b i) ≤ λ_i`, `K` contains
`conv {± b i / λ_i}`, of volume `2^n / (n! ∏ λ_i) · |det b| ≥ 2^n/n! · covol L`. Partial
ingredients — independent lattice vectors of norm `≤ λ_i + ε`, and `covol ≤ |det b|` — were
developed by swarm member m7 of `smxd8n6qb` and are recorded there.

## Practical notes

* `lake env lean <file>` must be run **from the repository root**; from a subdirectory it resolves
  the system Mathlib and fails with `incompatible header`.
* The top level of `CountingOMinimal/` holds the paper's statements. §2's are *proved* there and
  `Section2.lean` imports the proofs it needs (`Section2/Lemma24`, `Section2/MinkowskiSharp`,
  `Section2/Cassels`); the other sections' are still `sorry`-ed and must not be imported by
  proofs.
* The sharp constant's proof is a port of TauCeti's argument
  (`NumberTheory/GeometryOfNumbers/MinkowskiSecond.lean`, Apache 2.0, Lean `v4.37.0-rc1`) —
  the argument, not the code: TauCeti is not a dependency and its source does not compile against
  this pin.
