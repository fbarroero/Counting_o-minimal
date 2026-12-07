# Counting_o-minimal

Lean 4 formalization of

> F. Barroero, M. Widmer, *Counting Lattice Points and O-Minimal Structures*,
> International Mathematics Research Notices 2014 (18), 4932–4957. doi:10.1093/imrn/rnt102

The main theorem (paper, Theorem 1.3): for a lattice `Λ ⊆ ℝ^n` and a definable family
`Z ⊆ ℝ^{m+n}` with bounded fibers, there is `c_Z ≥ 0` depending only on `Z` such that for
every `T`

    | |Z_T ∩ Λ| − Vol(Z_T)/det Λ |  ≤  c_Z · Σ_{j=0}^{n-1} V_j(Z_T) / (λ_1···λ_j),

with `λ_i` the successive minima of `Λ` and `V_j` the sum of the `j`-volumes of the
orthogonal projections onto the `j`-dimensional coordinate subspaces.

## Status

`lake build` is green: 18 555 jobs, of which 5 303 are the root library's import cone and the
rest are Mathlib and the proof library (the exact count moves as work lands; this one was
measured at the §2 closure). **Theorem 1.3 is not proved.** What is proved is the
lattice-counting half of the paper (§§2 and 4, complete, with no `sorry` and no `sorryAx`
anywhere in §2) and much of the o-minimal preparation in §3; §§5–7 and with them the main
theorem are statements so far.

Two Lean libraries, and the split is deliberate:

* `CountingOMinimal` — Davenport's theorem and nothing else. Its import cone contains no
  `sorry`, so its axiom audit stays clean.
* `CountingOMinimal.Proofs` — the proofs of §§2–4 and the §3 material they rest on. They consume
  the `sorry`-ed statement layer, so they live in a second library rather than in the first.

| paper item | state |
|---|---|
| Theorem 1.1 (Davenport) | **proved**, `CountingOMinimal/Davenport/` |
| Lemma 2.1 | **proved**, `Statement/Section2.lean` |
| Lemma 2.2 | **proved** with the paper's constant `2^j/B_j`, `Statement/Section2.lean` |
| Cassels' Lemma 8 | **proved**, three independent proofs (`Section2/Cassels*.lean`) |
| Lemma 2.4 | **proved**, `Section2/Lemma24.lean` |
| Minkowski's second theorem | **proved**, both with the sharp constant `2^n/B_n` (`Section2/MinkowskiSharp.lean`, by Davenport's folding argument) and via the rounding induction (`Section2/MinkowskiFinal.lean`); an input to §2, not a paper statement |
| §2's error term, one constant uniform in `Λ` | **proved** (`section2_mainSum_bound_unconditional`, `Section2/Unconditional.lean`) |
| Lemmas 3.1, 3.4, 3.8 (i)–(iii), 3.15; Proposition 3.12 (fibres of cells are cells); Proposition 3.14 (both clauses) | **proved**, `CountingOMinimal/Section3/` |
| uniform finiteness of finite fibres over a 1-dimensional base | **proved**, three independent proofs (`Section3/UniformFiniteness.lean`, `Section3/WindowLocus.lean`) |
| Theorem 3.6 (cell decomposition) at `n = 1` and `n = 2` | **proved** |
| Corollary 3.13 | **proved** with Theorem 3.6 as its only input (`corollary_3_13_one`, `h313_of_theorem_3_6`) |
| Lemma 4.1 | **proved** from the component clause of Corollary 3.13 as one explicit hypothesis `h313` (`Section4.lean`) |
| the two definability facts of §6 (`O_n(ℝ)` is definable; the incidence set of (6.2) is definable) | **proved**, `Section3/Section6Definability.lean` |
| Theorem 3.6 for `n ≥ 3`; Corollary 3.13's component clause in general | open |
| Lemma 3.8 (iv) | **false** as written in the statement layer; the corrected version is open (`Section3/DimCell.lean`) |
| Theorem 3.10, Corollary 3.11 (Pila–Wilkie) | open; carried as an explicit hypothesis where used |
| §5 (Lemmas 5.1, 5.3, 5.4, 5.8; Propositions 5.2, 5.6; Theorem 5.7) | statements only |
| §6 (Lemma 6.2, Proposition 6.1) | statements only |
| §7 and Theorem 1.3, in both forms | statements only |

Every theorem above marked proved has axiom print exactly `[propext, Classical.choice,
Quot.sound]`; they were checked with `#print axioms` at this commit.

The §2 error term still carries two hypotheses of the paper's own: a Davenport constant for the
transformed set, and Proposition 6.1's estimate `V'_j ≤ B · V_j`. The second one is a theorem of
§6 that is not proved here yet.

### What is still missing, and in what order

Theorem 1.3 needs §7's assembly, which needs §6 (Lemma 6.2, Proposition 6.1) and §5 (Lemmas
5.3/5.4 and the rectifiability behind Propositions 5.2/5.6), which need §3's decomposition and
stratification. So the open frontier of the whole project is, in order:

1. Theorem 3.6 for `n ≥ 3` — cell decomposition in dimension 3 and above. Equivalently, uniform
   finiteness of finite fibres over a base of dimension `≥ 2`, which is what the component clause
   of Corollary 3.13 and hence Lemma 4.1 need. In the plane this is proved; the step from a
   base of dimension `k` to `k + 1` is the remaining content of §3.
2. §5 and §6, on top of (1).
3. §7's assembly, i.e. Theorem 1.3.

Pila–Wilkie's reparameterization theorem (Theorem 3.10 / Corollary 3.11) is deliberately not
formalized: the semialgebraic form of Theorem 1.3 (`theorem_1_3`) is unconditional, and the
o-minimal form (`theorem_1_3_ominimal`) takes Corollary 3.11 as an explicit hypothesis
(`ReparameterizationHypothesis`), never as a `sorry`-theorem and never as an axiom.

## The statement layer

`CountingOMinimal/Statement/` is the paper's interface plus its numbered statements:
`Basic.lean` holds the definitions (`Space`, `OMinStructure`, `IsCell`, `dim`, `IsParameterization`,
…), and `Section2.lean` … `Section7.lean` plus `Theorem13.lean` hold the paper's items as
`theorem … := by sorry`, 41 of them — §2's are all proved, see below. The docstring of each opens with the paper's numbering, and
the statements were audited line by line against the paper; the defects found that way are
recorded in [docs/plan.md](docs/plan.md). Two of them are worth knowing before reading the code:
Lemma 3.8 (iv) is false as the paper's phrasing suggests and carries `0 < n`, `0 < k` here (a
machine-checked refutation sits beside the correction), and Proposition 5.2 bounds the Hausdorff
measure of `A` under an explicit `IsBounded A`, because it is false for unbounded `A`.

The statement layer is not imported by the root library, so `sorryAx` never enters
`CountingOMinimal`.

**§2 is sorry-free, and it is the one section whose statement file imports its proofs.**
`Statement/Section2.lean` imports `Section2/Lemma24`, `Section2/MinkowskiSharp` and
`Section2/Cassels`, because the objects those proofs need — `Σ_I`, `gram`, `coordProjection`,
`volDI` — were split out into `Statement/Section2Defs.lean`. So `lemma_2_1`, `lemma_2_2`,
`lemma_2_4` and `exists_cassels_basis` are theorems there, and nothing in §2 depends on
`sorryAx`.

The last of them was the interesting one. Lemma 2.2's constant `2^j/B_j` is Minkowski's second
theorem in *sharp* form, and the rounding induction of `Section2/MinkowskiTransport.lean` cannot
reach it — its constant grows like `C^(n(n-1)/2)` while the sharp one grows like `2^n/B_n`.
`Section2/Lemma22Reduction.lean` machine-checks that Lemma 2.2 is *equivalent* to that sharp bound,
so there was no way around it. The sharp bound is proved in `Section2/MinkowskiSharp.lean` by
Davenport's folding argument, ported from TauCeti: `Section2/FoldingCore.lean` folds a set modulo
`ℤⁿ` into the unit cube and trades an unfolding estimate against a dilation estimate, and
`Section2/AdaptedBasis.lean` supplies the `ℤ`-basis of an arbitrary lattice adapted to the real flag
spanned by its successive-minima vectors.

## Layout

    CountingOMinimal.lean             root library: Davenport's theorem only
    CountingOMinimal/
      Davenport/                      Theorem 1.1: Defs, OneDim, Mixed, Main, Convex
      Statement/                      the paper's interface and its numbered statements
      Section2/                       §2: sublattices, Lemma 2.4, Cassels, Minkowski II, the chain
      Section3/                       §3: cells, monotonicity, cell decomposition, uniform finiteness
      Section4.lean                   Lemma 4.1
      Section2Proofs.lean             library root of CountingOMinimal.Proofs
      Section3Proofs.lean             library root of CountingOMinimal.Proofs
    docs/                             plan.md, ingredients.md, pin-probe.md, minkowski-blueprint.md

## Toolchain

Lean and Mathlib `v4.37.0-rc2`, pinned in `lean-toolchain`, `lakefile.toml` and
`lake-manifest.json`.

## Building

    lake exe cache get
    lake build

`lake build` builds both libraries (`defaultTargets` in `lakefile.toml`); of its 18 555 jobs
almost all are Mathlib. There is no CI — the workflow files were removed on purpose, and builds are
run locally. The pinned toolchain has to be the one on `PATH` (`lake --version` says
`4.37.0-rc2`); with `elan` installed, `lean-toolchain` arranges that, and without it a different
Lean will corrupt the build. A single file can be checked without a full build, from the
repository root:

    lake env lean CountingOMinimal/Section3/UniformFiniteness.lean

## Documentation

* [docs/plan.md](docs/plan.md) — the running record: what is proved, what is open, why, and the
  formulations that turned out to be false on the way. §5a–§5b are the early decisions, §5c
  onwards the dated log, newest last. §5p records how §2 was closed; §5j onwards is the current
  state of §3.
* [docs/ingredients.md](docs/ingredients.md) — item-by-item status against the paper, with
  sources and sizes.
* [docs/minkowski-blueprint.md](docs/minkowski-blueprint.md) — Minkowski's second theorem: the two
  proofs in the tree, why the sharper one was unavoidable, and what remains (the lower bound).
* [docs/pin-probe.md](docs/pin-probe.md) — the measurement behind the toolchain pin.

## Contributions

`master` is the default branch. Keep one mathematical topic per file and the import graph
acyclic. New paper statements go into `CountingOMinimal/Statement/` with the paper's numbering
opening the docstring; their proofs go into `CountingOMinimal/Section*/` and are imported from
`CountingOMinimal/Section2Proofs.lean` or `CountingOMinimal/Section3Proofs.lean`. A proof may use
the statement layer's definitions but not its `sorry`-ed theorems, and nothing `sorry`-ed or
`axiom`-ed may enter the root library's import cone.

## Licence

No licence has been chosen yet; the source files carry `Copyright: TBD`.
