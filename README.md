# Counting_o-minimal

[![CI](https://github.com/fbarroero/Counting_o-minimal/actions/workflows/ci.yml/badge.svg)](https://github.com/fbarroero/Counting_o-minimal/actions/workflows/ci.yml)

Lean 4 formalization of

> F. Barroero, M. Widmer, *Counting Lattice Points and O-Minimal Structures*,
> International Mathematics Research Notices 2014 (18), 4932–4957. doi:10.1093/imrn/rnt102

**Theorem 1.3.** Let `Z ⊆ ℝ^{m+n}` be a definable family with bounded fibres.
There is a constant `c_Z ≥ 0` such that for every full-rank lattice `Λ ⊆ ℝ^n`
and every parameter `T ∈ ℝ^m`,

    | |Z_T ∩ Λ| − Vol(Z_T)/det Λ |  ≤  c_Z · Σ_{j=0}^{n-1} V_j(Z_T) / (λ_1···λ_j).

Here `det Λ` is the covolume, `λ_i` are the Euclidean successive minima, and
`V_j` sums the volumes of the projections onto the coordinate `j`-planes.
For `n > 0` the zeroth summand is one. The bound on a fibre may depend on `T`, but `c_Z`
is independent of both `T` and `Λ`.

## Using the theorem

| Import | Result in namespace `CountingOMinimal` |
|---|---|
| [`CountingOMinimal.Theorem13.OMinimal`](CountingOMinimal/Theorem13/OMinimal.lean) | `theorem_1_3_unconditional` for any o-minimal structure, and `exists_countingBound` with `0 ≤ c` in all dimensions |
| [`CountingOMinimal.Theorem13`](CountingOMinimal/Theorem13.lean) | Also `theorem_1_3` for semialgebraic families, via `semialgebraicStructure` |
| [`CountingOMinimal`](CountingOMinimal.lean) | All proved paper results |

For a single bounded definable set, use `exists_countingBound_set`.
The general theorem needs no Tarski–Seidenberg import. To use it with a Mathlib
lattice, bundle a discrete full-rank submodule with `Lattice.ofSubmodule`.
The following example specializes the uniform estimate to a lattice and a parameter.

```lean
import CountingOMinimal.Theorem13.OMinimal

open CountingOMinimal MeasureTheory

example {m n : ℕ} {Z : Set (Space (m + n))} {c : ℝ} (hc : HasCountingBound Z c)
    (L : Submodule ℤ (Space n)) [DiscreteTopology L] [IsZLattice ℝ L] (T : Space m) :
    |((fiber Z T ∩ (L : Set (Space n))).ncard : ℝ) - volume.real (fiber Z T) / ZLattice.covolume L| ≤
      c * mainSum (Lattice.ofSubmodule L) (fiber Z T) :=
  hc (Lattice.ofSubmodule L) T
```

## How the proof fits together

1. [Section 2](CountingOMinimal/Section2/Chain.lean) proves `Statement.exists_section2_bound`.
   Given a Davenport constant and a projection bound, it chooses a single constant
   before the compact set, the lattice or the choice of basis.
2. [The compact case](CountingOMinimal/Section7/ClosedFibres.lean) gets the Davenport
   constant from Lemma 4.1 and takes a common nonnegative upper bound for the constants in Proposition 6.1
   over `j : Fin n`. The resulting estimate holds for every fibre.
3. [The reduction](CountingOMinimal/Section7/Reduction.lean) applies that result to the
   families of closures and frontiers. Taking the closure preserves volume and
   `mainSum`. The frontier has zero volume and controls the difference of the
   counts. Adding the two constants gives the result for the original family.

## Status

CI builds the whole tree and checks the axioms on every push to `master` and
every pull request. See [Building](#building) for the corresponding local commands.

**Two declarations in the tree are still `sorry`ed, and neither is used by Theorem 1.3**:
Pila–Wilkie's `theorem_3_10` and `corollary_3_11` (deliberately not formalized), which sit alone in
`CountingOMinimal/PilaWilkie.lean`. Every other paper item is proved, including Theorem 5.7 and the
semialgebraic `theorem_1_3`, and **`import CountingOMinimal` gives all of them**: the root module
imports every statement file except `PilaWilkie.lean`, and nothing `sorry`-ed is in its import
cone.

| paper item | state |
|---|---|
| Theorem 1.1 (Davenport) | **proved** in [toMathlib/Davenport](toMathlib/Davenport/Main.lean) |
| Lemma 2.1 | **proved**, `Section2.lean` |
| Lemma 2.2, with the paper's constant `2^j/B_j` | **proved**, `Section2.lean`, from the sharp Minkowski bound |
| Cassels' Lemma 8 | **proved** in [toMathlib/Cassels](toMathlib/Cassels/Basis.lean) and specialized in `Section2/Cassels.lean` |
| Lemma 2.4 | **proved**, `Section2/Lemma24.lean` |
| Minkowski's second theorem | **proved two-sided for an arbitrary convex body**: `2^n/n! · det Λ ≤ (λ₀⋯λₙ₋₁)·vol K ≤ 2^n · det Λ` (`Extras/Supplements/Section2/MinkowskiSecondBoth.lean`), from `MinkowskiSecondUpper`/`Lower` — Davenport's folding argument and the weighted cross-polytope. The ball case is `Section2/MinkowskiSharp.lean` |
| §2's error term, one constant uniform in `Λ` | **proved** (`section2_mainSum_bound_unconditional`, `Section2/Chain.lean`) |
| Lemmas 3.1, 3.4, 3.8 (i)–(iv), 3.15; Proposition 3.12 (both clauses); Proposition 3.14 (both clauses) | **proved**, `Section3/`. Lemma 3.8 (iv) is proved in its corrected form (`0 < n`, `0 < k`) from `DimImageLowerBoundPos`; Proposition 3.12's decomposition clause from `cutIsPartition` and `cellPartitionIsCut` |
| uniform finiteness of finite fibres over a 1-dimensional base | **proved**, three independent proofs (`Section3/UniformFiniteness.lean`, `Section3/WindowLocus.lean`) |
| Theorem 3.6 (cell decomposition) | **proved in every dimension, in both forms**: the adapted `IsCellPartitionAdapted` form the rest of the tree consumes (`theorem36Hypothesis_unconditional`, `Section3/CR/Main.lean`) and the paper-literal inductive `IsDecomposition` form (`Section3/LiteralDecomposition.lean`), |
| Corollary 3.13 | **proved**, both clauses, with Theorem 3.6 as its only input |
| Lemma 4.1 | **proved** unconditionally (`lemma_4_1_unconditional`, `Section3/CR/Main.lean`); the paper's own route is `Extras/Alternatives/Section4/PaperRoute.lean` |
| Lemma 5.1 (Hausdorff measure under endomorphisms, projections, `O_n(ℝ)`) | **proved** (`Section5/Lemma51.lean`) — after repairing `eucOpNorm`, which was identically zero; see below |
| Proposition 5.2 (o-minimal dimension = Hausdorff dimension) | **proved** (`Section5/DimH.lean`), with an independent audit in `Extras/Checks/Section5/DimHAudit.lean` |
| Lemmas 5.3, 5.4 (`Vol(bd A) = 0` and its consequences) | **proved** (`Section5/FrontierNull.lean`) |
| Proposition 5.6 (rectifiability of definable sets) | **proved unconditionally** (`Section5/CompleteFinitenessGeneral.lean`), from cell decomposition and Sard nullity — Pila–Wilkie is not used |
| Lemma 5.8 and Federer 3.2.27's upper half | **proved**: Lemma 5.8 (`Section5/GeneralCrofton.lean`, four independent proofs in all), and Federer's upper half with the sharp constant `1` for measurable rectifiable sets (`Federer.measurable_rectifiable_pointCroftonUpperENN_one`, `Section5/FedererSharp.lean`; an independent proof with constant `9` in `Section5/FedererMain.lean`) |
| Theorem 5.7 (Federer 3.2.27) | **repaired and proved, both halves**: the paper's statement is false without Federer's measurability hypothesis, which `theorem_5_7` carries. Lower half `(∑ a_I²)^{1/2} ≤ H^j(A)` (`Federer.measurable_rectifiable_sqrt_sum_sq_fiberIntegral_le`, with an independent proof in `Extras/Alternatives/Section5/FedererLowerHalfAlternate.lean`), upper half with the sharp constant `1` (`Section5/FedererSharp.lean`, independent proof with constant `9` in `Section5/FedererMain.lean`), and the real-valued assembly with the finiteness `∑_I a_I(A) < ⊤` in `Section5/Theorem57.lean` |
| §6: Lemma 6.2 and Proposition 6.1 | **proved** (`Section6/Unconditional.lean`), with no `sorry` left in `Section6.lean`. Lemma 6.2 carries `BoundedFibers Z`, the paper's own hypothesis in force at that point — without it the statement is false for the paper's construction (`Extras/Counterexamples/Section6/Counterexample.lean`) |
| §7: the closed-fibre case and the reduction | **proved** (`Section7/ClosedFibres.lean`, `Section7/Reduction.lean`), over an arbitrary `OMinStructure` |
| **Theorem 1.3** | **proved** unconditionally as `theorem_1_3_unconditional`, and **proved in its purely semialgebraic form** as `theorem_1_3`, from the concrete o-minimal structure `semialgebraicStructure` (Tarski–Seidenberg) |
| Theorem 3.10, Corollary 3.11 (Pila–Wilkie) | open, deliberately not formalized, and cited by nothing; stated in `PilaWilkie.lean` |

The [axiom audit](scripts/CheckAxioms.lean) checks that headline theorems use only
`propext`, `Classical.choice` and `Quot.sound`. It also checks direct axiom uses
in each compiled module.

### What is still missing

**Pila–Wilkie** (`theorem_3_10`, `corollary_3_11`) — not formalized and not assumed anywhere.
These are the paper's only unformalized arguments: §3's reparameterization is replaced, not
reproduced, everywhere it is used.

Nothing else is missing, and nothing in the tree is under a licence other than Apache 2.0. The
Tarski–Seidenberg proof is the Tau Ceti library's (Apache 2.0), copied into `TauCeti/`,
and the proofs for §§2 and 5 adapt declarations from Tau Ceti (Minkowski's second theorem, the
adapted basis, the area formula), with its notice in their headers; see `NOTICE`. §3's cell decomposition follows the route of `github.com/tonysf/lean-OMIN`, which is
unlicensed, but its Lean code was written here. That was checked declaration by declaration on
2026-12-12, and the five declarations that matched were re-proved.

## The statement layer

[`Basic.lean`](CountingOMinimal/Basic.lean) collects the shared definitions.
The numbered statements in `Section2.lean` through `Section6.lean` import their proofs.
`Section5.lean` collects `Section5Sets.lean` and `Section5Area.lean`.
`Section7.lean` exposes the two steps used by Theorem 1.3.
Section-specific definitions live in `Section2Defs`, `Section3Defs` and `Section6.Defs`
so the proofs can import them independently.

The statements were audited line by line against the paper. **Four of them were false as our
layer first stated them** and now carry a repaired hypothesis: Lemma 3.8 (iv) needs `0 < n`,
`0 < k` (a machine-checked refutation sits beside the correction, `Section3/DimCell.lean`);
Proposition 5.2 needs `IsBounded A` for `H^d(A) < ∞`; Lemma 6.2 needs `BoundedFibers Z`; and
Theorem 5.7 needs Federer's `MeasurableSet A`. A fifth was a defect in our own definition rather
than in a statement: `eucOpNorm` was the `sSup` of an upward-closed, unbounded set, hence
identically `0`, which made Lemma 5.1 false; it is now the `sInf`, i.e. the operator norm
(`Section5/LinearImageBound.lean` proves `eucOpNorm_eq_opNorm`), and Lemma 5.1 is proved against it.
All of this, paper error versus our error, is written up in
[docs/paper-errata.md](docs/paper-errata.md).

The root module `CountingOMinimal` imports every statement file except `PilaWilkie.lean`, so
`import CountingOMinimal` gives Theorem 1.3 and every proved paper item, and `sorryAx` never enters
its import cone.

## Layout

[**toMathlib**](toMathlib/README.md) collects reusable results by proposed Mathlib pull
request. The index links to the proofs and records dependencies between proposals.
The original import paths remain available.

    CountingOMinimal.lean      the root module: every proved paper item, Theorem 1.3 included
    CountingOMinimal/
      Basic.lean, Basic/       Space, Definability, Lattice, Geometry
      Davenport/               re-exports of toMathlib.Davenport
      SectionN.lean            entries for §§2–7
      Section2/                lattice geometry, Minkowski, Cassels and the uniform estimate
      Section3/                definability, cell decomposition and uniform finiteness
      Section4/                uniform Davenport constant
      Section5/                measure, dimension, rectifiability and projection bounds
      Section6/                comparison of arbitrary and coordinate projections
      Section7/                HasCountingBound, compact fibres and the frontier reduction
      Theorem13/OMinimal.lean  the general theorem
      Theorem13.lean           both the general and the semialgebraic results
      TarskiSeidenberg.lean    semialgebraic projection theorem from Tau Ceti
      PilaWilkie.lean          two unproved statements outside the root module
    toMathlib/                 proposed Mathlib contributions, one directory per PR
    Extras/                    supplementary material, 78 files, ~35 300 lines, in section subfolders
      Counterexamples/          9 files,   ~3 000 lines   statements and routes shown false,
                                                          several cited in docs/paper-errata.md
      Alternatives/            11 files,   ~7 500 lines   second proofs of results proved in
                                                          CountingOMinimal/ (Cassels, Lemma 5.8,
                                                          the lower half of Theorem 5.7, …)
      Checks/                   4 files,     ~510 lines   referee and audit restatements
      Supplements/             54 files,  ~24 300 lines   further and partial results (Minkowski
                                                          II's lower bound, Lemma 5.8 for j = 1, 2,
                                                          surfaces in ℝ³, …) and superseded routes
    TauCeti/                 179 files,  ~50 600 lines   Tau Ceti's proof of Tarski–Seidenberg by
                                                          cylindrical algebraic decomposition,
                                                          copied, 5 files patched (Apache 2.0, NOTICE)
    docs/                      paper-errata.md, minkowski-blueprint.md, pin-probe.md, audits/
    scripts/                   check_tauceti.sh, CheckAxioms.lean: the checks CI runs
    .github/workflows/ci.yml   CI: build, Tau Ceti integrity, axioms

`CountingOMinimal/` holds only what the root module imports, plus `PilaWilkie.lean`; nothing in it
imports `Extras/`. The `toMathlib` library depends only on Mathlib.
Several files in `CountingOMinimal/Section3/` and `Section5/` still prove a named residual on the
way to a paper statement rather than a paper statement itself. A directory's size is therefore not
a measure of what remains: the honest ledger is the two `sorry`s above.

## Toolchain

Lean `v4.38.0-rc1` (`lean-toolchain`) and Mathlib `38b052b30f923f32ed8dc036e833f3ae0dc6a526`
(2026-12-19), pinned in `lakefile.toml` and `lake-manifest.json`. Moving here from the previous
pin `a7bad5ae` (2026-12-09, the commit the copied Tau Ceti files are built on upstream; 268 Mathlib
commits earlier) took two renamed arguments in our own files (`isPreconnected_univ` and
`Fin.appendIsometry` now name their type `X`, not `α`) and small proof repairs in five of the
copied Tau Ceti files, mostly because `Finsupp.single_apply` now reads `if a' = a`. Those repairs
are `TauCeti/local-changes.patch`; `TauCeti/README.md` says how to bump again.

## Building

To build and audit just the paper and its dependencies, run

    lake exe cache get
    lake build CountingOMinimal toMathlib
    lake env lean --run scripts/CheckAxioms.lean --paper

For only the general theorem, use `lake build CountingOMinimal.Theorem13.OMinimal`.

The four libraries in `lakefile.toml` each have a glob covering every module in
their directory. Run `lake build toMathlib` to check just the proposed contributions.
The corresponding axiom check is `lake env lean --run scripts/CheckAxioms.lean --toMathlib`.
The default `lake build` also builds the paper and `Extras/`. The vendored `TauCeti`
library uses the options described in [its README](TauCeti/README.md).

CI (`.github/workflows/ci.yml`) runs three steps, which can also be run locally from the repository
root:

    scripts/check_tauceti.sh                      # TauCeti/ is upstream + local-changes.patch
    lake build
    lake env lean --run scripts/CheckAxioms.lean  # axioms, after the build

`scripts/CheckAxioms.lean` fails if a headline theorem (`theorem_1_3`, `theorem_1_3_unconditional`,
the paper's other numbered results, selected Mathlib candidates, Tarski–Seidenberg) depends on an axiom
beyond `propext`, `Classical.choice` and `Quot.sound`, or if any declaration of any module, the ones
no other module imports included, uses `sorry` or another axiom directly. The only exception is the
two Pila–Wilkie statements in `PilaWilkie.lean`. When a headline theorem is renamed, update the list
at the top of the script. The workflow only builds and checks: it publishes no documentation and
creates no releases, the two things that made the earlier workflows, removed on 2026-12-04, fail or
act unasked.

The pinned toolchain has to be the one on `PATH` (`lake --version` reports Lean `4.38.0-rc1`); with `elan`
installed `lean-toolchain` arranges that, and without it a different Lean corrupts the build
artefacts. A single file can be checked without a full build, from the repository root:

    lake env lean CountingOMinimal/Section5/FedererSharp.lean

## Documentation

* [docs/paper-errata.md](docs/paper-errata.md) — every mistake found, separated into errors in the
  paper, proof-level findings, typos, and defects of our own statement layer.
* [docs/minkowski-blueprint.md](docs/minkowski-blueprint.md) — Minkowski's second theorem: both
  bounds, the two architectures tried, and why the crude one could never be sharpened.
* [docs/pin-probe.md](docs/pin-probe.md) — a historical measurement (2026-12-04) of the cost of
  moving between Lean and Mathlib pins, superseded by the current pin.

## Contributions

`master` is the default branch. Keep one mathematical topic per file and the import graph acyclic.
New paper statements go into `CountingOMinimal/SectionN.lean` with the paper's numbering opening
the docstring; their proofs go into `CountingOMinimal/SectionN/`, which `lake build` compiles
automatically. A proof may use the definitions of `Basic.lean`, `Section2Defs.lean` and
`Section3Defs.lean`, but not a `sorry`-ed theorem, and nothing `sorry`-ed or `axiom`-ed may enter
the import cone of the root module `CountingOMinimal`.

Put reusable results that can be stated independently of the paper in `toMathlib/`.
Group them by proposed PR and record dependencies in [the index](toMathlib/README.md).
Keep applications to the paper's definitions in the corresponding section.

A supplementary file the root module does not import (a counterexample, a second proof, an audit, a result the
paper does not need) goes into the matching folder of `Extras/` instead, under its section
subfolder; `Extras/README.md` describes the four folders. Files in `CountingOMinimal/` must not
import `Extras/`.

## Licence

**Apache License 2.0, © 2026 Fabrizio Barroero** — the full text is in [LICENSE](LICENSE), and the
source files carry `Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license`.

`TauCeti/` holds 179 files of the Tau Ceti library (`github.com/TauCetiProject/TauCeti`, commit
`2e7315c3`). They are copied unmodified except five whose proofs were adapted to the current
Mathlib (each says so in a comment; the changes are `TauCeti/local-changes.patch`), are released
under the same Apache 2.0 licence and keep
their own copyright headers (The Tau Ceti contributors, Lean FRO, LLC, Chris Birkbeck); see
[NOTICE](NOTICE) and [TauCeti/README.md](TauCeti/README.md).

The geometry of numbers and area formula proofs include declarations adapted from
Tau Ceti (commit `fe8dc169`). [NOTICE](NOTICE) maps the current files to their upstream
sources. The corresponding headers preserve the copyright notices and name the
adapted declarations.

`NOTICE` also acknowledges `github.com/tonysf/lean-OMIN`, whose route §3's cell decomposition
follows; none of its code is included.
