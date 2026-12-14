# S0 — TauCeti pin probe

Measurement, no decision (a historical record: the development log it accompanied, `docs/plan.md`,
was removed in `d76d43c` and is in the git history). Raw logs: `.scratch/s0/{probe.log,build-rc1.log,
build-rc2.log,cache-rc1.log,numbers.txt}`; the runner is `.scratch/s0/probe.sh`.

Run 2026-12-04 21:25–21:40 UTC on this VM (4 CPUs, 15 GB RAM, 199 GB free at the start).

## Question

Can this repository depend on `TauCetiProject/TauCeti` (commit
`63a91ecb510db982ce6fa91790b8b14cf480c8f4`, 2026-12-04, Lean `v4.37.0-rc1`, Mathlib
`9a422c5b`)? Four numbers, at both pins:

- (a) errors when building the thirteen modules of the paper that TauCeti is supposed to
  supply, at Mathlib `0c200c9b`/`v4.37.0-rc2` (ours) versus `9a422c5b`/`v4.37.0-rc1` (its);
- (b) whether a file without a `module` header can import TauCeti;
- (c) wall clock and disk for the cone;
- (d) whether prebuilt oleans are fetchable, or the cone must be compiled from source.

## Method

Two checkouts of the same TauCeti commit, each with its own `.lake`:

- **rc1 arm** — TauCeti's `lean-toolchain` (`v4.37.0-rc1`, downloaded: 629 MB, 10 s,
  3.4 GB installed) and its `lake-manifest.json` (Mathlib `9a422c5b`), then
  `lake exe cache get` and `lake build <target>` per target.
- **rc2 arm** — our `lean-toolchain` (`v4.37.0-rc2`), our `lake-manifest.json` with the
  `mathlib` entry rewritten to `rev = 0c200c9b…` and `inputRev = master` (TauCeti's
  `lakefile.toml` requires Mathlib at `master`), and `.lake/packages` a **hardlink copy** of
  this repository's already-built packages — so Mathlib is not rebuilt, which is sound only
  because the manifest pins the same commit.

Targets (13): `MeasureTheory/Group/GeometryOfNumbers/SuccessiveMinima`,
`NumberTheory/GeometryOfNumbers/{MinkowskiSecond,Covolume/Basic,BoundaryCount,LatticePointCount,SupNormMinima}`,
`MeasureTheory/Function/AreaFormula/{Lipschitz,Multiplicity}`,
`Geometry/MeasureTheory/Rectifiable/AreaFormula`, `ModelTheory/OMinimal/{Basic,Topology}`,
`Geometry/RealAlgebraic/Semialgebraic/Dimension/Basic`, `Geometry/RealAlgebraic/Semialgebraic/OMinimal`.

## Results

| | rc2 arm (ours) | rc1 arm (TauCeti's) |
|---|---|---|
| targets built | **6 / 13** | **13 / 13** |
| error lines | 109 (17 distinct texts) | 0 |
| failing source files | 12 | 0 |
| TauCeti modules compiled | 833 | 1024 |
| wall clock, 13 targets | 350 s | 479 s |
| disk for the arm | 1.06 GB (Mathlib hardlinked) | 11.2 GB |

At rc2 the six that build are `SuccessiveMinima`, `BoundaryCount`, `LatticePointCount`,
`OMinimal.Basic`, `OMinimal.Topology`, `Semialgebraic/OMinimal`; the seven that fail are
`MinkowskiSecond`, `Covolume/Basic`, `SupNormMinima`, `AreaFormula/{Lipschitz,Multiplicity}`,
`Rectifiable/AreaFormula`, `Semialgebraic/Dimension/Basic`.

The 12 files that break at rc2, by failure mode:

- **deprecated names promoted to errors** by TauCeti's `warningAsError = true` (4 files):
  `LinearAlgebra/Matrix/Triangular` (`Subtype.strictMono_coe`),
  `Topology/Algebra/ContinuousMonoidHom/Basic` (`pow_apply`, `mul_apply`, `coe_one`,
  `one_toFun`), and the same within `MeasureTheory/Function/LpSeminorm/{AddMeasure,CompareExp}`.
- **structure syntax changed between the two release candidates** (2 files):
  `LinearAlgebra/Matrix/Symmetric` and `LinearAlgebra/QuadraticForm/Basic`
  (`Invalid alternative name 'h': Expected 'mk'`).
- **module-system duplicate declarations** (1 file): `LinearAlgebra/Prod`
  (`LinearMap.snd_comp_prodMap` and `prodMap_comp_inl` already declared).
- **real tactic/type breakage** (5 files): `Analysis/InnerProductSpace/Adjoint`,
  `GroupTheory/Finiteness`, `MeasureTheory/Function/Lp/LinearIsometry`,
  `MeasureTheory/Function/LpSeminorm/{Lintegral,Comp}`.

`declaration uses 'sorry'` lines in the log are knock-on: a declaration that fails to
elaborate is filled with `sorryAx`, and downstream declarations report it. They are not
sorries in TauCeti's source.

**(b) module header.** A file with no `module` header, containing only
`import TauCeti.ModelTheory.OMinimal.Basic` and `example : True := trivial`, elaborates with
exit 0 and **no warnings** in both arms. The mixing is a non-issue, as expected.

**(c) wall clock and disk.** See the table. The expensive parts are the Lean toolchain
(629 MB download, 3.4 GB installed, 10 s on this VM's link), Mathlib's oleans and the
1024-module TauCeti cone. A full rc1 arm costs 11.2 GB; the rc2 arm costs 1.06 GB on top of
this repository because Mathlib is reused.

**(d) oleans.** `lake exe cache get` fetches Mathlib's oleans at `9a422c5b`: 9166 files,
7.26 GB, **51 s**. It does **not** fetch TauCeti's own artifacts: the cone was compiled from
source (1024 modules, 479 s ≈ 0.5 s/module), even though its lakefile sets
`platformIndependent = true`. No published cache for the package was found in this flow.

## What this means for D1

- Depending on TauCeti **at `v4.37.0-rc2`** costs a patched copy: 12 files break, ~4 of them
  only because deprecations are errors in TauCeti's own `leanOptions`. A git dependency
  cannot carry those patches; it would need a fork, or a local `path` dependency with the
  patches and `warningAsError` relaxed.
- Moving **the whole repository to `v4.37.0-rc1` + Mathlib `9a422c5b`** costs: a toolchain
  download (10 s), Mathlib's cache (51 s), a rebuild of this repository's five modules, and
  then 8 minutes for TauCeti's cone once. **0 errors.** That is the cheaper option by a wide
  margin, and it was the plan's option 2.
- Either way the o-minimal half still needs lean-OMIN (§1.2) or a semialgebraic
  stratification; TauCeti has no cell decomposition or triangulation.

## What was not tested

- Only the cone of those 13 modules, not TauCeti's whole library (57,663 `.lean` files).
- Only `lake build`, not TauCeti's axiom audit or its linter contract.
- The rc2 patches were not attempted: the count is 12 files, but the effort per file is a
  guess.
- Nothing here says the *semialgebraic* route compiles against TauCeti's
  `Semialgebraic/OMinimal.lean`: that module builds, but no lemma of the paper was stated
  against its API.

## Outcome — read this before acting on the numbers above

The measurement was superseded by the decision, in four steps:

1. On these numbers D1 went to option 2: the repository moved to `v4.37.0-rc1` + Mathlib
   `9a422c5b` (`02e8833`, 2026-12-05), and this file's 13/13-versus-6/13 was the reason.
2. Then the author declined the TauCeti dependency altogether, so the reason for that move
   disappeared, and the pin is to return to `v4.37.0-rc2` / `0c200c9b` — where Davenport was
   written and which is the newer release candidate. That repin is queued behind two in-house
   runs; the tree is still at rc1.
3. So nothing here is a live recommendation. It is the record of a road measured and not taken,
   and it stays useful for two things: the per-module cost of a Lean toolchain swap on this VM
   (10 s download, 3.4 GB, 51 s for Mathlib's cache, ~0.5 s per module of a foreign cone), and
   the exact list of what breaks when a large third-party Lean project meets a different
   Mathlib release candidate.
4. Addendum, 2026-12-13. The repin of step 2 was made on 2026-12-06 (`70643c1`). Later,
   Tarski–Seidenberg brought TauCeti back in a different form. It is still not a dependency, but
   179 of its files, the proof of Tarski–Seidenberg by cylindrical algebraic decomposition, are
   copied unmodified into `TauCeti/` (Apache 2.0, `517a013`). For that, Mathlib moved to
   TauCeti's pin `a7bad5ae` (`e7bc6c9`), with Lean staying at `v4.37.0-rc2`. The move cost three
   renames of deprecated lemmas in this repository and nothing in the copied files. The current
   pin and how to change it are in the README's Toolchain section and in `TauCeti/README.md`.

Consequence worth keeping in view: with no dependency, **Minkowski's second theorem and
Cassels' Lemma 8 were ours to prove**. Both now are — Minkowski's second theorem with the sharp
constant, in `Section2/MinkowskiSharp.lean`, by the *folding* argument read off TauCeti's
`MinkowskiSecond.lean` and re-formalised here — and §2 states them as explicit
hypotheses (`hMin`, `hCassels`) rather than silently importing them.
