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

`lake build` is green at 18 607 jobs, almost all of them Mathlib (measured at the reorganization
commit; the count moves as work lands). **Theorem 1.3 is not proved.** What is proved is the
lattice-counting half of the paper (§§2 and 4, complete, with no `sorry` and no `sorryAx`
anywhere in §2), and §3's cell decomposition (Theorem 3.6) in every dimension, with Corollary
3.13 and Lemma 4.1 as its consumers; §§5–7 and with them the main theorem are statements so far.

One Lean library, with one glob (`CountingOMinimal.*` in `lakefile.toml`), so `lake build`
compiles every module under `CountingOMinimal/` and no module can rot outside the build graph.
The root module `CountingOMinimal` still imports only `Davenport/`, so `import CountingOMinimal`
gives an import cone with no `sorry` in it; the statement layer is `sorry`-ed in places and lives
outside that cone.

| paper item | state |
|---|---|
| Theorem 1.1 (Davenport) | **proved**, `CountingOMinimal/Davenport/` |
| Lemma 2.1 | **proved**, `Section2.lean` |
| Lemma 2.2 | **proved** with the paper's constant `2^j/B_j`, `Section2.lean` |
| Cassels' Lemma 8 | **proved**, three independent proofs (`Section2/Cassels*.lean`) |
| Lemma 2.4 | **proved**, `Section2/Lemma24.lean` |
| Minkowski's second theorem | **proved two-sided for an arbitrary convex body**: `2^n/n! · det Λ ≤ (λ₀⋯λₙ₋₁)·vol K ≤ 2^n · det Λ` (`Section2/MinkowskiSecondBoth.lean`, from `MinkowskiSecondUpper`/`Lower`, by Davenport's folding argument and the weighted cross-polytope). The ball case is `Section2/MinkowskiSharp.lean` |
| §2's error term, one constant uniform in `Λ` | **proved** (`section2_mainSum_bound_unconditional`, `Section2/Chain.lean`) |
| Lemmas 3.1, 3.4, 3.8 (i)–(iii), 3.15; Proposition 3.12 (fibres of cells are cells); Proposition 3.14 (both clauses) | **proved**, `CountingOMinimal/Section3/` |
| uniform finiteness of finite fibres over a 1-dimensional base | **proved**, three independent proofs (`Section3/UniformFiniteness.lean`, `Section3/WindowLocus.lean`) |
| Theorem 3.6 (cell decomposition) | **proved in every dimension in the form Corollary 3.13 consumes** — `IsCellPartitionAdapted`, `theorem36Hypothesis_unconditional`, `Section3/CR/Main.lean`. The paper-literal `IsDecomposition` form is open for `n ≥ 2` and does **not** follow from the adapted one (machine-checked: `Section3/Bridge.lean`'s `cellPartition_not_isDecomposition`) |
| Corollary 3.13 | **proved**, both clauses, with Theorem 3.6 as its only input (`h313_of_theorem_3_6`) |
| Lemma 4.1 | **proved** unconditionally (`lemma_4_1_unconditional`, `Section3/CR/Main.lean`); paper-literal statement in `Section4.lean`, proofs in `Section4/` |
| the two definability facts of §6 (`O_n(ℝ)` is definable; the incidence set of (6.2) is definable) | **proved**, `Section3/Section6Definability.lean`, and imported by `Section6.lean` itself, so the §6 statement layer no longer `sorry`s them |
| Lemma 3.8 (iv) | **false** as written in the statement layer; the corrected version is open (`Section3/DimCell.lean`) |
| Theorem 3.10, Corollary 3.11 (Pila–Wilkie) | open; carried as an explicit hypothesis where used |
| §5 (Lemmas 5.1, 5.3, 5.4, 5.8; Propositions 5.2, 5.6; Theorem 5.7) | **Lemmas 5.3 and 5.4 proved in full** (`Section5/FrontierNull.lean`, `Section5/Lemma54Projections.lean`: a definable set has null frontier, and `V_j(Z_T) = V_j(cl Z_T)`), plus: rectification modulo null sets in every dimension; **Proposition 5.6 for `d = 1` in every ambient dimension and for `d = 2` with `n ≤ 3`, unconditionally**; the C¹ locus density theorem; many structured `d = 2` families; and the reduction of general `d = 2` to two named inputs — see `docs/plan.md` §5t–§5ac. Lemma 5.8 is reduced to one cell-level statement (§5af) and, at `j = 2`, to the point-Crofton inequality for planar definable sets (§5ag). Theorem 5.7 is open, and **false as quoted**: it needs `A` measurable (Vitali counterexample, §5ag) |
| §6 (Lemma 6.2, Proposition 6.1) | **proved from four named inputs** (`Section6/`): the paper's Lemmas 5.8 and 5.4, plus `BoundedDefinableHFinite` and the *positive-target* cell-image lower bound (the missing half of the corrected Lemma 3.8 (iv); its literal form without `0 < k` is false, `Section3/DimImageRefutation.lean`). `Section6/HFinite.lean` derives `BoundedDefinableHFinite` from §5's finite Lipschitz chart property, proves it unconditionally for `j ≤ 1`, and for `j ≤ 2` from 2-cell `H²`-finiteness; `Section6/MCellFinite.lean` proves it unconditionally for ambient dimension `≤ 3` (every `j`) and derives it from the M-cell chart property in general; `Section5/Lemma54Projections.lean` proves Lemma 5.4's projection clause, with only `V n (closure A) j ≤ V n A j` missing. For the open `j = 2`, `n ≥ 4` case, `Section6/VectorJacobianAtlas.lean` reduces it to constructing a finite atlas of derivative-bounded or minor-controlled coordinate-pair charts. `lemma_6_2` carries `BoundedFibers Z`, which is the paper's own hypothesis in force at that point; the unbounded form fails for the paper's construction (`Section6/Counterexample.lean`) |
| §7 and Theorem 1.3, in both forms | statements only |

Every theorem above marked proved has axiom print exactly `[propext, Classical.choice,
Quot.sound]`; they were checked with `#print axioms` at this commit.

The §2 error term still carries two hypotheses of the paper's own: a Davenport constant for the
transformed set, and Proposition 6.1's estimate `V'_j ≤ B · V_j`. The second one is a theorem of
§6 that is not proved here yet.

### What is still missing, and in what order

Theorem 1.3 needs §7's assembly, which needs §6 (Lemma 6.2, Proposition 6.1) and §5 (Lemmas
5.3/5.4 and the rectifiability behind Propositions 5.2/5.6). §3's decomposition, which both
rested on, is done in the form they consume — Theorem 3.6 as a cell partition; its paper-literal
`IsDecomposition` form is open, but nothing in the paper's chain needs it. So the open frontier
of the whole project is, in order:

1. §5 — the area formula and the rectifiability items: `lemma_5_8` (which §6 consumes), the
   finiteness clause `BoundedDefinableHFinite`, and the rectifiability behind Propositions 5.2/5.6.
   `H_coord_subspace` and `H_card_eq_volume` are done (`Section5/MeasureNormalization.lean`).
2. §6 — done modulo `OrthogonalDimensionReflection` (dimension is not lost under an isometry) and
   the §5 inputs named in `Section6/Core.lean`.
3. §7's assembly, i.e. Theorem 1.3.

Pila–Wilkie's reparameterization theorem (Theorem 3.10 / Corollary 3.11) is deliberately not
formalized: the semialgebraic form of Theorem 1.3 (`theorem_1_3`) is unconditional, and the
o-minimal form (`theorem_1_3_ominimal`) takes Corollary 3.11 as an explicit hypothesis
(`ReparameterizationHypothesis`), never as a `sorry`-theorem and never as an axiom.

## The statement layer

The paper's interface plus its numbered statements are the top-level files: `Basic.lean` holds
the definitions (`Space`, `OMinStructure`, `IsCell`, `dim`, `IsParameterization`, …), and
`Section2.lean` … `Section7.lean` plus `Theorem13.lean` hold the paper's items as
`theorem … := by sorry` — 38 of them at this commit, read off the build's `sorry` warnings: 22 in
§3, 10 in §5, 2 in §6, 2 in §7 and 2 in Theorem 1.3. §2's and §4's items are all proved, and §6's
two unnumbered definability facts are proved and imported by `Section6.lean` itself. The
docstring of each opens with the paper's
numbering, and the statements were audited line by line against the paper; the defects found that
way are recorded in [docs/plan.md](docs/plan.md). Two of them are worth knowing before reading
the code: Lemma 3.8 (iv) is false as the paper's phrasing suggests and carries `0 < n`, `0 < k`
here (a machine-checked refutation sits beside the correction), and Proposition 5.2 bounds the
Hausdorff measure of `A` under an explicit `IsBounded A`, because it is false for unbounded `A`.

The statement files are not imported by the root module, so `sorryAx` never enters the import
cone of `CountingOMinimal`.

**§2 is sorry-free, and it is the one section whose statement file imports its proofs.**
`Section2.lean` imports `Section2/Lemma24`, `Section2/MinkowskiSharp` and `Section2/Cassels`,
because the objects those proofs need — `Σ_I`, `gram`, `coordProjection`, `volDI` — were split
out into `Section2Defs.lean`. So `lemma_2_1`, `lemma_2_2`, `lemma_2_4` and
`exists_cassels_basis` are theorems there, and nothing in §2 depends on `sorryAx`.
`Section4.lean` is the other statement file that imports its proof (`Section3/CR/Main.lean`).

The last of them was the interesting one. Lemma 2.2's constant `2^j/B_j` is Minkowski's second
theorem in *sharp* form, and the rounding induction that §2 originally used cannot reach it — its
constant grows like `C^(n(n-1)/2)` while the sharp one grows like `2^n/B_n`, so no improvement of
the rounding factor suffices. `Section2/Lemma22Reduction.lean` machine-checks that Lemma 2.2 is
*equivalent* to that sharp bound, so there was no way around it.

The sharp bound is TauCeti's proof, re-formalised here: `Section2/FoldingCore.lean` folds a set
modulo `ℤⁿ` into the unit cube and trades an unfolding estimate against a dilation estimate,
`Section2/AdaptedBasis.lean` supplies the `ℤ`-basis of an arbitrary lattice adapted to the real
flag spanned by its successive-minima vectors, and `Section2/SuccMinGen.lean` carries the
successive minima measured by the gauge of an arbitrary convex body, with the bridge
`successiveMinGen_unitBall` to the paper's `eucNorm`-defined ones. On that architecture
`Section2/MinkowskiSharp.lean` is a three-line corollary of the general body theorem, and
`Section2/StatementCheck.lean` re-verifies §2's exported statements on every build.

## Layout

    CountingOMinimal.lean      the root module: Davenport's theorem only
    CountingOMinimal/
      Basic.lean               the definition layer (Definition 1.2 and every shared object)
      Section2.lean            §2's statements, proved — imports Section2/
      Section2Defs.lean        the objects §2's statements need (Σ_I, gram, coordProjection, volDI)
      Section3.lean            §3's statements
      Section4.lean            §4's statement (Lemma 4.1, proved) — imports Section3/CR/
      Section5Sets.lean        §5's statements: sets
      Section5Area.lean        §5's statements: the area formula
      Section6.lean            §6's statements
      Section7.lean            §7's statements
      Theorem13.lean           Theorem 1.3, both forms
      Davenport/               Theorem 1.1: Defs, OneDim, Mixed, Main, Convex
      Section2/                §2: sublattices, Lemma 2.4, Cassels, Minkowski II (both bounds,
                               arbitrary convex body), the chain, StatementCheck
      Section3/                §3: cells, monotonicity, cell decomposition, uniform finiteness
      Section4/                §4: Reduction (the paper's route) and Uniform (the cell-free route)
      Section5/                §5: the Hausdorff-versus-Lebesgue normalisation
      Section6/                §6: Lemma 6.2 (bounded) and Proposition 6.1, plus the counterexample
    docs/                      plan.md, ingredients.md, pin-probe.md, minkowski-blueprint.md

## Toolchain

Lean and Mathlib `v4.37.0-rc2`, pinned in `lean-toolchain`, `lakefile.toml` and
`lake-manifest.json`.

## Building

    lake exe cache get
    lake build

`lake build` builds the whole library — every module under `CountingOMinimal/`, because `globs`
in `lakefile.toml` is `CountingOMinimal.*` — and of its 18 607 jobs almost all are Mathlib. There
is no CI: the workflow files were removed on purpose, and builds are run locally. The pinned toolchain has to be the one on `PATH` (`lake --version` says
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
* [docs/minkowski-blueprint.md](docs/minkowski-blueprint.md) — Minkowski's second theorem: both
  bounds, the two architectures that were tried, and why the crude one could never be sharpened.
* [docs/pin-probe.md](docs/pin-probe.md) — the measurement behind the toolchain pin.

## Contributions

`master` is the default branch. Keep one mathematical topic per file and the import graph
acyclic. New paper statements go into `CountingOMinimal/SectionN.lean` with the paper's numbering
opening the docstring; their proofs go into `CountingOMinimal/SectionN/`, which `lake build`
compiles automatically. A proof may use the statement layer's definitions but not its `sorry`-ed
theorems, and nothing `sorry`-ed or `axiom`-ed may enter the import cone of the root module
`CountingOMinimal`.

## Licence

No licence has been chosen yet; the source files carry `Copyright: TBD`.
