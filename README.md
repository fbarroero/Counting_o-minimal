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

`lake build` is green at 18 887 jobs, almost all of them Mathlib. **Theorem 1.3 is proved**:
`theorem_1_3_unconditional` (`Theorem13.lean`) is the paper's theorem for a definable family in an
arbitrary o-minimal structure, with no hypothesis beyond the paper's, and
`theorem_1_3_ominimal` is the same statement carrying the paper's `ReparameterizationHypothesis`
— which is not used. Pila--Wilkie is nowhere on the critical path: §3's cell decomposition, §5 and
§6 are proved unconditionally, and §7's two steps are in `Section7/`. Every one of those
declarations prints exactly `[propext, Classical.choice, Quot.sound]`.

**Four** declarations are still `sorry`ed in the whole tree, and none of them is used by
Theorem 1.3: Pila–Wilkie's `theorem_3_10` and `corollary_3_11` (deliberately not formalized),
`theorem_5_7` (repaired statement; its upper half is proved in `ℝ≥0∞` form with constant 1), and
the purely semialgebraic `theorem_1_3` (Tarski–Seidenberg).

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
| Lemmas 3.1, 3.4, 3.8 (i)–(iv), 3.15; Proposition 3.12 (both clauses); Proposition 3.14 (both clauses) | **proved**, `CountingOMinimal/Section3/`, and imported by `Section3.lean` itself, which is `sorry`-free except for the four items listed below. Lemma 3.8 (iv) is proved in its corrected form (`0 < n`, `0 < k`) from `DimImageLowerBoundPos`; Proposition 3.12's decomposition clause from `cutIsPartition` and `cellPartitionIsCut` |
| uniform finiteness of finite fibres over a 1-dimensional base | **proved**, three independent proofs (`Section3/UniformFiniteness.lean`, `Section3/WindowLocus.lean`) |
| Theorem 3.6 (cell decomposition) | **proved in every dimension in the form Corollary 3.13 consumes** — `IsCellPartitionAdapted`, `theorem36Hypothesis_unconditional`, `Section3/CR/Main.lean`. The paper-literal `IsDecomposition` form is open for `n ≥ 2` and does **not** follow from the adapted one (machine-checked: `Section3/Bridge.lean`'s `cellPartition_not_isDecomposition`) |
| Corollary 3.13 | **proved**, both clauses, with Theorem 3.6 as its only input (`h313_of_theorem_3_6`) |
| Lemma 4.1 | **proved** unconditionally (`lemma_4_1_unconditional`, `Section3/CR/Main.lean`); paper-literal statement in `Section4.lean`, proofs in `Section4/` |
| the two definability facts of §6 (`O_n(ℝ)` is definable; the incidence set of (6.2) is definable) | **proved**, `Section3/Section6Definability.lean`, and imported by `Section6.lean` itself, so the §6 statement layer no longer `sorry`s them |
| `eucOpNorm` (Lemma 5.1's `‖φ‖_op`) | **was identically zero**: defined as the `sSup` of an upward-closed set of Lipschitz bounds, which is unbounded, so Lemma 5.1 was false (machine-checked: identity on `ℝ¹`, `A = univ`). Repaired to the `sInf` — the operator norm — with `Section5/LinearImageBound.lean` proving `eucOpNorm_eq_opNorm`; the lemma is now true and proved. See `docs/plan.md` §5ap |
| Lemma 3.8 (iv) | **false** as the paper's phrasing suggests; the corrected form (`0 < n`, `0 < k`) is **proved** (`Section3.lean`, from `DimImageLowerBoundPos`), with the refutation kept beside it (`Section3/DimCell.lean`) |
| Theorem 3.10, Corollary 3.11 (Pila–Wilkie) | open, deliberately not formalized; **nothing cites them** — the `ReparameterizationHypothesis` of `Theorem13.lean` is a statement of Corollary 3.11 that the proof of Theorem 1.3 does not use |
| §5 (Lemmas 5.1, 5.3, 5.4, 5.8; Propositions 5.2, 5.6; Theorem 5.7) | **every item but Theorem 5.7 proved**: Lemma 5.1 (`Section5/Lemma51.lean`, after the repair of `eucOpNorm` — see below), Lemmas 5.3/5.4 (`Section5/FrontierNull.lean`), Lemma 5.8 (`Section5/GeneralCrofton.lean`), Proposition 5.2 (`Section5/DimH.lean`), Proposition 5.6 (`Section5/CompleteFinitenessGeneral.lean`) | **Lemmas 5.3, 5.4 and 5.8 proved** (`Section5/FrontierNull.lean`, `Section5/GeneralCrofton.lean` — the coordinate Crofton inequality, verbatim) and **Proposition 5.6 proved** (unconditionally, no Pila–Wilkie). Lemma 5.1 and Proposition 5.2 remain. Theorem 5.7's literal statement is **false** — `IsHJRctifiable` does not require measurability and `∫⁻` of a non-measurable function is its inner integral (Vitali-diagonal witness); the **repaired upper half is proved** with the paper's constant `1` for measurable sets (`Section5/FedererSharp.lean`, an independent proof with constant `9` in `FedererMain.lean`); the lower half is not proved and the statement needs a fidelity decision — see `docs/plan.md` §5ag |
| **§7 and Theorem 1.3** | **proved**: `theorem_1_3_unconditional` — the paper's theorem, no reparameterization hypothesis — plus `theorem_1_3_ominimal` (same, with the unused hypothesis). §7's closed-fibre case (`Section7/ClosedFibres.lean`) and the `clFamily`/`bdFamily` reduction (`Section7/Reduction.lean`) are proved for an arbitrary `OMinStructure`, and `Theorem13/Semialgebraic.lean` reduces the purely semialgebraic form to `Nonempty OMinStructure` (Tarski–Seidenberg), the only form of the theorem not proved |
| §6 (Lemma 6.2, Proposition 6.1) | **CLOSED, unconditionally** (`Section6.lean` has no `sorry`): Lemma 6.2 with `BoundedFibers Z` — which is the paper's own hypothesis in force at that point, the unbounded form being false for the paper's construction (`Section6/Counterexample.lean`) — and Proposition 6.1 in the paper's quantifier order. All four §6 declarations print exactly `[propext, Classical.choice, Quot.sound]` |
| §7 and Theorem 1.3, in both forms | statements only |

Every theorem above marked proved has axiom print exactly `[propext, Classical.choice,
Quot.sound]`; they were checked with `#print axioms` at this commit.

The §2 error term carries two hypotheses: a Davenport constant for the transformed set (the
paper's own) and Proposition 6.1's estimate `V'_j ≤ B · V_j`. **That second one is now a theorem**
(`CountingOMinimal.proposition_6_1`, §6 closed); the §2 chain still states it as an explicit
hypothesis, and wiring the proof in is a mechanical refactor not yet done.

### What is still missing, and in what order

**Theorem 1.3 is done**, and so is every paper item except four:

1. **Theorem 5.7's two real-valued halves** — the statement is repaired (it carries Federer's
   measurability hypothesis, without which it is false). The upper half is proved in `ℝ≥0∞` form
   with the constant `1` (`Section5/FedererSharp.lean`, plus an independent constant-9 proof); what
   is missing is the lower half `(∑ a_I²)^{1/2} ≤ H^j(A)`, and the passage from the `ℝ≥0∞` form to
   the `ℝ`-valued form, which needs `∑_I a_I(A) < ⊤`.
2. **Pila–Wilkie** (`theorem_3_10`, `corollary_3_11`) — deliberately not formalized, and not
   assumed anywhere.
3. **`theorem_1_3`, the purely semialgebraic form** — reduced, exactly, to `Nonempty OMinStructure`
   (Tarski–Seidenberg) in `Theorem13/Semialgebraic.lean`; `theorem_1_3_of_nonempty_structure` is
   that implication, proved.

The paper-literal Theorem 3.6 (`IsDecomposition`) is proved: `Section3/LiteralDecomposition.lean`,
with a second, independent proof verified in `.ultramath/smxg9uxjw/m2/Main.lean`.

Pila–Wilkie's reparameterization theorem (Theorem 3.10 / Corollary 3.11) is deliberately not
formalized, and it is not assumed anywhere: the paper's Theorem 1.3 is
`theorem_1_3_unconditional` (`Theorem13.lean`), and `theorem_1_3_ominimal` carries
Corollary 3.11 only as an unused hypothesis (`ReparameterizationHypothesis`), never as a
`sorry`-theorem and never as an axiom.

## The statement layer

The paper's interface plus its numbered statements are the top-level files: `Basic.lean` holds
the definitions (`Space`, `OMinStructure`, `IsCell`, `dim`, `IsParameterization`, …), and
`Section2.lean` … `Section7.lean` plus `Theorem13.lean` hold the paper's items as
`theorem … := by sorry` — **four** of them at this commit: `theorem_3_10` and `corollary_3_11`
(Pila–Wilkie), `theorem_5_7` (repaired statement; upper half proved in `ℝ≥0∞` form) and
`theorem_1_3` (the purely semialgebraic form, which needs Tarski–Seidenberg). §2, §4, §5's sets and
measure items, §6 and §7 are fully proved, as are 20 of §3's 22 items. The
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
