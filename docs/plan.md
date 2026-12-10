# Next steps — plan

Written against `53ebbdd`; §5a records the decisions taken on 2026-12-04, §5b the state on
2026-12-06 after `S0`, `S1` and `S2` landed. **§1 below is kept current** (last refreshed
2026-12-09, after Theorem 1.3 was proved); everything from §2 onwards is a dated entry and is not
rewritten. Companion to [ingredients.md](ingredients.md),
which stays the status table for the paper's items, and to
[paper-errata.md](paper-errata.md), which holds the consolidated list of mistakes found. §2 below
records what TauCeti offered and why §4 changed; it is history now, since D1 went the other way.

## 1. Where we are

- **Theorem 1.3 is proved.** `theorem_1_3_unconditional` (`CountingOMinimal/Theorem13.lean`) is the
  paper's theorem for a definable family in an arbitrary o-minimal structure, with no hypothesis
  beyond the paper's own, and `theorem_1_3` is the purely semialgebraic form, from the concrete
  structure `semialgebraicStructure` (Tarski–Seidenberg, `TarskiSeidenberg/` together with
  `Theorem13/SemialgebraicStructure.lean`, commit `47feed7`). §5s–§5at below are the campaign that
  got there, and §5an is the entry that records it; §5aw withdraws the one statement that carried
  reparameterization as a hypothesis.
- **Two declarations in the whole tree are `sorry`ed, and none is used by Theorem 1.3**:
  `theorem_3_10` and `corollary_3_11` (Pila–Wilkie, deliberately not formalized and cited by
  nothing). Counted from the source (every `sorry` term outside comments), and cross-checked
  against the build's `sorry` warnings.
- **Every section of the paper is closed except the two items above.** §2 in full, with the
  paper's constant `2^j/B_j` in Lemma 2.2 (it is *equivalent* to Minkowski's second theorem in
  sharp form, `Section2/Lemma22Reduction.lean`), with Cassels' Lemma 8 proved three times over and
  Minkowski II two-sided for an arbitrary convex body; §3 complete except the two Pila–Wilkie
  items, in **both** forms of Theorem 3.6 (the adapted `IsCellPartitionAdapted` form the tree
  consumes, and the paper-literal inductive `IsDecomposition` form, §5aq); §4's Lemma 4.1
  unconditionally; §5 complete, Theorem 5.7 in its real-valued form included (§5av), with Prop 5.6
  proved without Pila–Wilkie; §6 with zero `sorry`s; §7 closed.
- **The statement layer is no longer a layer of shells.** The top-level files
  (`Basic.lean`, `Section2.lean` … `Section7.lean`, `Theorem13.lean`) still hold the paper's items
  with the paper's numbering in the docstring, but most of them now import their own proofs; the
  definitions the proofs need were split out into `Section2Defs.lean` and `Section3Defs.lean`
  (§5ao, §5r) so that a proof file does not have to import the statement file that imports it. The
  root module `CountingOMinimal` still imports only `Davenport/`, so `sorryAx` never enters its
  import cone.
- **Five statement-layer defects were found and repaired**: Lemma 3.8 (iv) needs `0 < n`, `0 < k`;
  Proposition 5.2 needs `IsBounded A` for `H^d(A) < ∞`; Lemma 6.2 needs `BoundedFibers Z`;
  Theorem 5.7 needs `MeasurableSet A`; and `eucOpNorm` was the `sSup` of an upward-closed unbounded
  set, hence identically `0`, which made Lemma 5.1 false (§5ap) — it is now the operator norm and
  Lemma 5.1 is proved. All five, and what is a paper error versus our own, are collected in
  [paper-errata.md](paper-errata.md).
- Build state: `lake build` green at `3af032e`, 18 889 jobs, 266 `.lean` files, about 129 000
  lines. There is one library (a glob in `lakefile.toml`), so the split is between the root
  module's import cone (`lake build CountingOMinimal`, 5 303 jobs, Davenport only) and the whole
  tree. Earlier job numbers in this file are the ones measured on their own date.
- One refactor is deliberately **not** done: §2's chain still carries Proposition 6.1's estimate
  `V'_j(D) ≤ B · V_j(D)` as an explicit hypothesis `L61` (`Section2/Chain.lean`), as the paper
  states it, although `proposition_6_1` is now a theorem and §7 uses the proof. Wiring it in is
  mechanical and changes no statement.
- The dependency order that forced the work: §2 (lattice counting) needs no o-minimality; §3
  (cell decomposition, uniform finiteness) is the o-minimal foundation; §5 (Hausdorff measure,
  rectifiability, Crofton) and §6 (the `O_n(ℝ)` sup) sit on §3; §7 assembles. Theorem 1.3 is the
  last line of the last file.

## 2. What changed: TauCeti is at our pin, and has the ingredients we thought were missing

Checked today, 2026-12-04, by reading `TauCetiProject/TauCeti`'s tree and source on `main`
(not by building it — see §6). Two facts:

- TauCeti `main` is Lean `v4.37.0-rc1`, Mathlib `9a422c5b`; this repository was then
  `v4.37.0-rc2`, Mathlib `0c200c9b`. **One release candidate apart**, where lean-OMIN is
  seven releases behind and lattice-volume-interpolation eight.
- It has, with zero `sorry` in every file I read:

| Paper item | TauCeti file | What is there |
|---|---|---|
| §1, `λ_i` w.r.t. a convex body | `MeasureTheory/Group/GeometryOfNumbers/SuccessiveMinima.lean` (367 lines) | `successiveMin`, monotonicity, `exists_linearIndependent_of_successiveMin_lt`, `exists_directional_basis` |
| Minkowski's second theorem, **both directions** | `NumberTheory/GeometryOfNumbers/MinkowskiSecond.lean` (844) | `two_pow_div_factorial_mul_covolume_le_prod_mul_measure` and `prod_mul_measure_le_two_pow_mul_covolume` |
| `det Λ`, counting, boundary | `NumberTheory/GeometryOfNumbers/{Covolume, BoundaryCount, LatticePointCount, SupNormMinima}` | covolume API, boundary counts |
| Lemma 5.1, Thm 5.7 (area formula with multiplicity) | `MeasureTheory/Function/AreaFormula/{Lipschitz, Multiplicity}` (289 + 985) | `lintegral_normDet_fderiv_mul_eq_lintegral_tsum` (i.e. `∫_A J = ∫ N` over the fibers of the projection), `lintegral_normDet_fderiv_eq_lintegral_encard`, Lipschitz and locally-Lipschitz versions, `exists_bilipschitz_cover` |
| Prop 5.6 (rectifiability) | `Geometry/MeasureTheory/Rectifiable/AreaFormula.lean` (244), `MeasureTheory/Function/Coarea/*` | tangential Jacobian over `μHE[k]`, image formula, fiber integrals |
| Def 1.2 (o-minimal structure) | `ModelTheory/OMinimal/{Basic,Topology}` (540) | `OMinimalStructure` with `Definable n : Set (Fin n → R)`, set-algebra lemmas |
| semialgebraic side of §3, §5 | `Geometry/RealAlgebraic/Semialgebraic/*` incl. `Dimension/Basic`, `Dimension/Closure`, `Components`, `Connected` | semialgebraic sets, dimension, closure |

and it has **no** cell decomposition, no triangulation, no Pila–Wilkie, no `Definable`
family/pushforward API (grepped: `CellDecomp` 0 files, `PilaWilkie` 0, `Definab` 0).

Two consequences for ingredients.md:

1. Its §1.3 (`lvi` at 4.31) and §1.5 (`simongmt`, whose Chapter-3 headlines are `sorry`)
   are **superseded**: the geometry of numbers and the multiplicity area formula are
   available one release candidate from us, sorry-free. The rows "successive minima",
   "Minkowski 2nd thm", "Lemma 5.1" and the `simongmt` dependency of Thm 5.7 change status.
2. The **pin dilemma in its §4 is smaller than stated**: the choice is no longer
   "port lean-OMIN from 4.30 or run two toolchains". The counting and measure-theory half
   of the paper can live at TauCeti's pin, which is one rc from ours; the o-minimal half
   still needs stratification, and that is the only thing left that wants lean-OMIN.

What is *not* solved by TauCeti: Cor 3.11 (finitely many Lipschitz maps covering a bounded
definable set) and hence the stratification in Prop 5.2/5.6 and Lemma 6.2. For a
semialgebraic `Z` this can be built from a semialgebraic stratification over TauCeti's
dimension theory, or taken from lean-OMIN's triangulation. That is now the single largest
open engineering risk in the project, and the one item worth a swarm.

## 3. Revised route

Three changes of order against ingredients.md §4:

- **A paper-literal interface of our own** (`OMinStructure`, `Definable`, families `Z_T`,
  definable choice) written in this repository in ~100 lines, with the paper's set-theoretic
  formulation, and *instance bridges* to lean-OMIN's and TauCeti's APIs written only when
  each is actually used. This makes every statement file independent of which third-party
  library we end up depending on, which is what the pin question has been blocking.
- **§2 before §5 before §6**, statements first, each proof landed on the ingredient that
  exists rather than waiting for the pin decision.
- **The unconditional semialgebraic Theorem 1.3 is the release target**; the abstract
  o-minimal statement is published with reparameterization as an explicit hypothesis until
  (or unless) Pila–Wilkie is formalized.

## 4. Steps

Each step ends with `lake build` clean and, for anything proved, `#print axioms` showing only
`[propext, Classical.choice, Quot.sound]`.

**S0 — pin probe (measurement, no decision).** A scratch Lake project that depends on TauCeti
at a pinned commit, builds only the cone of the six files above, and reports: (a) error count
at Mathlib `0c200c9b`/`rc2` versus at TauCeti's own `9a422c5b`/`rc1`; (b) that a file *without*
a `module` header can import TauCeti, which mandates `module` on all of its own files — the same
mixing already happens today, since Mathlib is module-designed and all five `Davenport/` files
import it without a header, so this is expected to be a formality; (c) wall-clock and disk for
the cone; (d) whether prebuilt oleans are fetchable, or the cone must be compiled from source.
Deliverable: `docs/pin-probe.md` with those four numbers. Gate: a decision on D1 becomes
mechanical. *Half a day, mostly waiting.*

**S1 — statements (P0).** `CountingOMinimal/Statement/` with the paper-literal interface and
every intermediate statement of §§2, 4, 5, 6, 7 and Theorem 1.3, as `theorem … := by sorry`
with the paper's numbering in the docstring. Kept **out of the root import** and out of the CI
axiom audit until proved, so the audit of the proved part stays clean and `sorryAx` never
silently enters `CountingOMinimal`. Gate: the definitions (`V_j`, `V'_j`, `Z_T`, `c_Z`
uniformity, the `∃ c, ∀ T` quantifier order) are reviewable in one file by the author.
*2–3 days, highest value per hour, needs no decision.*

**S2 — §2, lattice counting on the modern pin.** Lemma 2.1 (transport to `ℤ^n` via `Ψ`),
Cassels' Lemma 8 (`‖v_i‖ ≤ i·λ_i` — in neither lvi nor TauCeti, ours), Lemmas 2.2 and 2.4
(Thunder, with `Matrix.det_le` in place of Hadamard and a worse constant, which `c_Z` absorbs),
Def 2.3 (`V'_j`), and Lemma 4.1 (uniform Davenport constant, from the uniform fiber bound).
Deliverable: **Theorem 1.3 conditional on Davenport's hypotheses, for an arbitrary lattice
`Λ`, with no o-minimality.** That is a publishable, reusable statement on its own, and it
rests only on TauCeti's geometry of numbers plus Davenport. *1–2 weeks.*

**S3 — §5, Hausdorff measure.** Prop 5.2 (o-minimal dim = Hausdorff dim, `H^d < ∞`,
`H^j = 0` for `j > d`), Lemma 5.3 (`Vol(bd A) = 0`), Lemma 5.4, Prop 5.6, Thm 5.7
(Federer 3.2.27 from TauCeti's area formula), Lemma 5.8. The constant in `μHE[n] = c • volume`
is carried explicitly once, at the top of the file, rather than assumed. *1–2 weeks.*

**S4 — the core.** Lemma 6.2 (definable section, `dim ≤ j`, `H^j` comparison) and Prop 6.1
(`V'_j(cl Z_T) ≤ B_Z·V_j(Z_T)`), then §7's reduction and Theorem 1.3. The uniformity in
`φ ∈ O_n(ℝ)` is the whole difficulty; the sup must be taken inside the definable family, never
by choosing `φ` externally. *Weeks, not days. This is the one place I would run a swarm, once
S1–S3 have fixed the interface it has to fit.*

**S5 — stratification (Cor 3.11).** Either a forward port of lean-OMIN's Chapter 4
triangulation, or a semialgebraic stratification built on TauCeti's `Semialgebraic/Dimension`.
S0's numbers decide which. Gate: Prop 5.6 and Lemma 6.2 can cite a single lemma.

**S6 — abstract o-minimal, optional.** Theorem 1.3 with the reparameterization lemma as an
explicit hypothesis, documented as such in the README. Pila–Wilkie itself is XL and is not on
the critical path to anything we can promise.

## 5. Decisions I need

**D1 — the pin.** Recommendation: keep `v4.37.0-rc2` if S0 shows the TauCeti cone builds
against our Mathlib commit (depend on TauCeti by exact `rev`); if it does not, move the whole
repository to `v4.37.0-rc1` + Mathlib `9a422c5b` and re-verify Davenport there — a small
rollback, and the only thing we give up is the `module`-header advisory, which we would then
have to satisfy. Deferring costs nothing except that S2's proofs are written against an API
that may move once.

**D2 — licence and copyright holder.** Still open (README says none). Blocks the five
`Copyright too short!` lints; it also decides whether TauCeti's Apache-2.0 code can be
vendored rather than depended on, if D1 goes that way. I will not invent either.

**D2 — decided, 2026-12-10.** The author: *"add license under my name Fabrizio Barroero"*. The
repository is **Apache License 2.0, © 2026 Fabrizio Barroero**: `LICENSE` carries the canonical
text with the appendix filled in, `NOTICE` records the attribution and the one exception, and all
source files carry `Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license`
in place of the `Copyright: TBD` placeholders. The exception is
`CountingOMinimal/TarskiSeidenberg/`, the port of `jbaelaw/tarski-seidenberg-lean-20261011`
(a repository with no `LICENSE` file): those files are **not** covered by the Apache licence and
must be relicensed or replaced by an independent proof before publication. The standard Mathlib
lints stay off in `lakefile.toml`; nothing about them was changed to satisfy the licence.

**D3 — scope.** Ship the unconditional **semialgebraic** Theorem 1.3 as the release target, and
state the general o-minimal theorem with reparameterization as a hypothesis. Recommendation:
yes — it removes Pila–Wilkie from the critical path.

**D4 — CI.** `create-release.yml` tags a release on `master` whenever `lean-toolchain` changes,
so D1's pin move publishes a release whether or not we mean it; and the docgen step fails
unless Pages is enabled with "GitHub Actions" as source. Tell me which way you want either,
and I will not touch them silently.

## 5a. Status, later on 2026-12-04

Written after the decisions below were taken and the first two stages were started.

- **D3 — decided: yes**, semialgebraic-first. `S1` is being written to that scope: Theorem 1.3
  unconditional for semialgebraic families, the general o-minimal form with reparameterization
  as an explicit hypothesis.
- **D1 — revised by the author: no TauCeti, and back to `v4.37.0-rc2`.**
  The move to `v4.37.0-rc1` + Mathlib `9a422c5b` (done 2026-12-05, cache 33 s, root build 8 s,
  statement layer 16 s, Davenport axioms unchanged) existed only so that TauCeti could be a
  dependency. The author does not want TauCeti, so that reason is gone and the repository
  returns to `v4.37.0-rc2` / `0c200c9b` — the newer release candidate, and the pin on which
  Davenport's theorem was developed. The move is queued until the two in-flight runs end, since
  their compile checks run against the repository manifest: Minkowski's second theorem
  (`smxb3a5tr`) and Cassels' Lemma 8 (`smxb3eeif`), both in house, no dependency. Then: repin,
  `lake exe cache get`, rebuild, and repair whatever rc1 → rc2 breakage the four files written
  at rc1 have (`Section2/{Foundation,Lemma24,Chain}.lean`, `Section4.lean`; the nine statement
  files were already green at rc2).
- **D4 — moot for now.** The three workflows were deleted in `774161f` ("Enable Lean module
  system and disable CI"), which landed from another writer while this was being worked on, so
  neither the Pages/docgen failure nor the auto-release-on-toolchain-change can fire. Revisit
  when CI is turned back on.
- **D2 — still open.** No licence, no copyright holder; the `Copyright too short!` lints are
  suppressed for now by turning `weak.linter.mathlibStandardSet` off in `774161f`, which is a
  workaround, not a decision.

## 5b. Status, 2026-12-06

After S0, S1 and S2.

- **S0 — done.** [pin-probe.md](pin-probe.md): TauCeti's 13 relevant modules build 13/13 with 0
  errors at its own pin, 6/13 at ours. Moot in the end, because D1 went the other way.
- **S1 — done.** Nine statement files under `CountingOMinimal/Statement/`, 44 `sorry`s (the
  inventory is in [ingredients.md](ingredients.md) §5), the paper-literal interface in
  `Basic.lean`. Kept out of the root import; the root library's axiom audit is unaffected.
- **S2 — done.** `b1b7b1a` lands §2's chain, Lemma 2.4 with `hMin`, Lemma 2.1, Lemma 4.1 with
  the two §3 hypotheses, and the bookkeeping. `CountingOMinimal.Proofs` is the separate library
  that holds them, because they consume the `sorry`-ed statement layer.
- **What S2 did *not* do.** It did not prove Minkowski's second theorem or Cassels' Lemma 8 —
  both are explicit hypotheses in the signatures that use them — and it did not touch Prop 6.1,
  whose conclusion enters the chain as `L61`. Do not read "`lake build` succeeds" as "§2 is
  unconditional"; read the signatures.
- **S2 closed (2026-12-05).** Both in-house geometry-of-numbers runs finished; the repository is
  back on `v4.37.0-rc2` / `0c200c9b` and green (18401 jobs, no errors, no rc1→rc2 breakage).
  **Cassels' Lemma 8 is proved**, in the paper's sharp form `|v_i| ≤ (i+1)λ_i`, three times over
  (`Section2/Cassels.lean` greedy coset-minimal, `CasselsOrbit.lean` unimodular orbit,
  `CasselsInduction.lean` rank induction, the last importing only `Statement/Basic` so it sits
  upstream of `Foundation`), audited (`Cassels.audit.md`), with its statement-layer form
  discharged (`CasselsStatement.lean`). **Minkowski's second theorem is not proved.** It is now
  conditional on three facts about a projected lattice (`Section2/MinkowskiTransport.lean`):
  `π(L)` discrete, `π(L)` spanning `y^⊥`, and `det L = ‖y‖·det(π L)`. Everything around it is
  proved: the transport `succMin_subE`, the rounding lemma `λ_{j+1}(L) ≤ (4/3)λ_j(πL)`, both base
  cases, the assembly, and the `Λ_I` glue (`Glue.lean`, with `covol = √det(gram)`).
  `Section2/ChainNoCassels.lean` gives the §2 error term with Cassels and Lemma 2.2 discharged, so
  **§2's only unproved input is Minkowski II**, together with Prop 6.1 (which is §6, not §2).
  Note the constant: with `N_j` from a crude Minkowski II, Lemma 2.2 holds with `N_j` in place of
  `2^j/B_j`; the paper's literal constant needs the sharp `2^n/B_n` and is not available.
- **Next, in order.** (1) Either one more focused run on the covolume identity, or accept §2
  modulo Minkowski II; (2) S3 (§5: Prop 5.2, Lemma 5.3, Thm 5.7, Lemma 5.8), which is where §3's
  stratification first has to be cited, and where the paper's real risk now sits.
- **Open with the author.** D2 (licence and copyright holder) is still unanswered, and it is
  the only decision that blocks nothing technically but everything administratively.

## 6. What I did not verify

- I did not build TauCeti. Every statement in §2's table is read off its source at `main`, and
  its "no sorries" claim is grep plus its own `lakefile.toml` CI policy, not a local
  `#print axioms`. (S0 later built thirteen of its modules, not its axiom audit.)
- I did not check that its statements have the shape our lemmas need: the area formula is
  stated over `μHE[k]` for a Lipschitz map on a `NullMeasurableSet`, and whether the
  coordinate-projection case of Federer 3.2.27 drops out of it directly is a question for S3,
  not an established fact.
- The build time and disk of TauCeti's cone are unknown; TauCeti is a very large repository
  (tens of thousands of `.lean` files) and `platformIndependent = true` in its lakefile
  suggests its oleans are meant to be cacheable, but I have not found out how they are
  distributed.
- Whether a non-`module` file can import TauCeti is not a real question: it already does the
  equivalent here, since Mathlib is module-designed and `Davenport/Defs.lean` imports it with
  only an advisory warning. TauCeti's own files carrying `module` should behave the same way.

## 7. What is next

Not S0 and S1 — those are done (§5b). The order that costs least:

1. **Close §2's frontier.** Minkowski's second theorem and Cassels' Lemma 8, both in house
   already; when they land, `hMin` and `hCassels` fall out and §2 becomes unconditional. This is
   the cheapest remaining step and it makes a self-contained publishable result (Theorem 1.3 for
   Davenport sets over an arbitrary lattice).
2. **The repin to `v4.37.0-rc2`** queued in §5a, before more files are written at rc1.
3. **S3 (§5).** Prop 5.2 first, because Lemma 5.3, Prop 5.6 and Lemma 5.8 all cite it, and it is
   the first place §3's stratification has to be quoted. That decision — forward-port lean-OMIN's
   Chapter 2/4 files, or build a semialgebraic stratification on Mathlib — is the one worth a
   swarm, and it should be taken *before* Prop 5.2 is written, not after.
4. **S4 (§6–7)** afterwards, once S3 has fixed the shapes Lemma 6.2 and Prop 6.1 must fit.

## 5c. Status, 2026-12-07: §3 started

- **§3 has its own proof library**: `CountingOMinimal.Section3Proofs`, a second root of
  `CountingOMinimal.Proofs`, holds §3's proofs apart from the `sorry`-ed statement layer. Two
  files are proved and landed, both axiom-clean (`[propext, Classical.choice, Quot.sound]`):
  - `Section3/Cells.lean` — **Lemma 3.4**, every cell is connected. The engine is
    `isPreconnected_region`: over a preconnected `X`, the region `{f x < t < g x}` between two
    `ContinuousOn` functions into `EReal` is preconnected (colour each `x` by the piece containing
    its monochromatic vertical fibre; both colour classes are closed in `X`, using only that
    `EReal` carries the order topology). So the interface's `EReal`-valued hypothesis is enough:
    no `C_∞` restriction to real-valued or `±∞` functions is needed, and o-minimality is not used.
  - `Section3/Elementary.lean` — **Lemma 3.1 (i)–(vi)**, display (3.1) and **Lemma 3.8 (i)–(iii)**,
    from the `OMinStructure` axioms alone. It also supplies the coordinate-transport toolkit the
    interface was missing (`definable_coordMap_preimage` for an arbitrary index map,
    `definable_projFirst` for the *first* block, `definable_singleton`, `definable_of_bijOn`).
- **Lemma 3.1 (iv) is no longer a hypothesis of Lemma 4.1.** `lemma_4_1_proof` now takes only the
  component clause of Corollary 3.13; its axiom print is unchanged. Note that this is the
  hypothesis-free *conditional* form: `corollary_3_13` is still `sorry`-ed, so
  `lemma_4_1_of_section3` still carries `sorryAx`, as before, but through one input instead of two.
- **Statement-layer correction**: `lemma_3_8_iii` now uses `Function.invFunOn f A` rather than
  `Function.invFun f`. The paper's `f⁻¹` is the *canonical* inverse, returning the preimage in `A`;
  `invFun f` chooses from the whole fibre `{a | f a = y}`, and `BijOn f A B` gives injectivity only
  on `A`, so the chosen preimage may lie outside `A` and its graph is not determined by the
  hypotheses. The old form is therefore not derivable. This is another defect of the S1 statement
  layer, and unlike the earlier ones it is not repaired by adding a hypothesis: the right
  formalisation of the paper's inverse is `invFunOn`. The conditional forms with `invFun`
  (`lemma_3_8_iii_of_mem`, `lemma_3_8_iii_of_injective`) are recorded in `Elementary.lean`.
- **What is left in §3**: Lemma 3.8 (iv) (`dim` is preserved by a definable bijection — needs cell
  decomposition), Theorem 3.6 (cell decomposition), Proposition 3.12, Corollary 3.13,
  Proposition 3.14, Lemma 3.15, and Theorem 3.10 / Corollary 3.11 (Pila–Wilkie). Theorem 3.6 is
  the weight: it needs the monotonicity theorem and uniform finiteness for definable families
  first, and those are not in Mathlib.

## 5d. Status, 2026-12-07: §3's base is proved, and §3 is now exactly one theorem

The uniform-finiteness run (8 members, ~5 h) ended with the headline **not** proved, and with a
machine-checked determination of why — which is the useful result.

**Proved and landed** (`CountingOMinimal/Section3/`, axiom-clean, `lake build` green):
Lemma 3.1 (i)–(vi), display (3.1), Lemma 3.8 (i)–(iii) (`Elementary`); Lemma 3.4 (`Cells`);
Lemma 3.15 (`Lemma315`); every cell is definable and definable substitution (`CellsDefinable`);
the one-dimensional o-minimal toolkit and **`finite_discontinuities`** (`Ominimal1D`,
`FibreCard`, `Continuity`); the frontier engine `#components(S) ≤ #∂S + 1`, the definability of
the boundary family and the reduction (`Frontier`, `Boundary`, `FrontierReduction`,
`FiniteBoundary`, `BaseCase`); the fibrewise Cantor–Bendixson split and the component identity
(`Derived`); the leftmost-component selection core for Proposition 3.14 (`LeftComp`);
Corollary 3.13 in all fibre dimensions, and Lemma 4.1, both from `Theorem36Hypothesis`
(`Corollary313`); and §6's two unnumbered definability facts — `O_n(ℝ)` definable and the
rotated family definable (`Section6Definability`).

**What is open in §3** is now: Lemma 3.8 (iv), Theorem 3.6, Proposition 3.12 and Proposition
3.14 in general, and Theorem 3.10 / Corollary 3.11. Theorem 3.6 is the whole difficulty, and
the run established that in four independent ways, each machine-checked:

* the fibre count is not a definable function — `ℕ` is not definable in an o-minimal structure —
  so no counting argument can work;
* the naive induction over parameters is refuted: decreasing definable sets with empty
  intersection exist (`{x : |x| > n}`);
* fibre cardinality is a `diam/gap` bound and gaps can shrink geometrically, so no pigeonhole
  closes;
* the Cantor–Bendixson split reduces the component count to the finite-fibre bound, so it does
  not separate off the problem.

Equivalently: **uniform finiteness of finite fibres ⟺ the component bound ⟺ cell decomposition.**

**The route to Theorem 3.6 is now concrete.** `finite_discontinuities` together with
`not_interval_localMax`/`not_interval_localMin` is the analytic half of van den Dries 3.1.2; what
is left there is the assembly of the piecewise-monotone splitting. Cell decomposition is then the
induction over the ambient dimension with adapted partitions, and `CellsDefinable`,
`Corollary313`'s `Theorem36Hypothesis` and `Lemma315` are the shapes it must fit.

## 5e. Status, 2026-12-07: §3 is Theorem 3.6 for n ≥ 2, and nothing else

The §3 run (8 members) landed every part of §3 that does not need the induction. Proved and in
the repository now, all axiom-clean (`CountingOMinimal/Section3/`):

* **Proposition 3.12**, both claims (`Prop312.lean`) — the fibre of a cell is empty or a cell,
  and the fibre collection is a decomposition;
* **Proposition 3.14**, both forms (`Prop314.lean`) — definable choice, via a definable canonical
  point of each fibre (midpoint of the closure's extremes when bounded, `inf+1`/`sup-1` when
  half-unbounded, `0` when unbounded) and iteration over coordinate blocks;
* **Theorem 3.6 at `n = 1`**, proved twice and independently;
* the **bridge** between the paper-literal `IsDecomposition` and the `IsCellPartitionAdapted`
  form Corollary 3.13 consumes, at every `n ≥ 1` (`Bridge.lean`, and a second proof that had to
  be dropped on merging because of a name clash);
* the **dimension interface** (`DimCell.lean`): `dim_cell`, `IsCell.index_le_of_subset`;
* **products of cells** have additive index (`CellProd.lean`);
* cells are **parameterized by the cube** `(0,1)^d` (`Param.lean`) — the `IsParameterization`
  half of Definition 3.9, with the Lipschitz/`C^p` half deliberately left as the Pila–Wilkie
  hypothesis;
* the **discreteness calculus** (`Discrete.lean`): no definable injection from an interval into
  `ℕ`, hence no definable integer-valued counting function;
* two **refutations**: `CellIntersect.lean` shows the intersection of two cells need not be a
  cell, which kills the "refine by intersecting" strategy for the induction; `DimCell.lean` shows
  Lemma 3.8 (iv) as stated is false.

**Lemma 3.8 (iv) corrected.** It now carries `0 < n` and `0 < k`: `IsCell` has no cells in `ℝ⁰`,
so `dim S 0 A = ⊥` for every `A ⊆ ℝ⁰`, and a point of `ℝ¹` is definably bijective with `ℝ⁰`.
The refutation is kept beside the correction. This is the fourth statement-layer defect found;
the first caught by counterexample rather than by a stalled proof.

**What is left of §3 is one theorem.** Theorem 3.6 for `n ≥ 2`: the induction that refines a
decomposition of `ℝⁿ` to one of `ℝⁿ⁺¹`, adapted to a definable set. Everything it needs is now
in place — the monotonicity engine (`exists_breakpoints`), the base case, the bridge, the 1-D
normal form, `IsCell.definable`, `definable_substitution`, products of cells, the dimension
interface — and the one open question is exactly the one the task named: **how the step produces
uniformity in the parameter**. One member's run on the induction ended without a result, so it is
the hard step rather than bookkeeping. Also outstanding, deliberately: Theorem 3.10 and Corollary
3.11 (Pila–Wilkie), kept as hypotheses.

## 5f. Theorem 3.6 for n ≥ 2: where uniformity comes from

The one open question in the induction — "how does the `n → n+1` step produce uniformity in the
parameter?" — is answered, and the answer is machine-checked in
`CountingOMinimal/Section3/CellFibre.lean`.

**The wrong idea** is to bound the fibres. The number of pieces of a fibre `A_x ⊆ ℝ` can be
unbounded in `x`, and a uniform bound cannot be assumed: uniform finiteness of finite fibres is
provably equivalent to the component bound of Corollary 3.13 (`Section3/Obstructions.lean`,
`Section3/Derived.lean`). Every argument that starts from "the fibres are finitely many, so
uniformly many" is circular.

**The right idea**, and the classical one: uniformity comes from the *finiteness of a cell
partition*, never from a numerical bound on a fibre. The chain is

* a cell partition adapted to `A` consists of cells inside `A` or disjoint from it;
* a cell inside `A` has finite fibres, its fibres being contained in those of `A`;
* **a cell of `ℝⁿ⁺¹` with `0 < n` whose fibres are all finite is a graph cell**
  (`IsCell.fiber_finite_graph`): the region constructor `(f,g)_X` has fibre `(f x, g x)` at every
  `x ∈ X`, a nonempty open interval of `ℝ`, hence infinite (`infinite_fiber_EReal`,
  `fiber_ivl_infinite`);
* a graph cell contributes **at most one point** to each fibre (`fiber_graph_subsingleton`);
* hence `#(A_x) ≤ |D|` for every `x` (`ncard_fiber_le_card_of_adapted`) — a cardinality bound
  obtained with no bound on any fibre assumed.

So the induction may assume a uniform bound **only in the harmless direction**: an adapted cell
partition gives one for free. The corresponding three-way simultaneous induction of the literature
(cell decomposition, piecewise continuity, uniform finiteness — T. Lê Loi, *Lecture 1: O-minimal
structures*, Theorem 2.10; van den Dries, *Tame Topology*, §3.2) is consistent with this: the step
that makes the count constant on a cell uses connectedness of cells (`IsCell.isPreconnected`) and
the finiteness of the decomposition, and the base case of uniform finiteness is a separate direct
argument.

**Two corrections to the paragraph above, both machine-checked by the follow-up run.**

1. The *Baire-category / dimension-descent* route that was suggested as an alternative engine is
   **not sound as stated**. If `{x ∈ C : #components(A_x) ≤ k}` contains a relatively open `U ⊆ C`,
   its complement `C \ U` still has the *same* cell-dimension index — a dimension-descent needs a
   properly smaller-dimensional subset, which is not what a Baire argument produces. And descent on
   the cell index alone is impossible: `(0,1)` sits inside `(0,2)` and both have index 1. The
   cardinality route above needs no descent at all, which is why it is the one that is proved.
2. The *per-cell* form of the fibre description is **false**. For `C = (-1,1)` and
   `A = ({x ∈ C : 0 < x} × (0,1)) ∪ (C × (2,3))` the fibre is `(0,1) ∪ (2,3)` for `x > 0` and
   `(2,3)` for `x ≤ 0`; continuity of the level functions then forces the levels `0` and `1` across
   all of `C`, contradicting the fibre at `x = 0`. So the base must itself be decomposed further,
   and the fibre description has to be stated over a partition adapted to the projection.

3. **The "count is constant on a cell" step, as usually quoted, is FALSE**, and this is why the
   gap looks stubborn. The published argument runs "the set of `x ∈ C` with `#(A_x) = #(A_a)` is
   definable, open and closed in `C`, hence all of `C` by connectedness". Machine-checked
   counterexample: over the cell `univ ⊆ Space 1`, `A = {y = 0} ∪ {y = x}` is a union of two graphs
   of continuous definable functions with finite fibres everywhere, yet the fibre has 1 point at
   `x = 0` and 2 points at `x = 1`. **Openness fails at a coincidence**: the two sheets meet at
   `x = 0`. So the base must be decomposed until the *coincidence pattern* of the level functions is
   constant, and that is exactly the `StrictMono (fun i => t i x)` conjunct of `FibreData`. Two
   independent directions found this from opposite sides (this counterexample, and m1's example with
   fibres `(0,1) ∪ (2,3)` for `x > 0` and `(2,3)` for `x ≤ 0`), so the condition in `FibreData` is
   a real mathematical requirement, not a technicality.

**What is still missing for `theorem36`, exactly.** `Section3/Theorem36Induction.lean` reduces the
whole of Theorem 3.6 to **one named statement**:

```
def FibreDecompositionGap (S : OMinStructure) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (A : Set (Space (n + 1))), S.Definable (n + 1) A →
    ∃ D : Finset (Set (Space n)),
      IsCellPartitionAdapted S n D (fibreProj A) ∧ ∀ C ∈ D, Nonempty (FibreData S n C A)

theorem theorem36_of_fibreGap (hgap : FibreDecompositionGap S) : Theorem36Hypothesis S
```

with `FibreData` the data "finitely many continuous definable functions `t 0 < ⋯ < t (k-1)` on `C`,
strictly increasing at each point, whose graphs and the regions between them are adapted to `A`".
`theorem36_succ_of_fibreData` proves the induction step is analytic-free given that data. So §3's
remaining content is one lemma about fibre descriptions. `(II₁)` is proved, in three forms; `(IIₙ)`
for `n ≥ 2` is not, and is subsumed by `FibreData` — nobody should prove it separately.

## 5g. The reduction of Theorem 3.6 to `IntervalLayer`, and what is left

The `smxd04pvv` run closed the reduction. Two files carry it.

**`Section3/Step36.lean`.** `exists_isCellPartitionAdapted_succ`: from a cell partition of the base
adapted to the projection, plus `HasLayerDescr` over every base cell, produce an adapted cell
partition of `Space (n+1)`. `HasLayerDescr S C A` is the fibre description in its *correct* form:
finitely many continuous definable `t 0 < ⋯ < t (k-1)` on `C`, **`StrictMono (fun i => t i x)` at
every point of `C`** — the coincidence condition that a counterexample shows cannot be dropped — and
the graphs and the open regions between consecutive levels each inside `A` or disjoint from it.
Point cells are discharged outright (`hasLayerDescr_of_pointCell`), so:

* `IntervalLayer S` — the layer description over an open interval base, i.e. the `n = 2` case;
* `theorem36_two_of_intervalLayer : IntervalLayer S → Theorem 3.6 at n = 2`;
* `theorem36Hypothesis_of_layer : (layer descriptions in every dimension) → Theorem36Hypothesis`;
* `component_bound_of_layerDescr` — the component bound of Corollary 3.13 from a layer description.

**`Section3/Planar.lean`** gives the independent planar route: `theorem36_two_of_fibre_bound`
(Theorem 3.6 at `n = 2` from a uniform bound on the vertical fibres) and
`cellDecomp_two_iff_fibreBound` (the equivalence, at `n = 2`).

**So §3 is now**: `IntervalLayer`, equivalently a uniform bound on the vertical fibres of a definable
`A ⊆ ℝ²` over an interval base, and nothing else. Everything upstream and downstream of that one
statement is machine-checked.

### Why the obvious attacks at `IntervalLayer` fail — all machine-checked

1. *Baire category plus dimension descent.* The complement of a relatively open subset of a cell has
   the **same** cell index, so there is no descent.
2. *Descent on the cell index at all.* `(0,1) ⊆ (0,2)` are both cells of index 1 with strict
   containment, so no well-founded descent on indices exists.
3. *The per-cell fibre description.* False: for `C = (-1,1)` and
   `A = ({x ∈ C : 0 < x} × (0,1)) ∪ (C × (2,3))` the fibre is `(0,1) ∪ (2,3)` for `x > 0` and
   `(2,3)` for `x ≤ 0`, and continuity of the levels forces `0` and `1` across all of `C`.
4. *"The count is constant on a cell".* False at a coincidence: `A = {y = 0} ∪ {y = x}` over
   `univ ⊆ ℝ` is two continuous graphs with finite fibres, and the fibre has 1 point at `x = 0` and 2
   at `x = 1`. Openness fails where the sheets meet. **This is why `StrictMono` is in
   `HasLayerDescr`**, and it is the sharpest statement of what `IntervalLayer` must contend with.
5. *Monotone branch limits.* Limits of nested branches need not lie in the fibre — a branch may
   escape to `±∞`, or branches may collapse onto one height.

The one published route that does produce uniformity is van den Dries 3.2.13 via **normal points**
(a box around `(a,b)` meets `A` in nothing or in a single continuous graph); the count is closed by
continuity and open by normalcy, hence constant on a cell. That is what `IntervalLayer` should be
proved by.

## 5g-bis. `IntervalLayer` is FALSE — correction to §5g

`Section3/LayerConst.lean` proves, for **every** o-minimal structure, `¬ IntervalLayer S`, and more
usefully `fibCard_eq_of_hasLayerDescr`: **a layer description over a cell forces the fibre
cardinality to be constant on that cell.** The reason is short — the pieces of the cylinder over a
strictly ordered tuple of continuous levels are the graphs and the open regions between consecutive
levels, and a region piece is a nonempty open interval in every fibre, so for finite fibres only
graph pieces occur, each contributing exactly one point at every parameter.

Counterexample: over `C = (0,1)` let `A = {y = 0} ∪ ({y = 1} for `x < 1/2`) ∪ ({y = -1} for
`x ≥ 1/2`)`. The fibre count is `2` everywhere, yet the two levels would have to jump from
`(0, 1)` to `(-1, 0)` at `x = 1/2`, which continuity forbids. `A` is semialgebraic, hence definable
in every structure.

**Consequence for §5g**: `theorem36_two_of_intervalLayer` and `theorem36Hypothesis_of_layer` are
*vacuously true* — their hypothesis never holds. They are not wrong, but they carry no information,
and §5g's claim that "§3 reduces to `IntervalLayer`" was wrong. The correct reducee is the layer
description over each cell of a **finite partition** of the base, which is `FibreDecompositionGap`
(m1's form already in the tree) and which does imply `u1`
(`exists_fibCard_le_of_hasDescr`, `LayerConst`). The end-to-end statement is unchanged: §3's
remaining content is still uniform finiteness, `u1` = van den Dries 3.2.13 at `n = 2`.

## 5h. Why uniform finiteness is the hard statement, and what its standard proof needs

Read against the sources rather than guessed, because the earlier sections of this plan contained
two wrong mechanisms and a task brief built on a third. The statement left in §3 — a uniform bound
on the number of points of the fibres of a definable `A ⊆ ℝ²` (`u1`), equivalently `IntervalLayer`
(`Section3/Planar.lean`: `cellDecomp_two_iff_fibreBound`) — is the `n = 2` case of

> **`(U_n)`.** Let `A ⊆ ℝⁿ` be definable and suppose `A_x = {y : (x,y) ∈ A} ⊆ ℝ` is finite for
> every `x ∈ ℝⁿ⁻¹`. Then there is `l` with `#A_x ≤ l` for all `x`.

(T. Lê Loi, *Lecture 1: O-minimal structures*, Theorem 2.10; van den Dries, *Tame Topology*,
3.2.13.) Note the indexing: **`(U_1)` is trivial** — over a point there is one fibre — so the
statement this project needs is `(U_2)`, and it is the induction step of the three-way simultaneous
induction `(U_n)`, `(I_n)`, `(II_n)`, not a base case.

**The standard proof, as reported by the sources.**
1. Replace `A` by its image under `(x,y) ↦ (x, y/(1+y²))` (or any definable injection
   `ℝ → (-1,1)`), so that all fibres are contained in `(-1,1)`; cardinalities are preserved.
2. For `x` with `A_x = {f_1(x) < ⋯ < f_k(x)}`, the `f_i` are definable on their domains. Call `a`
   **good** if `f_1, …, f_{#A_a}` are defined and continuous on an open box around `a`.
3. Conclude by a contradiction argument that uses `(U_m)`, `(I_m)`, `(II_m)` for `m < n`.

**What the sources say the difficulty is, and what it means here.** The Scanlon notes describe the
step as: "the boundaries of the fibres `A_{i,b}` are finite sets which **by the compactness theorem**
and strong o-minimality must have size bounded by some `B`." That is *first-order compactness* — a
metatheoretic property of the theory. **The abstract interface `OMinStructure` has no syntax and no
compactness theorem**: it is a family of sets closed under boolean operations, cylinders,
projections, coordinate hyperplanes, with the one-dimensional o-minimality axiom. So the compactness
route is not available, and neither is the "types over a saturated model" route. What remains is the
"intricate direct argument" the Lê Loi notes refer to and decline to give, and its formalization is a
genuine research-level effort, not a bookkeeping exercise.

**What is nevertheless available, and the shape any proof here must take.** The contradiction in the
good-points argument is local, and the tools for it are all in this repository:

* `(II_1)` is proved (`Section3/Theorem36Induction.lean`, `piecewise_continuous_one`): the `i`-th
  fibre point, as a partial definable function, is continuous off a finite set. Since `#A_a = m`
  bounds which `f_i` are relevant at `a`, the points `a` that are bad *with `#A_a = m`* form a finite
  set — for each `m` separately.
* `(U_1)`, `(I_1)` are proved. So the induction hypotheses the classical step needs are present.
* The obstruction to the naive completion is exactly the "peak": `⋂_j cl{x : #A_x ≥ j}` is nonempty
  (`Section3/FibreCard.lean`, `exists_peak_of_unbounded`), and at a peak the fibre points *collide*,
  which is why the count is not upper or lower semicontinuous (`Section3/CountMechanism` in the run's
  directory: `{y=0} ∪ {y=x}` has `c = 1` at `0` and `c = 2` elsewhere).

So: §3's remaining statement is `(U_2)` = van den Dries 3.2.13 at `n = 2`, whose published proofs
use a tool the interface does not provide. Anyone attempting it should go through the good-point
analysis with `(II_1)` supplying continuity, and should expect the difficulty to be the peak, not the
definitions.

## 5i. The residual, after two runs on it: `GoodDefinable`, and a sharper form of it

Two runs (16 directions) attacked `u1`. None proved it. What they produced is a precise account of
what is missing, and it is worth recording in the sharpest available form rather than as a list.

**Proved and in the tree.** `Section3/Normal.lean`: the set of *normal* points — those around which
a box meets `A` in the graph of a continuous function — is **definable** in the abstract interface
(`definable_normalSet`, with `normal_iff_graph` certifying the definition), and the normal-point
route reduces `u1` to local constancy of the fibre count off a finite set. `Section3/GoodDense.lean`:
the set of base points at which the fibre count is locally constant is **open and dense**,
unconditionally (`dense_locConstCount`, `isOpen_goodSet`, `interior_notGood`). `Section3/Peak.lean`:
the set of parameters where the count is unbounded in every neighbourhood is **finite**
(`peakSet_finite`). `Section3/Core.lean`: `u1` ⟺ the same statement at a single base point.
`Section3/LocBounded*.lean`: `u1` ⟺ the count is locally bounded at each point.

**The sharpest form of the residual.** Write `ClFib A a = {b : ∀ε>0 ∃y, (a,y) ∈ A ∧ |y − b| < ε}`,
the closed fibre, which is definable (an `∀ε∃y` block). Call `a` *fully normal* if **every** point
of `ClFib A a` is normal. Then:

* the set of fully normal `a` is **definable** — it is built from `definable_normalSet` and the
  definability of `ClFib`, with a universal block over `b`;
* fully normal ⟹ the count is locally constant: the closed fibre is finite, each of its points has
  a box meeting `A` in a single graph, and finitely many such boxes around a compact set swallow
  every point of every nearby fibre. So `Bad ⊆ {a : ¬ fully normal}`;
* hence **`u1` follows from "the set of `a` over which some point of the closed fibre is non-normal
  is finite"** — and that set is definable, so by `definable_finite_of_no_interval` it suffices for
  it to have empty interior.

So the gap is now a single geometric statement about **non-normal points**: they do not project onto
an interval. That is van den Dries 3.2.12–3.2.13's `β = liminf` argument, and it is the one place
where the two runs' work has not reached. `GoodDefinable` (m8's form) and this form are equivalent
in practice, but this one is stated in terms of normal points, which are already definable here, so
it is the form to attack.

### 5i-bis. Which formulation of the residual to use

A third run direction settled this, and it matters: `goodSetDense_iff_of_goodSetDefinable`
(`.ultramath/smxd1yjce/m3/Main.lean`) shows that if "good" means the *strong* condition — the fibre
is exactly described by finitely many continuous levels on a neighbourhood — then **the density of
the good points is equivalent to uniform finiteness**. So with the strong notion, density is not a
weakening of the target; it *is* the target, and attempting it is circular.

The weak notion is the one to use. `LocConstCount A a` — the fibre count is locally constant at `a`
— is **dense unconditionally** (`Section3/GoodDense.lean`, `dense_locConstCount`), and open
(`isOpen_goodSet`). So with the weak notion the only gap is **definability** of that set, and
`definable_finite_of_no_interval` then finishes. That is the residual of §5i, and it is strictly
better than every earlier formulation: one formula, not a density statement.

A note on the repository, for whoever reads it next: several files under `Section3/` carry
*reductions* of `u1` to a named statement rather than proofs of `u1` — `Core`, `NoPeak`, `Peak`,
`Normal`, `GoodDense`, `LocBounded*`. They are kept because the bricks in them are used
(`peakSet_finite`, `definable_normalSet`, `dense_locConstCount`, `u1_of_locallyBounded`), but a
reader should not mistake the number of files for progress on `u1`: **`u1` is a single open
statement and none of these files proves it.**

## 5j. The proof exists: lean-OMIN, and the formulation error it exposes

**`tonysf/lean-OMIN` has the theorem.** A local clone is at `.scratch/omin/lean-OMIN`
(Lean v4.30.0-rc1, 360 files, **zero `sorry`**, not a dependency and not to become one). Its
Chapter 2 proves uniform finiteness, cell decomposition and piecewise continuity together:

```
theorem OMinStructure.hasUniformFiniteness (S : OMinStructure) [DefinableRealField S] (m : ℕ) :
    S.HasUniformFiniteness m := (S.chapter2 m).2.1
```

with `chapter2` returning `OpenSubsetContinuity`, `HasUniformFiniteness`,
`HasRecursiveCellDecomposition`, `HasRecursivePiecewiseContinuity`. The files that carry our gap:

| our gap | their file |
|---|---|
| uniform finiteness | `Chapter2/UniformFiniteness.lean`, `UniformFinitenessStep.lean`, `Chapter2Induction.lean` |
| good locus dense (the β argument) | `Chapter2/GoodFiberDensity.lean` |
| good locus definable | `Chapter2/GoodFibers.lean`, `NormalFibers.lean`, `NormalDefinable.lean` |
| the β function | `Chapter2/NonnormalHeight.lean` |
| ordered fibre functions, definable level sets | `UniformFiniteness.lean` (`orderedFiberGraph`, `definable_fiberCard_eq`) |
| Theorem 3.6 in the plane | `Chapter2/PlaneDecomposition.lean` |

**The formulation error this exposes.** Two notions of "good point" were in play:

* **ours** (`Section3/GoodDense.lean`, `LocConstCount`): the fibre count is *locally constant* at
  `x`. We proved this is **dense** (`dense_locConstCount`) and open, unconditionally. What we could
  not do was prove it **definable** — because `∃ k, ∀ᶠ x', #(A_{x'}) = k` quantifies over `ℕ`,
  which is not definable (`not_definable_nat`).
* **theirs** (`goodFiberLocus`): there is an open neighbourhood on which the fibre count is constant
  **and the ordered fibre functions are continuous**. This is *definable by construction* — it is
  an explicit `∃ U r, …` formula with an ε-δ continuity clause — and the work goes into proving it
  **dense**, which is what `GoodFiberDensity.lean` does with the non-normal height
  `β x := sInf {t ∈ [-1,1] : t is not a normal height at x}`.

So the two runs attacked the side of the equivalence that is not provable. The port should follow
their choice: define the *stronger* good locus, which is first-order, and prove it dense. Density
plus definability plus openness, and `definable_finite_of_no_interval` on the complement, gives the
bound.

Their `normalFiberPoint` (`Chapter2/NormalFibers.lean`) is the height version — a box around
`(x,t)` meets `A` in `∅` or one continuous graph — and it is an explicit first-order formula, so
its definability is the same style of argument as our `definable_normalSet`
(`Section3/Normal.lean`, for points of `A`). That is the first brick of the port.

## 5k. Uniform finiteness is PROVED — for the plane. What that does and does not give

`Section3/UniformFiniteness.lean` (ported from lean-OMIN, re-proved against our interface,
axiom-clean, no `sorry`) proves:

```
theorem u1_target_fiber (S : OMinStructure) {A : Set (Space 2)} (hA : S.Definable 2 A)
    (hfin : ∀ x : Space 1, (fiber A x).Finite) :
    ∃ M : ℕ, ∀ x : Space 1, (fiber A x).ncard ≤ M
```

with the real chain behind it: `definable_normalHeights` (normal heights definable),
`normalAt_of_normalHeight` / `normalHeight_of_normalAt` (the height↔point normality bridge),
`dense_normalAtLocus` (**every height in `[-1,1]` is normal at a dense set of parameters** — the
β argument), `u1_of_heightBounded` (heights squashed into `[-1,1]`), then `u1_target`, then
`theorem36_two_unconditional` — **Theorem 3.6 at `n = 2`, unconditionally**.

**What this closes.** §3's uniform finiteness in base dimension 1, and cell decomposition in the
plane. Those were the last two §3 statements not gated on Pila–Wilkie.

**What it does not close, and this matters.** `h313` — the input to §4's Lemma 4.1 — needs

```
∀ {k : ℕ} (W : Set (Space (k + 1))), S.Definable (k + 1) W →
  ∃ M, ∀ a : Space k, (fiber (bdFam W) a).encard ≤ M
```

which is uniform finiteness at **every** base dimension `k`, not just `k = 1`
(`Section3/FrontierReduction.lean`, `h313_of_boundary`, whose hypothesis is exactly that). So
Lemma 4.1 is *not* yet unconditional, and neither is Corollary 3.13 at general fibre dimension.

The missing step is the **induction over the ambient dimension**, which is lean-OMIN's
`Chapter2/UniformFinitenessStep.lean` (`hasUniformFiniteness_of_lowerDimensions`) plus
`Chapter2Induction.lean` — 4.8 KB and 6.1 KB, the smallest files in their chain and the last of
it. The port is one step from finished, and the step is small.

## 5l. Result of the lean-OMIN adaptation

The port worked, and it went better than a port: `u1` ended up with three proofs.

| proof | file | source | size |
|---|---|---|---|
| `u1_target`, `u1_target_fiber` | `Section3/UniformFiniteness.lean` | ported from lean-OMIN | 1885 lines |
| `u1`, `u1_norm` | `Section3/WindowLocus.lean` | **our own earlier material** | 1175 lines |
| (third, not landed) | `.ultramath/smxd4hr63/m7/UniformFiniteness.lean` | independent assembly | 2042 lines |

All axiom-clean, all verified by me in-tree.

**The idea that unlocked it**, and it went into `WindowLocus.lean`: the residual had been stated as "prove the good locus definable", which is blocked because `Good` quantifies over `k : ℕ` and `ℕ` is not definable. Inverting it — define a *larger* set `windowLocus A = {x | ∃ z, pair x z ∈ winBody₃ A}` from explicit **real** witnesses, so it is first-order, then prove `Good ⊆ windowLocus` (hence dense, since `dense_good` is unconditional) and `windowLocus ⊆ {locally constant count}` — is the trade that works. It is the design the reference uses, reached independently.

**Also earned, and worth keeping**: `exists_breakpoints_family` (van den Dries 3.1.2 for a finite family, which our single-function version could not give), `openSubsetContinuity_one` (a named input of the reference's induction), and the **escape counterexample** — the naive bridge from normal heights to a locally constant count is false, because `A = {xy = 1}` has an empty fibre at `x = 0` while nearby fibres have one point and every box around `(0,t)`, `t ≠ 0`, misses `A`. That is why the squash map is essential and not cosmetic.

**What is still open, unchanged**: uniform finiteness at every base dimension, which `h313` needs and hence Lemma 4.1. Its gate is cell decomposition of the base in dimension 3 and above — the simultaneous induction. Ingredients now in place: `OpenSubsetContinuity 1`, family breakpoints, the height-normal gate, cell charts (`Param.lean`), definable choice (`Prop314.lean`). Missing: cell decomposition at general dimension, and the map calculus to transport definability along a chart.

## 5m. The m = 3 step, and the residual it reduces to

Traced from the reference and partly proved. Abbreviations: `OC_m` open-subset continuity, `CD_m`
cell decomposition, `UF_m` uniform finiteness over an `m`-dimensional base, `PC_m` piecewise
continuity. The reference's step is

    CD_{m+1}  ⟸  UF_m + (CD_m + PC_m)

and for `CD_3` this needs `UF_2` and `PC_2`, with `UF_2 ⟸ OC_2 + CD_2 + UF_0 + UF_1`. Everything
except `UF_2`, `OC_2`, `PC_2` is already in the tree: `OC_1`
(`Section3/FamilyContinuity.lean`), `CD_1`, `CD_2` (`theorem36_two_unconditional`), `PC_1`
(`piecewise_continuous_one`), `UF_0`, and **`UF_1`, which is `u1`**, proved three times over.

**The chart problem, and how it was avoided.** The reference proves `UF_m` through a cylindrical
cell structure whose `CellOf` carries a `shape` and a homeomorphism to `Rn shape.dim`. Our `IsCell`
carries only a dimension index. At `m = 2` that did not matter (a one-dimensional base needs no
charts); at `m = 3` it would — so porting their structure was the obvious plan.

`Section3/LevelStep.lean` replaces it with a residual in our own vocabulary:

```
def RefinedCD (S) (K : ℕ) : Prop :=   -- a cell partition of Space K that is
  …                                   -- adapted to finitely many definable sets, and
                                      -- on whose cells inside a definable P, finitely many
                                      -- definable functions are continuous

theorem cellDecomp_succ_of_fibreBound_refined : RefinedCD S K → UF_K → CD_{K+1}
theorem uf_iff_cd_succ (hK : 0 < K) : RefinedCD S K → (UF_K ↔ CD_{K+1})
theorem refinedCD_one : RefinedCD S 1     -- PROVED
```

No `CellShape`, no homeomorphism. `RefinedCD 1` is proved outright, which makes the `K = 1`
instance of the equivalence a consistency check that passes — we independently have both `UF_1`
and `CD_2`.

**So the m = 3 residual is now one statement: `RefinedCD S 2`** — a two-dimensional refined cell
decomposition adapted to finitely many definable sets and continuous for finitely many definable
functions. It is what `CD_2` plus piecewise continuity at dimension 2 should give, and it is
strictly better than porting forty files: the same content, our own representation, `K = 1` done.

### 5m-bis. The chart obstruction is gone

The reason `m = 3` looked like it needed the reference's cylindrical cell structure was
`isOpen_iff_dimension_eq` and `dense_fullDimension`, both of which they take from a cell's
homeomorphism to `Rn shape.dim`. `Section3/GoodLocus2.lean` supplies the chart-free versions:

* **`IsCell.isOpen_of_index_eq`** — a cell whose index equals the ambient dimension is **open**,
  by induction on the constructors (`isOpen_ivlRegion2` handles the region case from openness of the
  base);
* `IsCell.index_lt_of_interior_eq_empty` — a cell with empty interior is not full-dimensional;
* `IsCell.index_le_one_of_disjoint_dense`, `IsCell.index_le` — the dimension bookkeeping;
* `countBound_of_chartedGoodLocus`, `locConstCount2_of_fan`, `ncard_eq_of_locConst`,
  `preFibR_eq_vfib` — the assembly around them.

So `UF_2` is no longer gated on porting a representation: it is gated on two named statements about
a good locus, which is what the window-locus route (d1 in the same run) is trying to supply.

### 5m-ter. The m = 3 step is proved

`Section3/CellDecomp3.lean` closes it, chart-free:

```
def RefinedBase (S) (m : ℕ) : Prop :=      -- a cell partition of Space m adapted to finitely
  …                                        -- many definable sets, on whose cells finitely many
                                           -- definable functions are continuous

theorem cd_of_refinedBase : RefinedBase S m → CellDecomposition S m
theorem theorem36_three_of_fibreBound (hbase : RefinedBase S 2) : (uniform bound on the vertical
    fibres of a definable A ⊆ Space 3) → ∃ D, IsCellPartitionAdapted S 3 D A
theorem theorem36Hypothesis_three (hUF : HasUniformFiniteness S 2) (hbase : RefinedBase S 2) :
    ∀ A : Set (Space 3), S.Definable 3 A → ∃ D, IsCellPartitionAdapted S 3 D A
```

So **cell decomposition at ambient dimension 3 holds for every definable set**, from exactly two
inputs:

1. `RefinedBase S 2` — a refined cell partition of `Space 2`, which is `CD_2` (proved,
   `theorem36_two_unconditional`) plus piecewise continuity at dimension 2;
2. `UF_2` — uniform finiteness over a two-dimensional base.

`RefinedBase` and the `RefinedCD` of §5m came out as the same statement from two independent
directions, which is evidence that it is the right residual rather than an artefact.

Together with §5m-bis (the chart-free cell geometry) the "port forty files" estimate is dead: the
m = 3 step needed neither the reference's chart structure nor its cylindrical machinery.

### 5m-quater. The chart gap is closed at every dimension

`Section3/ChartFree.lean` gives the dimension dichotomy for our cells, chart-free and at general
`n`:

```
theorem IsCell.dimension_dichotomy (hC : IsCell S n C d) :
    (d = n ∧ IsOpen C) ∨ (d < n ∧ interior (closure C) = ∅)
```

with `isOpen_ivlCell`, `interior_closure_graphCell`, `interior_closure_ivlCell`,
`lastCoord_eq_of_mem_closure_graph` and the metric bookkeeping behind it.

Those are exactly the two facts the reference takes from `CellOf.homeomorph`
(`isOpen_iff_dimension_eq` and `dense_fullDimension`). So from here on, `UF_m` for any `m` needs no
representation change: our `IsCell` is enough. Together with `Section3/U2LowDim.lean` (the
low-dimensional cells of `UF_2`) and `Section3/GoodLocus2.lean` (the earlier chart-free geometry),
the "port the cylindrical structure" plan is dead for good.

The residual the member isolates, `IsCubeImageRegionStep`, is the remaining geometric input with
the full induction derived from it.

### 5m-quinquies. The cheap route does not exist — and that is now known, not hoped

The strategic question for `UF_m` was whether the `WindowLocus` trick (avoid proving the good locus
definable by defining a *larger* first-order set from explicit real witnesses) generalises from
`Space 1` to `Space m`, which would have given `UF_m` from `CD_m` alone at every dimension.

**It generalises, and it is not enough.** `Section3/WindowGen.lean` (the member's file) does the
general-`m` construction: every quantifier stays over a real or a coordinate block (no
quantification over functions or over `ℕ`, so no map calculus needed), with a block calculus for
`pair`-nestings and a shrinking-witness replacement for van den Dries' `Normal`. What it buys is
**definability** of the window locus, and `windowLocusG_subset_locConst`.

What it does *not* buy is **density**. Density at general `m` is still the non-normal height
argument (`GoodFiberDensity.lean`'s β), and no amount of definability supplies it.

So the state of `UF_m` is now sharp and attributable to exactly one ingredient:

| ingredient | status |
|---|---|
| chart-free cell geometry (open ⟺ full-dimensional) | proved, all `n` |
| low-dimensional cells of `UF_2` | proved |
| definability of a good locus, all `m` | available (window construction) |
| **density of the good locus at general `m`** | **the one thing missing** |
| `CD_3` from `UF_2` + `RefinedBase 2` | proved |

That is a better place to stop than a list of partial constructions: the remaining problem is one
analytic argument, not a mixture of geometry, representation and analysis.

### 5m-sexies. Vertical endpoints, at every dimension

`Section3/{OpenContinuity,VertSup,VerticalEndpoints}.lean`: the `OC`/`PC`/`HeightEndpoints`
interface in our vocabulary, and — the reusable part —

```
theorem hasVerticalEndpoints (S : OMinStructure) (m : ℕ) : HasVerticalEndpoints S m
```

**proved unconditionally at every `m`**, from definable choice (`Prop314`) plus the
`Candidates`/sup machinery. That is one of the inputs of lean-OMIN's
`openSubsetContinuity_step_of_verticalEndpoints`, and it is the piece that makes `OC_{m+1}` from
`OC_m` mechanical.

With it and `openSubsetContinuity_one'` (`OC_1`), the `OC_2` chain is one step from done: the
member proved 4 of the 5 inputs and ran out of budget on the fifth, so `OC_2` is not proved and I am
not claiming it.

(Landing these three cost five rounds of identifier clashes — `CellDecomposition`,
`OpenSubsetContinuity`, `HasVerticalEndpoints`, `HasUniformFiniteness`, `rfib`, `mem_rfib` all
existed already. They are suffixed `OC` now. Worth remembering for the next merge: the `Section3/`
namespace is crowded and a member working in isolation will not hit this.)

## 5n. The capstone: Lemma 4.1 modulo two dimension-indexed inputs

`Section3/Capstone.lean` assembles the whole downstream chain, so the project's remaining obligation
is now a single explicit statement rather than a web of partial aims:

```
theorem h313_of_uniformFiniteness (hUF : ∀ m, HasUniformFiniteness S m)
    (hRB : ∀ m, RefinedBase S m) : h313

theorem lemma_4_1_of_uniformFiniteness (hUF : ∀ k, HasUniformFiniteness S k)
    (hRB : ∀ k, RefinedBase S k) :
    ∃ M, ∀ (T : Space m) (Ψ : Space n →ₗ[ℝ] Space n), IsDavenportConstant M (Ψ '' fiber Z T)
```

**Lemma 4.1 — the paper's §4 — from two families of inputs indexed by the base dimension.** Nothing
else. Plus `refinedBase_of_refinedCD` / `refinedCD_of_refinedBase` showing the two formulations of
the refined decomposition are equivalent, and `hasUniformFiniteness_one` deriving `UF_1` from the
tree's `u1` as an interface check.

Honest reading: `∀ m, RefinedBase S m` is not free — it composes `CD_m` and `PC_m` at every
dimension, which is the simultaneous induction. So Lemma 4.1 is now reduced to the reference's
`chapter2` (uniform finiteness + cell decomposition + piecewise continuity, together) and not
further. That is the right place for the dependency to sit, and it is worth having it stated once.

### 5n-bis. The density theorem loses its hypothesis

`dense_goodFiberLocus` has `hpc : OpenSubsetContinuity S m` as a hypothesis. `Section3/OCHpc.lean`
shows that hypothesis is not an assumption:

```
theorem openSubsetContinuityOC_of_refinedCD  : RefinedCD S m  → OpenSubsetContinuityOC S m
theorem openSubsetContinuityOC_of_pcsingle   : PCsingle S m   → OpenSubsetContinuityOC S m
```

`RefinedCD` is already one of the two inputs in the capstone's statement of Lemma 4.1 (§5n), so
discharging `hpc` this way does not add a dependency — it removes one. The mechanism: reduce the
graph of `f` over the open definable `U` to a definable extended-real function, take a
full-dimensional cell meeting `U` in a partition adapted to it, and use
`exists_mem_open_of_fullCellSet` (the chart-free `dense_fullDimension`) to get an open piece of
continuity.

So the target for `UF_m` is now: `dense_goodFiberLocus` with `hpc` derived, composed with the two
capstone inputs.

### 5n-ter. The chart-free geometry is complete; the density ingredients are nearly all in

Two more pieces landed, and with them the geometry the port needs no longer has any residual.

* `Section3/CubeImage.lean` — **`isCell_isCubeImage`**: every cell is the definable image of the
  open cube of its own index, at every dimension, hence also `IsCubeImageRegionStep` — the statement
  `ChartFree.lean` isolated as its residual, with the full induction derived from it. That residual
  is now discharged, so `Section3/` needs nothing of the reference's `CellShape`/homeomorphism
  representation.
* `Section3/NormalWindow.lean` — `normalWindow_of_continuous_gap` and
  `false_of_continuous_gap_of_lim`: the lemmas the density argument turns on. If β sits inside a
  continuous gap between the fibre-neighbour functions, the points of the gap are normal — which
  contradicts β's defining property.

With `FibreExtremaK` (lo/hi at general base dimension, §5n-ter above) and `OCHpc` (open-subset
continuity discharged from `RefinedCD`, §5n-bis), three of the four ingredients of
`dense_goodFiberLocus` are in the tree. The fourth is the assembling argument itself.

## 5o. The density theorem at every base dimension is in the tree; what is left is the induction

`Section3/GoodDenseMerged.lean` now contains the whole of lean-OMIN's good-locus density argument
at **general** base dimension `m`, ported to this tree's interface:

```
theorem GFD.dense_goodFiberLocus (S) (m) (hpc : OpenSubsetContinuityOC S m)
    (hA) (hfin) (hbounded) :
    Dense {x : Space m | ∀ t ∈ Icc (-1) 1, NormalHeightG A x t}
```

The normal-point predicate is `EmptySlab ∨ GraphSlab`, with `GraphSlab` carrying an explicit ε-δ
continuity clause (so no closure and no cell chart is involved); the non-normal heights are closed
and compact in the height window, `β = sInf (nonNormalHeights A x)` is definable **globally**
(off the bad locus `β = sInf ∅ = 0`, which is what makes the *unrestricted* graph definable),
the indicator of the bad locus is definable, and the four applications of open-subset continuity
close the argument against `normalPt_of_continuous_gap`.

Verified at the pin: `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for
`dense_goodFiberLocus`, `dense_normalHeight`, `definable_normalHeightPair`, `definable_beta_global`,
`beta_isLeast`, `not_bad_iff` and `definable_chiGraph`; `lake build` is green at 18555 jobs.

**A build pathology, and why the port is one module.** The ten files the port arrived in form a
chain in which each imports only the previous one. With that chain in the library, `lake build`
aborts ("Stack overflow detected") while generating the module-system setup of any module importing
it, and emits ~26 million repeated `Statement/Basic.lean … module system` warnings per run; the
module at the *top* of the chain still builds on its own. The repository's other modules are flat,
and flattening the chain — one module, ten `/-! # part -/` sections — builds cleanly. Nothing of the
content depends on the split.

**What this does and does not close.** `GFD.hasUniformFiniteness_all_of_dense_normal` (in
`.ultramath/smxd8mulu/m4/UFm.lean`, not yet landed) turns density into `∀ m, HasUniformFiniteness S m`
given two further inputs: definability of `{x | ∀ t ∈ Icc (-1) 1, NormalHeightG A x t}` (a `∀`-block
over the definable pair set, `definable_normalHeightPair` is here) and `∀ m, RefinedCD S m`.

**The remaining blocker is family-adapted cell decomposition.** The reference obtains it by
refining cylindrical cells with charts (`PlaneDecomposition.lean:326`); this tree has no charts and
cannot refine inside a cell (§5g-bis). The substitute under test: a cell is preconnected
(`IsCell.isPreconnected`), so a partition making a single ℕ-valued definable function continuous
forces that function constant on every cell — hence, for `f = Σ 3^i χ_{A_i}`, a partition adapted to
the whole finite family. That would give `PiecewiseContinuity S m → CellDecompositionFam S m →
RefinedBase S m`, and with `RefinedCD → OpenSubsetContinuityOC` (§5n-bis) and the reference's
piecewise-continuity step the induction closes at each level with no circularity. Swarm
`smxdajm59` is working that chain; the directions and their interfaces are on its board.

## 5p. §2 is closed: the sharp Minkowski constant, by folding

**Status 2026-12-07: `Statement/Section2.lean` has no `sorry`, and §2 carries no `sorryAx`.** The
three open statements were `lemma_2_2`, `lemma_2_4` and `exists_cassels_basis`. The last two were
composition — `lemma_2_4` from `Lemma24.lemma_2_4_proof` plus the `∃ N₀` form of Minkowski II,
`exists_cassels_basis` from `Cassels.exists_cassels_basis` — once the file's import direction was
turned around: it *defined* `Σ_I`, `gram`, `coordProjection`, `volDI`, so the proofs in
`Section2/` had to import it and it could not import them. The objects moved to
`Statement/Section2Defs.lean`; `Foundation`, `Glue` and `Lemma24` import that instead, and
`Statement/Section2.lean` imports the proofs. This exposed a latent duplicate —
`Statement.successiveMin_nonneg` was declared in both `Chain` and `Lemma24`, invisible while they
were never in one import cone — and Lemma24's copy was removed.

**`lemma_2_2` was the real problem, and it was not a plumbing problem.** Its constant `2^j/B_j` is
Minkowski's second theorem in *sharp* form. §5b recorded the state of the art then: the theorem
was reduced to three facts about a projected lattice, and the constant produced by the rounding
induction was `(4/3)^(n(n-1)/2)`. Two swarms then established that this route cannot be repaired
(`smxd6py5a`, `smxd8n6qb`): the induction's constant has `log = Θ(n² log C)` against
`log(2^n/B_n) = O(n log n)`, so *no* improvement of the rounding factor reaches the paper's
constant — with the optimal `2/√3` it reaches `j = 8` and fails at `j = 9`. And
`Section2/Lemma22Reduction.lean` proves the equivalence
`Lemma 2.2 ↔ ∏_{i<j} λ_i ≤ (2^j/B_j)·√det (gram b I)`, so the constant could not be argued away.

**The turn was reading TauCeti again.** Its `NumberTheory/GeometryOfNumbers/MinkowskiSecond.lean`
has the sharp bound, and — the point that mattered — its proof is *elementary*: Davenport's
folding argument, not Brunn–Minkowski. The earlier verdict ("needs infrastructure Mathlib lacks")
was true of the projection induction we had chosen and false of the theorem. `smxd8n6qb` ported it
in one run:

| file | lines | content |
|---|---|---|
| `Section2/FoldingCore.lean` | 804 | fold modulo `ℤⁿ` into the unit cube; unfolding vs dilation; `(∏ i<n, g i)·vol C ≤ 1` |
| `Section2/AdaptedBasis.lean` | 337 | a `ℤ`-basis with the same real flag as given lattice vectors |
| `Section2/MinkowskiSharp.lean` | 918 → **42** | the successive-minima bridge and the assembly; since §5q a corollary of the general theorem |
| `Section2/MinkowskiGeneralBody.lean` | 472 | the same for an arbitrary convex symmetric body, via the gauge (superseded, §5q) |
| `Section2/Blichfeldt.lean` | 336 | Blichfeldt and Minkowski's *first* theorem, sharp (retired, §5q) |

The argument is TauCeti's, the code is ours: no dependency, nothing copied, and the port is
against `Space n = Fin n → ℝ` with Lebesgue measure rather than a general normed space with a Haar
measure. `Statement/Section2.lean` closes with
`lemma_2_2_of_minkowskiSharp CountingOMinimal.minkowskiSharp …`.

**Independent confirmation.** Five proofs of `MinkowskiSharp` were built in the swarm (by m1, m3,
m4, m6 and m8) from different interfaces, all reporting `[propext, Classical.choice, Quot.sound]`;
m7 separately compiled the landed tree and printed `minkowskiSharp` clean. Two members abandoned
the projection-induction route with the same diagnosis, which is the negative result that
justified the port.

**What this leaves as §2's frontier:** nothing. The one hypothesis the chain still takes beyond
§2 is Proposition 6.1's conclusion (`L61`), and the hypothesis-shaped signatures (`hMin`,
`hCassels`) are kept because the paper states them that way. The lesson worth carrying into §5 is
in the first line of this entry: the expensive part was the *choice of proof*, not the theorem.

### 5o-bis. The level-0 defect in the capstone, and the induction's four verified bricks

Swarm `smxdajm59` (8 members, `deepseek-v4.1-flash`) closed most of the induction and found a
defect in the tree that would have made the capstone unusable:

**`∀ m, RefinedBase S m` is refutable.** Every `IsCell S 0 C d` is false (`CellProd.lean`'s
`isCell_zero_false`: the cell constructors all need at least one coordinate), while every §3
interface demands a *cover* of `Space m` by cells — and `Space 0` is a singleton. So
`RefinedBase S 0`, `RefinedCD S 0`, `CellDecomposition (Fam) S 0` and `PiecewiseContinuity S 0` are
all false, and the hypotheses `∀ m, RefinedBase S m` of `Capstone.lean` and `∀ m, RefinedCD S m` of
the UF chain are uninhabited. `Section3/LevelZero.lean` now records this
(`not_forall_refinedBase`, `not_forall_refinedCD`, `not_forall_piecewiseContinuity`,
`not_forall_cellDecompositionFam`, plus `openSubsetContinuityOC_zero`, which *is* true at 0 since it
produces an open set and not a cell). `Capstone.lean` is reindexed to positive levels:
`hRB : ∀ m, RefinedBase S (m + 1)`, `hR : ∀ m, RefinedCD S (m + 1)`, `hpc : ∀ m, PiecewiseContinuity S (m + 1)`,
with the `n = 1` case of Theorem 3.6 taken from the tree's `theorem36_one` and the step running from
`n = m + 2`. `UF` keeps its all-`m` form: `HasUniformFiniteness S 0` is true.

**The chart-free substitute for chart refinement is valid.** `Section3/FamAdapt.lean`:

```
cellDecompositionFam_of_piecewiseContinuity : PiecewiseContinuity S m → CellDecompositionFam S m
refinedBase_of_piecewiseContinuity          : PiecewiseContinuity S m → RefinedBase S m
refinedCD_of_piecewiseContinuity            : PiecewiseContinuity S m → RefinedCD S m
```

The argument: a cell is preconnected, so a partition making one ℕ-valued definable function
continuous forces that function constant on each cell, and the injective weighting `Σ 3^i χ_{A_i}`
carries a whole finite family at once. This is what the reference buys with cylindrical cell charts
and what §5g-bis said this tree could not do by intersecting cells. With it, `PC_m` alone gives the
whole refined base decomposition — no family-adapted decomposition has to be assumed anywhere.

Verified this run, each compiled at the pin with `#print axioms` clean and no `sorryAx`:

* `Section3/FamAdapt.lean` (above), and `theorem36Hypothesis_of_uniformFiniteness_pc`,
  `lemma_4_1_of_uniformFiniteness_pc` from `UF` and positive-level `PC`.
* `.ultramath/smxdajm59/m4/OpenBoxContinuity.lean`: **the open-subset-continuity step**
  `openSubsetContinuityOC_succ (hpc : OC S m) (hCD : ∀ A definable at m+1, ∃ D adapted) : OC S (m+1)`,
  with the single-set decomposition as the hypothesis — the chart-free replacement of the
  reference's "decompose adapted to `{slab, horizCont}`" is sound. Not yet landed.
* `.ultramath/smxdajm59/m8/`: `definable_goodLocusG` (the good locus is the complement of the
  definable bad locus, so no `∀`-block machinery is needed), the equivalence of the tree's
  `NormalPt`/`NormalHeight` with m6's `NormalPtG`/`NormalHeightG`, and positive-indexed capstones.
  Not yet landed.
* `.ultramath/smxdajm59/m7/Chapter2Assembly.lean`: the `Chapter2Steps` interface with
  `chapter2Level_all`, `refinedBase_pos`, `piecewiseContinuity_pos` and `lemma_4_1_of_steps`. Not
  yet landed.

Still open after this run: the **piecewise-continuity step** `PC_{m+1}` from `OC_{m+1}`,
single-set `CD_{m+1}` and `PC_m` (member `m2` of the swarm, still running), and with it the
discharge of `Chapter2Steps`. The UF half needs `CellDecomposition S m` at positive levels and
`OC S m`; the run's `S7` deliverable was rejected only because it was indexed at every `m`,
including the false `m = 0`.

## 5q. §4 needs uniform finiteness alone: cell decomposition is out of the dependency

The paper's §4 is the definition of a Davenport constant plus Lemma 4.1 (a definable family has
one constant `M` that works for every `T` and every endomorphism `Ψ`).  It was formalized in
`CountingOMinimal/Section4.lean` early, from Corollary 3.13's component clause for
one-dimensional fibres (`lemma_4_1_proof`, hypothesis `h313`), and §5n reduced `h313` to two
dimension-indexed inputs: uniform finiteness `∀ m, HasUniformFiniteness S m` *and* the refined
base decomposition `∀ m, RefinedBase S m`.

**`CountingOMinimal/Section4Uniform.lean` (new, roots at `CountingOMinimal.Section4Proofs`)
removes the second input.**  The lemma is now

```
theorem lemma_4_1_of_uniformFiniteness_alone (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (hUF : ∀ k, HasUniformFiniteness S k) :
    ∃ M, ∀ (T : Space m) (Ψ : Space n →ₗ[ℝ] Space n), IsDavenportConstant M (Ψ '' fiber Z T)
```

with `#print axioms = [propext, Classical.choice, Quot.sound]` and no `sorryAx`.  The route does
not mention cells at all; it is the one the tree had already prepared in three pieces:

* `Section3/FiniteBoundary.lean`: a definable subset of `ℝ` is a finite union of order-convex
  sets, so it has at most `2 * h` boundary points (`bdSet_encard_le_of_definable`);
* `Section3/Boundary.lean`: the boundary family `{(a,t) : t ∈ bd(W_a)}` is definable
  (`definable_bdFam`), so `HasUniformFiniteness` applies to it — its fibres are finite by the
  previous point — and gives `∃ M, ∀ a, #(bd(W_a)) ≤ M` (`exists_boundary_bound_of_uniformFiniteness`);
* `Section3/Frontier.lean` + `Section3/FrontierReduction.lean`: for **every** `S ⊆ ℝ`,
  `#components(S) ≤ #(frontier S) + 1`, hence that boundary bound gives `h313`
  (`uniform_component_bound_of_uniformFiniteness`).

So the remaining §3 obligation of the paper's §4 is exactly `∀ k, HasUniformFiniteness S k` —
uniform finiteness of families with finite fibres — and no cell decomposition, no piecewise
continuity, no `RefinedBase`.  (`UF_0` and `UF_1` are already unconditional:
`hasUniformFiniteness_zero`, `hasUniformFiniteness_one`.)  The two conditional assemblies in the
tree stay as they are and are superseded for §4's purposes: `Capstone.lemma_4_1_of_uniformFiniteness`
(still taking `∀ k, RefinedBase S (k + 1)`) and `Corollary313.lemma_4_1_of_theorem36`
(still taking `Theorem36Hypothesis`); the latter is what §7's assembly wants, and that is the
subject of §5o–§5p, not of §4.

### 5o-ter. §3's obligation is now one dimensionless hypothesis

The swarm's positive-indexed UF chain closes the loop that §5o-bis left open. In
`.ultramath/smxdajm59/m1/S7.lean` (verified: compiles at the pin, no `sorryAx`, axioms
`[propext, Classical.choice, Quot.sound]`):

```
hasUniformFiniteness_all_of_piecewiseContinuity_succ
    (hpc : ∀ m, PiecewiseContinuity S (m + 1)) (hdef) : ∀ m, HasUniformFiniteness S m
theorem36Hypothesis_of_piecewiseContinuity_succ
    (hpc : ∀ m, PiecewiseContinuity S (m + 1)) : Theorem36Hypothesis S
lemma_4_1_of_piecewiseContinuity_succ
    (hZ) (hpc : ∀ m, PiecewiseContinuity S (m + 1)) :
    ∃ M, ∀ T Ψ, IsDavenportConstant M (Ψ '' fiber Z T)
```

So **Lemma 4.1 of the paper follows from `∀ m, PiecewiseContinuity S (m + 1)` and nothing else** —
no uniform finiteness, no cell decomposition, no refined base decomposition as a hypothesis. The
`n = 1` case of Theorem 3.6 comes from `cellDecompositionFam_one`, the rest from
`PiecewiseContinuity → RefinedBase` (`FamAdapt.lean`). This is the sharpest form the §3 obligation
has had: one statement, indexed on positive levels only, and `PiecewiseContinuity` is the natural
induction target because `PC_{m+1}` follows from `OC_{m+1}`, single-set `CD_{m+1}` and `PC_m`.

Not yet landed: `S7.lean` is 3093 lines whose Parts I–X are the UF chain of §5o and which inline the
`FamAdapt` argument, so it overlaps two modules that are already in the tree, and it imports
`CountingOMinimal.Section3.DenseMain`, a module that no longer exists (it compiles only against a
stale `.olean`, now removed). Landing it is a merge — deduplicate against `GoodDenseMerged.lean` and
`FamAdapt.lean`, repoint the imports — not a copy. The same applies to
`.ultramath/smxdajm59/m8/` (good-locus definability and the normal-point bridge) and
`.ultramath/smxdajm59/m4/OpenBoxContinuity.lean` (the open-subset-continuity step).

Remaining: `PC_{m+1}` itself — `OC_{m+1}` + single-set `CD_{m+1}` + `PC_m` — which `Chart.lean`'s
`exists_continuousPieces_of_chart` and `OpenBoxContinuity.lean` are the two halves of. Nothing in
§5 or §6 moves until that is closed.

### 5q-bis. How §5o-ter's route compares

§5o-ter derives Lemma 4.1 from `UF` together with positive-level `PC` (piecewise continuity).
That is strictly more than §4 needs: §5q's `lemma_4_1_of_uniformFiniteness_alone` takes `UF`
alone, because the paper's own route through Corollary 3.13 can be replaced by the boundary
count (`#components(S) ≤ #(frontier S) + 1`, `Section3/Frontier.lean`) applied to the boundary
family, and `UF` bounds that family's fibres uniformly.  So for §4's sake `PC` is not needed; it
remains needed for §7's assembly, which wants `Theorem 3.6` itself and not only its component
consequence.  `uniform_component_bound_of_uniformFiniteness_at` records the sharp form: the
component bound for families over `Space k` uses `HasUniformFiniteness S k` only.

The reduction is also **lossless** (`uniformFiniteness_iff_componentBound`): the component clause
of Corollary 3.13 for one-dimensional fibres over `Space k` is *equivalent* to
`HasUniformFiniteness S k`, the converse being that a finite subset of a `T1` space is discrete,
so `#components = #points` (`encard_connectedComponents_of_finite`).  Hence no weaker §3 statement
than uniform finiteness can give §4, and §5o-ter's `PC` route cannot be traded for one.

### 5o-quater. Level 2 is unconditional, and a build-hygiene limit worth recording

Three files of the swarm's accepted work are now in `CountingOMinimal/Section3/`, each compiled at
the pin with no `sorryAx` and axioms `[propext, Classical.choice, Quot.sound]`:

* `OCStep.lean` — the accepted open-subset-continuity step
  `openSubsetContinuityOC_succ (hpc : OC_m) (hCD : single-set CD_{m+1}) : OC_{m+1}`, with
  `openSubsetContinuityOC_two` and the tree-interface form
  `openSubsetContinuityOC_succ_of_uniformFiniteness`. The two level-0 lemmas it came with are
  removed in favour of `LevelZero.lean`, where they live.
* `Regress2.lean` — the level-2 regression (`cd_two`, `oc_two_of_steps`, `pc_two_of_steps`,
  `rb_two_of_steps`, `cd_two_of_steps`, `theorem36_three_of_steps`) and the **direct
  normality-to-local-constancy bridge** `eventually_ncard_preFibR_eq_of_normalHeightG`: normal at
  every height of the compact window implies the fibre count is eventually constant, proved
  chart-free from `EmptySlab`/`GraphSlab`.
* `UFTwo.lean` — **`HasUniformFiniteness S 2`, unconditionally**. Level 2 is the first level where
  nothing is assumed: `cd_two` is unconditional in the tree, `oc_two` follows from the step at level
  1, and the good locus is `GoodDenseMerged`'s definable set.

**These three are not in `Section3Proofs.lean`, deliberately.** `lake build` in this repository
re-emits the `Statement/Basic.lean` module-system warning once per replayed job; a full replay is
~26 million lines and its message accumulator grows to several gigabytes (one run wrote a 10 GB log,
another was killed by the OOM killer at 25 s). Adding modules to the roots forces such a replay, and
with other sessions building concurrently it no longer completes. The files are therefore verified
individually with `lake env lean` (which neither replays nor writes into `.lake/build`), and the
library itself still builds green. Adding them to the roots is a single line each, to be done when
the machine is quiet or once the warning is silenced at its source — `Statement/Basic.lean` imports
`Mathlib` without the `module` keyword, and making that file a module is the only real fix, which is
a change to the statement layer and not one to make casually.

With `UFTwo.lean`, the only thing missing between the tree and an unconditional `HasUniformFiniteness S m`
for all `m` is `PiecewiseContinuity` at positive levels — one step, still running at the time of
writing.

### 5o-quinquies. The piecewise-continuity step: the residual is now one statement

The last step of the induction did not close, and what it reduces to is worth recording precisely,
because it is the chart-free framework's real boundary rather than a gap in the work.

`.ultramath/smxdajm59/m2/PCStep.lean` (verified: compiles at the pin, no `sorryAx`, imports only
`CountingOMinimal.Section3.*`) proves

```
piecewiseContinuity_of_cellRefine : CellDecomposition S n → OpenSubsetContinuityOC S n →
    CellRefine S n → PiecewiseContinuity S n
```

where `CellRefine S n` says: for a cell `C` of index `d < n` and a definable `g : Space n → ℝ`,
`C` admits a sub-decomposition into cells of the same ambient space, each inside `C`, on which `g`
is continuous. The reduction needs **no** piecewise continuity at lower levels — that is an
improvement on the reference's `hasRecursivePiecewiseContinuity_of_lowerDimensions` — and
`cellRefine_one` proves the residual at `n = 1`, so it is inhabited where the tree already knows the
answer. It also adds `definable_continuousAt_locus` at general `n` (the tree had it at `m = 1`).

So `PC_{m+1}` follows from `OC_{m+1}`, single-set `CD_{m+1}` and `CellRefine S (m+1)`, and the whole
of §3 now hangs on `CellRefine`. That statement is exactly what the reference's cylindrical cells
give for free — a cell there comes with a homeomorphism to `Rn shape.dim`, so you pull `g` back to
the cube, decompose the cube, and transport the decomposition back along a chart that maps cells to
cells. This tree has no charts, and `CellRefine` says in one line what that costs.

What the attack on it now has that it did not before: `FamAdapt.lean`'s
`PiecewiseContinuity → CellDecompositionFam` (the family-adapted re-decomposition the chart route
uses), and `Chart.lean`'s `IsCell.exists_dmapOn_surjection` plus `exists_continuousPieces_of_chart`
(definable pieces of a cell on which a definable function is continuous, from `PC` at the cell's own
index). The pieces are not cells, and the tree cannot refine a cell by intersecting — so either the
`IsCell` constructors can be refined directly (`graph`, `ivl`, product and the lower-cell cases are
different problems), or `CellRefine` is genuinely stronger than what the framework provides, in
which case a machine-checked refutation is the answer that matters. Member `m2` is on that
question.

### 5o-sexies. Theorem 3.6 at `n = 3` is unconditional; the wall is the `ivl` constructor

`Section3/PCStep.lean` and `Section3/LevelTwo.lean` (verified individually at the pin, no `sorryAx`,
axioms `[propext, Classical.choice, Quot.sound]`) close the level-2 boundary completely:

```
piecewiseContinuity_two_free  : PiecewiseContinuity S 2
refinedBase_two               : RefinedBase S 2
cellDecompositionFam_two      : CellDecompositionFam S 2
theorem36_three_unconditional  : ∀ A ⊆ ℝ³ definable, ∃ D, IsCellPartitionAdapted S 3 D A
```

Nothing is assumed: `OC_2` is `OCStep.openSubsetContinuityOC_two`, `CellRefine S 2` is
`PCStep.cellRefine_two` (every cell of index `< 2` is a point, a vertical interval over a point, or a
graph over one), `RefinedBase S 2` is `FamAdapt`, and `UF_2` is `UFTwo`. This is the first dimension
in which Theorem 3.6 is proved with no hypothesis anywhere, and it is where the paper's `n = 3` case
now sits.

`PCStep.lean` also carries the sharp statement of what stops the induction, and it is worth having
in one line: `CellRefine` is proved for **every cell of index at most one at every dimension**
(`subdecomp_of_index_le_one`, by induction on the `IsCell` constructors), and it fails exactly at

**`IsCell.ivl` over a base cell of index `≥ 1`** — the vertical interval over a positive-dimensional
base.

The reason is structural, not a gap in the work. `isCell_isCubeImage` gives a definable *surjection*
from the cube onto a cell and nothing more: no injectivity, no left inverse, no continuity of an
inverse. So `g ∘ φ` continuous on a piece says nothing about `g` on its image, because `φ` may fold.
Turning the reference's definable *pieces* into cells needs family-adapted decomposition at the
stepped level, and `FamAdapt` supplies that only from `PiecewiseContinuity` at the *same* level —
`PC → CDfam → PC` is circular. Recursion on the cell index does not terminate either, since a cell
and a sub-cell can share an index.

**Correction to an earlier draft of this section** (and to the handover note it came from): the
tree's `IsCell` does **not** omit the paper's continuity hypothesis. `Statement/Basic.lean:228`
already carries `ContinuousOn f X` in the `graph` constructor and `ContinuousOn f X`,
`ContinuousOn g X`, `f < g` in `ivl` (commits `9362ff8`, `b0b92b0`); "defect (d)" was fixed and the
patch `.ultramath/smx9inx6d/m2/InterfaceFix.lean` is no longer needed. So the interface must not be
changed, and the obstruction is *not* a missing hypothesis.

What is missing is the **chart**: nothing in the tree produces a continuous inverse (or section) of
`isCell_isCubeImage`'s surjection. With `ContinuousOn` available for the endpoints it should be
constructible by induction on the constructors — the chart *is* the recursive cell construction, so
it maps cells to cells — and then `CellRefine` should follow by induction on the dimension with `PC`
at the cell's own index. That is what swarm `smxdcm4f9` is testing, with the premise corrected
mid-run.

### 5o-septies. The shape of the closing induction, and the chart's gap

Two things from the level-3 work, both worth having before the next attempt.

**The chart exists but is inert.** `.ultramath/smxdcm4f9/m1/Chart.lean` proves
`IsCell.exists_cellChart : IsCell S n C d → Nonempty (CellChart n C d)` by induction on the
constructors, with `φ : Space d → Space n`, `ψ` its inverse on `C`, `Continuous φ`, `ContinuousOn ψ C`,
`ψ ∘ φ = id`, `φ ∘ ψ = id` on `C` — axiom-clean, all four constructors. That is the reference's
chart, obtained here rather than assumed. It cannot yet be used: the structure records no
_definability_ of `φ`, and the only consumer pulls a definable `g` back along `φ` to apply
`PiecewiseContinuity S d`, which needs `graphOf φ` definable. Adding the field is a stronger motive
on the same induction, since `φ` is built from definable data in every constructor (constant;
the cut interpolation of `a`, `b`, `s 0`; `u ↦ (φ_X u, f (φ_X u))`; `(u,t) ↦ (φ_X u, interp (f,g,t))`).
Whether `φ` maps cells to cells is the second question, and it is the one that decides whether the
chart route produces *cells* (D2's push-forward) or only pieces.

**The level-by-level induction is the more promising route, and its shape is now clear.**
`CellRefine S 3` reduces to a single constructor — `IsCell.ivl` over a base of index exactly `1` in
`Space 2` — and the recipe for it uses `RefinedBase S 2`, which is unconditional. That is the
pattern:

```
RefinedBase S k  (for every k ≤ n)   →   CellRefine S (n+1)   →   PC_{n+1}
                                     →   RefinedBase S (n+1)        [FamAdapt]
```

and `RefinedBase S (n+1)` feeds the next step. At level `n+1`, an `ivl` cell over a base of index
`d ≥ 1` is straightened to a definable set in `Space (d+1)` (`Φ(q₀,…,q_d) = (q₀, h q₀, …, q_d)` in
the curve case, an insertion in the vertical case), `RefinedBase S (d+1)` is applied to it with
`γ = g ∘ Φ`, and each resulting cell is realised back as a cell of `Space (n+1)` — `isCell_prod` and
`isCell_ivl_lift`/`isCell_graph_lift` in `PCStep.lean` are the tools, and `d + 1 ≤ n` keeps the
recursion inside the induction hypothesis. Base: `RefinedBase S 1` and `RefinedBase S 2` are
unconditional (`LevelTwo.lean`), as are `PC_1` and `PC_2`.

If that goes through, §3 closes with no chart at all, and `∀ m, PiecewiseContinuity S (m+1)` — hence
`∀ m, HasUniformFiniteness S m`, Theorem 3.6 and Lemma 4.1 — follows from `PC_1`/`PC_2` and the
induction.

### 5o-octies. Where §3 actually stops, after the chart run

Swarm `smxdcm4f9` (4 members) did not close the last step, but it turned "the `ivl` constructor is
the wall" into a small number of concrete, separately-machine-checked facts. This is the state to
start from.

**1. The cycle, proved.** `m2`'s `cellRefine_of_refinedBase : RefinedBase S n → CellRefine S n`
(`.ultramath/smxdcm4f9/m2/ContinuityDim.lean`, axiom-clean) applies the family-adapted decomposition
to the family `{C}` and the function family `{g}` and filters. Hence

```
PC_n  →  RefinedBase n  →  CellRefine n  →  PC_n
```

is a genuine cycle. Every chart-free route tried so far lands on it. The way out must break it
**from below**, with `RefinedBase S d` at `d < n`: the straightened strip of an `ivl` cell of index
`d` lives in `Space (d+1)`, so `d + 1 ≤ n` keeps the application inside the induction hypothesis.

**2. The chart exists, in two forms, neither usable yet.**
`IsCell.exists_cellChart : IsCell S n C d → Nonempty (CellChart n C d)` (`.ultramath/smxdcm4f9/m1/Chart.lean`,
all four constructors, axiom-clean) gives `φ : Space d → Space n`, `ψ` inverse on `C`, `Continuous φ`,
`ContinuousOn ψ C`, both inverse laws, `C = φ '' univ`. Two forms of `φ`:
* the compressed one, `Ω A B s = κ⁻¹(A + σ s (B−A))` with `κ y = y/(1+|y|)`, `κ̂⊥ = −1`, `κ̂⊤ = 1` —
  a bijection `ℝ → (f x, g x)` for every endpoint pattern with no case analysis, but its
  definability needs the semialgebraic `κ, κ⁻¹, σ, σ⁻¹` and the relation `y = Ω a b s`;
* the **height-keeping** one — `point`: constant; `interval`: identity; `graph`:
  `u ↦ snocPt (φ' u) (f (φ' u))`; `ivl`: `u ↦ snocPt (φ' (init u)) (lastCoord u)` — whose
  definability needs only `definable_substitution`, `DMapOn` preimages under the index maps that
  drop a block's last coordinate, `S.definable_eq`, and a pairing lemma for
  `u ↦ snocPt (a u) (s u)`.

Neither form has its definability proved. With the height-keeping form, **cell preservation is
checked on paper and is the key**: `graph h over Y' ↦ graph of x ↦ h(ψ' x) over φ'(Y')`, and
`ivl(a,b) over Y' ↦ the same f, g over φ'(Y')` with index `e ↦ e+1`. With preservation plus
definability, `CellRefine n` follows from `PC_d` at `d = index < n` via
`cellDecompositionFam_of_piecewiseContinuity` — which is item 1's escape route.

**3. Level 3, as far as it got.** `CellRefine S 3` is reduced to `CurveResidual S`
(`.ultramath/smxdcm4f9/m3/CR3.lean`): the strip over the graph of a continuous `h` on an interval,
to be sub-decomposed into cells with `g₀` continuous. The full-dimensional case, the `graph` case,
the vertical-interval case and the index-≤1 cases are all proved. The remaining step is the
cell-image statement for `Φ(q₀,q₁) = (q₀, h q₀, q₁)`: a `graph` cell maps to a graph cell, an
`ivl` cell to an `ivl` cell with interpolated `EReal` endpoints, and the infinite endpoints must be
handled.

**4. Two theorems worth landing.** `dim_discLocus_le` (the o-minimal continuity theorem: a definable
`f : Space n → ℝ` is discontinuous only on a set of dimension `< n`), with `definable_discLocus` and
`isCell_index_lt_of_subset_discLocus`; and the chart above. Both are axiom-clean and neither is in
the tree yet (build reason, §5o-quater).

**The shortest path from here**: prove the pairing lemma, then `DMapOn S univ φ` for the
height-keeping chart, then its cell preservation, then `CellRefine n` from `PC_d` (`d < n`) and
`PC_{n+1}` by induction with `PC_1`/`PC_2` as base. That is four lemmas and it closes §3.

### 5o-nonies. `BlockCalc.lean` landed: the chart's definability has its missing brick

`Section3/BlockCalc.lean` (verified at the pin, axiom-clean) is the piece every earlier attempt at
chart definability stalled on:

```
pairIdxA / pairIdxB          coordMap_pairIdxA (q,z) = pair q (init z)
                             coordMap_pairIdxB (q,z) = snocPt q (lastCoord z)
definable_snocPtPair         DMapOn S D a → graphOn s definable → DMapOn S D (fun u => snocPt (a u) (s u))
definable_graphOn_lastCoord  the graph of lastCoord is definable
```

With it, the height-keeping chart of §5o-octies — `point` constant, `interval` identity, `graph`
`u ↦ snocPt (φ' u) (f (φ' u))`, `ivl` `u ↦ snocPt (φ' (init u)) (lastCoord u)` — should be
`DMapOn S univ φ` by the *same* induction that already proves `IsCell.exists_cellChart`
(`.ultramath/smxdcm4f9/m1/Chart.lean`), with `definable_substitution` for `f ∘ φ'` and the
`DMapOn` preimage lemmas for the index maps. Then, in order: cell preservation for that `φ` (the
paper-checked statement earlier in this section), and `CellRefine n` from `PC_d` at `d = index < n`
through `cellDecompositionFam_of_piecewiseContinuity`, which breaks the `PC → CDfam → PC` cycle.

State of §3, stated plainly so that no one re-derives it: everything is proved except
`PiecewiseContinuity S n` for `n ≥ 3`, and the shortest route to it is the four lemmas above.
`PC_1`, `PC_2`, `OC_1`–`OC_3`, `CD_1`–`CD_3`, `UF_0`–`UF_2`, `RefinedBase 1`, `RefinedBase 2` and
Theorem 3.6 at `n = 3` are unconditional; `∀ m, PiecewiseContinuity S (m+1)` gives
`∀ m, HasUniformFiniteness S m`, Theorem 3.6 in every dimension and Lemma 4.1 (`.ultramath/smxdajm59/m1/S7.lean`).

### 5o-decies. The build pathology is fixed, and three files are in the build

`lake build` had been unusable for landing: it re-emitted the
`Statement/Basic.lean: imports Mathlib … module system` warning once per replayed job, tens of
millions of lines and a message accumulator large enough to be OOM-killed (a 10 GB log, then two
kills). The warning is Lake's, and Lake documents the opt-out: `allowNonModules` on the importing
code unit (`Lake/Config/LeanConfig.lean:276`, `requiresModuleSystem` being what Mathlib sets).
`lakefile.toml` now sets `allowNonModules = true` on both libraries. `lake build` is 31 s from
scratch, 18579 jobs, no storm.

With that resolved, the files that had been kept out of the build (§5o-quater) are in it, and three
more are added: `Section3/ContinuityDim.lean` (the o-minimal continuity theorem
`dim (discLocus f) ≤ n - 1`, and `RefinedBase S n → CellRefine S n`), `Section3/CellChart.lean`
(`IsCell.exists_cellChart`, the compressed `Ω` chart), and `Section3/CellGeometry.lean`
(`IsCell.exists_dmapOn_surjection`, `exists_continuousPieces_of_chart`) — the last with four
declarations renamed because `Regress2.lean` already carries them. All axiom-clean.

### 5o-undecies. Lemma 1 is down to one constructor, and the height-keeping chart is refuted

Two corrections and a result.

**The height-keeping chart of §5o-octies does not exist.** `CellChart.mapsTo` demands
`φ u ∈ C` for *all* `u : Space d`, so `φ` must be a bijection `Space d → C`, not an embedding of the
cell's own coordinate system. Concretely: `interval` cannot take `φ = id` (it lands outside `(a,b)`),
and the `ivl` map `u ↦ snocPt (φ' (init u)) (lastCoord u)` has image the whole cylinder over the base
cell, not the strip between `f` and `g`. Both were machine-checked by swarm members
(`.ultramath/smxdglr5e/m1/Obstruction.lean`, and independently by m2). The compressed `Ω` chart of
`CellChart.lean` is therefore the *only* one available, and its definability is what lemma 1 has to
prove — the height coordinate must be pushed through `κ` and pulled back inside `(f x, g x)`.

**Lemma 1 is three quarters done.** `.ultramath/smxdglr5e/m2/` (verified, axiom-clean):

* `exists_definableCellChart_point`, `..._interval` (the `Ω` chart with `graphOf φ` definable, via the
  semialgebraic graphs of `ccSig`, `ccK`, `ccKinv` and an affine map), `..._graph'`;
* `IvlCase S` — the `ivl` constructor's step with the induction hypothesis in, and nothing else;
* `IsCell.exists_definableCellChart_of (hivl : IvlCase S) : ∀ {n d C}, IsCell S n C d → ∃ c : CellChart n d C, DMapOn S univ c.φ`
  — the whole induction, `ivl` the only hypothesis; `..._of_graphOf` in the `graphOf` shape the
  consumer wants;
* `regression_graph_d1` — the chart's `DMapOn` fed to `definable_substitution` end to end, which is
  what makes the chart *usable* rather than merely definable.

**`IvlCase` needs two lemmas**, both now reduced to concrete statements:
1. `DMapOn S X (fun x => ccEK (f x))` from the definability of `f`'s graph and `f < g` on `X`
   (which rules out `f = ⊤` there) — a coordMap-preimage construction on the graph of `f`;
2. definability of `graphOn (fun u => snocPt (φ' (init u)) (ccOmega (A (init u)) (B (init u)) (lastCoord u)))`
   with `A = ccEK ∘ f ∘ φ'`, `B = ccEK ∘ g ∘ φ'`. `ccK_eq_iff` (`t = ccK s ↔ t·(1+|s|) = s`) and the
   relation `t = ccOmega a b l ↔ 2·(κ t − a) = (κ l + 1)·(b − a)` reduce this to two
   `definable_ccK_graph` preimages plus one projection, the side conditions `−1 ≤ a`, `b ≤ 1`,
   `a < b` coming from `ccEK_mem` and `ccEK_strictMono`.

So lemma 1 of the four is: three constructors plus the induction proved, one constructor reduced to
two named lemmas. Lemmas 2–4 (cell preservation, `CellRefine n` from `PC_d` at `d < n`, and
`PC_{n+1}` by induction) are untouched.

### 5o-duodecies. Lemma 1 of four is done: every cell carries a definable chart

`Section3/CellChartDefinable.lean` (landed, verified at the pin, axiom-clean):

```
IsCell.exists_definableCellChart : IsCell S n C d → ∃ c : CellChart n d C, S.Definable (d + n) (graphOf c.φ)
IsCell.exists_dmapOn_chart      : ... → ∃ φ, DMapOn S univ φ ∧ (∀ u, φ u ∈ C) ∧ (∀ p ∈ C, ∃ u, φ u = p)
```

That closes the first of the four lemmas of §5o-octies. The `ivl` constructor goes through the
compressed chart of §5o-undecies — `φ u = snocPt (φ' (init u)) (ccOmega (A (init u)) (B (init u))
(lastCoord u))`, `A = κ̂ ∘ f ∘ φ'`, `B = κ̂ ∘ g ∘ φ'` — because `CellChart.mapsTo` forces `φ` to be
a bijection onto the cell, so the height-keeping map is not a chart at all
(`heightKeeping_mapsTo_false`; m1's `interval_id_not_mapsTo` is the same fact on an interval). The
endpoint patterns are split into `definable_graphOn_ccEK_comp_of_ne_top` and `_of_ne_bot` rather
than case-analysed inside the proof.

What it cost, in the order it took: `BlockCalc.lean`'s pairing lemma; the `cc`-calculus of
`CellChart.lean`; the `EReal` bridge `x ↦ κ̂ (f x)` from the graph of `f`; `definable_ccOmega4`; the
chart laws for the compressed strip; and the induction assembly with `ivl` as its only hypothesis.
Two of those were delivered twice independently (the bridge by m1 and m4, the assembly by m2 and m4),
which is why the swarm converged even though three separate directions named the same wall.

Remaining, and now the whole of the open part of §3:

2. **cell preservation**: for that `φ`, the image of a cell of `Space d` is a cell of `Space n`
   (checked on paper in §5o-octies: `graph h over Y' ↦ graph of x ↦ h(ψ' x) over φ'(Y')`, and
   `ivl(a,b) over Y' ↦ the same f, g over φ'(Y')` with index `e ↦ e+1`);
3. **`CellRefine n` from `PC_d`** at `d = index < n`, through `cellDecompositionFam_of_piecewiseContinuity`,
   which is what breaks the `PC → CDfam → PC` cycle;
4. **`PC_{n+1}` by induction**, with `PC_1` and `PC_2` as the base.

### 5o-terdecies. §3 is closed: Lemma 4.1 of the paper, unconditionally

`Section3/CR/` contains the cell-preservation and `CellRefine` chain, and `Section3/CR/Main.lean`
the induction. In the tree, with `lake build` green and every axiom print
`[propext, Classical.choice, Quot.sound]`:

```
CountingOMinimal.IsCell.isCellImg                     (lemma 2: chart + cell preservation)
CountingOMinimal.lemma_2_cell_preservation
CountingOMinimal.cellRefine_of_pc_lt_all              (lemma 3)
CountingOMinimal.piecewiseContinuity_succ_unconditional   ∀ m, PiecewiseContinuity S (m+1)
CountingOMinimal.hasUniformFiniteness_all_unconditional    ∀ m, HasUniformFiniteness S m
CountingOMinimal.cellDecomposition_pos_unconditional       ∀ k ≥ 1, CellDecomposition S k
CountingOMinimal.theorem36Hypothesis_unconditional         Theorem 3.6 in every dimension
CountingOMinimal.lemma_4_1_unconditional                   Lemma 4.1 of the paper
```

`lemma_4_1_unconditional {m n} (Z) (hZ : S.IsDefinableFamily Z) : ∃ M, ∀ T Ψ, IsDavenportConstant M
(Ψ '' fiber Z T)` — no hypotheses beyond the definable family. `h313` follows the same way from
`theorem36Hypothesis_unconditional` through `h313_of_theorem36`, so Barroero--Widmer's Corollary 3.13
is now unconditional in the tree as well.

How it closed, in the order that worked: the chart (§5o-decies) needed its *definability*, which is
lemma 1 (`CellChartDefinable.lean`, §5o-duodecies); the chart then had to send cells to cells — lemma
2 — and to make `CellRefine n` follow from `PiecewiseContinuity S d` at `d < n`, lemma 3, which is
the step that breaks the `PC → CDfam → PC` cycle (§5o-octies); and the last piece was the strong
induction `P k = CD_k ∧ OC_k ∧ PC_k ∧ UF_k`, in which every step uses only level `j`, level `j+1` and
`PC_d` for `d < j+1`:

```
RefinedBase j ← PC_j                          (FamAdapt)
CD_{j+1}     ← RefinedBase j + UF_j           (CellDecomp3)
OC_{j+1}     ← OC_j + CD_{j+1}                (OCStep)
CellRefine_{j+1} ← PC_d, d < j+1              (lemma 3)
PC_{j+1}     ← CD_{j+1} + OC_{j+1} + CellRefine_{j+1}   (PCStep)
UF_{j+1}     ← OC_{j+1} + CD_{j+1} + UF_{≤j}  (Regress2's chain step, good-locus definability discharged)
```

Base `P 1` from the unconditional `CD_1`, `OC_1`, `PC_1`, `UF_1`.

Two remarks worth keeping. First: the chart at the heart of it is *not* the one I specified in the
swarm task (§5o-undecies) — the height-keeping map fails `mapsTo` and two members proved that before
building the right one. Second: lemmas 2 and 3 were proved twice, independently, by `m3` and `m4` of
swarm `smxdhmcy3`; the copies landed are `m4`'s, byte-identical to the verified originals.

What §3 does not give, and what is left in the paper: §5 (Proposition 5.2, Lemma 5.3/5.4, Theorem
5.7's area formula, Lemma 5.8), §6 (Proposition 6.1, whose `L61` is the constant §2's error term
needs), §7, and Theorem 1.3 itself. Pila--Wilkie (Theorem 3.10, Corollary 3.11) is still carried as a
hypothesis by an earlier decision of the person's, and is not needed for the statements landed here.

## 5r. Reorganization: one library, the statements at the top level, §4 in one file

Structural change, no mathematics. Asked for by the person: "move the statements up one folder so
you can get rid of the 'Proof' files", plus "unify the two Section4 files".

**Before.** `CountingOMinimal/Statement/` held the paper-literal statements; the proofs were in
`CountingOMinimal/Section2/`, `Section3/`, and in `CountingOMinimal/Section4.lean` +
`Section4Uniform.lean`. Because the statement layer sits outside the root module's import cone,
the proofs needed explicit `lean_lib` roots — `CountingOMinimal.Proofs` with
`roots = [Section2Proofs, Section3Proofs, Section4Proofs, StatementProofs]` — and `lake build`
compiled only what those four aggregators imported. Twelve committed modules were outside that
cone and had only ever been built by hand.

**After.**

* `SectionN.lean` at the top level of `CountingOMinimal/` holds §N's statements, and `SectionN/`
  holds their proofs. `Basic.lean` is the definition layer. `Davenport/` is unchanged.
* One library, `CountingOMinimal`, with `globs = ["CountingOMinimal.*"]`. `lake build` compiles
  every module in the directory, so the four aggregators have no job left and are deleted, and the
  twelve unreachable modules are now in the build. Total: 18607 jobs, 0 errors.
* The namespace `CountingOMinimal.Statement` is kept verbatim for the files that already used it
  (`Section2`, `Section2Defs`, `Section4`). It is load-bearing — the §2 proofs name
  `Statement.MinkowskiSharp` — and the §3/§5/§6/§7/Theorem13 files were already in
  `CountingOMinimal`, so renaming the rest would have been churn in a hundred docstrings for no
  reader.
* Their docstrings — the §2 and §3 module maps, the statement-layer map — moved to
  `Section2.lean`, `Section3.lean` and `Basic.lean`, where they are reachable without importing
  anything. `README.md`'s status table was brought up to date in the same pass; it had still said
  Theorem 3.6 was open for `n ≥ 3`. What `3d45e0c` closed is the *adapted* form of that theorem,
  not the paper-literal one — §5s below has the distinction.

**Why §4's two files could not literally become one module.** `Section4.lean`'s `lemma_4_1_proof`
takes the component clause `h313` of Corollary 3.13 as a hypothesis and is *upstream* of §3 —
`Section3/Corollary313.lean` and `Section3/CR/Main.lean` both use it. `Statement/Section4.lean`
proved the paper-literal `lemma_4_1` from `lemma_4_1_unconditional`, which lives in
`Section3/CR/Main.lean`, i.e. *downstream* of §3. One module importing both ways is a cycle. So
the split is now by role, not by accident: `Section4.lean` is §4's statement file (like
`Section2.lean` and `Section3.lean`), and `Section4/Reduction.lean` (the old `Section4.lean`) and
`Section4/Uniform.lean` (the old `Section4Uniform.lean`) are its two proofs. The
`lemma_4_1_of_section3` fallback, which goes through the `sorry`-ed `corollary_3_13`, stays in
`Reduction.lean` and is the only §4 route whose axiom print is not clean.

Verified: `lake build` green at 18607 jobs with the pinned `v4.37.0-rc2`; every `#print axioms` in
the tree unchanged (`[propext, Classical.choice, Quot.sound]` on the §2/§3/§4 headline theorems,
including `theorem36Hypothesis_unconditional` and `lemma_4_1_unconditional`); 40 `sorry` warnings,
counted off the build — 22 (§3) + 10 (§5) + 4 (§6) + 2 (§7) + 2 (Theorem 1.3). The figure of 41
in the earlier notes predates §4's landing.

## 5s. Which form of Theorem 3.6 is proved (status correction, 2026-12-08)

Found while drafting the Minkowski II report, and it corrects a claim that had drifted into
`README.md` and into the notes: **the paper-literal Theorem 3.6 is not proved.** What is proved in
every dimension is the form the rest of §3 consumes.

* The tree's `Theorem36Hypothesis S` is `∀ n ≥ 1, ∀ A` definable, `∃ D, IsCellPartitionAdapted S n
  D A` — a finite family of pairwise disjoint cells covering `ℝⁿ` and partitioning `A`, with **no
  condition on the projections** `π(C)`. `theorem36Hypothesis_unconditional`
  (`Section3/CR/Main.lean`) proves exactly that, and `CellDecomposition`/`cellDecomposition_pos_unconditional`
  are the same predicate.
* The paper's Definition 3.5 (2) additionally requires the projections `π(C) = init '' C` to form a
  decomposition of `ℝⁿ⁻¹`. `IsDecomposition` is that literal predicate, and the statement layer's
  `theorem_3_6` is stated with it.
* `IsDecomposition → IsCellPartitionAdapted` holds for `n ≥ 1`
  (`isCellPartitionAdapted_of_isDecomposition_all`, `Section3/BaseCase36.lean`). The converse is
  **false for `n ≥ 2`**, machine-checked: `cellPartition_not_isDecomposition` (`Section3/Bridge.lean`)
  exhibits a 7-cell adapted partition of `ℝ²` whose projections are not pairwise disjoint. So the
  §3 induction, which carries `IsCellPartitionAdapted` at every level, cannot be shortened into the
  literal theorem; an induction carrying `IsDecomposition.succ` is needed.
* The literal form is proved at `n = 1` (`theorem_3_6_one`, `Section3/BaseCase36.lean`); it is
  open from `n ≥ 2`.
* **Nothing in the paper's chain needs it.** Corollary 3.13's cell clause, its component clause,
  `h313` and hence Lemma 4.1 all consume the adapted form. The literal form is used only by
  `corollary_3_13_decomposition`, which is the stronger *non-paper* form of Corollary 3.13 kept as
  a cross-check, and by nothing else.

So the §3 statement layer's genuinely open items are: `theorem_3_6` (literal), Proposition 3.12
(second claim), Lemma 3.8 (iv) (false as stated), Theorem 3.10 and Corollary 3.11 (Pila--Wilkie,
deliberately not formalized). Everything else in `Section3.lean` already has a proof in the tree
under a `stmt_*` name, `_proof` name or `_gen` name — see §5s-bis.

## 5s-bis. The statement layer's ledger: 18 of the 40 `sorry`s already have proofs

Counted off the build (40 `sorry` warnings, list in §5r), and matched against the proof layer.
Eighteen statement-layer items already have a theorem in the tree with the same statement, under
a `stmt_*`, `_proof` or `_gen` name; they are `sorry`-ed only because the statement file sits
*upstream* of its proofs, so it cannot import them.

| statement item | where its proof already is |
|---|---|
| `lemma_3_1_i` … `lemma_3_1_vi` (6) | `stmt_lemma_3_1_i` … `stmt_lemma_3_1_vi`, `Section3/Bridge.lean` |
| `endGraph_isDefinable` | `stmt_endGraph_isDefinable`, `Section3/Bridge.lean` |
| `lemma_3_4` | `stmt_lemma_3_4`, `Section3/Bridge.lean` |
| `lemma_3_8_i`, `_ii`, `_iii` (3) | `stmt_lemma_3_8_i/ii/iii`, `Section3/Bridge.lean` |
| `lemma_3_15` | `stmt_lemma_3_15`, `Section3/Bridge.lean` |
| `proposition_3_12_cell` | `stmt_proposition_3_12_cell`, `Section3/Bridge.lean` |
| `proposition_3_14` | `Prop314.proposition_3_14_proof`, `Section3/Prop314.lean` |
| `proposition_3_14_graph` | `Prop314.proposition_3_14_graph_proof`, same file |
| `corollary_3_13` | `corollary_3_13_gen` + `theorem36Hypothesis_unconditional` |
| `orthogonalGroup_isDefinable` | `orthogonalGroup_isDefinable_proof`, `Section3/Section6Definability.lean` |
| `definableSet_6_2` | `definableSet_6_2_proof`, same file |

The rest of the ledger: §3's five genuinely open items above; §5's ten; §6's `lemma_6_2` and
`proposition_6_1`; §7's two; Theorem 1.3's two. The two §6 definability rows are no longer "to be
wired": they were wired on 2026-12-09 (plan §5ab), so `Section6.lean` now has two `sorry`s, not four.

Discharging the remaining ledger items is a refactor, not mathematics, and it is the same refactor
§4 already had (§5r): the statement file must import its proofs, so the *definitions* the proofs
use have to move out first — `Section3Defs.lean`, the §2 analogue (`Section2Defs.lean`). For §3
those definitions are `IsDecomposition`, `Partitions`, `cellsOfCut`, `decompEndLeft/Right`,
`fibreDecomp`, `IsPartitionOf`, `projSpace`, `graphOnSet`, `intFamily`, `clFamily`, `bdFamily`;
for §6 they were all in `Basic.lean` already, which is why §6 needed only the import.

Do **not** do this by renaming the proofs: `CountingOMinimal.Statement.lemma_2_1` and friends are
the names the docs and the audit tables use, and `Statement.MinkowskiSharp` is referred to from the
§2 proofs. The wiring should keep the statement names and let the proofs keep their `_proof` names,
with the statement file re-exporting (or restating) them.

## 5t. §5: Pila–Wilkie is not needed for Proposition 5.6 (2026-12-08)

Prompted by the observation that the paper uses Theorem 3.10 / Corollary 3.11 (Pila–Wilkie) in
exactly one place — the proof of Proposition 5.6 — and that 5.6 is far weaker than a
`p`-parameterization, a swarm (`smxdwv9oz`, 8 members) was run on whether 5.6 has a direct proof.
Outcome, all machine-checked and landed:

* `Section5/Measure.lean` — the `H^j` toolbox of Definition 5.5: `H_apply`, finiteness of a single
  Lipschitz piece (`IsJRectifiable.measure_ne_top`), nullity in every higher dimension, closure
  under null sets and finite/countable unions and finite exact covers, top-dimensional
  rectifiability of bounded sets.
* `Section5/Reduction.lean` — `proposition_5_6` verbatim (no weakening) from exactly two inputs:
  `DefinableContinuousScalarCountableLipschitz` (every total continuous definable scalar function
  is Lipschitz on a countable bounded cover of `ℝ^d`) and
  `BoundedPositiveProperCellExactMeasureFinite` (bounded cells of index `0 < d < n` have finite
  `H^d`), via the *definable* cell charts `IsCell.exists_dmapOn_chart`; plus the intermediate form
  `proposition_5_6_of_positiveProperCellExactRectifiable` and the machine-checked independence of
  the finiteness clause (`exists_bounded_exact_countable_zero_rectification_measure_top`).
* `Section5/C1.lean` — `ContDiffOn ℝ 1` on an open set gives an exact countable cover by bounded
  Lipschitz pieces, so a C¹ cell chart leaves only `H^d C ≠ ⊤`.  The tree's charts are only
  continuous, which is exactly the remaining gap.
* `Section5/DimensionOne.lean` — **Proposition 5.6 at `d = 1`, unconditionally**, every ambient
  dimension: `proposition_5_6_dimension_one`, `isHJRctifiable_cell_of_index_one`,
  `measure_eq_zero_of_dim_eq_one`.  Method: definable chart from `ℝ`, compression by `ccKinv`,
  zero extension, common breakpoints from `exists_breakpoints`, then the signed-speed
  parametrization `g(t) = t + ∑ᵢ σᵢ γᵢ(t)` (strictly increasing, inverse 1-Lipschitz) — no
  derivatives.  This also disposes of the `0 < d < n` cell gap at `d = 1` in every codimension.
* `Section5/Obstruction.lean` — the graph of `(x,t) ↦ √x` over `(0,1)²` is bounded, continuous,
  semialgebraic (definable in every structure) with monotone vertical slices, yet `√x` is not
  Lipschitz.  Vertical monotonicity alone therefore cannot close `d ≥ 2`; the missing hypothesis
  is horizontal regularity.
* `Section3/DerivDefinable.lean` — the derivative of a definable real function is definable, and a
  definable `f : ℝ → ℝ` has finitely many non-differentiability points on each bounded interval.
  These are base-case inputs for a regular cell decomposition.

What is left of 5.6 is exactly `d ≥ 2`.  Two completions, both requiring a regular cell
decomposition: **(A)** a finite Lipschitz/`M`-cell decomposition (Fornasiero–Vasquez Rifo,
arXiv:1011.1629, Theorem 3.8 with Corollary 4.5 via the Whitney-arc theory of their §4), which
supplies coverage and finiteness at once; **(B)** a finite C¹ cell decomposition plus an
independent area-finiteness theorem.  Two cautions measured on the way: bare C¹ plus countable
exhaustion gives coverage but **not** finiteness (countably many finite pieces need not have
summable area; `x sin(1/x)` is the non-definable witness), and arXiv:1011.1629 Definition 3.9 /
Lemma 3.10 must not be quoted as already giving `IsJRectifiable` — their Remark 4.1 says bounded
derivative on an arbitrary open base is not Lipschitz, so Corollary 4.5 is essential.

Not landed, available as evidence under `.ultramath/smxdwv9oz/`: m8's direct route to Lemma 5.8
(reduces it to uniform per-cell coordinate-area bounds, `DirectArea.lean`), and m2's abandoned
almost-everywhere-differentiation route.  A fidelity question raised by m8: the formalized
`lemma_5_8` uses `Measure.real`, which sends `⊤` to `0`, so the statement is trivial where `H^j` is
infinite; the paper's displayed inequality is not.  That belongs to the statement layer and is
open.

## 5t. §6: Lemma 6.2 and Proposition 6.1, modulo two named residuals — and a statement defect

One Ultramath swarm (`smxdx5h85`, 8 members, `moonshotai/kimi-k3.1-pro`), seven submissions
accepted, all recompiled and re-audited by the coordinator before landing.  Files are in
`CountingOMinimal/Section6/`, entry point `Section6/Main.lean`; `lake build` green at 18645 jobs.

**What §6 reduces to.**  `Section6/Proposition.lean` proves

```
proposition_6_1_of_dim_iso (hZ) (hb : BoundedFibers Z) (hjn) (h_iso) (h58) (h54) (hH) :
  ∃ B, 0 ≤ B ∧ ∀ T, V' n (closure (fiber Z T)) j ≤ B * V n (fiber Z T) j
```

and `Section6/Bounded.lean` proves `lemma_6_2_bounded` with the same inputs and all four clauses of
the paper's Lemma 6.2.  The four inputs are the paper's own Lemmas 5.8 (`h58`) and 5.4 (`h54`), plus
two propositions stated in `Section6/Core.lean`:

* `OrthogonalDimensionReflection S n j : ∀ A φ, φ ∈ O_n(ℝ) → dim S n (φ '' A) ≤ j → dim S n A ≤ j`
  — the lower-bound half of Lemma 3.8(iv), restricted to isometries;
* `BoundedDefinableHFinite S : ∀ A, definable A → bounded A → dim A ≤ j → H n j A ≠ ⊤`
  — the finiteness clause of Proposition 5.2.

Both are natural §5/§3 statements rather than artefacts.  `BoundedDefinableHFinite` is §5 work;
`OrthogonalDimensionReflection` is the one genuinely new dimension input, and it resisted a direct
cell argument (an isometry does not send cells to cells).

**What was gained outright.**  `Section6/GraphDim.lean` proves `dim_graphOnSet_le
(hm : 0 < m) : dim S (m+r) (graphOnSet f A) ≤ dim S m A` — the graph case of van den Dries
4.1.3(iv), which `DimCell.lean`'s header recorded as missing from the tree.  Also
`dim_graphRight_le`, `dim_fiber_graphRight_le_rank`, `dim_transportSet` (dimension is free under a
change of ambient split), the twisted-family fibre identities
`φ(Z'_(φ,T)) = G_(φ,T)` for orthogonal `φ`, and the cover identity `firstCoords_twisted_cover`
which the paper leaves implicit between (6.6) and (6.11).

**The defect: `lemma_6_2` without boundedness is false for the paper's construction.**
`Section6/Counterexample.lean` machine-checks it.  Take `badCurve = {(x,y) : 0 < x < 1, xy = 1}`,
semialgebraic hence definable in every structure, as a zero-parameter family (`m = 0`, `n = 2`,
`j = 1`).  Then `V'_1 = 1`.  But for **every** `Z'` satisfying the paper's two identities —
`φ(Z'_(φ,T)) ⊆ φ(badCurve)` with full first-coordinate cover — the fibre has `H¹ = ⊤` for every
orthogonal `φ`: if the first row of `φ` has a nonzero second entry the projection is an infinite
interval, and if it vanishes the graph cover is forced to be the whole transformed curve.  Since
`orthSupH` is built with `.toReal` and `toReal ⊤ = 0`, every term of the supremum is `0`, so (6.3)
demands `1 ≤ 0`.

This refutes the paper's *construction*, not the existential `∃ Z'` — a clipped or otherwise
different `Z'` need not satisfy the cover identity, and none was ruled out.  But it does settle
that `lemma_6_2` as the statement layer writes it cannot be proved by the paper's route, and that
the fix is `BoundedFibers Z` (or keeping the supremum in `ENNReal`).  The paper states Lemma 6.2
only after Proposition 6.1 has introduced boundedness of the fibres, and every application has it,
so the bounded form is the faithful one.

**Decided by the person (yes): `Statement/Section6.lean`'s `lemma_6_2` now carries
`hb : BoundedFibers Z`.**  This is a fidelity repair, not a weakening — the hypothesis is the
paper's own, in force where the lemma is stated — and the alternative repair (stating `orthSupH`
in `ENNReal`) is recorded here as the other way to make the unbounded form true.  The theorem
remains `sorry` in the statement layer, since the file sits upstream of its proofs; the proof is
`Section6/Bounded.lean`'s `lemma_6_2_bounded`, which has the same four clauses from `hb` and the
two residuals.  Axiom prints after the change: `lemma_6_2_bounded` and
`proposition_6_1_of_dim_iso` unchanged at `[propext, Classical.choice, Quot.sound]`; the
statement layer's `lemma_6_2` and `proposition_6_1` still show `sorryAx`, as they should.

**Independently, §5 gained two items**: `Section5/MeasureNormalization.lean` proves
`H_coord_subspace` (on a coordinate `j`-plane `H^j` is `j`-dimensional Lebesgue measure, without any
measurability hypothesis) and `H_card_eq_volume` (`Hⁿ = Vol`), and settles `hconst = 1`.  So §5's
ten `sorry`s are down to eight.

## 5u. The rectifiability campaign: what is proved, and the two remaining inputs (2026-12-08)

A second swarm (`smxei0lx1`) attacked `d ≥ 2` directly.  Everything below is machine-checked,
landed and in the build:

* `Section5/FiniteCharts.lean` — `FiniteLipschitzCellChartsFromTwo S` (bounded cells of index
  `2 ≤ d < n` have a **finite** exact cover by bounded Lipschitz images) implies
  `BoundedPositiveProperCellExactRectifiable` and hence Proposition 5.6 verbatim.  Finiteness is
  what replaces a separate area-finiteness theorem: a finite exact cover gives `H^d ≠ ⊤`.
* `Section5/GraphCharts.lean` — the structured form a Lipschitz (`M`-)cell decomposition actually
  produces: `FiniteLipschitzGraphCellDecomposition` (finite covers by isometric images of bounded
  Lipschitz graphs), with `IsBoundedLipschitzGraphPiece.isHJRctifiable` and the permutation
  constructor.  The two reductions are interchangeable.
* `Section5/LipschitzCells.lean` — **the downstream half of the `M`-cell route, complete**: a
  bounded Lipschitz cell (point, interval, Lipschitz graph, band between bounded Lipschitz
  endpoints) is a *single* bounded-domain Lipschitz image at its own index
  (`IsBoundedLipschitzCell.isJRectifiable`, `.finiteBoundedLipschitzParametrization`), so finite
  `H^d` is automatic.  The band needs the exact chart `t ↦ f x + t (g x − f x)` on `B × (0,1)`.
* `Section5/TwoDim.lean` — **a genuine `d = 2` case, unconditional**: every bounded index-two cell
  whose outer constructor is `ivl` over a one-cell base (a ruled band over a curve, in any ambient
  dimension) is a **finite** exact union of bounded-domain Lipschitz images, hence `(H²,2)`-
  rectifiable with finite `H²` (`TwoDim.isHJRctifiable_erealBand_of_base_index_one`).  Boundedness
  is converted into finiteness of the EReal endpoints; the proof composes finite signed-speed
  rectification of the curve with a Lipschitz vertical interpolation.
* `Section3/C1Decomposition.lean` — the `C¹` ladder's base cases: `PiecewiseContDiff S 1`,
  `C1RefinedBase S 1` (dimension one closed for `C¹`), C¹ refinement of every cell of index ≤ 1 in
  `Space 2` (`cellRefineContDiff_two`), and the isolation
  `piecewiseContDiff_of_cellRefine : CellDecomposition ∧ OpenSubsetContDiffOC ∧ CellRefineContDiff
  → PiecewiseContDiff`.  So at dimension two the single cell-side input left on the `C¹` route is
  `OpenSubsetContDiffOC S 2` (the C¹ locus of a definable scalar function is definable and dense).

Consequently Proposition 5.6 rests on exactly two geometric inputs, both standard and both in the
literature (Fornasiero–Vasquez Rifo, arXiv:1011.1629, Theorem 3.8 + Corollary 4.5):

1. **`M`-cells are Lipschitz cells** (Whitney-arc property / Corollary 4.5);
2. **a finite decomposition of a bounded definable cell into Lipschitz cells** (their Theorem 3.8,
   with derivative bounds uniform in the dimension).

The `C¹` alternative replaces (1)–(2) by a finite C¹ cell decomposition (van den Loi/van den Dries
Ch. 7) plus `OpenSubsetContDiffOC`, and needs the finiteness clause from the Lipschitz side anyway.
For `d = 2` only the `graph`-over-a-two-cell shape remains open.  Not landed but kept as evidence
under `.ultramath/smxei0lx1/`: the affine-cell base cases (m4; subsumed by `LipschitzCells.lean`,
except the bridge that affine graphs are `IsCell`s in every structure).

## 5v. The C¹ locus is dense; what is left of rectifiability (2026-12-08)

A third swarm (`smxek4d9l`) attacked the three inputs left by §5u.  Everything below is
machine-checked, landed and in the build.

**The main theorem.** `Section3/C1Density.lean`: `openSubsetContDiffOC_all S n` — the C¹ locus of a
definable `f : Space n → ℝ` is definable and **dense**, in *every* dimension — with
`dim_nonContDiff_all` (the non-C¹ locus has dimension `< n`), and hence the dimension-two C¹ cell
decomposition `PiecewiseContDiff S 2` and its common-family form `C1RefinedBase S 2`,
unconditionally.  `Section3/C1DensityAlternate.lean` is an independent second proof of the
dimension-two case (different route: coordinate slices and partial-derivative loci), kept the way
the two Minkowski proofs are kept.

**The C¹ ladder, completed as bookkeeping.** `Section3/FDerivDefinable.lean` (Fréchet derivative
definable in every dimension, the `HasFDerivAt` relation definable, the C¹ locus definable),
`Section3/C1Refined.lean` (`c1RefinedBase_two_of_dense`, the two equivalences at dimension two, the
band residue `IvlCellRefineContDiff`, and the all-level induction), `Section3/C1Decomposition.lean`
(the one-variable case, `cellRefineContDiff_two`, and `piecewiseContDiff_of_cellRefine`).

**Finiteness.** `Section5/AreaFiniteness.lean`: for bounded measurable `B`, `f` differentiable on
`B` with `‖fderivWithin f B‖ ≤ K` on `B`, `H n d (f '' B) ≠ ⊤` — no openness, no convexity (the
measurable linear-approximation partition, then sum of Lipschitz bounds).  So a *bounded-derivative*
C¹ chart settles Definition 5.5 completely.  Note the limitation: a bounded definable C¹ function
can have unbounded derivative (`√x` on `(0,1)`), so a C¹ decomposition alone does not bound
derivatives and does not give finiteness.

**The M-cell route.** `Section5/LipschitzCells.lean` (a bounded Lipschitz cell is one Lipschitz
image at its own index), `Section5/MCellDecomposition.lean` (Theorem-3.8-shaped cover, base case in
dimension one unconditional, graph/band induction steps, adapters to 5.6), `Section5/WhitneyArcs.lean`
(controlled arcs inside Lipschitz cells with explicit constants, and the mean-value step "controlled
arcs + bounded derivative ⇒ Lipschitz").

**What is left, precisely.**

1. `IvlCellRefineContDiff S n` for `n ≥ 2` — the band step of the C¹ successor induction (open, and
   the only thing between `openSubsetContDiffOC_all` and `PiecewiseContDiff S n` for `n ≥ 3`).
2. Finiteness either via the M-cell decomposition with *bounded-derivative* defining functions — the
   flatness/coordinate-choice part of FVR Theorem 3.8, where the orientation is chosen so the
   defining functions have bounded derivative (`√x` is an M-function after swapping coordinates) —
   or as a separate theorem: a bounded definable `d`-set has finite `H^d`.  The C¹ route gives
   rectification but not this.
3. The simultaneous controlled-arc induction for M-cells (the two halves are in
   `Section5/WhitneyArcs.lean`).
4. For `d = 2` directly: the `graph` case over a two-cell base is still open in general, though the
   structured families are done — bands over curves (`Section5/TwoDim.lean`), ruled surfaces
   (`Section5/RuledSurfaces.lean`), additive `z = f x + g y` (`Section5/SeparableSurfaces.lean`),
   product `z = f x * g y` and finite tensor-separable `∑ᵢ fᵢ x · gᵢ y`
   (`Section5/SurfaceOperations.lean`, `Section5/TensorSurfaces.lean`).  Note `√x + √y` and `√x·√y`
   are both rectifiable although neither factor is Lipschitz: the structured route is a genuine
   alternative to regularity, not a special case of it.

## 5w. Rectification is proved in every dimension; only finiteness is left (2026-12-08)

A fourth swarm (`smxelpo2m`) pushed the remaining pieces.  Landed and machine-checked:

* `Section3/C1Band.lean` — **the C¹ cell decomposition is complete in every dimension**:
  `piecewiseContDiff_pos_all_proved : ∀ n ≥ 1, PiecewiseContDiff S n`, with the adapted
  common-family form `c1RefinedBase_pos_all_proved` and the band step
  `ivlCellRefineContDiff_pos_all_proved` that was the last cell-side input.
* With the general assembly (`Section5/TwoDimAssembly.lean`,
  `isJRectifiableModuloNull_definableContinuous_image_cell`) this gives: **every bounded definable
  cell is rectifiable modulo null sets, in every dimension**.  That is the rectification half of
  Proposition 5.6, finished in general, without Pila–Wilkie.
* `Section5/MCellArcs.lean` — the analytic half of the M-cell route is **complete**:
  `IsMCell.exists_controlledDifferentiableArcs` (the simultaneous induction),
  `IsMCell.exists_lipschitzOnWith_of_isMFunction` (Corollary 4.5), and
  `IsMCell.isHJRctifiable` — every bounded M-cell is `(H^d,d)`-rectifiable, finiteness included.
  A finite permuted M-cell cover therefore gives Proposition 5.6 verbatim
  (`proposition_5_6_of_finitePermutedMCellChartsFromTwo`).
* `Section5/MCellCoordinateChoice.lean` — the coordinate-choice mechanism of Theorem 3.8 in
  dimension one: **every bounded definable scalar graph has a finite exact cover by permuted bounded
  Lipschitz cells, with no regularity hypothesis** (split by `{-1 ≤ f' ≤ 1}`, `{1 ≤ f'}`, `{f' ≤ -1}`;
  keep the graph where the derivative is small, swap coordinates where it is large).
* `Section5/FinitenessTwo.lean` — H²-finiteness by *inverse-function charts* where one partial
  dominates, with the exact residual reduction `H_graphOn_ne_top_of_finiteProjectionChartCover`;
  and genuine cases: `isHJRctifiable_graphOn_of_injective_coordinate_projections`,
  `isHJRctifiable_graphOn_of_coordinateMono_convex` (bounded open convex base, non-strict slice
  monotonicity, no derivative bound).
* `Section5/DetourCounterexample.lean` — a bounded open *connected* planar domain with a C¹ function
  of uniformly bounded derivative that is not Lipschitz for any constant: bounded derivatives on
  non-convex domains give no Lipschitz charts (hence the need for controlled arcs).
* Further structured `d = 2` families, all with no regularity: oblique-ruled `f(a x + b y)` and
  surfaces of revolution `f(√(x²+y²))`.

**So Proposition 5.6 is now exactly: rectification (proved, all `d`) + finiteness
`H^d A ≠ ⊤` (open for `d ≥ 2`), and the finiteness clause is the same statement as Proposition
5.2's finiteness.**  For `d = 2` it has been reduced to one shape: `H²`-finiteness of a definable
graph over a 2-cell with bounded image (`BoundedGraphCellTwoExactMeasureFinite`, cf.
`proposition_5_6_dimension_two_of_graphMeasureFinite`).  The plan for that shape: C¹-refine the base
adapted to `f`, split each full-dimensional cell into the five definable regions
`{f_x > 1}`, `{f_x < -1}`, `{|f_x| ≤ 1 ∧ f_y > 1}`, `{|f_x| ≤ 1 ∧ f_y < -1}`, `{|f_x| ≤ 1 ∧ |f_y| ≤ 1}` —
bounded derivative on the last, injective coordinate projection on the others, inverse charts of
bounded derivative — and handle cells of index ≤ 1 by dimension-one rectification plus
higher-dimensional nullity.  A focused swarm (`smxena9sl`) is running on exactly this.

## 5x. `d = 2` down to one ambient case; the remaining gap is finiteness for `d ≥ 2` (2026-12-08)

A fifth swarm (`smxena9sl`) attacked the `H²`-finiteness of a definable graph over a 2-cell.  Landed:

* `Section5/PlanarGraphFiniteness.lean` — **`PlanarBoundedGraphCellTwoExactMeasureFinite`**: for a
  cell `B ⊆ Space 2` of index 2 and a continuous `f` with definable bounded graph, `H 3 2 ≠ ⊤`.
  Method: `C¹`-refine the base *adapted to the sign loci* of the two partials, so that on each cell
  of the dominant region a partial has constant sign; vertical order-connectedness of cells then
  gives injectivity of the corresponding projection with a bounded-derivative inverse; the small
  region goes to `AreaFiniteness`; the `x`-dominant region is handled by transporting through the
  coordinate swap.  `Section5/PlanarGraphFinitenessAlternate.lean` is an **independent** second proof
  (ordered monotone-boundary cuts of the planar band instead of the swap).
* `Section5/LowerIndexGraphNull.lean` — the graph over a cell of index `≤ 1` is `H²`-null, in every
  dimension.
* `Section5/MeasureTransport.lean` — exact `H`-transport under coordinate permutations and
  reflections; `H_surfaceParam_swap` and the chain rule exchanging the partials.
* `Section5/LipschitzTransport.lean` — a Lipschitz image of a set of finite `H^j` measure has finite
  `H^j` measure, for arbitrary source/target dimensions and measure dimension.
* `Section5/CoordinateMonoOpen.lean` — the coordinate-monotone finiteness theorem with the
  order-connectedness hypotheses removed (openness of slices suffices).
* `Section5/LargePartialObstruction.lean` — **the naive step is false**: `p ↦ p₀³ - 3p₀` on
  `(-2,2)×(-1,1)` is `C¹` with bounded image and first partial `6` at both `(√3,0)` and `(-√3,0)`,
  yet the values agree, so `|f_x| > 1` alone does not give injectivity of the height-first
  projection.  Magnitude is useless; constant *sign* plus slice connectedness is what works.
* `Section5/RefineGraphExtension.lean` — the `C¹` refinement from *restricted* graph definability.

**Where Proposition 5.6 stands.**

* Rectification modulo null sets: **proved in every dimension** (§5w).
* Finiteness: `d = 1` proved; `d = 2` proved for bases in `Space 2`, i.e. surfaces in `ℝ³`
  (`PlanarBoundedGraphCellTwoExactMeasureFinite`); **open** for a graph over a 2-cell in `Space n`
  with `n ≥ 3` (a surface over a *curved* base), and open in general.
* The reduction `boundedCellTwoExactMeasureFinite_of_graph` does **not** reduce the ambient
  dimension: in its `graph` case it delegates to `hgraph` for arbitrary `n`.  What the general
  `d = 2` case needs is a bounded *vector-valued* reduction of a graph tower to a planar base — not
  the planar scalar theorem.  That is the single missing step at `d = 2`.
* The `M`-cell route remains the cleanest complete route: everything analytic is proved (§5w), and
  what is missing there is FVR Theorem 3.8's finite coordinate-choice decomposition (proved in the
  curve case, `Section5/MCellCoordinateChoice.lean`).

## 5y. `d = 2`: bands done in cover form, three single-input reductions for the rest (2026-12-08)

A sixth swarm (`smxfd0g23`) went after the last shapes at `d = 2`.  Landed:

* `Section5/BandGraphCover.lean` — **a band over a curve has a finite exact cover by bounded
  Lipschitz graph pieces**, at dimension 2, in any ambient dimension, with *no* regularity on the
  endpoints (`MCellBand.finiteGraphCover_ereBand_cell_base_one`).  The reason this is not too strong
  is worth keeping: parameterise the band by `(x,t) ∈ B × ℝ`; the band's height coordinate becomes a
  *base* coordinate and the graph function is `q ∘ init`, Lipschitz on the parameter set.  Wild
  endpoints only make the parameter set an arbitrary bounded set, which the landed notion of a graph
  piece allows.
* `Section5/GraphOverBand.lean` (+ `GraphOverBandAlternate.lean`) — **a definable continuous graph
  over a band over a curve has finite `H²`**, every ambient dimension, no regularity on the outer
  function; proved twice, by definable planar-cell Lipschitz charts and by slicing/pullback.  The
  chart form is a genuine strengthening of rectifiability: `IsJRectifiable` charts erase
  definability and are not enough for the reductions below.
* `Section5/ControlledArcCharts.lean` — the link `controlled arcs + bounded derivative ⇒ Lipschitz`
  (`WhitneyArcs.lipschitzOnWith_of_controlledLipschitzArcs_of_contDiffOn`), and an **exact** finite
  cover by bounded Lipschitz graph pieces for every *planar* graph, from two named inputs
  (`OpenDefinableControlledArcCover`, `LowerIndexPlanarGraphCover`), with the three gradient regions
  handled separately.  Together with `Section5/GraphCharts.lean` this is the cover form, not merely
  finiteness.
* `Section5/CurvedBaseReduction.lean` — `d = 2` from a single vector-valued statement:
  `C1FullCellVectorImageTwoExactMeasureFinite` (finite `H²` for `C¹` images of full-index planar
  cells into any `Space m`).
* `Section5/CroftonFiniteness.lean` — `d = 2` from the coordinate Crofton inequality
  `H²(A) ≤ Σ_I ∫ (fibre component count)`, with everything else proved: the multiplicities are
  uniformly bounded by Corollary 3.13 and each projected area is finite, so the inequality gives
  finiteness outright.  Its hypothesis is the **upper half of Federer's Theorem 5.7**, which §5 needs
  for Lemma 5.8 anyway.
* `Section5/MinorObstruction.lean` — the rational Joukowski map on a bounded open rectangle is `C¹`,
  bounded, with strictly positive Jacobian everywhere, and not injective: a nonzero minor gives no
  injectivity, so a Lipschitz-graph cover needs a finite-sheet or local-chart argument.

**State of `d = 2`.**  Shapes settled: bands over curves (cover form), graphs over bands (finiteness,
twice), graphs over planar bases (finiteness, twice; cover form modulo two named inputs).  Backlog:
graph towers over curved bases, reducible to any one of (i) `C1FullCellVectorImageTwoExactMeasureFinite`,
(ii) the coordinate Crofton inequality, (iii) `FiniteDefinableCellLipschitzChartsTwo`.  For general
`d` the gap is unchanged: finiteness of `H^d` for bounded definable `d`-sets, equivalently (M-cell
route) FVR Theorem 3.8's decomposition.

## 5z. The unrestricted Crofton bound is false; definability is essential (2026-12-08)

I landed `Section5/CroftonFiniteness.lean` in §5y as a single-input reduction of `d = 2`, whose input
was the coordinate Crofton inequality for every `IsJRectifiableModuloNull` set at dimension 2.  **That
proposition is false**, proved independently three times in the next swarm (`smxfw6llt`, members m5,
m3, m6) and checked line by line:

* `Section5/CroftonCounterexample.lean` — `not_coordinateComponentProjectionBound`.  The witness is a
  `ℚ²`-orbit selector in the unit square: it is `IsJRectifiableModuloNull` at 2, has `H 2 2 ≠ 0`
  (equal to volume), yet each coordinate fibre is a singleton or empty and every *measurable* subset
  of each projection is null, so both multiplicity integrals vanish.

Two structural facts came out of it:

1. **`IsJRectifiable A j` is very weak when `j` is the ambient dimension**: it asks only for a
   *bounded* domain and a Lipschitz map onto `A`, with no measurability — so every bounded set is
   `IsJRectifiable` in its own dimension (`isJRectifiable_of_isBounded`), and every bounded planar set
   is even a bounded Lipschitz *graph piece* at dimension 2
   (`isBoundedLipschitzGraphPiece_of_isBounded_two`, m3).  The paper's Definition 5.5 has the same
   weakness.  `IsHJRctifiable` (adding `H^j A ≠ ⊤`) is the notion that does work.
2. **Definability is essential** in any Crofton-type inequality here, not cosmetic: it is exactly what
   excludes a null set hiding inside a non-measurable witness.

Consequences, landed: `Section5/MinimalCrofton.lean` (member m6) states the repaired fragments and
proves they suffice — `BoundedDefinableDimLeTwoCoordinateComponentProjectionBound`,
`BoundedDefinableCoordinateComponentProjectionBound`, and the minimal
`BoundedGraphCellTwoCoordinateComponentProjectionBound` (the inequality only for bounded definable
scalar graphs over two-cells), giving `proposition_5_6_dimension_two_of_boundedDefinableCrofton` and
`..._of_graphCellCrofton`.  It also proves that at dimension two `IsJRectifiableModuloNull` is not an
extra input for definable sets (`isJRectifiableModuloNull_definable_of_dim_le_two`).

`Section5/CroftonFiniteness.lean`'s header is corrected in place: the stated hypothesis is false, the
implication chain from it is vacuous, and the repaired statements are the live target.  So the honest
list of single inputs for `d = 2` is now: the vector-valued planar `C¹` finiteness
(`C1FullCellVectorImageTwoExactMeasureFinite`), or the coordinate Crofton inequality **for bounded
definable sets** (minimally: for scalar graphs over two-cells).

## 5aa. Proposition 5.6 is unconditional for ambient dimension ≤ 3 (2026-12-08, by hand)

Composing the landed pieces, without a swarm:  in ambient dimension `n ≤ 3` the `H²`-finiteness clause
that `Section5/TwoDimAssembly.lean` asks for is available from results already on disk, because a
2-cell in `Space 3` is either a `graph` over a *planar* 2-cell
(`PlanarGraphAssembly.H_graph_cell_two_ne_top`) or an `ivl` band over a 1-cell
(`Ruled.isHJRctifiable_ereBand_of_base_index_one`), and in `Space 2` it can only be a band.

`Section5/SurfacesInR3.lean`:

* `bounded_cell_two_measure_finite_space_two`, `..._space_three` — every bounded 2-cell has finite
  `H²` in `Space 2` / `Space 3`;
* `isHJRctifiable_of_dim_eq_two_of_cellFinite` — the assembly at a *fixed* ambient dimension (the
  uniform-in-`n` form is `isHJRctifiable_of_dim_eq_two_of_cellMeasureFinite`);
* **`proposition_5_6_space_two`** — Proposition 5.6 for `A ⊆ ℝ²` of dimension 2;
* **`proposition_5_6_space_three`** — Proposition 5.6 for `A ⊆ ℝ³` of dimension 2, i.e.
  `(H^j,j)`-rectifiable for `j = 2, 3`.

Together with `Section5/DimensionOne.lean` (`d = 1`, every ambient dimension) the status of
Proposition 5.6 is now:

| | `n = 1` | `n = 2` | `n = 3` | `n ≥ 4` |
|---|---|---|---|---|
| `d = 1` | ✅ | ✅ | ✅ | ✅ |
| `d = 2` | — | ✅ | ✅ | open |
| `d ≥ 3` | — | — | open | open |

The frontier is exactly `d = 2` with a curved base in `n ≥ 4`, and `d ≥ 3` in general.

## 5ab. §6: the two definability facts are discharged in the statement layer (2026-12-09)

`CountingOMinimal/Section6.lean` now imports `CountingOMinimal.Section3.Section6Definability` and
proves `orthogonalGroup_isDefinable` and `definableSet_6_2` by `orthogonalGroup_isDefinable_proof`
and `definableSet_6_2_proof` (the `example`s at the bottom of that module already checked that their
types *are* the statement layer's types). Its `sorry` count is therefore **2**, the two numbered
items `lemma_6_2` and `proposition_6_1`, down from 4. `lake build` is green at 18735 jobs, and
`lemma_6_2_bounded` / `proposition_6_1_of_dim_iso` keep the axiom print
`[propext, Classical.choice, Quot.sound]`.

Why the import is safe: `Section3/Section6Definability.lean` imports only `Section3/Elementary`,
which imports the §3 statement file, and nothing in that cone imports `CountingOMinimal.Section6`.
So the statement file gains a dependency but no cycle, and `Section6/Reduction.lean` and
`Section6/Counterexample.lean` — which do import `CountingOMinimal.Section6`, because `orthSupH` is
defined there — rebuild unchanged.

What is left in §6 is exactly the two residuals of `Section6/Core.lean`, plus the §5 items its two
headline theorems already take as explicit hypotheses:

* `OrthogonalDimensionReflection S n j`. Note that it is *reducible*:
  `Section3/DimCell.lean`'s `lemma_3_8_iv_of_dimImageLowerBound` derives dimension invariance under
  a definable bijection from `DimImageLowerBound S` ("the image of a cell under a definable
  injection has dimension at least the cell's index"), and `dim_le_iff` turns
  `dim A ≤ j` into a statement about the cells inside `A`. So one proof of `DimImageLowerBound S`
  disposes of this residual *and* of the corrected Lemma 3.8 (iv) — it is not §6-only work. **The
  reduction itself is done**: `Section6/OrthogonalReduction.lean` proves
  `orthogonalDimensionReflection_of_dimImageLowerBound` for every `n`, `j` (including `n = 0`),
  together with the definability of a fixed matrix action (`definable_graphOf_endApply`,
  `isDefinableOn_endApply`), all axiom-clean; so §6's dimension input is `DimImageLowerBound`,
  which stays open;
* `BoundedDefinableHFinite S` — the finiteness clause of Proposition 5.2, i.e. §5's open
  finiteness problem ("a bounded definable set of dimension `≤ j` has finite `H^j`"), not an
  artefact of §6. **The assembly is done**: `Section6/HFinite.lean` proves the residual from
  §5's `BoundedCellExactRectifiable`, hence from the finite Lipschitz chart property
  (`boundedDefinableHFinite_of_finiteLipschitzCellChartsFromTwo`), so a proof of that §5 input
  closes §6's finiteness residual too; it also gives `BoundedDefinableHFinite` **unconditionally
  for `j ≤ 1`** (`boundedDefinableHFinite_at_most_one`) and for `j ≤ 2` from the 2-cell
  `H²`-finiteness of `Section5/TwoDimAssembly.lean`. The general residual is not proved — through
  this assembly it is "bounded `d`-cells have finite `H^d`", the open half of Proposition 5.6;
* §5's Lemmas 5.4 and 5.8, still `sorry` in `Section5Sets.lean` / `Section5Area.lean`.

A swarm (`smxg23hjr`, 8 members, `moonshotai/kimi-k3.1-pro`, 6 h) was started on the two residuals
on 2026-12-09; its outcome is not recorded yet.

### §5ab addendum (2026-12-09, second and third §6 submissions)

**Lemma 5.4's projection clause is proved.** `Section5/Lemma54Projections.lean` (swarm `smxg23hjr`,
m2) gives `lemma_5_4_projections`: for a definable family with bounded fibres, *every* coordinate
projection `s.restrict '' fiber Z T` is Borel measurable with finite volume — the paper's
`s.card = j` and `1 ≤ j ≤ n-1` restrictions dropped, so stronger than the paper's clause. Also
`restrict_image_closure` (for bounded `A`, `s.restrict '' closure A = closure (s.restrict '' A)`)
and `V_le_V_closure`. The reverse inequality `V n (closure A) j ≤ V n A j` — bounded definable
frontier-nullity, i.e. Lemma 5.3's content — is the only part of Lemma 5.4 still missing.

**`DimImageLowerBound` is FALSE as declared** (swarm `smxg23hjr`, m1, machine-checked):
`Section3/DimImageRefutation.lean` proves `¬ DimImageLowerBound S` for every `S`. The defect is the
same convention as `lemma_3_8_iv_false`: the target dimension `k` must be positive. There are no
cells in `Space 0`, `dim S 0 A = ⊥` for every `A`, and a point of `Space 1` is a cell of index `0`
mapping definably and injectively to `Space 0`.

Consequences to keep straight:

* `lemma_3_8_iv_of_dimImageLowerBound` already carries `hk : 0 < k`, so Lemma 3.8 (iv)'s route is
  unaffected; the docstring of `DimImageLowerBound` now points at the refutation.
* The landed `Section6/OrthogonalReduction.lean`'s `orthogonalDimensionReflection_of_dimImageLowerBound`
  takes the *literal* `DimImageLowerBound S` as its hypothesis, hence is **vacuously true** as it
  stands and is not yet a reduction: it must be restated with the positive-target variant
  (`0 < n` on the target, `n = 0` being trivial because `dim S 0 A = ⊥`). That repair is in
  progress (swarm `smxg23hjr`, m1); until it lands, §6's dimension input is the *positive-target*
  cell-image lower bound, not the literal `DimImageLowerBound`.

### §5ab addendum 2 (2026-12-09, fourth §6 submission)

**`BoundedDefinableHFinite` is unconditional for ambient dimension `n ≤ 3`, every `j`.**
`Section6/MCellFinite.lean` (swarm `smxg23hjr`, m6) proves
`boundedDefinableHFinite_of_ambient_le_three` by `interval_cases` on `n`, each case using the
bounded-cell finiteness already available in `Space 0`–`Space 3` (curves from `OneDim`, surfaces
from `SurfacesInR3`, top dimension from `Measure`), fed into the assembly of `HFinite.lean`.  The
same file records the M-cell bridge: `FinitePermutedMCellChartsFromTwo S` (the flatness /
coordinate-choice property of `Section5/MCellArcs.lean`) implies `BoundedDefinableHFinite S`, with
index-one cells unconditional and index `≥ 2` the only place the hypothesis is used.

So the finiteness residual now stands as: **proved** for `j ≤ 1` in every ambient dimension and for
`n ≤ 3` with every `j`; **equivalent** to the M-cell chart property in general; and, for `n ≥ 4`,
still open, where the concrete missing statement is the bounded graph-cell `H²`-finiteness of
`Section5/TwoDimAssembly.lean` (`BoundedGraphCellTwoExactMeasureFinite`).

A duplicate submission (swarm `smxg23hjr`, m3) re-proved the already-landed `j ≤ 1` case and the
`n ≤ 3` case in a weaker form; it was rejected as duplicated, with the open `j = 2`, `n ≥ 4` case
as the redirection.  Nothing from it was landed.

### §5ab addendum 3 (2026-12-09, fifth and sixth §6 submissions): the input set is minimal

Two more reductions, both landed and axiom-clean, shrink §6's finiteness input to its minimal form.

**Rectification is free; only finiteness is missing.** `Section6/CellMeasureReduction.lean`
(swarm `smxg23hjr`, m4) first proves `isJRectifiableModuloNull_cell_allC1` — every cell is
rectifiable modulo `H^d`-null sets, from the completed C¹ ladder (`c1RefinedBase_pos_all_proved`) —
and then `boundedCellExactRectifiable_of_cellMeasureFinite_allC1`: since `IsJRectifiableModuloNull`
lacks only the exact-measure clause, **`BoundedCellExactMeasureFinite S` upgrades to
`BoundedCellExactRectifiable S` with no Lipschitz-cover input at all**.  Consequences:
`boundedDefinableHFinite_of_cellExactMeasureFinite_allC1` (§6's residual),
`boundedCellExactMeasureFinite_of_positiveProper_allC1` (indices `0` and `n` discharged, so only
positive proper cells are needed), and `proposition_5_6_of_cellMeasureFinite_allC1` (Proposition 5.6
from the same input).  So §6's finiteness residual and §5's Proposition 5.6 now have *one* common
geometric input: finite `H^d` of a bounded positive-proper `d`-cell.

**Bounded derivative suffices, not Lipschitz.** `Section6/DerivativeCharts.lean` (swarm
`smxg23hjr`, m5) defines `FiniteC1DerivativeCellChartsFromTwo` — finite exact C¹ charts with a
uniform bound on `fderivWithin`, on measurable bounded *non-convex* domains, only for bounded cells
of index `2 ≤ d < n` — and proves
`boundedDefinableHFinite_of_finiteC1DerivativeCellChartsFromTwo`.  This is strictly weaker than the
Lipschitz-chart input of `Section5/FiniteCharts.lean`, and it is what the M-cell/flatness theorem of
Fornasiero–Vasquez Rifo supplies.  (The member's verbatim copy of the cell assembly was dropped in
landing in favour of `H_ne_top_of_dim_le_of_cell_rectification`; the edited file was recompiled and
re-audited.)

A second file submitted with m4 (`LowDimensionalHFinite.lean`) was not landed: its `j ≤ 1` case is
the landed `boundedDefinableHFinite_at_most_one`, its `j ≤ 2, n ≤ 3` case is weaker than the landed
`boundedDefinableHFinite_of_ambient_le_three`, and its `n ≤ j` case is trivial.

### §5ab addendum 4 (2026-12-09, seventh §6 submission): the dimension residual, honestly restated

The false literal `DimImageLowerBound` is now separated from its repair, and the reduction is no
longer vacuous.

* `Section3/DimImagePos.lean` — `DimImageLowerBoundPos S`: the same cell-image lower bound **with
  the paper's `0 < k` on the target dimension**, plus `dimImageLowerBoundPos_index_zero`
  (the `e = 0` case the false boundary hid).  `DimImageLowerBound` itself stays in the tree only as
  the refuted literal form, with the refutation in `Section3/DimImageRefutation.lean`.
* `Section6/OrthogonalReduction.lean` — `orthogonalDimensionReflection_of_dimImageLowerBoundPos`:
  `DimImageLowerBoundPos S → OrthogonalDimensionReflection S n j`, for every `n`, `j`
  (`n = 0` trivial because `dim S 0 A = ⊥`).  This replaces the earlier landing, whose hypothesis
  was the refuted all-`k` form and which was therefore vacuously true.  So §6's dimension input is
  now the true statement, and one proof of it disposes of Lemma 3.8 (iv) as well.
* `Section6/OrthogonalLowDim.lean` — unconditional cases of the residual itself, for arbitrary `A`:
  `orthogonalDimensionReflection_zero_index` (`j = 0`, every `n`),
  `orthogonalDimensionReflection_pred` (`j = n - 1`, every `n`), and hence
  `orthogonalDimensionReflection_two` and `orthogonalDimensionReflection_ambient_le_two` (every
  `n ≤ 2`, every `j`).  Reusable by-products: `IsCell.index_eq_zero_of_finite`,
  `finite_of_dim_le_zero` (a definable set of dimension `≤ 0` is finite, via the unconditional cell
  decomposition), `dim_of_isOpen_definable` (a nonempty definable open set has full dimension) and
  `isOpen_endApply_image`.

The first case of the dimension residual that is not settled is `n = 3`, `j = 1`: there, a cell of
index `1` and its orthogonal image both have intermediate dimension, so neither the finiteness
argument (`j = 0`) nor the openness argument (`j = n - 1`) applies.

### §5ab addendum 5 (2026-12-09, eighth §6 submission): the open `j = 2` case, pinned to an atlas

`Section6/VectorJacobianAtlas.lean` (swarm `smxg23hjr`, m3, after the duplicate rejection) attacks
the one genuinely open low-dimensional case — `j = 2` for ambient dimension `m ≥ 4`, a bounded
definable 2-cell that is a graph over a *curved* 2-cell — and reduces it to a derivative/minor
statement with explicit constants:

* `H_image_ne_top_of_coordinatePair_inverse` — for C¹ `G : Plane → Space m` on an open `U`: if two
  output coordinates `P = (G a, G b)` are injective on `U` with bounded image, the Jacobian `δ` is
  nonzero, and the two families of minors `det ∂(G b, G k)`, `det ∂(G a, G k)` are each bounded by
  `2|δ|`, then inversion writes every remaining output derivative as a minor over `δ`, of norm at
  most `4`, and `H m 2 (G '' U) ≠ ⊤`.  Injectivity is an **explicit hypothesis**: the file does not
  repeat the refuted "nonzero minor gives injectivity" step (`Section5/MinorObstruction.lean`).
* `BoundedDerivativePatch`, `CoordinatePairMinorPatch`, `PlanarJacobianAtlas` — a finite open cover
  by patches with bounded derivative, or by minor-controlled coordinate-pair charts;
  `H_image_ne_top_of_planarJacobianAtlas` assembles them.
* `PlanarJacobianAtlasAvailable S` — the geometric input (no `H`-measure, no rectifiability, no
  boundedness of the parameter cell), and `boundedGraphCellTwoExactMeasureFinite_of_jacobianAtlas`,
  `boundedDefinableHFinite_at_most_two_of_jacobianAtlas`: it implies §5's
  `BoundedGraphCellTwoExactMeasureFinite` and §6's `j ≤ 2` residual.

What remains for `j = 2`, `m ≥ 4` is therefore *constructing the atlas by definable cell
decomposition* — an assertion about derivatives and Jacobian minors only.  That is a materially
smaller statement than the residual, and it is the natural next target for this case.

## 5q. §2 reorganised on TauCeti's architecture: 13 989 lines to 9 843

**Status 2026-12-08: §2 is one third smaller, with the same five outside-facing declarations and
every statement re-verified.** The trigger was a measurement: TauCeti proves Minkowski's second
theorem — both bounds, arbitrary convex body — in ~2 100 lines across four files, while §2 carried
**four parallel developments** of the upper bound and no lower bound at all. The cause was
historical: Lemma 2.2 needed the sharp constant, the crude rounding induction could not give it,
and each attempt had added a development rather than replacing one.

What the reorganisation did, in the order it happened:

1. **The chain: three files to one** (`9ce25ca`). `Chain` + `ChainNoCassels` + `Unconditional`
   were three variants of the same arithmetic; 1 046 lines → 481. Fourteen theorems went, all
   leaves. Three were kept against the member's recommendation — `section2_mainSum_bound`,
   `..._of_cassels` and `exists_uniform_mainSum_bound` — because they are the paper's §2 statement
   in its three quantifier forms and the last is Theorem 1.3's own order. "No consumer" is not
   "dead": §7 is unwritten.
2. **The crude rounding path retired** (`aa6e02c`). 11 files, 4 192 lines. The decisive
   observation, by the audit that preceded it: every Minkowski statement in that cluster concluded
   `∃ N₀` with `N₀` unspecified, so all eight were three-line corollaries of the sharp theorem with
   their hypotheses unused. Redundancy requires a different conclusion, and there was none. What
   survived: `Transfer.lean` (the `Lattice`↔`ZLattice` dictionary, which is not about Minkowski at
   all), `minkConst` (kept beside the `4/π < 4/3` comparison), and
   `MinkowskiCorollaries.lean` (56 lines, the `∃ N₀` form).
3. **TauCeti's successive minima** (`43bb0ea`). `SuccMinGen.lean`: `successiveMinGen Λ K i`,
   measured by the gauge of an arbitrary convex body, with attainment, monotonicity, the gap lemma,
   a basis realising them, and — the hinge — `successiveMinGen_unitBall`, without which the general
   theorem would be a different theorem from the paper's.
4. **Both bounds** (`d1dd7e9`). `MinkowskiSecondUpper.lean` (357, TauCeti's shape, `volume K` not
   `volume (interior K)`) and `MinkowskiSecondLower.lean` (602, the weighted cross-polytope — the
   first time the tree had the lower half).
5. **Minkowski I as a corollary** (`62a57fd`). `Blichfeldt.lean` (336) proved it by the pigeonhole;
   with the second theorem it is three lines (`MinkowskiFirst.lean`, 55).
6. **The corollary layer** (`ec3168e`). `MinkowskiGeneralCorollaries.lean`: the general-body
   theorem from the gauge-based minima, hence `minkowskiSharp_of_generalBody`, hence the ball case
   — which is what made the ball assembly redundant.
7. **The assembly retired** (`4c81f3a`). `MinkowskiSharp.lean` 919 → 42 lines: its 52 other
   declarations (`FoldCore`, `SuccMinBridge`, `lemma_2_2_sharp`, the ball-specific bridge) had no
   consumer, and the general form is in `SuccMinGen`.
8. **The harness becomes permanent** (`a0b4d21`). `Section2/StatementCheck.lean`: §2's seven
   exported statements transcribed by hand and re-derived, and the thirteen paper objects frozen by
   `rfl`. It passed every merge unchanged but for import lines, which is the evidence that the
   4 000-line reduction preserved the statements. Note what it does *not* do: it cannot catch a
   reorganisation that keeps the statement and loses a proof, only one that changes what is
   stated.

The measured end state: **9 843 lines in 22 files**, from 13 989 in 29; four proofs of Minkowski II
become one, two-sided and general; `MinkowskiSharp.lean` from 919 to 42.

Two things were deliberately *not* done. The three Cassels proofs (3 001 lines) are independent on
purpose and stay. The 84 duplicated ball/norm lemmas (679 lines, measured with a machine-checked
certificate that each copy's statement coincides with the canonical one) stay too: against the
survivors the duplication is ~500 lines, so a canonical `Ball.lean` plus repointing would net
about 100, at the price of editing the proofs of `Cassels`, `CasselsOrbit` and `Lemma24` — a bad
trade for a hundred lines. The census is on file if that ever changes.

## 5ac. Lemmas 5.3 and 5.4 are proved — §6's closure inequality is closed (2026-12-09)

Swarm `smxg3ka6q` (8 members, `moonshotai/kimi-k3.1-pro`) was pointed at the two §5 statements that
§6 still consumed: Lemma 5.4's closure equality and Lemma 5.8.  The first is **done**.

`Section5/FrontierNull.lean` proves `volume_frontier_eq_zero_of_definable`: for every definable
`A ⊆ Space n`, `volume (frontier A) = 0` — with **no boundedness hypothesis**.  The argument is the
right one: an adapted cell partition of `A` (`theorem36Hypothesis_unconditional`) has full-index
cells open and contained in `A` or in `Aᶜ`, so they contribute no frontier point; the frontier is
therefore covered by the finitely many cells of index `< n`, each `H^n`-null by
`isJRectifiableModuloNull_cell_all` + `higher_measure_eq_zero`, and `H^n = volume` by
`H_card_eq_volume_proved`.  Consequences:

* `lemma_5_3_proved` — Lemma 5.3 in full, boundedness unused;
* `volume_restrict_image_closure`, `V_eq_V_closure_of_definable` — for bounded definable `A`,
  `volume (s.restrict '' A) = volume (s.restrict '' closure A)` and `V n A j = V n (closure A) j`;
* `lemma_5_4_closure` — **Lemma 5.4 verbatim**: the projection measurability/finiteness clause
  (from `Lemma54Projections.lean`) together with the closure equality.

Wiring done at the same time: `Section5Sets.lean`'s `lemma_5_3` and `lemma_5_4` are no longer
`sorry` (they are now the statements of the two proofs, imported by the statement file — §5's
remaining `sorry` count drops by two), and `Section6/Proposition.lean` gains
`proposition_6_1_of_lemma58`, in which the Lemma 5.4 hypothesis of `proposition_6_1_of_dim_iso` is
supplied from `lemma_5_4_closure`.  So **Proposition 6.1 now rests on three inputs**: Lemma 5.8 and
the two §6 residuals (`OrthogonalDimensionReflection`, `BoundedDefinableHFinite`).

Still open in this campaign: Lemma 5.8 itself, which seven members are still working on.

### §5ac addendum: the three remaining inputs of Proposition 6.1, in one statement

Two wirings landed with the Lemma 5.4 closure result:

* `Section6/CellMeasureReduction.lean`'s `boundedDefinableHFinite_of_graphBand`: §5's
  `BoundedGraphBandMeasureFinite S` (the graph case over an arbitrary-codimension base plus the band
  case, `Section5/GraphBandAssembly.lean`) implies §6's finiteness residual — it gives finite `H^d`
  of every bounded `d`-cell, and the assembly turns that into `BoundedDefinableHFinite`.  So the
  finiteness residual now has a single named §5 input, the same one that gives Proposition 5.6 in
  full.
* `Section6/Proposition.lean`'s `proposition_6_1_of_inputs`: Proposition 6.1 from exactly three
  statements — Lemma 5.8, `DimImageLowerBoundPos` (the positive-target cell-image bound), and
  `BoundedGraphBandMeasureFinite`.  This is the target shape for the rest of the campaign.

## 5ad. Lemma 5.8: the degenerate indices are closed, and the residual is proper codimension (2026-12-09)

Swarm `smxg3ka6q` has, besides the closure inequality (§5ac), landed two pieces of Lemma 5.8.

`Section5/Lemma58Degenerate.lean` (m8):

* `lemma_5_8_of_gt` — for `n < j` both sides vanish (`H^j = 0` from top-dimensional rectifiability
  and boundedness; the coordinate sum is empty);
* `lemma_5_8_of_eq` — for `j = n`, `H^n = volume` and the unique full coordinate set carries
  constant `1`;
* `lemma_5_8_of_le` — the verbatim statement for **every `j ≥ n`**, and `lemma_5_8_space_le_one`
  for ambient dimension `n ≤ 1`;
* `ProperCodimLemma58 S` — the remaining case `1 ≤ j < n`, as a single `Prop`;
  `lemma_5_8_of_properCodim` — **that case implies Lemma 5.8 in full**.

`Section5/HigherNullity.lean` (m3):

* `H_eq_zero_of_dim_lt` — a definable set of dimension `< j` is `H^j`-null, with **no** boundedness
  and **no** exact-dimensional finiteness hypothesis (every cell of an adapted decomposition has
  index `< j`, and cell rectification modulo null sets is unconditional);
* `volume_eq_zero_of_dim_lt`, and `boundedDefinableHigherNull_unconditional` — §5's higher-nullity
  input, unconditionally;
* `lemma_5_8_of_exact_dimensional_bound` — Lemma 5.8 reduces to bounding the fibres of dimension
  **exactly** `j` by a nonnegative family-uniform constant; lower-dimensional fibres are null.

So Lemma 5.8 is now open only in the proper-codimension, exact-dimension case `1 ≤ j < n`,
`dim Z_T = j`.  Members were redirected there: `j = 1` (curves: length ≤ sum of the coordinate total
variations, via the one-variable monotonicity theorem) and `j = n - 1` (codimension one: the graph
area element bounded by the cofactors), while two others continue on the general single-chart bound
and the Banach-indicatrix route.

### §5ad addendum: (5.2) is proved in every dimension; Lemma 5.8 reduces to Federer's upper half

`Section5/Equation52.lean` (swarm `smxg3ka6q`, m4, landed and axiom-audited):

* `eq_5_2_proved` — **equation (5.2) verbatim, every `m, n, j`**: for each `j`-subset `I` there is a
  constant `E_I` with `∫ N(π_I|Z_T, y) dL^j y ≤ E_I · Vol_j(π_I(Z_T))` uniformly in `T`.  The proof
  is the paper's: Corollary 3.13's parametrised uniform bound on the component multiplicity, the a.e.
  identification of actual and component multiplicity (from unconditional cell rectification), then
  integration.  The statement layer's `eq_5_2` is still `sorry` only because `Section5Area.lean` and
  the proof file share the definitions `fiberIntegral`/`fiberCount`; discharging it needs the
  definitions moved to a defs module first (the §5r pattern), which has not been done.
* `lemma_5_8_of_pointCrofton` — Lemma 5.8 from the point-Crofton inequality on each fibre.
* `RectifiablePointCroftonUpper` — **the upper half of Theorem 5.7** (Federer 3.2.27) as one `Prop`
  about a single `(H^j,j)`-rectifiable set: no definable family, no constants, no uniformity.  This
  is the second of the three interchangeable §5 inputs recorded in §5y.
* `lemma_5_8_of_rectifiablePointCroftonUpper` — Lemma 5.8 in proper codimension from that upper half
  plus rectifiability of the fibres.

Together with `HigherNullity.lean` and `Lemma58Degenerate.lean`, Lemma 5.8 is now exactly:

  **(Federer upper)** `RectifiablePointCroftonUpper` **+ (Prop 5.6 at `d ≤ j`) fibre rectifiability**.

Since Proposition 5.6 in full is `BoundedGraphBandMeasureFinite` (§5ab addendum), the whole input
list of §6 is now three statements: `RectifiablePointCroftonUpper`, `BoundedGraphBandMeasureFinite`
and `DimImageLowerBoundPos`.

### §5ad addendum 2: the codimension-one graph case, quantitatively (2026-12-09)

`Section5/CodimOneCrofton.lean` (swarm `smxg3ka6q`, m2).  For a C¹ scalar graph over an open domain
`B ⊆ Space d`, the `j = d` case of Lemma 5.8 in ambient dimension `d + 1` is proved, with an
explicit constant:

  `(H (d+1) d).real (graph f) ≤ ∑_{|I| = d} `graphCroftonRealConst d · `volume.real (I.restrict '' graph)`

(`H_real_surfaceParam_le_sum_coordinate_projections`, and in the paper's `real` form with the
injectivity hypothesis discharged from coordinate-connectedness plus one-sign partials,
`H_real_surfaceParam_le_sum_of_oneSign`); `exists_uniform_coordinate_bound_codimOne_graph_family` is
the family form with a constant independent of `T`.  The proof splits into the small-partial regime
(a Lipschitz piece, with a quantitative bounded-derivative bound) and the large-partial regime, where
the height-first coordinate map is used — with **injectivity as an explicit hypothesis**, never
inferred from a minor (`Section5/MinorObstruction.lean`, `Section5/LargePartialObstruction.lean`).

Not covered: bands in codimension one, and `1 < j < n - 1`.  So `ProperCodimLemma58` is still open,
but its graph half at `j = n - 1` is now a theorem under the hypotheses the monotone cell
decomposition supplies.

### §5ad addendum 3: §6's finiteness input is the graph case alone (2026-12-09)

`Section6/CellMeasureReduction.lean` now has
`boundedDefinableHFinite_of_graphMeasureFinite`: `∀ d, BoundedGraphMeasureFiniteAt S d` — the graph
case (G), a bounded definable scalar graph over a base of dimension `d` in any ambient dimension has
finite `H^d` — implies §6's finiteness residual.  This uses the other session's
`Section5/GraphOnlyReduction.lean`, which eliminates the band case entirely (every cell of index
`d < n` is, up to a coordinate permutation, a graph over an extended cell of the same index, so
bounded-cell finiteness at `d` is *equivalent* to the graph-cell statement at `d`).

So the input list of §6 is now three statements, all about a single bounded definable set:

1. **(G)** `∀ d, BoundedGraphMeasureFiniteAt S d` — gives Proposition 5.6 (rectifiability) **and**
   §6's finiteness residual;
2. **(Federer upper)** `RectifiablePointCroftonUpper` — with (5.2) and Proposition 5.6, gives
   Lemma 5.8;
3. **`DimImageLowerBoundPos`** — gives the orthogonal dimension residual.

Note the other session's companion result, `no_finite_heightOnly_graph_measure_multiplier`: a
graph's `H^d` is **not** bounded multiplicatively by its base's (semialgebraic, bounded witness
`steepGraph N` with base measure `1/N` and graph measure `≥ 1`).  So any proof of (G) needs an
additive oscillation term or a derivative-controlled covering argument — the product/slab idea is
refuted.

### §5ad addendum 4: the `j = 1` case of Lemma 5.8, sharp (2026-12-09)

`Section5/OneChartCrofton.lean` (swarm `smxg3ka6q`, m5):

* `H_one_chart_le`, `H_one_chart_real_le` — the single-chart inequality with an explicit constant:
  for a curve `γ` on an interval whose coordinates are monotone up to sign and whose signed-speed
  parametrization `∑ᵢ σᵢ γᵢ` is strictly monotone,
  `(H n 1).real (γ '' Icc a b) ≤ ∑_{|I| = 1} chartConst n · Vol_1(π_I (γ '' Icc a b))`.
  The reparametrization is Euclidean 1-Lipschitz and its parameter length is *exactly* the sum of the
  coordinate projected lengths — no `√n` loss, and sharper than the crude total-variation bound;
* `H_one_curve_of_coordinate_pieces` — piecewise-monotone coordinates, which is what the one-variable
  monotonicity theorem (`exists_breakpoints`) supplies;
* `H_real_le_of_finite_one_charts` — a finite `K`-cover costs a factor `K`;
* `UniformFiniteOneChartCover Z` — one `K`, independent of `T`, with each fibre covered by at most
  `K` monotone-coordinate curve charts; `lemma_5_8_one_of_uniformFiniteOneChartCover` — **Lemma 5.8
  at `j = 1`** from it.

Still open: the uniform chart cover, which should follow from a cell decomposition of the family
(each 1-cell of a fibre is a graph over an interval, split into monotone pieces; the number of pieces
is uniform in `T` because a decomposition of the total space is finite).

### §5ad addendum 5: Cauchy–Binet, and the affine case of the point-Crofton upper bound (2026-12-09)

`Section5/LinearCrofton.lean` (swarm `smxg3ka6q`, m7) proves the linear-algebra heart of Federer's
upper half, in every `j` and `n`:

* `normDet_sq_eq_sum_linearCoordinateMinor_sq` — **Cauchy–Binet for `LinearMap.normDet`**: the squared
  `j`-volume factor of a linear map is the sum of the squares of the determinants of its `j × j`
  coordinate minors; `normDet_le_sum_abs_det_linearCoordinateMinor` — the inequality form;
* `H_toSpaceLinear_image_le_sum_finset_restrict_volume` — the `j`-Hausdorff measure of a linear image
  is at most the sum of the `j`-volumes of its coordinate projections;
* `volume_real_le_fiberIntegral_linear_image`, `H_real_linear_image_le_sum_fiberIntegral` — **the
  point-Crofton upper bound with actual multiplicities for linear images of bounded measurable sets**,
  which is the affine case of `RectifiablePointCroftonUpper`.

`Section5/GraphChartCrofton.lean` (same submission) adds a chart-level bound with explicit constant
(`chartAreaConst`) and `lemma_5_8_of_uniformGraphChartCover`: Lemma 5.8 from a uniform graph-chart
cover of the fibres.

So `RectifiablePointCroftonUpper` is now: the affine case (done) plus countable unions of Lipschitz
pieces; and Lemma 5.8 has three parallel reductions — point-Crofton (affine case done), uniform
graph-chart covers, and the `j = 1` sharp chart cover.

## 5ae. Lemma 5.8 at `j = 1` is proved; the swarm's board (§5ac–§5ad) (2026-12-09)

Swarm `smxg3ka6q` (8 members, `moonshotai/kimi-k3.1-pro`) ended solved: **8 submissions accepted,
2 rejected as duplicates**, everything landed and axiom-audited by the coordinator.

* **Lemma 5.4 and Lemma 5.3 are proved** (§5ac): `Section5/FrontierNull.lean`, with a definable set's
  frontier null in every dimension, and the two statement-layer `sorry`s replaced.
* **Lemma 5.8 at `j ≥ n` is proved**, and the full statement reduced to proper codimension
  (`Section5/Lemma58Degenerate.lean`).
* **Higher nullity is unconditional** (`Section5/HigherNullity.lean`), and Lemma 5.8 reduced to the
  exact-dimension fibres.
* **Equation (5.2) is proved in every dimension** (`Section5/Equation52.lean`), and Lemma 5.8 reduced
  to the upper half of Federer's Theorem 5.7 plus Proposition 5.6.
* **Cauchy–Binet for `LinearMap.normDet`** and the **affine case of the point-Crofton upper bound**
  (`Section5/LinearCrofton.lean`), plus a uniform graph-chart reduction (`Section5/GraphChartCrofton.lean`).
* **Lemma 5.8 at `j = 1` is proved** (`Section5/CurveCrofton.lean`): the verbatim inequality with a
  constant independent of the parameter, via injective cell charts, monotone breakpoints, exact point
  multiplicities and the sharp signed-speed one-chart bound.
* The codimension-one graph estimate, quantitative and with the right constants
  (`Section5/CodimOneCrofton.lean`).

After the run, Lemma 5.8 is open exactly for `1 < j < n`: the codimension-one **band** case and the
middle codimensions.  Everything else in §5 that §6 consumes is a theorem.

### §5ae addendum: three more §5 statement-layer items discharged (2026-12-09)

The only definitions `Section5Area.lean` contained were `fiberCount` and `fiberIntegral` (the paper's
(5.1) and `a_I`).  Moving them to `Section5/FiberNotation.lean` — the §5r "definitions first" pattern —
lets the statement file import the proofs of its own items, and three are now discharged:

* `H_coord_subspace` ← `MeasureNormalization.lean`'s `H_coord_subspace_proved`;
* `H_card_eq_volume` ← `H_card_eq_volume_proved`;
* `eq_5_2` ← `Equation52.lean`'s `eq_5_2_proved` (equation (5.2), proved above).

`Section5Area.lean` therefore has **two** `sorry`s left: `theorem_5_7` (Federer, both halves) and
`lemma_5_8`.  With `Lemma58Degenerate.lean`, `HigherNullity.lean`, `Equation52.lean`,
`LinearCrofton.lean` and `CurveCrofton.lean` landed, `lemma_5_8` can be discharged as soon as its
middle codimensions `1 < j < n` are proved.

### §5af. A new run on the last two §6 inputs; `DimImageLowerBoundPos` at low index (2026-12-09)

Swarm `smxg5brd1` (8 members, `moonshotai/kimi-k3.1-pro`) is attacking the two inputs nobody else is
on: Lemma 5.8's middle codimensions `1 < j < n`, and `DimImageLowerBoundPos`.  First landing:

`Section6/DimImageLowIndex.lean` (m1):

* `dimImageLowerBoundPos_index_one` — a cell of index `1` cannot be compressed to dimension `0`:
  the image would be finite, injectivity would make the cell finite, and a finite cell has index `0`;
* `dimImageLowerBoundPos_index_le_one`, `dimImageLowerBoundPos_source_one` — indices `≤ 1`, and every
  index in source ambient dimension `1`; `dimImageLowerBoundPos_source_zero` is vacuous; plus the
  reusable `finite_of_not_one_le_dim`.

Still open in `DimImageLowerBoundPos`: index `≥ 2` in source dimension `≥ 2`.

### §5af addendum: Lemma 5.8 from one cell-level statement (2026-12-09)

`Section5/CellPointCrofton.lean` (swarm `smxg5brd1`, m2):

* `PointCroftonUpperENN j A` — Federer's upper half in untruncated `ℝ≥0∞` form,
  `H^j(A) ≤ ∑_{|I|=j} ∫⁻ N(π_I|A, y) dy`, **stronger** than the paper's `(H n j).real` form and immune
  to the `toReal ⊤ = 0` trap;
* `CellPointCroftonUpperENN S` — **the single analytic residual**: that inequality only for a cell of
  exactly positive proper index `1 ≤ j < n`, with no boundedness, rectifiability or truncation;
* `pointCroftonUpperENN_definable_of_dim_le` — from cells to every definable set of dimension `≤ j`
  (adapted decomposition, higher nullity, point-multiplicity additivity on disjoint pieces);
* `lemma_5_8_of_cellPointCroftonUpperENN` — **Lemma 5.8 verbatim** from it.

So Lemma 5.8 now rests on one statement about single cells, which the affine case
(`LinearCrofton.lean`) and the codimension-one graph estimate already feed.

### §5af addendum 2: the codimension-one band estimate, quantitative (2026-12-09)

`Section5/BandLipschitzCrofton.lean` (swarm `smxg5brd1`, m5).  A band between **arbitrary** real
endpoints over a `K`-Lipschitz graph, after a coordinate permutation selecting the band's own
coordinate, is a Lipschitz image of a `(d+1)`-parameter set (Lipschitz constant `1 + K`), hence

  `(H (n+1) (d+1)).real (band) ≤ ∑_{|I| = d+1} permutedGraphBandBoundConst d n K · Vol_{d+1}(π_I band)`

(`H_real_realBand_permutedGraph_le_sum`, explicit constant).  With
`UniformLipschitzSelectionChartCover` / `UniformPermutedGraphBandCover` this gives Lemma 5.8 at index
`d + 1` from a uniform cover by such charts and bands, one constant for all parameters
(`lemma_5_8_of_uniformLipschitzSelectionChartCover`,
`lemma_5_8_of_uniformPermutedGraphBandCover`).  What is missing is the definable decomposition that
produces the cover — it needs the one-sign/monotone refinement of the base.

## 5ag. Federer 3.2.27: where the theorem lives, and its measurability defect (2026-12-09)

**The search.** There is no public Lean 4 formalization of Federer's area formula (3.2.27) at a pin
usable here.

* Mathlib *at this repository's pin* has the three ingredients one needs for the injective case: the
  injective change of variables
  (`MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image`, `MeasureTheory/Function/Jacobian.lean`),
  the linearisation partition
  (`MeasureTheory.exists_partition_approximatesLinearOn_of_hasFDerivWithinAt`, same file), the linear
  Jacobian formula (`LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume`,
  `Mathlib/Analysis/InnerProductSpace/NormDet.lean`) and `LipschitzWith.ae_differentiableAt`
  (`Mathlib/Analysis/Calculus/Rademacher.lean`).  It has **no** area formula with multiplicity, no
  rectifiability API, and no `MeasureTheory/Function/AreaFormula` directory — the row in
  `docs/ingredients.md` that credits Mathlib with `AreaFormula/{Lipschitz, Multiplicity}` is wrong at
  this pin (checked in both the repository's Mathlib and `/opt/mathlib`).
* TauCeti has the whole area formula with multiplicity at its own pin
  `leanprover/lean4:v4.37.0-rc1`:
  `TauCeti/MeasureTheory/Function/AreaFormula/{Basic,Lipschitz,Integral,Multiplicity}.lean`,
  including `LipschitzWith.lintegral_normDet_fderiv_mul_eq_lintegral_tsum` and the upper area bound
  `ApproximatesLinearOn.euclideanHausdorffMeasure_image_le`.  Its transitive TauCeti import closure
  is 225–300 modules and 81 000–100 000 lines (measured from a sparse clone), so it is a blueprint to
  read, not a port; the pin is one RC behind and D3 excludes the dependency.
* Nothing else: `lean-OMIN`, `gmt-formalize` and `atlas-lean` carry no area formula.

**Landed from that blueprint** (`Section5/FedererArea.lean`): the normalised Lipschitz image bound
for `μHE[d]`, and `ApproximatesLinearOn.euclideanHausdorffMeasure_image_le`, the quantitative area
bound near a linearisation,
`μHE[dim U] (f '' s) ≤ (1 + δK)^(dim U) · ofReal A.normDet · volume s` for a `δ`-approximation by
an antilipschitz `A`.

**The statement defect.** `theorem_5_7` (`Section5Area.lean`) and `RectifiablePointCroftonUpper`
(`Section5/Equation52.lean`) are **false as stated**, because `IsHJRctifiable` does not require `A` to
be measurable and Lean's `∫⁻` of a non-measurable function is its *inner* integral.  For a Vitali set
`V ⊆ ℝ`, the diagonal `A = {(t,t) : t ∈ V}` is `1`-rectifiable (the diagonal map is Lipschitz on the
bounded set `V`), `H^1(A) = √2·H^1(V) > 0`, while both coordinate multiplicity functions are
indicators of inner-null sets, so both integrals are `0`.  Federer's 3.2.14 includes
`H^j`-measurability; the paper's paraphrase of Definition 5.5 dropped it.  The tree already carries
this repair for the `d = 2` component Crofton
(`MeasurableCoordinateComponentProjectionBound`, `Section5/DefinableMeasurable.lean`, whose docstring
names a Vitali example); `Section5/FedererCrofton.lean` records it for Theorem 5.7, as
`PointCroftonUpperENNConst` and `MeasurableRectifiablePointCroftonUpperENNConst`.

**Lemma 5.8 at `j = 2`.** `Section5/FedererCrofton.lean`'s
`lemma_5_8_two_of_pointCroftonUpperENNConst` proves Lemma 5.8 at `j = 2` **in every ambient
dimension** from the constant form of the point-Crofton inequality for bounded definable planar sets;
Proposition 5.6 is no longer an input at `j = 2`.  Lemma 5.8's remaining cases are `1 < j < n` with
`j ≠ 2`, where the cell-level residual `CellPointCroftonUpperENN` (§5af) is the single analytic
input.

**What remains of Theorem 5.7.** The passage from the affine case to measurable
`(H^j,j)`-rectifiable sets: a countable decomposition into pieces carrying a fixed injective
coordinate projection (dominant minor, `normDet A ≤ #I · |det A_I|`), each piece handled by
`ApproximatesLinearOn.euclideanHausdorffMeasure_image_le` and Mathlib's injective change of
variables, with the pieces whose linearisation is singular bounded by a ball cover.  The
multiplicity bookkeeping is `≤`-directional and needs no measurability of `fiberCount`, since
`le_lintegral_add` holds for arbitrary `ℝ≥0∞`-valued functions.  The sharp constant `1` is *not*
reachable this way — the dominant-minor split loses a factor `#{I}` — and it is not needed: Lemma 5.8
absorbs any constant into its `E_I`.

## 5ah. `DimImageLowerBoundPos` is proved — §6's input list drops to two (2026-12-09)

Swarm `smxg5brd1`, member m3.  **`dimImageLowerBoundPos (S) : DimImageLowerBoundPos S`** — van den
Dries, *Tame Topology*, 4.1.3(iv) — is proved, axiom-clean, in
`Section6/DimImageFull.lean`.  This is the theorem that three campaigns had left open.

The architecture is the correct one:

* `interior_image_nonempty_of_definable_injOn_fullCell` — **Coste's interior-image lemma**: the image
  of a definable injection on a full-index cell has nonempty interior, by strong induction on the
  ambient dimension;
* `not_injective_continuous_definable_of_lt` — no continuous definable injection `Space n → Space m`
  for `m < n` (slice through `0` and apply the induction hypothesis);
* `dimImageLowerBoundPos_full_index` — a full-index cell cannot be compressed: decompose the image,
  refine the source cells against that decomposition, use piecewise continuity and the openness of
  full-index cells;
* `dimImageLowerBoundPos` — the general case, by charting an arbitrary cell
  (`IsCell.exists_definableCellChart`) and reducing to `Space e`.

Consequences, wired in `Section6/OrthogonalResolved.lean`:

* `orthogonalDimensionReflection (S) (n j) : OrthogonalDimensionReflection S n j` — **unconditional**,
  so §6's dimension residual is closed;
* `lemma_6_2_of_lemma58`, `proposition_6_1_of_lemma58'` — Lemma 6.2 and Proposition 6.1 from
  **Lemma 5.8 and the finiteness residual**;
* `proposition_6_1_of_lemma58_and_graphFinite` — Proposition 6.1 from **Lemma 5.8 and §5's graph
  finiteness case `(G)`**.

**§6's input list is now two statements**: Lemma 5.8 and (G).  And one proof of
`DimImageLowerBoundPos` also disposes of the corrected Lemma 3.8(iv)
(`lemma_3_8_iv_of_dimImageLowerBound`, which needs `0 < k` — exactly the hypothesis the proved form
carries).

### §5ah addendum: the `j = 2` single-set Crofton bound, unconditional (2026-12-09)

`Section5/RankTwoCrofton.lean` (swarm `smxg5brd1`, m8): for every ambient `m > 0` and every bounded
definable `A ⊆ Space m` with `dim A ≤ 2` there is `E` with

  `(H m 2).real A ≤ ∑_{|I| = 2} E I · Vol_2(π_I A)`

— the `j = 2` case of Lemma 5.8 **for a single set, unconditionally**, in the exact `real` form.  The
route is quantitative planar chart bounds, the projection-volume sum `projectionVolumeSum` and its
multiplicative form `CoordBound2`, additivity over finite unions, and the rank-two decomposition of a
bounded definable planar set into an injective layer and dominant-minor regions.

This is the single-set form.  §6's `h58` needs the **family** form (one constant uniform in the
parameter), which is the other session's route in `Section5/FedererCrofton.lean`.  So Lemma 5.8 at
`j = 2` in the form §6 consumes still comes from there, not from this file.

### §5ah addendum 2: a second, measure-theoretic proof of the orthogonal residual (2026-12-09)

`Section6/OrthogonalMeasure.lean` (swarm `smxg5brd1`, m6) proves `OrthogonalDimensionReflection S n j`
along a route independent of `DimImageLowerBoundPos`, kept the way the two Minkowski proofs are:

* `ActiveCellChart` — an active-coordinate chart for every cell, by induction on the
  point/interval/graph/band constructors (a `coordMap`-selection retraction with open image in
  `Space e`); `exists_coordMap_volume_pos_of_isCell` — the image is a nonempty open set;
* **`H_cell_ne_zero`** — a cell of index `e` has `H^e C ≠ 0` (Lipschitz image bound plus `H^e = volume`);
* `dimImageLowerBoundPos_orthogonal` — for orthogonal `φ`, `e ≤ dim (φ '' C)`, from `H_cell_ne_zero`,
  the landed `H_eq_zero_of_dim_lt` and isometry-invariance of Hausdorff measure;
* `orthogonalDimensionReflection_proved` — the residual.

Reusable: `H_cell_ne_zero` and the active-coordinate charts.

### §5ah addendum 3: a second, graph-decomposition proof of `DimImageLowerBoundPos` (2026-12-09)

`Section6/DimImageGraph.lean` (swarm `smxg5brd1`, m4) proves `DimImageLowerBoundPos S` along a route
independent of Coste's interior-image lemma, kept like the two Minkowski proofs:

* `exists_cell_fst_image_of_subset_graphOnSet` — a cell inside a graph projects to a domain cell of
  the same index;
* **`exists_cell_index_ge_of_finite_cover`** — a cell of index `e` admits no finite cover by cells of
  lower index (the load-bearing combinatorial fact);
* `exists_cell_index_ge_of_subset_graphOnSet_cell` — so a cell inside the graph of an injection gives
  an image cell of index `≥ e`;
* `CoordinateSwapDimLower`, `coordinateSwapDimLower_proved` — the block swap, by the Hausdorff-measure
  argument of `Section6/OrthogonalMeasure.lean`;
* `dimImageLowerBoundPos_graphDecomposition` — the theorem.

The tree now carries **two independent proofs** of van den Dries 4.1.3(iv) in the positive-target form
(`Section6/DimImageFull.lean` and `Section6/DimImageGraph.lean`).

## 5ai. Lemma 5.8 at `j = 2` in the family form; the second run's board (2026-12-09)

Swarm `smxg5brd1` ended solved: **8 submissions accepted, 0 rejected**.

**`DimImageLowerBoundPos` is proved** — §5ah — twice over: by Coste's interior-image lemma
(`Section6/DimImageFull.lean`) and independently by graph decomposition
(`Section6/DimImageGraph.lean`), with a third, measure-theoretic proof of the orthogonal residual in
`Section6/OrthogonalMeasure.lean` and the reusable `H_cell_ne_zero`.  §6's dimension input is closed.

**Lemma 5.8's remaining cases were pushed hard.** Landed:

* `Section5/CellPointCrofton.lean` — Lemma 5.8 from one cell-level statement, in untruncated `ℝ≥0∞`
  form (`CellPointCroftonUpperENN`), avoiding the `toReal ⊤ = 0` trap;
* `Section5/BandLipschitzCrofton.lean` — the codimension-one band estimate, quantitative, arbitrary
  endpoints over a `K`-Lipschitz graph (`permutedGraphBandConst d n K`);
* `Section5/RankTwoCrofton.lean` — the `j = 2` single-set Crofton bound, unconditional;
* **`Section5/PlanarCellCrofton.lean`** — **`lemma_5_8_j_two`: Lemma 5.8 at `j = 2` in the family
  form**, i.e. the exact shape §6's `h58` consumes, unconditional, for every `m, n, S`.

So Lemma 5.8 stands as: **proved at `j = 1`, at `j = 2` (family form), and at `j ≥ n`**; open for
`3 ≤ j ≤ n - 2`, where `CellPointCroftonUpperENN` is the single cell-level statement and the affine
case (Cauchy–Binet, `Section5/LinearCrofton.lean`) is done.

## 5ab. **Proposition 5.6 is proved** (2026-12-09)

`proposition_5_6` in `CountingOMinimal/Section5Sets.lean` is a theorem.  It is the paper's own
statement — `IsDefinable`, `IsBounded`, `dim = d`, `0 < d`, conclusion `∀ j, d ≤ j → j ≤ n →
IsHJRctifiable A j` — with `#print axioms` = `[propext, Classical.choice, Quot.sound]`.  No
Pila–Wilkie, no Lipschitz-parameterization hypothesis, no statement of `Section5Sets`/`Section5Area`
used in its proof.

**Two independent proofs**, both in the build:

* `Section5/CompleteFinitenessGeneral.lean` — `MaximalRank.proposition_5_6_unconditional`, the one
  wired into `Section5Sets.lean`.  Regular region: finitely many dominant `d × d` minor regions, each
  peeled into *definable injective layers* (uniform fibre bound), bounded-derivative charts, finite
  `H^d` — finiteness of sheets, never global injectivity of a minor (the Joukowski obstruction).
  Singular region: every coordinate projection of the singular image is a `C¹` self-map of `Space d`
  with vanishing determinant, hence null by same-space Sard; a definable set of dimension `d` would
  contain a `d`-cell with an injective coordinate projection of positive volume — contradiction — so
  the dimension drops and `H^d = 0`.
* `Section5/CompleteFinitenessAlternate.lean` — `proposition_5_6_coordinateSard`, by a different
  route: cell-projection positivity (`IsCell.volume_coordinateProjection_pos`) instead of the
  regular/singular split and the induction.

A third independent proof (member m6, `.ultramath/smxg5ig3i/m6/FullProof.lean`) confirms the same
statement and shows in particular that Mathlib's Sard theorem is available at exactly the dimension
needed (`k = d`); not landed, since it redeclares the already-landed maximal-rank theorems.

**What the campaign built on the way**, all unconditional and in the build: rectification modulo null
sets in every dimension (`Section3/C1Density.lean`, `Section3/C1Band.lean`,
`Section5/TwoDimAssembly.lean`); the general assembly (`Section5/GeneralDimAssembly.lean`); the
monotone cell decomposition (`Section3/MonotoneCells.lean`); the Banach-indicatrix formula
(`Section5/BanachIndicatrix.lean`); the cylinder theorem (`Section5/BandCylinder.lean`); the graph-only
reduction (`Section5/GraphOnlyReduction.lean`); the maximal-rank minor charts in general `d`
(`Section5/MaximalRankGeneral.lean`); the measure glue (`Section5/SingularInductionGlue.lean`,
`Section5/LocalImageMeasure.lean`); and `d = 1`, `d = 2` in every ambient dimension, plus the graph
case at codimension one and a library of structured families.

**Obstructions recorded as guards** (all machine-checked): a large partial does not give injectivity
(`LargePartialObstruction`), nor a positive Jacobian (`MinorObstruction`); `√x` is not Lipschitz but
its graph is rectifiable (`Obstruction`); bounded derivative on a non-convex open set gives no
Lipschitz chart (`DetourCounterexample`); the Crofton bound for all rectifiable-modulo-null sets is
false (`CroftonCounterexample`); component multiplicity is not monotone and its union inequality runs
the wrong way (`CroftonCodimZero`, `DefinableCrofton`); the unweighted grid estimate is false
(`GridTelescopingTwo`); a graph's measure is not multiplicatively bounded by its base's
(`SteepGraphObstruction`); finite `H^d` gives no covering exponent (`EntropyObstruction`); and a
positive-radius thickening of a rank-deficient image has infinite `H^d` in a higher-dimensional
target, so the naive tube/Sard-in-ambient argument fails.

**What remains in the paper**: `Section5Sets.lean` still has `lemma_5_1` and `proposition_5_2`;
`Section5Area.lean`'s Theorem 5.7 and Lemma 5.8 (the Banach-indicatrix formula and the point
multiplicity additivity landed here are most of the shape); §6 (`lemma_6_2`, `proposition_6_1`), §7,
and Theorem 1.3.

## 5aj. The finiteness residual is discharged — §6's input list is ONE statement (2026-12-09)

The other session's `MaximalRank.proposition_5_6_unconditional`
(`Section5/CompleteFinitenessGeneral.lean`) gives `IsHJRctifiable A j` for every bounded definable `A`
of dimension `d` and `d ≤ j ≤ n` — and `IsHJRctifiable` **contains the finiteness clause**
`H n j A ≠ ⊤`.  So applying it at `j = d` to a bounded cell of index `d` gives cell measure finiteness
outright, and the cell-to-set assembly of `CellMeasureReduction.lean` gives the residual:

* `boundedCellExactMeasureFinite_unconditional` (`Section6/FinitenessResolved.lean`);
* **`boundedDefinableHFinite_unconditional (S) : BoundedDefinableHFinite S`**;
* **`lemma_6_2_of_lemma58_only`** — Lemma 6.2 (bounded fibres) from **Lemma 5.8 alone**;
* **`proposition_6_1_of_lemma58_only`** — Proposition 6.1 from **Lemma 5.8 alone**.

Together with §5ah (the dimension residual closed by `DimImageLowerBoundPos`), **§6's input list is now
a single statement**: Lemma 5.8, the coordinate Crofton inequality.  It is proved at `j = 1`
(`Section5/CurveCrofton.lean`), at `j = 2` in the family form (`Section5/PlanarCellCrofton.lean`) and
for `j ≥ n` (`Section5/Lemma58Degenerate.lean`); the open case is `3 ≤ j ≤ n - 2`, where
`CellPointCroftonUpperENN` (`Section5/CellPointCrofton.lean`) is the single cell-level statement and
the affine case (Cauchy–Binet, `Section5/LinearCrofton.lean`) is done.

### §5ag addendum: what the Federer campaign landed (2026-12-09)

Swarm `smxg6gcoz` (8 members, `moonshotai/kimi-k3.1-pro`), coordinator-verified pieces, all
axiom-clean `[propext, Classical.choice, Quot.sound]` and in the build:

* `Section5/FedererArea.lean` — the normalised Lipschitz image bound for `μHE`, the quantitative area
  bound near a linearisation (`ApproximatesLinearOn.euclideanHausdorffMeasure_image_le`), and the
  injectivity lemmas (`ApproximatesLinearOn.injOn`, `comp_linearMap`, `injOn_comp`).
* `Section5/FedererPartition.lean` — Rademacher plus Mathlib's linearisation partition: a volume-null
  residual with `H^j`-null image and a countable disjoint measurable partition of the regular part
  (`MeasurableLinearizationPartition`).
* `Section5/FedererMultiplicity.lean` — **the Banach-indicatrix formula on an arbitrary measurable
  set** (`∫⁻ |det Df| = ∫⁻ #fibres`, no injectivity, no open domain), the partition of the regular
  locus into injective pieces, and the injective-piece Crofton bound.
* `Section5/FedererSingularNullity.lean` — **the singular locus is null** in arbitrary codimension
  (lifting trick `x ↦ (f x, ε x)`), the codimension **upper area inequality**
  `μHE[j] (f '' s) ≤ ∫⁻ normDet (fderiv f x)`, and the globally Lipschitz forms.
* `Section5/FedererAssembly.lean` — multiplicities are additive over disjoint unions, and the
  constant-form point-Crofton bound passes to countable disjoint unions with the same constant, with
  no measurability hypotheses (all estimates are `≤`-directional in the inner lintegral).
* `Section5/FedererSheetAssembly.lean` — the overlap obstruction over injective charts is solved by
  disjointifying the *images* and pulling back to measurable sub-charts.
* `Section5/FedererTopDimension.lean` — the `j = n` case, and the `Space` ↔ coordinate-space
  multiplicity transport.

What these give together: for a Lipschitz `f` on a bounded measurable `s`,
`μHE[j] (f '' s) ≤ C ∑_I ∫⁻ N(π_I | f '' s)` — modulo assembling the pieces (partition the regular
locus into injective charts, apply the injective-piece Crofton, sum with `FedererAssembly` /
`FedererSheetAssembly`, discard the singular locus by `FedererSingularNullity`), and modulo the
final `Space` ↔ `EuclideanSpace` transport of the statement.  The assembly works in
`EuclideanSpace`, where `normDet` and `det` live; `Space` enters only through `H = μHE.map
WithLp.ofLp`, and `FedererTopDimension.lean` carries the corresponding multiplicity transport.

## 5ak. §6 HAS ZERO SORRIES (2026-12-09)

`CountingOMinimal/Section6.lean` — the §6 statement file — now elaborates with **no `sorry` at all**,
and all four of its declarations print exactly `[propext, Classical.choice, Quot.sound]`:

* `orthogonalGroup_isDefinable`, `definableSet_6_2` (the two unnumbered facts);
* **`lemma_6_2`** — Lemma 6.2 with `BoundedFibers Z`;
* **`proposition_6_1`** — Proposition 6.1, paper's quantifier order.

What made it possible, in order:

1. **Lemma 5.8, the coordinate Crofton inequality, proved in full generality** —
   `Section5/GeneralCrofton.lean`'s `lemma_5_8_unconditional`, verbatim, with `E` independent of `T`.
   The proof generalises the planar dominant-minor atlas: `ScaledFiberCrofton` as a multiplicative
   point-Crofton bound, closed under finite unions and over the singular locus (via the singular-locus
   nullity of `Section5/CompleteFinitenessGeneral.lean`), a C¹ cell refinement producing open pieces
   with a nonzero `j × j` coordinate minor, definable disjointening of the injective layers, and the
   affine Cauchy–Binet bound (`Section5/LinearCrofton.lean`) on each.
2. `Section6/FinitenessResolved.lean` — the finiteness residual from Proposition 5.6 (whose
   `IsHJRctifiable` conclusion contains `H^j ≠ ⊤`);
3. `Section6/OrthogonalResolved.lean` — the dimension residual from `DimImageLowerBoundPos`;
4. `Section6/Unconditional.lean` — `lemma_6_2_unconditional` and `proposition_6_1_unconditional`;
5. `Section6/Defs.lean` — `orthSupH` moved out of the statement file so that it can import its own
   proofs (the §5r pattern), with `Section6/{Reduction,Counterexample,Geometry}.lean` repointed at the
   definitions module.

§6 is closed.  What remains of the paper is §7 (the assembly of Theorem 1.3) and the statement-layer
`sorry`s of §§5, 7 and Theorem 1.3.

### §5ak addendum: an independent audit of Lemma 5.8 (2026-12-09)

`Section5/Lemma58Audit.lean` (swarm `smxg77w1r`, m1) audits the load-bearing theorem the way
`Section2/Minkowski.audit.md` audited Minkowski II: it imports **only** `Section5/GeneralCrofton.lean`
(not the `sorry`-ed statement files), restates Lemma 5.8 verbatim for every `j`
(`lemma_5_8_all_j_audited`) and separately in the formerly open range `3 ≤ j ≤ n - 2`
(`lemma_5_8_intermediate_j_audited`), with no extra hypothesis, and both print exactly
`[propext, Classical.choice, Quot.sound]`.  So the coordinate Crofton inequality — and §6, which is
closed from it — rests on no unproved statement.

### §5ak addendum 2: the cell-level Crofton residual reduces to scalar graph cells (2026-12-09)

`Section5/ScalarGraphCrofton.lean` (swarm `smxg77w1r`, m6): the `ℝ≥0∞` point-Crofton bound for an
arbitrary cell of positive proper index (`CellPointCroftonUpperENN`) reduces to the **scalar graph
cells** alone — `ScalarGraphCellPointCroftonUpperENN`, i.e. only `graphOver X f` with `X` a cell of
index `j ≥ 1` and `f` continuous.  The permutation machinery (`pointCroftonUpperENN_permIso` and the
`fiberCount`/`lintegral` invariance lemmas) plus `graphUpToPerm_of_isCell_of_index_lt` removes the
band case entirely, and `lemma_5_8_of_scalarGraphCellPointCroftonUpperENN` gives Lemma 5.8 from the
fragment.

Scope: this targets the stronger **unbounded-cell** form needed by the §5 statement layer.
§6 is closed in the paper's bounded-family form (`Section5/GeneralCrofton.lean`'s
`lemma_5_8_unconditional`), so this is not on §6's critical path.

### §5ak addendum 3: the Crofton bound without boundedness (2026-12-09)

`Section5/UnboundedCrofton.lean` (swarm `smxg77w1r`, m3).  The scaled point-Crofton bound of
`Section5/GeneralCrofton.lean` was proved for bounded definable sets; this file removes that
hypothesis by a countable exhaustion:

* `boundedShell A k = A ∩ (ball k \\ ball (k-1))` — a partition of any `A` into bounded, pairwise
  disjoint, definable shells (`boundedShell_pairwise_disjoint`, `iUnion_boundedShell`);
* **`pointCroftonUpperENNConst_definable_dim_le_unbounded`** — the scaled point-Crofton bound with
  **no boundedness**, only `dim A ≤ j`, by countable point-multiplicity assembly;
* `pointCroftonUpperENNConst_cell_unbounded` — for a cell of its exact positive proper index;
* `lemma_5_8_unbounded_exhaustion` — Lemma 5.8 verbatim again, an independent second proof.

The constant is `regularAreaConst j n`, not 1: strictly weaker than `CellPointCroftonUpperENN` but
sufficient for Lemma 5.8, where any constant is absorbed into `E`.

### §5ak addendum 4: the point-Crofton glue layer (2026-12-09)

`Section5/CroftonAssembly.lean` (swarm `smxg77w1r`, m2): the general-`j` bookkeeping every chart or
exhaustion route to `CellPointCroftonUpperENN` needs, independent of any chart method —

* `fiberCount_mono`, `pointCroftonRHS_mono` — point multiplicity and its coordinate sum are monotone;
* `pointCroftonUpperENN_union_null`, `pointCroftonUpperENN_of_subset_diff_null` — the bound survives
  adding an `H^j`-null set, and passes from `A ⊆ C` with `H^j (C \ A) = 0` (with `Const`-scaled
  versions);
* `pointCroftonUpperENN_of_finite_disjoint_null_cover` — assembly from a finite pairwise-disjoint
  cover plus an `H^j`-null remainder.

Point multiplicity, not component multiplicity — which is exactly where the non-subadditivity of the
component notion would have broken the argument.

### §5ak addendum 5: uniform point-fibre bounds; a third route to Lemma 5.8 (2026-12-09)

`Section5/UniformFiberCrofton.lean` (swarm `smxg77w1r`, m7):

* `exists_fiberCount_ae_bound_parameterized` — **one natural number `M`, independent of the family
  parameter**, bounds the genuine *point* multiplicity of every coordinate projection almost
  everywhere (o-minimal uniform finiteness for the component multiplicity plus the a.e. equality of
  point and component multiplicity at `dim ≤ |I|`); infinite exceptional fibres live only on a
  volume-null parameter set;
* `exists_fiberCount_lintegral_le_nat_mul_volume_parameterized` —
  `∫⁻ N(π_I|Z_T, y) dy ≤ M · Vol(π_I (Z_T))` for every `T`, **with no boundedness hypothesis**: the
  cleanest form of (5.2) in the tree;
* `lemma_5_8_via_uniform_point_fibres` — Lemma 5.8 verbatim, a **third** independent proof.

So the coordinate Crofton inequality now has three routes: the dominant-minor atlas
(`GeneralCrofton.lean`), the bounded-shell exhaustion (`UnboundedCrofton.lean`), and the uniform
point-fibre bound here.

### §5ag addendum 2: the upper half of Theorem 5.7 is proved (2026-12-09)

Swarm `smxg6gcoz` ended solved: **8 submissions accepted**, one rejected first and resubmitted.

**The theorem.** `Section5/FedererSharp.lean`, `Federer.measurable_rectifiable_pointCroftonUpperENN_one`:

  `∃ C, C ≠ 0 ∧ C ≠ ⊤ ∧ ∀ {j n}, 1 ≤ j → j ≤ n → ∀ {A : Set (Space n)},
      MeasurableSet A → IsHJRctifiable A j →
        H n j A ≤ C * ∑_{|I| = j} ∫⁻ N(π_I | A, y) dy`

with the paper's **constant `1`**, uniformly in `j ≤ n`.  Axioms
`[propext, Classical.choice, Quot.sound]`.  This is the upper half of Federer 3.2.27 in the form the
paper uses, with the measurability hypothesis of Federer's 3.2.14 restored; without it the statement
is false (Vitali diagonal, §5ag).

Why sharpness is possible: the argument never uses the `(1 ± δK)` factors of the antilipschitz area
estimates.  On a piece of the regular locus the derivative is injective *everywhere*, so the upper
area inequality `H^j (f '' s) ≤ ∫⁻ normDet (Df)` holds with no factor (`FedererSingularNullity`),
Cauchy–Binet bounds `normDet` by the sum of the coordinate minors, and the Banach-indicatrix formula
(`FedererMultiplicity`) turns each minor integral into a fibre integral **with equality**, because
`f` is injective on the piece.  The images of the pieces are disjointified (`disjointed` plus
preimages), the singular locus is null by the lifting argument, and the rectifiable assembly extends
each chart to a globally Lipschitz map, exhausts it by compact sets and discards the null residual.

**An independent second proof** with constant `9`: `Section5/FedererMain.lean`,
`FedererMain.federer_3_2_27_upper_measurable_const`, through the antilipschitz area estimates
(`(1+δK)^j ≤ 3` times `(1-δK_s)^{-j} ≤ 3`).  Two routes, one sharp, one with a constant — the same
pattern as the two Minkowski proofs.

**Lemma 5.8, a second proof.** `Section5/FedererLemma58.lean`,
`CroftonFiniteness.lemma_5_8_unconditional`: Lemma 5.8 verbatim, from the sharp upper half,
Proposition 5.6 (`MaximalRank.proposition_5_6_unconditional`) and equation (5.2).  The statement was
already discharged in `Section5Area.lean` through the cell-level Crofton route
(`GeneralCrofton.lemma_5_8_unconditional`); the tree now carries both proofs.

**The campaign's modules** (all in the build, all axiom-clean): `FedererArea`, `FedererPartition`,
`FedererMultiplicity`, `FedererSingularNullity`, `FedererAssembly`, `FedererSheetAssembly`,
`FedererTopDimension`, `FedererCrofton` (the corrected statements and the `j = 2` case),
`FedererMain` (constant 9), `FedererSharp` (constant 1), `FedererLemma58`.

**What is not done.** The *lower* half of Theorem 5.7
(`(∑ a_I²)^{1/2} ≤ H^j(A)`) is not proved and is not needed by the paper; `Section5Area.lean`'s
`theorem_5_7` therefore remains a `sorry`-ed conjunction (with a docstring pointing at the correct
measurable form of the upper half).  The sharpness here is in the constant, not in the measurability
hypothesis: for non-measurable `A` the statement is refuted.

### §5ak addendum 6: point-Crofton from an overlapping finite cover (2026-12-09)

`Section5/CroftonCover.lean` (swarm `smxg77w1r`, m8): where `CroftonAssembly.lean` needs a
*pairwise-disjoint* cover, this file handles covers that may overlap, at the cost of the cardinality
factor —

* `pointCroftonUpperENNConst_sum_of_finite_cover` — `A ⊆ ⋃ i, U i`, each `U i ⊆ A` with constant `K i`,
  gives the bound on `A` with constant `∑ i, K i`;
* `pointCroftonUpperENNConst_of_finite_cover` — a common `K` gives `#ι · K`;
* `pointCroftonUpperENNConst_of_fin_cover` — the `Fin N` form for ball and chart covers.

Useful bookkeeping for any route covering a cell by finitely many charts or balls without first
disjointening.  (The member's two restatements of Lemma 5.8 were duplicates of
`Section5/Lemma58Audit.lean` and were dropped in landing.)

## 5al. The sharp cell-level point-Crofton bound is proved; the third run's board (2026-12-09)

Swarm `smxg77w1r` ended solved: **8 submissions accepted, 0 rejected**.  Its original target (the
remaining case `3 ≤ j ≤ n - 2` of Lemma 5.8) was reached in the first submission, and the rest of the
run became verification and strengthening.

* **`Section5/GeneralCrofton.lean` — Lemma 5.8, the coordinate Crofton inequality, proved in full
  generality**, verbatim, with constants independent of the parameter.  This closed §6 (§5ak).
* `Section5/Lemma58Audit.lean` — an independent statement-and-axiom audit: the theorem recompiled
  from a module importing only the proof, no reliance on the `sorry`-ed statement files.
* `Section5/UnboundedCrofton.lean` — the scaled bound **without boundedness**, by countable shell
  exhaustion; a second proof of Lemma 5.8.
* `Section5/UniformFiberCrofton.lean` — one uniform natural bound on the *point* multiplicity of every
  coordinate projection a.e., hence `∫⁻ N(π_I|Z_T) ≤ M · Vol(π_I Z_T)` with no boundedness (the
  cleanest (5.2) in the tree); a third proof of Lemma 5.8.
* `Section5/CroftonAssembly.lean`, `Section5/CroftonCover.lean` — the glue: monotonicity, null-set
  invariance, finite disjoint covers, and overlapping covers with the cardinality factor.
* `Section5/ScalarGraphCrofton.lean` — the cell-level residual reduces to scalar graph cells.
* **`Section5/FedererChartCrofton.lean` — `cellPointCroftonUpperENN_unconditional`**: the untruncated
  `ℝ≥0∞` point-Crofton bound **with constant one** for a cell of positive proper index, in the
  **unbounded** form, via measurable rectifiable-modulo-null point Crofton without an `H^j`-finiteness
  hypothesis (injective linearisation pieces, singular image discarded, Cauchy–Binet, Banach
  indicatrix).  This is the sharp form of the residual `Section5/CellPointCrofton.lean` isolated.

So the coordinate Crofton inequality now has **four independent proofs** (dominant-minor atlas,
shell exhaustion, uniform point fibres, measurable rectification), one of them sharp and unbounded.

## 5am. Theorem 1.3: the last four `sorry`s, and what the semialgebraic form needs (2026-12-09)

After §5al the tree is green at `5406bc6` (18869 jobs, 2.2 s) and **§§2–6 are closed for an
arbitrary `S : OMinStructure`**: the §2 chain, §3's cell decomposition, §4's Lemma 4.1, §5's
Lemma 5.3/5.4/5.8 and Prop 5.6, and §6's Lemma 6.2 and Prop 6.1 are all unconditional, and
`Section6.lean` has no `sorry`.  What is left of the paper is the final assembly, four `sorry`s:

| file | declaration | what it is |
|---|---|---|
| `Section7.lean` | `theorem_1_3_closed_fibres` | §7 ¶1: the closed-fibre case |
| `Section7.lean` | `theorem_1_3_of_closed_fibres` | §7 ¶2–3: reduction to it via `clFamily`/`bdFamily` |
| `Theorem13.lean` | `theorem_1_3_ominimal` | the paper's theorem, general `S` |
| `Theorem13.lean` | `theorem_1_3` | the semialgebraic form |

**The general form is the paper's form and it is now within reach.**  The two §7 lemmas are
auxiliary (NOT NUMBERED IN THE PAPER) and currently phrased for `IsSemialgebraic`, but every
ingredient they cite is already proved for an arbitrary `OMinStructure`, so they should be stated
that way and `theorem_1_3_ominimal` follows with `hreparam` *unused* — Pila—Wilkie is not on the
critical path at all, which is what §5ab already showed for Prop 5.6.

**The semialgebraic form is a different matter, and the obstacle is exact.**  `theorem_1_3` is
stated with `IsSemialgebraic (m+n) Z` and no `S`.  `IsSemialgebraic` is the *inductive* predicate of
`Basic.lean` (polynomial zero/negativity sets, boolean algebra), it is **not** shown to be an
`OMinStructure`, and no `OMinStructure` instance exists anywhere in the tree.  Tarski—Seidenberg is
not formalized, so there is no way to turn "semialgebraic" into "`S`-definable".  The precise
reduction is:

    theorem_1_3  ⟸  theorem_1_3_ominimal  +  Nonempty OMinStructure,

because the **intersection of a nonempty family of o-minimal structures**,
`S.Definable n A := ∀ i, S_i.Definable n A`, is again an `OMinStructure`: every field axiom is
`∀ i`-introduced, o-minimality is inherited from any one member (the same set `A ⊆ ℝ` is then a
finite union of intervals), and the `semialgebraic` field holds in every member.  So the
intersection of *all* o-minimal structures contains every semialgebraic set, and `theorem_1_3`
needs only that the type `OMinStructure` be inhabited.  That inhabitation is exactly the classical
"the semialgebraic sets form an o-minimal structure" theorem (Tarski—Seidenberg plus o-minimality in
dimension 1), and it is the only thing standing between the tree and the literal paper statement.

**Campaign (swarm `smxg8y5j6`, 8 members, `moonshotai/kimi-k3.1-pro`, 300 min).**  Targets, in
order: (1) `theorem_1_3_closed_fibres` over a general `S` from
`Section2/Chain.lean`'s `exists_uniform_mainSum_bound` + `Statement.lemma_4_1` +
`proposition_6_1_unconditional`; (2) `theorem_1_3_of_closed_fibres` via `clFamily`/`bdFamily`,
`lemma_3_15_proof`, Lemma 5.3/5.4 and monotonicity of `V`/`mainSum`; (3)
`theorem_1_3_ominimal`; (4) wiring §3's statement layer to its `*_proof` forms (19 declarations,
`theorem_3_10`/`corollary_3_11` excluded: Pila—Wilkie, deliberately unproved).

### §5am addendum: why §3's statement layer cannot simply be wired (2026-12-09)

`Section3.lean` has 23 `sorry`s, and every one of them has a proved `*_proof` form in
`CountingOMinimal/Section3/` except `theorem_3_10`, `corollary_3_11` (Pila--Wilkie),
`proposition_3_12_decomposition` and `lemma_3_8_iv`.  So the obvious move is the §2/§4 pattern:
import the proof into the statement file.  That does not work here, and the reason is structural:

* `Section3/Elementary.lean`, `Section3/Prop312.lean`, `Section3/Corollary313.lean`,
  `Section3/Bridge.lean` and `Section4/Reduction.lean` all **import `CountingOMinimal.Section3`**;
* they do so for the *definitions* that live in it (`IsDecomposition`, `Partitions`, `fibreDecomp`,
  `intFamily`, `clFamily`, `bdFamily`, the §3 vocabulary), which is also why `Lemma315.lean` —
  through `Elementary` — imports it transitively.

So importing `Lemma315` into `Section3.lean` is an import cycle.  Wiring §3 needs the same split
that §2 needed (`Section2Defs.lean`): move §3's definitions into a `Section3Defs.lean`, repoint the
proof modules at it, and let `Section3.lean` import its proofs.  That is a refactor of ~20 files'
imports plus the statement file, not a mechanical wrapper.  It is **not** on Theorem 1.3's critical
path: the §7 proof cites `lemma_3_15_proof` from `Section3/Lemma315.lean` directly, exactly as §6's
proofs cite §5's proofs.

## 5an. **Theorem 1.3 is proved** (2026-12-09)

§7 is closed and Theorem 1.3 follows.  The tree is green (`lake build`, 18875 jobs) and

* `theorem_1_3_unconditional` — the paper's Theorem 1.3 for a family definable in an **arbitrary**
  o-minimal structure `S`, with no other hypothesis;
* `theorem_1_3_ominimal` — the same statement carrying the paper's `ReparameterizationHypothesis`,
  which is **not used**: Pila--Wilkie is not on the critical path anywhere in the development;
* `theorem_1_3_of_nonempty_structure` — the semialgebraic form from `Nonempty OMinStructure`;

all print exactly `[propext, Classical.choice, Quot.sound]`.

**What was added.**

* `Section7/ClosedFibres.lean` (swarm `smxg8y5j6` m6, landed `6b5cb51`) — §7 ¶1 for arbitrary `S`:
  `Statement.lemma_4_1`'s Davenport constant uniform in `T` and in the endomorphism, one
  `B = ∑_j B_j` from `proposition_6_1_unconditional`, compactness from closed + bounded fibres, and
  `exists_uniform_mainSum_bound` fed by Lemmas 2.1, 2.2 (sharp `2^j/B_j`) and 2.4 with
  `exists_cassels_basis`.
* `Section7/Reduction.lean` (swarm `smxg8y5j6` m8, verified and landed here) — §7 ¶2–3 for arbitrary
  `S`: `clFamily`/`bdFamily` with `lemma_3_15_proof`, `cl A = A ∪ bd A` for the count,
  Lemma 5.3 (`Vol bd = 0`, `Vol cl = Vol`), Lemma 5.4 (`V_j cl = V_j`), monotonicity of `V`
  (`volume.real` monotone because Lemma 5.4 supplies the finiteness), and the observation that the
  closed-fibre constant for the *boundary* family needs no sign condition since its `mainSum` is the
  same as `Z_T`'s.
* `Section7.lean` — restated the two §7 lemmas for an arbitrary `S` (they were phrased for
  `IsSemialgebraic`, which is *also* blocked by Tarski--Seidenberg: with no `OMinStructure` instance
  there is no `S` in which a merely semialgebraic `Z` is definable).  Both are proved.
* `Theorem13.lean` — `theorem_1_3_unconditional`, `theorem_1_3_ominimal` (via the former),
  `theorem_1_3_of_nonempty_structure` (via `Theorem13/Semialgebraic.lean`).

**What is still `sorry`ed: 26 declarations.**

| file | count | what |
|---|---|---|
| `Section3.lean` | 22 | the §3 statement layer, wired to its `*_proof` forms except `theorem_3_10`, `corollary_3_11`, `proposition_3_12_decomposition`, `lemma_3_8_iv`; blocked on the `Section3Defs` split (§5am addendum) |
| `Section5Sets.lean` | 2 | `lemma_5_1` (the `H^j` image bounds) and `proposition_5_2` (`dim = dimH`, measurability, finiteness) |
| `Section5Area.lean` | 1 | `theorem_5_7`: the upper half is proved (`FedererSharp`, constant 1); the lower half is false without an `H^j`-measurability hypothesis, which the paper's paraphrase dropped |
| `Theorem13.lean` | 1 | `theorem_1_3` in the purely semialgebraic form: Tarski--Seidenberg |

None of the 26 is used by `theorem_1_3_unconditional`; each is a paper statement that stands on its
own (or, for `theorem_3_10`/`corollary_3_11`, deliberately unproved Pila--Wilkie).

## 5ao. §3's statement layer: 22 sorries to 4 (2026-12-09)

Swarm `smxg8y5j6` m7 delivered `Section3Wired.lean`: 24 statement-shaped wrappers over the §3 proof
modules, every one axiom-clean, including three items that were recorded as open:

* `lemma_3_8_iv` in its corrected form (`0 < n`, `0 < k`), from `dimImageLowerBoundPos`
  (`Section6/DimImageFull.lean`) in both directions via `dim_le_of_cells`, `dim_mono` and
  `Function.invFunOn`;
* `cutIsPartition` and `cellPartitionIsCut`, that is Proposition 3.12's two residual hypotheses;
* `proposition_3_12_decomposition` (both hypotheses discharged) and, with it,
  `corollary_3_13_decomposition_of_theorem_3_6`'s `h312`;
* `corollary_3_13` from `corollary_3_13_gen theorem36Hypothesis_unconditional`.

**Landed as the real thing, not as wrappers.**  `Section3.lean` now imports its proofs and 18 of its
22 numbered items are proved, all `[propext, Classical.choice, Quot.sound]`.  The split that made it
possible is `Section3Defs.lean` (the §3 definitions, moved verbatim out of `Section3.lean`, the same
manoeuvre as `Section2Defs.lean`): `Section3/Elementary`, `Prop312`, `Corollary313`, `Bridge`,
`CellsDefinable` and `Section4/Reduction` imported `Section3.lean` for those definitions, so
`Section3.lean` could not import its own proofs.  They now import `Section3Defs`.

One consequence had to be fixed: `Section4/Reduction.lean`'s `lemma_4_1_of_section3` (the paper's
route to Lemma 4.1) needs the statement-layer `corollary_3_13`, while `Corollary313` (which proves
it) imports `Section4/Reduction` — a cycle once `Section3.lean` carries proofs.  That one theorem
moved to `Section4/PaperRoute.lean`, downstream of both; `Section4/Reduction.lean` keeps
`lemma_4_1_proof` with `h313` as a hypothesis, and nothing there depends on the statement layer.

**Four sorries remain in §3**, and they are the honest ones: `theorem_3_6` in the paper-literal
`IsDecomposition` form (the adapted cell partition `Theorem36Hypothesis` is proved, and
`Bridge.lean` machine-checks that it does not imply the literal form — this needs an induction
carrying `IsDecomposition.succ`), `corollary_3_13_decomposition` (from it, via
`corollary_3_13_decomposition_of_theorem_3_6`), and `theorem_3_10` / `corollary_3_11`
(Pila--Wilkie, deliberately unformalized, cited by nothing).

Tree-wide the `sorry` count is now **8 declarations**: §3's four, `lemma_5_1` and `proposition_5_2`,
`theorem_5_7`, and `theorem_1_3` (semialgebraic, Tarski--Seidenberg).  None is used by
`theorem_1_3_unconditional`.

## 5ap. A statement-layer defect in Lemma 5.1: `eucOpNorm` was identically zero (2026-12-09)

Swarm `smxg9uxjw` m3 (target B) did not prove Lemma 5.1 — it **refuted** it, and was right.

`Basic.lean` defined `eucOpNorm p := sSup {c : ℝ | ∀ x, eucNorm (endApply p x) ≤ c * eucNorm x}`.
That set is upward closed: if `c` is in it then so is `c + 1`. It is therefore unbounded above, and
`Real.sSup` of an unbounded set is `0` by convention.  So **`eucOpNorm p = 0` for every `p`**
(machine-checked, `.ultramath/smxg9uxjw/m3/Lemma51.lean`, `eucOpNorm_eq_zero`), and Lemma 5.1's
first conjunct reads `H^j (φ(A)) ≤ ofReal (0^j) · H^j(A) = 0`, which is false already for `φ = id`,
`A = univ ⊆ ℝ¹`, `j = 1` (`lemma_5_1_not_valid_as_stated`, same file, axiom-clean).

The paper's `‖φ‖_op` is the *least* admissible constant, so the definition is repaired to
`eucOpNorm p := sInf {c | ∀ x, eucNorm (endApply p x) ≤ c * eucNorm x}`.  That is the operator norm:
`Section5/LinearImageBound.lean` proves `eucOpNorm_eq_opNorm`,
`eucOpNorm p = ‖Matrix.toEuclideanCLM (toMatrix p)‖` on `EuclideanSpace ℝ (Fin n)` (for `0 < n`,
the only case Lemma 5.1 uses, since `1 ≤ j ≤ n`), together with the bound
`eucNorm (endApply p x) ≤ eucOpNorm p * eucNorm x` and the least-ness of `eucOpNorm`.

The old defect is the third of its kind in this corner of the statement layer (after the sup-norm
vs Euclidean operator norm confusion and the `IsBounded` repair of Proposition 5.2) and it is the
first one to be caught by a member's refutation rather than by a stalled proof.  **Lemma 5.1 itself
is still `sorry`**, now as a true statement; it needs the measure transport described in
`Section5Sets.lean`'s fidelity note.

## 5aq. Theorem 3.6 in the paper-literal form — §3 is down to Pila--Wilkie (2026-12-09)

Swarm `smxg9uxjw` m1 did what the first §3 campaign did not: it proved `theorem_3_6` with
Definition 3.5's *inductive* `IsDecomposition`, and with it `corollary_3_13_decomposition`.
Landed as `Section3/LiteralDecomposition.lean`, both `[propext, Classical.choice, Quot.sound]`, and
wired into `Section3.lean` (which now has two `sorry`s left, both Pila--Wilkie).

The idea is short and is the one `Bridge.lean` said was needed.  Induct on `n` with the
*finite-family* strengthening `LiteralDecompositionFam S n` ("for every finite family of definable
sets there is one decomposition partitioning all of them").  At `n + 1`, take the proved
family-adapted cell partition `D₀` of `ℝⁿ⁺¹` (`cellDecompositionFam_of_piecewiseContinuity` with
`piecewiseContinuity_succ_unconditional`), apply the induction hypothesis to **all** projections
`init '' C` (`C ∈ D₀`) at once, getting a literal decomposition `E` of `ℝⁿ`, and refine:

  `D = {C ∩ init ⁻¹' B : C ∈ D₀, B ∈ E, B ⊆ init '' C}`.

Each member is a cell — `isCell_restrict_init`, by cases on `C`'s constructor: a graph or an
interval restricted over a cell of its projection is again a graph or an interval, with projection
exactly that cell — the members partition `ℝⁿ⁺¹`, and their projections are *exactly* `E`: `E`
partitions every `init '' C`, and every `B ∈ E` is nonempty (it is a cell).  That last point is what
`IsDecomposition.succ` wants and what the adapted form alone does not give.

So §3's only remaining `sorry`s are the two Pila--Wilkie items.  Tree-wide the count is **6**:
`theorem_3_10`, `corollary_3_11`, `lemma_5_1` (repaired, still unproved), `proposition_5_2` (a
member proof is being verified), `theorem_5_7` and `theorem_1_3`.

## 5ar. Proposition 5.2 is proved (2026-12-09)

`proposition_5_2` (`Section5Sets.lean`) is a theorem: `dimH A = d` for a nonempty definable
`A ⊆ ℝⁿ` of o-minimal dimension `d`, with the bounded-measurability, finite-`H^d` and
`H^j = 0 (j > d)` conjuncts.  Axioms `[propext, Classical.choice, Quot.sound]`.

Landed as `Section5/DimH.lean` (swarm `smxg9uxjw` m5, verified and recompiled by the coordinator),
with the general API kept: `dimH_toLp_image`, `le_dimH_of_H_ne_zero`, `dimH_le_of_H_ne_top`,
`dimH_le_of_isJRectifiableModuloNull`, and the two halves
`dimH_le_of_definable_dim_eq` / `dimH_ge_of_definable_dim_eq`.

The two halves are worth recording, because they are the paper's actual mathematical content here:

* **upper**: `A` is `d`-rectifiable modulo null sets
  (`CroftonFiniteness.isJRectifiableModuloNull_definable_of_dim_le`), each rectifying piece is
  bounded so `dimH ≤ d` there by finiteness of `H^d`, and `dimH` is countably stable;
* **lower**: `dim A = d` forces a **`d`-cell inside `A`** (`exists_isCell_subset_of_dim_eq`: if not,
  every contained cell has index `< d` and `dim_le_of_cells` gives `dim A ≤ d - 1`, resp. `⊥` at
  `d = 0`), a cell of index `d` has `H^d ≠ 0` (`H_cell_ne_zero`), and nonzero `d`-dimensional
  Hausdorff measure gives `d ≤ dimH`.

Two side effects: `HausdorffMeasurable` moved from `Section5Sets.lean` to `Basic.lean` (a proof of
Proposition 5.2 must state it, and a proof file cannot import the statement layer that imports it);
and a member (m7) submitted a **byte-identical copy** of m5's file, which is recorded here as one
proof, not two.

Tree-wide `sorry`s: **5** — `theorem_3_10` and `corollary_3_11` (Pila--Wilkie), `lemma_5_1`
(repaired, unproved), `theorem_5_7` (lower half false as literally stated), and `theorem_1_3`
(Tarski--Seidenberg).

## 5as. The last defective statement repaired: Theorem 5.7's measurability hypothesis

`theorem_5_7` (`Section5Area.lean`) was the last statement in the tree that was *false as written*:
Federer's 3.2.14 includes `H^j`-measurability of `A`, and the paper's paraphrase dropped it (a
Vitali diagonal has positive `H^1` while both multiplicity integrals vanish).  It now carries
`(hAmeas : MeasurableSet A)`, the same kind of repair as `IsBounded` in Proposition 5.2 and
`0 < n`, `0 < k` in Lemma 3.8 (iv).  The statement is still `sorry`, but it is no longer false.

Two things are worth recording about what remains there.  The **upper half in `ℝ≥0∞` form with the
constant 1** is proved (`Federer.measurable_rectifiable_pointCroftonUpperENN_one`,
`Section5/FedererSharp.lean`, plus an independent proof with constant 9), so the paper's use of
Theorem 5.7 — the upper half only — is available.  What is *not* proved is the lower half, and the
passage from the `ℝ≥0∞` form to the `ℝ`-valued form: the latter needs `∑_I a_I(A) < ⊤`, true for a
rectifiable `A` with `H^j(A) < ⊤` but not formalized (it is the `a_I ≤ C·H^j` direction, which is
not the Crofton direction the tree proves).

## 5at. Lemma 5.1 is proved against the repaired norm — §5's statement file is closed (2026-12-09)

`lemma_5_1` (`Section5Sets.lean`) is a theorem, for the repaired `eucOpNorm` (the `sInf`, i.e. the
operator norm): `Section5/Lemma51.lean`, axioms `[propext, Classical.choice, Quot.sound]`.

Landed from swarm `smxg9uxjw` m3's `Lemma51Proof.lean`, verified line by line and recompiled.  The
three conjuncts: the image bound transports along `WithLp.toLp` to `EuclideanSpace ℝ (Fin n)`, where
`endApply p` becomes `Matrix.toEuclideanCLM (toMatrix p)` of norm `eucOpNorm p`
(`eucOpNorm_eq_opNorm`) and the Euclidean Hausdorff measure's scalar factor cancels
(`Section6Geometry.H_apply_toLp`); an orthogonal projection has `eucOpNorm p ≤ 1` from
`|p x|² = ⟪x, p x⟫ ≤ |x| |p x|` (symmetry + idempotence); an orthogonal matrix preserves `H^j` by
`H_endApply_image'`.  The paper's `HausdorffMeasurable j A` hypothesis is kept but not needed (the
estimates are for an outer measure).

Two provenance notes.  Member m6 submitted a **byte-identical copy** of m3's file, so the record has
one proof of Lemma 5.1, not two; and m3's own transport lemmas (`H_apply_toLp_m3`,
`orthogonalEndLinear_m3`, …) were duplicates of `Section6/`'s and were dropped in landing — the file
uses `Section6Geometry.H_apply_toLp`, `orthogonalEndIsometry` and `H_endApply_image'`.

**The whole §5 statement layer is now proved** except `theorem_5_7`, whose statement is repaired
(measurability) but whose two real-valued halves remain: the upper half is proved in `ℝ≥0∞` form
with constant 1, and the passage to `ℝ` needs `∑_I a_I < ⊤`.

Tree-wide `sorry`s: **4** — `theorem_3_10`, `corollary_3_11` (Pila--Wilkie), `theorem_5_7`,
`theorem_1_3` (Tarski--Seidenberg).

### §5aq addendum: a second, independent proof of the paper-literal Theorem 3.6

Swarm `smxg9uxjw` m2 attacked the same target from its own direction (a refinement theorem rather
than a direct induction) and produced `.ultramath/smxg9uxjw/m2/Main.lean`: `IsCell.restrictBase`,
`decompLift`, `isDecomposition_decompLift` (with the partition hypothesis as an explicit argument),
`partitions_decompLift`, `cellDecompositionFam_one`, and a `Nat.strong_induction_on` — no code shared
with m1's landed file, statement character-identical, axioms
`[propext, Classical.choice, Quot.sound]`.  The two directions were registered before either file
existed, so this is a genuine independent confirmation of the paper-literal Theorem 3.6, the same
kind of redundancy as the two Minkowski proofs.  Not landed (it redeclares the landed names); kept
as evidence.

### §5at addendum: an independent, *stable* record of the `eucOpNorm` defect

Swarm `smxg9uxjw` m8 saw the risk in m3's refutation: once `eucOpNorm` is repaired, a file that
proves `eucOpNorm p = 0` no longer compiles.  Its `.ultramath/smxg9uxjw/m8/OriginalLemma51Counterexample.lean`
defines the old expression verbatim as `originalEucOpNorm`, proves `originalEucOpNorm_eq_zero`, the
identity-on-`Space 1`/`A = univ`/`j = 1` counterexample and
`original_lemma_5_1_not_valid_as_stated`, all axiom-clean.  So the defect stays reproducible after
the repair, which is what a record of it should be.

## 5au. Documentation reconciled with the tree (2026-12-09, commit `3af032e`)

A documentation pass, no mathematics. What it found and fixed:

* **README.** The status table still had the row "§7 and Theorem 1.3, in both forms — statements
  only" (contradicting the row above it), a fragment of an older cell pasted into the §5 row that
  said Lemma 5.1 and Proposition 5.2 "remain", and two different job counts (18 887, 18 607) in
  two places. It is rewritten around one table, one measured build (18 889 jobs at `3af032e`) and
  the four remaining `sorry`s, with the repaired statements and the `eucOpNorm` defect moved into
  a single "statement layer" section that points at [paper-errata.md](paper-errata.md).
* **§1 above** was last refreshed on 2026-12-07, when Theorem 1.3 was still open and the statement
  layer was 41 `sorry`-ed shells. Refreshed to the state after §5an–§5at.
* **[ingredients.md](ingredients.md)** carried the same stale claims in three places: its status
  box ("three things are proved", "the remaining 40 statements"), §2's item table (Theorem 3.6,
  Proposition 5.2, Lemmas 5.3/5.4/5.8, Proposition 5.6, §6, §7 and Theorem 1.3 all marked as
  gaps), and §5's `sorry` ledger. All three are reconciled.
* **Two stale docstrings**, both of which contradicted the tree in a way a reader would not
  check: `Section2.lean`'s `lemma_2_2` still said "This is the one statement of §2 still
  unproved" and described the crude `minkConst`, and `Section3.lean`'s header still called the
  paper-literal `theorem_3_6` open after §5aq landed it. Both corrected. They are comment-only
  edits: a comment-stripping diff against `HEAD` shows the code of both files byte-identical, and
  both files elaborate.

Verified during the pass, at `3af032e`: `lake build` green, 18 889 jobs; four `declaration uses
sorry` warnings, at `Section3.lean:567` (`theorem_3_10`), `Section3.lean:586` (`corollary_3_11`),
`Section5Area.lean:110` (`theorem_5_7`) and `Theorem13.lean:125` (`theorem_1_3`); and
`#print axioms` clean for `theorem_1_3_unconditional`, `theorem_1_3_ominimal`, `theorem_3_6`,
`corollary_3_13`, `lemma_4_1`, `lemma_5_1`, `proposition_5_2`, `lemma_5_3`, `lemma_5_4`,
`lemma_5_8`, `lemma_6_2`, `proposition_6_1`, `lemma_2_1`, `lemma_2_2`, `lemma_2_4`,
`exists_cassels_basis`, `section2_mainSum_bound_unconditional` and Davenport's theorem. Two of
those names are namespaced: the §2 items are in `CountingOMinimal.Statement` (`Section2.lean`'s
namespace), so `CountingOMinimal.lemma_2_2` is an unknown identifier and
`CountingOMinimal.Statement.lemma_2_2` is the theorem.

### §5ag addendum 3: Definition 5.5 repaired, and the lower half started (2026-12-09)

**Definition 5.5.** `Basic.lean` now carries the corrected notion,
`IsHJRctifiableMeas A j := HausdorffMeasurable j A ∧ IsHJRctifiable A j` (Federer 3.2.14's
measurability clause), and `Section5Area.lean`'s `theorem_5_7` takes it instead of the paper's
unmeasured paraphrase.  `HausdorffMeasurable j A` is Carathéodory measurability for `H n j`
(`Basic.lean`), which is the paper's "`j`-Hausdorff measurable" and is already the hypothesis of the
repaired Lemma 5.1 and of Proposition 5.2's measurability conclusion.

*Not* done, and deliberately: switching the 49-file infrastructure from `IsHJRctifiable` to
`IsHJRctifiableMeas`.  Every *constructor* of `IsHJRctifiable` would have to supply the
measurability of its set — `IsJRectifiable.isHJRctifiable`, `isHJRctifiable_of_measure_eq_zero`
(a null set need not be Borel, which is why `HausdorffMeasurable` rather than `MeasurableSet` is the
right clause), `IsHJRctifiable.union`, `isHJRctifiable_iUnion`, `isHJRctifiable_of_finite_exact_cover`,
`isHJRctifiable_top_of_isBounded` and their call sites (≈40 of them, mostly definable sets where
`MeasurableSet` is available).  A first attempt at the definition-level change was measured: 5 errors
in `Section5/Measure.lean`, then 12 more in `Section5/{Lemma58Degenerate, C1, Reduction,
DimensionOne}`, and further layers behind those; it was reverted rather than left half-done.  The
closure API it needs (`HausdorffMeasurable` is closed under null sets, unions, countable unions,
complements, differences, and contains the Borel sets) was written and compiles; it is not landed.

**The lower half of Theorem 5.7.** Swarm `smxget60y` (8 members) is on
`Real.sqrt (∑_I (fiberIntegral I A)²) ≤ (H n j).real A` for `IsHJRctifiableMeas A j`.  The plan:
the sharp per-piece *lower* area inequality `∫⁻ normDet (Df) ≤ H^j (f '' s)` (from
`ApproximatesLinearOn.ofReal_normDet_mul_volume_le` plus `τ → 1`), the per-piece identity
`a_I(f '' s) = ∫⁻ |det D(σ_I ∘ f)|` (`FedererMultiplicity`), Cauchy–Binet squared
(`LinearCrofton`), the `ℓ²` dual-norm step `√(∑ a_I²) = sup_{‖c‖≤1} ∑ c_I a_I ≤ ∫ √(∑ g_I²) = ∫ J`,
and the assembly over the rectifiable set using `fiberCount_iUnion`.

> Delivered; see §5av.  The lower half is proved and Theorem 5.7 is closed.

## 5av. **Theorem 5.7 is closed** — the real-valued form of Federer 3.2.27 (2026-12-09)

`theorem_5_7` was the last `sorry` in §5 and is now proved, axiom-clean
(`[propext, Classical.choice, Quot.sound]`).  The state it was left in by §5ag addendum 3 was: the
lower half proved in `ℝ` for measurable rectifiable sets
(`Federer.measurable_rectifiable_sqrt_sum_sq_fiberIntegral_le`), the upper half proved in `ℝ≥0∞` with
the sharp constant one (`Federer.measurable_rectifiable_pointCroftonUpperENN_one`), and no bridge
between the two worlds.

**What was actually missing was one finiteness fact, and the lower half supplies it.**  `Measure.real`
is `ENNReal.toReal`, which sends `⊤` to `0`; so `toReal` cannot be applied to the upper bound
`H^j(A) ≤ ∑_I a_I` unless `∑_I a_I(A) < ⊤`, and that is not part of `IsHJRctifiable`.  The route
(`Section5/Theorem57.lean`):

* on each chart of `exists_disjoint_regular_chart_cover_of_isHJRctifiable`, the sharp *chart-level*
  bound `(∑_I a_I(D_q)²)^{1/2} ≤ H^j(D_q)` (in `ℝ≥0∞`, `rpow_sum_sq_fiberIntegralENNReal_ofLp_image_le`)
  gives `a_I(D_q) ≤ H^j(D_q)` for each coordinate `I` — the `ℓ²` norm dominates each member;
* the charts are pairwise disjoint and measurable, so `∑'_q a_I(D_q) ≤ ∑'_q H^j(D_q) = `
  `H^j(⋃_q D_q) ≤ H^j(A) < ⊤`, and `lintegral_fiberCount_eq_tsum_of_countable_disjoint_exhaustion`
  identifies `a_I(A)` with that series;
* hence each `a_I(A)` and the finite sum `∑_I a_I(A)` are finite, and `ENNReal.toReal_mono` plus
  `ENNReal.toReal_sum` turn the `ℝ≥0∞` upper half into `H^j(A) ≤ ∑_I a_I(A)` in `ℝ`.

Two independent routes were open and are *not* used: going through
`Lower.sum_fiberIntegralENNReal_ne_top_of_ennreal` (which wants an `ℝ≥0∞` lower bound at set level,
not available as a theorem), and proving `a_I ≤ H^j(A)` per coordinate directly (which needs the area
formula `∫ N ≤ ∫ J`).  The two halves are re-proof-checked by their own files; the finiteness above
is the only new content, and it is 3 lemmas.

**Consequences.**  §5 is complete: every item of the paper's §5 is now a theorem, with the paper's
statements as printed except the four repaired hypotheses (Lemma 5.1's Euclidean operator norm,
Proposition 5.2's `IsBounded A`, Lemma 3.8 (iv)'s `0 < n`, `0 < k`, Theorem 5.7's `MeasurableSet A`).
Tree-wide `sorry`s drop from four to **three**: Pila–Wilkie's `theorem_3_10` and `corollary_3_11`,
and the semialgebraic `theorem_1_3`.  `lake build` green at `2207831`, 18 907 jobs, 275 `.lean` files.

The §5ag addendum 3 note on the 49-file `IsHJRctifiable` → `IsHJRctifiableMeas` refactor still
stands: it was not done, and Theorem 5.7 did not need it, because the lower half is available with
`MeasurableSet A` and `IsHJRctifiable A j` as they are.

## 5aw. Theorem 1.3 in the semialgebraic form landed, and a cleanup pass (2026-12-10)

**Tarski–Seidenberg is in** (commit `47feed7`, another session): a self-contained port under
`CountingOMinimal/TarskiSeidenberg/` (11 modules, no `sorry`) supplies `semialgebraicStructure` —
Definition 1.2 with `Definable n A := IsSemialgebraic n A` — so the purely semialgebraic
`theorem_1_3` is now proved outright. The tree's `sorry` count is **2**: `theorem_3_10` and
`corollary_3_11`, neither cited by anything. The port carries no `LICENSE` upstream; that is still
open (README, "What is still missing").

**Cleanup pass.**  Dead weight removed, no statement changed:

* `ReparameterizationHypothesis` and `theorem_1_3_ominimal` deleted.  The predicate packaged
  Corollary 3.11 as a hypothesis; its only use was the conditional form of Theorem 1.3, whose proof
  never touched it (it is `theorem_1_3_unconditional` applied).  With the unconditional and the
  semialgebraic forms both proved, the conditional form said nothing the tree does not already
  prove, so it went — together with the `set_option linter.unusedVariables false` that hid the
  unused hypothesis.  `IsLipschitzParameterization` stays: `corollary_3_11` uses it.
  `.scratch/cleanup/drop_ominimal.py` redoes the removal idempotently.
* Three file-wide `set_option linter.unusedVariables false` suppressions replaced by the renames
  the linter asks for (`_hf`, `_hA`, `_hlu`, …), so those files lint clean and cannot hide a *new*
  unused hypothesis: `Section3/CR/GraphCase.lean`, `Section3/CellDecomp3.lean`,
  `Section3/Step36.lean`.  `Section3/FamAdapt.lean`'s suppression hid nothing and was deleted.
  `Section2/Chain.lean`'s stays: `section2_mainSum_bound_unconditional`'s `0 < n` is the paper's
  own hypothesis, not dead weight (true without it, which is why the linter fires).
* Documentation reconciled: README, this file's §1, `docs/ingredients.md`, and the docstrings of
  `Section3.lean`, `Theorem13/Semialgebraic.lean`, `Theorem13.lean` no longer describe a
  conditional Theorem 1.3.

**Two sessions, one file.**  `Theorem13.lean` was edited by two sessions at once, and `47feed7` was
made from a version of it that predated this pass, so the deletion had to be reapplied on top.  In
the same window the older `lake` failure record for `TarskiSeidenberg.Param` was superseded by the
commit's own green build.  Anyone touching that file should read `git log` first;
`drop_ominimal.py` is idempotent for exactly this reason.

**Open, and delegated.**  A five-member Ultramath swarm (`smxgsgvo7`) is auditing the tree file by
file for three things: unused hypotheses, declarations nothing outside their own file cites, and
proofs that shorten materially without changing their statement.  Every claim it makes has to come
with a copy that `lake env lean` accepts, so landing is mechanical; nothing below §5aw depends on it.

**Dead-declaration sweep.**  A static scan for declarations that no line of the tree mentions — not
in prose, not attributed, not a paper item (`lemma_*`, `theorem_*`, …), not in an audit or guard
file, not Davenport, not the Tarski–Seidenberg port — produced **234 candidates**.  **154 went, in 55
files, 1 366 lines**, each gated on `lake env lean` re-accepting the modified file; `def`s were left
alone, because a definition is vocabulary and not dead weight even when unused.  Docstrings that the
deletions stranded above a *different* declaration were removed too (32 of them); Lean does not warn
about those, so they were found from the diff.

The whole-tree `lake build` is the final gate, and it earned its keep: it caught two declarations used
only through `name.mp`/`name.mpr` (`mem_unitCube_succ`, `mem_fibSet_iff`) and one used inside its own
file (`fibreBound_of_layerOnFinitePartition`); those were restored, the last with its whole file.
The lesson is worth keeping: "nothing mentions this name" is cheap to compute and *wrong* about
projection-style uses, so the compiler, not the grep, decides.

What the sweep cannot see is the **cones** — groups of declarations that keep each other alive while
nothing outside the group uses any of them.  That is what the swarm is for, and the §2 answer alone
is 1 222 lines across seven files (m1's findings, on the board of `smxgsgvo7`).

Nothing mathematical changed in this commit: no statement, no hypothesis, no definition.
