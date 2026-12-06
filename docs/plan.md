# Next steps — plan

Written against `de0fcff` (master, pushed, build green). Companion to
[ingredients.md](ingredients.md), which stays the status table for the paper's items.
§2 below corrects two of its entries and shrinks a third (its §4 pin dilemma), and §5 lists the
decisions this plan needs.

## 1. Where we are

- Theorem 1.1 (Davenport) is proved in this repository, at Lean/Mathlib `v4.37.0-rc1`,
  in `CountingOMinimal/Davenport/`. `#print axioms` on the four main theorems gives only
  `[propext, Classical.choice, Quot.sound]`. Re-checked when this plan was written: `lake build`
  completes (18367 jobs), the only warnings being the five `Copyright too short!` lints and the
  `module`-header advisory on `Defs.lean`. Since then the Davenport modules import only the
  parts of Mathlib they use, and `lake build` completes in 5303 jobs with no warnings.
  Nothing else in the paper is formalized.
- So the repository currently contains: one complete theorem of the paper, and one stale
  hazard — `docs/ingredients.md` §4 still describes the pin question as it looked before
  today's evidence (see §2).
- Everything the paper needs outside §1 lives in §§2–7. The dependency order is forced:
  §2 (lattice counting) needs no o-minimality; §5 (Hausdorff measure and rectifiability)
  and §6 (the `O_n(ℝ)` sup) need §3's stratification; §7 assembles. The main theorem is
  the last line of the last file.

## 2. What changed: TauCeti is at our pin, and has the ingredients we thought were missing

Checked today, 2026-12-04, by reading `TauCetiProject/TauCeti`'s tree and source on `main`
(not by building it — see §6). Two facts:

- TauCeti `main` is Lean `v4.37.0-rc1`, Mathlib `9a422c5b`; this repository is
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

## 6. What I did not verify

- I did not build TauCeti. Every statement in §2's table is read off its source at `main`, and
  its "no sorries" claim is grep plus its own `lakefile.toml` CI policy, not a local
  `#print axioms`.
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

## 7. What I would start on

S0 as a background job (it is mostly waiting), and S1 in the same working session, because S1
needs no decision and unblocks review of every later step.
