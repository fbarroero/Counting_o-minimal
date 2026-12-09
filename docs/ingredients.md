# Ingredients of Barroero–Widmer, *Counting Lattice Points and O-Minimal Structures* (IMRN 2014)

Formalization audit: what already exists in Lean 4, and what is missing.

Provenance. Web search was done for each ingredient separately. The "Mathlib" verdicts in §1.1
were verified by `#check` / `rg` against the read-only Mathlib `4.33.1` at `/opt/mathlib` on
this VM, not from memory — so §1.1 records **4.33.1**, not this repository's pin. The verdicts
about this repository (§5) come from an actual build at the pin.

> **Status (2026-12-07).** At Lean/Mathlib `v4.37.0-rc2`, `lake build` succeeds and `#print
> axioms` on every theorem that is supposed to be clean reports only `propext, Classical.choice,
> Quot.sound`. Three things are proved: Davenport's theorem (§3 item 3) in
> `CountingOMinimal/Davenport/`; **all of §2**, including Minkowski's second theorem with its
> sharp constant and Cassels' Lemma 8, so that `Section2.lean` has no `sorry` and §2
> carries no `sorryAx`; and Lemma 4.1, unconditionally (`CountingOMinimal/Section4/Reduction.lean`
> with `Section3/CR/Main.lean`; the paper-literal statement is `CountingOMinimal/Section4.lean`).
> Beyond §2 the chain assumes the conclusion of **Proposition 6.1** (`L61`) and nothing else.
> The remaining 40 statements of the paper (§§3, 5, 6, 7 and Theorem 1.3 — §3's cell decomposition
> included) exist as declarations with `sorry` proofs in `CountingOMinimal/`, kept out of the root
> module's import cone. Evidence: §5.

Status legend

| mark | meaning |
|---|---|
| ✅ | checked and usable: in Mathlib at its pin, or proved in this repository |
| 🟡 | exists in a third-party Lean repo, at a **different** Lean/Mathlib pin; usable after a port or a pin change |
| ⚠️ | exists but is partially `sorry`-ed / not suitable for a clean `#print axioms` audit |
| ❌ | nothing found anywhere; must be built |

---

## 1. What we can build on

### 1.1 Mathlib (Lean 4.33.1, this VM)

Verified present and directly relevant:

- Hausdorff measure and dimension: `MeasureTheory.Measure.hausdorffMeasure` (`μH[d]`,
  Carathéodory construction with `Metric.ediam`), `hausdorffMeasure_apply`, `dimH`.
- Lipschitz/Hölder control of Hausdorff measure:
  `LipschitzOnWith.hausdorffMeasure_image_le`, `LipschitzWith.hausdorffMeasure_image_le`,
  `HolderOnWith.hausdorffMeasure_image_le`, `AntilipschitzWith.hausdorffMeasure_preimage_le`.
- Euclidean (normalized) Hausdorff measure: `MeasureTheory.Measure.euclideanHausdorffMeasure`
  (`μHE[d]`), `isAddHaarMeasure_euclideanHausdorffMeasure`.
- Linear-map measure scaling: `MeasureTheory.Measure.addHaar_image_linearMap`
  (`μ (f '' s) = |det f| * μ s`), `map_linearMap_addHaar_eq_smul_addHaar`,
  `addHaar_preimage_linearMap`, `OrthonormalBasis.volume_parallelepiped`.
- `k`-dimensional Jacobian for maps between inner product spaces of different dimension:
  `LinearMap.normDet`, with `normDet_sq_eq_det_gram`, `normDet_comp`,
  `LinearIsometry.normDet_eq_one`. (This is recent: it does **not** exist at the Mathlib
  commits the o-minimal and lattice projects are pinned to — see §4.)
- Hadamard-type determinant bound: `Matrix.det_le` (`abv A.det ≤ n! * x^n` when all entries
  are `≤ x`). Constant is `n!` rather than `n^{n/2}`; harmless, since every constant in this
  paper is allowed to depend on `n`.
- Geometry of numbers: `MeasureTheory.exists_pair_mem_lattice_not_disjoint_vadd`
  (Blichfeldt), `MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure`
  (Minkowski's convex body theorem).
- Lattices and covolume: `ZLattice.covolume`, `ZLattice.covolume_eq_measure_fundamentalDomain`,
  `IsAddFundamentalDomain`, `ZLattice.covolume_eq_det`, plus the asymptotics
  `ZLattice.covolume.tendsto_card_le_div`; `Submodule ℤ E` with `IsZLattice ℝ L`.
- Volumes of balls: `EuclideanSpace.volume_ball`,
  `InnerProductSpace.volume_ball` (`= r^d * √π^d / Γ(d/2+1)`), i.e. `B_j` is available.
- `Matrix.orthogonalGroup` as a submonoid of `Matrix n n ℝ`.

### 1.2 `tonysf/lean-OMIN` — o-minimal geometry after Coste

<https://github.com/tonysf/lean-OMIN>, Lean `v4.30.0-rc1`, Mathlib `f8770bc8b0`.
Per its README (not independently audited here):

- Tarski–Seidenberg over ℝ in all dimensions, `IsSemialgebraic.prefixProjection`, sorry-free;
  a concrete semialgebraic o-minimal structure `OMinStructure.semialgebraic`;
  a general `OMinStructure` interface for an o-minimal expansion of the ordered field ℝ.
- Cell decomposition in all dimensions (`Chapter2/Chapter2Induction.lean`: uniform finiteness,
  cylindrical cell decomposition, piecewise continuity); cells and dimension.
- **Uniform bounds in definable families** (`Chapter3/CellFibers.lean`) — this is the paper's
  Corollary 3.13, the source of both the uniform Davenport constant (Lemma 4.1) and the
  uniform multiplicity bound `E_I` (Lemma 5.8).
- Definable choice / curve selection (`Chapter3`) — the paper's Proposition 3.14 (Skolem).
- Dimension of closures and remainders (`Chapter3/ClosureDimension.lean`) — the input to
  the paper's Lemma 5.3 (`dim bd A < n`).
- Triangulation of closed bounded definable sets (`Chapter4`) — see §3, item 4: this is the
  route around the Pila–Wilkie reparameterization lemma.
- Smooth cell decomposition, definable `fderiv`, tubular neighbourhoods (`Chapter6`).

This is the single most important find: without it, §3 of the paper is years of work.

### 1.3 `LeonardoSanBenitez/lattice-volume-interpolation-lean` — superseded by §1.4

<https://github.com/LeonardoSanBenitez/lattice-volume-interpolation-lean>, Lean `v4.31.0`,
Mathlib `fabf563a` — eight Mathlib releases behind this repository. Formalizes Freyer–Lucas,
*Interpolating between volume and lattice point enumerator with successive minima*. Per its
README it proves, among what it uses:

- **Minkowski's second theorem in both directions**, successive minima, van der Corput,
  Rogers–Shephard.
- It depends on `LeonardoSanBenitez/discrete-minkowski-lean` (Tointon's discrete analogue),
  which "supplies the successive minima, the gauge bridges and the upper half of Minkowski's
  second theorem".

Caveat: the item it calls *Davenport's inequality* is a lattice-polytope inequality, **not**
Davenport's 1951 "principle of Lipschitz" that this paper's Theorem 1.1 is. Do not confuse them.

**Superseded as a dependency (2026-12-04), then moot.** §1.4 has the same successive minima and
Minkowski's second theorem in both directions at Lean `v4.37.0-rc1`, one release candidate from
this repository's pin. But D1 took no third-party package at all (§1.4, "Not adopted"), so
lvi stays prior art: useful to read for the shape of the arguments, not something we can import.
Its own pin (`v4.31.0`, `fabf563a`) is eight releases back.

### 1.4 `TauCetiProject/TauCeti` — geometry of numbers, measure theory, semialgebraic dimension

<https://github.com/TauCetiProject/TauCeti>, `main` at
`63a91ecb510db982ce6fa91790b8b14cf480c8f4` (2026-12-04): Lean `v4.37.0-rc1`, Mathlib
`9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52` — the same pin as this repository while D1 was in
force between 2026-12-05 and its reversal (`v4.37.0-rc1` / `9a422c5b`). 57,663 `.lean` files under
`TauCeti/` (853 MB of source),
`platformIndependent = true` in its lakefile, and a CI axiom audit that rejects any axiom
outside the standard allowlist, so the files it builds are `sorry`-free by construction (I did
not run that audit myself). What it has, read off its source on `main`:

- `MeasureTheory/Group/GeometryOfNumbers/SuccessiveMinima.lean` (367 lines): `successiveMin`,
  monotonicity, `exists_linearIndependent_of_successiveMin_lt`, `exists_directional_basis`.
- `NumberTheory/GeometryOfNumbers/MinkowskiSecond.lean` (844): Minkowski's second theorem **both
  directions**, `two_pow_div_factorial_mul_covolume_le_prod_mul_measure` and
  `prod_mul_measure_le_two_pow_mul_covolume`.
- `NumberTheory/GeometryOfNumbers/{Covolume, BoundaryCount, LatticePointCount, SupNormMinima}`:
  the covolume API, boundary counts, lattice-point counts.
- `MeasureTheory/Function/AreaFormula/{Lipschitz, Multiplicity}` (289 + 985): the area formula
  with multiplicity, `lintegral_normDet_fderiv_mul_eq_lintegral_tsum` (i.e. `∫_A J = ∫ N` over
  the fibres of the projection), Lipschitz and locally-Lipschitz versions,
  `exists_bilipschitz_cover`. This is the engine of the paper's Lemma 5.1 and Theorem 5.7.
- `Geometry/MeasureTheory/Rectifiable/AreaFormula.lean` (244) and
  `MeasureTheory/Function/Coarea/*`: tangential Jacobian over `μHE[k]`, image formula, fibre
  integrals — the shape of Proposition 5.6.
- `ModelTheory/OMinimal/{Basic, Topology}` (540): `OMinimalStructure` with
  `Definable n : Set (Fin n → R)` and the set-algebra lemmas.
- `Geometry/RealAlgebraic/Semialgebraic/*`, including `Dimension/Basic`, `Dimension/Closure`,
  `Dimension/{Fiber, Projection, Product, Strata, Stack}` and `Semialgebraic/OMinimal.lean`:
  semialgebraic sets, dimension, closure — and, to judge by the file name, the o-minimal
  instance for the semialgebraic sets, which the semialgebraic-first route of §4 needs.

It has **no** cell decomposition, no triangulation, no Pila–Wilkie, no `Definable`
family/pushforward API (grepped: `CellDecomp` 0 files, `PilaWilkie` 0, `Definab` 0). So §3's
item 4 and Corollary 3.11 are still ours, and lean-OMIN (§1.2) stays the only source for them.
PR #12942 is where the successive-minima work landed; the repository now contains far more than
that PR.

**Not adopted.** TauCeti was read, and the S0 probe measured it ([pin-probe.md](pin-probe.md)),
but the author declined the dependency (D1 in [plan.md](plan.md) §5a): this project takes no
third-party package beyond Mathlib. The consequences were that Minkowski's second theorem and
Cassels' Lemma 8 had to be proved **in this repository** rather than imported — both now are —
and that §2's Lemma 2.4 carries Minkowski II as the named hypothesis `hMin` instead of citing a
library, which is kept because it is how the paper uses it. TauCeti's *argument* for the sharp
constant was read and re-formalised here (`Section2/FoldingCore.lean`,
`Section2/AdaptedBasis.lean`); none of its code is used. §1.3 and §1.5 are prior art we keep on
file, not dependencies either.

### 1.5 `ZhengyangZhang06/gmt-formalize` + pinned package `simongmt` — fallback only

Lean 4 formalization of Simon's *Introduction to Geometric Measure Theory*, one chapter per
problem, on Mathlib `25730c7c` (v4.35.0-rc3). It was superseded as the source of the area
formula by §1.4's `AreaFormula/Multiplicity` (one release candidate away instead of three, and
`normDet` — which `simongmt`'s pin lacks — is available); with D1 declining TauCeti as well, it
is prior art and a fallback, and its definitions are still the clearest thing to read.

- Available and usable: Ch. 2 Lipschitz material (`hausdorffMeasure_image_le_of_lipschitzOn`,
  near-optimal `δ`-covers), **Lipschitz area formula in fiber-sum form**
  (`weighted_area_formula_lipschitz_fiberSum`, `weighted_area_formula_lipschitz_injOn`,
  `area_image_compl_regularSet_eq_zero`), `normDet` chain rules, countably-rectifiable
  definitions and some lemmas (`countablyRectifiable_iUnion`, `_of_measure_zero`, ...).
- ⚠️ The Chapter 3 headline contract (`AreaFormula`, `CoareaFormula`, ... ,
  `RectifiabilityTheoremForSets`) is stated as a conjunction proved by `sorry`, and individual
  children are separate issues. Treat it as a source of definitions and of the
  Euclidean-domain area formula only; do not import its headline theorems.

### 1.6 `facebookresearch/atlas-lean` PR #11845

Greedy successive minima and the weak form of Minkowski's second theorem for `ℤ^g`
(unmerged PR). Redundant with §1.3.

### 1.7 Searched for, and did **not** find

- Any formalization of Barroero–Widmer, or of any lattice-point-counting-vs-volume theorem
  with Davenport's hypotheses, in Lean, Coq, Isabelle or HOL.
- Any formalization of the Pila–Wilkie reparameterization lemma (Thm 3.10) or of the
  Yomdin–Gromov algebraic lemma.
- Any formalization of the Federer projection/area inequality 3.2.27 (Thm 5.7) *as stated*.
  The multiplicity area formula it rests on does now exist, in TauCeti (§1.4).
- Mathlib content on o-minimal structures, semialgebraic sets, cells, rectifiability, coarea.
  (No file in Mathlib mentions `semialgebraic`, `o-minimal`, `rectifiab*` or `coarea`.)

---

## 2. Ingredient-by-ingredient status

Line numbers are the paper's; `§` are its sections.

| Paper item | What it is | Status | Where |
|---|---|---|---|
| Def 1.2 | o-minimal structure `(S_n)` | 🟡 | lean-OMIN `OMinStructure` |
| §1, after 1.2 | `S` contains the semialgebraic sets | 🟡 | lean-OMIN `OMinStructure.semialgebraic` + Tarski–Seidenberg |
| Def (fibers) | definable family `Z ⊆ ℝ^{m+n}`, `Z_T` | 🟡 | lean-OMIN definability API |
| §1 | successive minima `λ_i` w.r.t. the unit ball | ✅ | ours (`Basic.lean` `successiveMin`, `lambdaProd`) with the elementary theory in `Section2/Foundation.lean`: `successiveMin_pos`, `lambdaProd_pos`, monotonicity; Minkowski's second theorem on top of them is item 9 below and is proved |
| §1 | `det Λ`, `Λ` a lattice in `ℝ^n` | ✅ | `ZLattice.covolume`, `IsZLattice` |
| §1 | `V_j(Z_T)`: sum of `j`-volumes of coordinate projections | ✅ | `Basic.lean` `V`, `V'`, `volDI`, with the bookkeeping in `Section2/Foundation.lean` (`V_eq_sum_coordProjection`) |
| Lemma 3.1 | closure properties of definable sets | 🟡 | lean-OMIN ch. 1 |
| Thm 3.6 | cell decomposition | 🟡 | lean-OMIN `Chapter2` |
| Def 3.7, Lemma 3.8 | cells, dimension, invariance of dimension | 🟡 | lean-OMIN `Chapter3` |
| **Thm 3.10** | **Pila–Wilkie `p`-parameterization** | ❌ | nothing anywhere |
| **Cor 3.11** | Lipschitz parameterization of a bounded definable set | ❌ | derivable from lean-OMIN triangulation, see §3 item 4 |
| Prop 3.12, **Cor 3.13** | fibers of a decomposition are cells; uniform bound `M_S` on cells/components in fibers | 🟡 | lean-OMIN `Chapter3/CellFibers.lean` |
| Prop 3.14 | definable Skolem functions ("definable choice") | 🟡 | lean-OMIN `Chapter3` |
| Lemma 3.15 | `{(T,x) : x ∈ int/cl/bd(Z_T)}` definable | ❌ | closure part in lean-OMIN; packaging missing, small |
| **Thm 1.1** | **Davenport's counting theorem** | ✅ | this repository: `Davenport.abs_latticeCount_sub_volume_le` (three variants), `…_of_convex`; see §5 |
| Lemma 2.1 | transport to `ℤ^n` via `Ψ` | ✅ | proved (`4ac4b04`): `Statement.lemma_2_1`, axiom-free, character-identical to the paper with no extra hypothesis |
| Cassels Lemma 8 | lattice basis with `\|v_i\| ≤ i·λ_i` | ✅ | proved in house, three independent proofs (`Section2/Cassels*.lean`); `Statement.exists_cassels_basis` is a theorem |
| Minkowski 2nd thm | `det Λ_I ≥ (B_j/2^j)·λ_1···λ_j` | ✅ | proved **two-sided for an arbitrary convex body**: `2^n/n!·det Λ ≤ (λ_0⋯λ_{n-1})·vol K ≤ 2^n·det Λ` (`Section2/MinkowskiSecondBoth.lean`, from `MinkowskiSecondUpper` by Davenport's folding argument and `MinkowskiSecondLower` by the weighted cross-polytope). The ball case is `Section2/MinkowskiSharp.lean`, a corollary |
| Lemma 2.2 | Thunder: `V_j(Ψ(D)) ≤ Σ_I (2^j/B_j)·Vol_j(D_I)/(λ_1···λ_j)` | ✅ | proved with the paper's constant (`Statement.lemma_2_2`, from `MinkowskiSharp`); `Section2/Lemma22Reduction.lean` machine-checks that it is *equivalent* to the sharp Minkowski bound, so the constant was never avoidable |
| Lemma 2.4 | `Vol_j(D_I) ≤ c(n,j)·V'_j(D)` | ✅ | proved (`b1b7b1a`): `lemma_2_4_proof`, axiom-free, with `hMin` (Minkowski II) as its only hypothesis and `c = n!·n^n·N₀` |
| Def 2.3 | `V'_j(D)`: sup over *all* `j`-subspaces | ✅ | defined in `Basic.lean` as `V'` |
| Def 4 (Davenport const.), **Lemma 4.1** | uniform Davenport constant `M_Z` | ✅ | proved (`b1b7b1a`): `lemma_4_1_proof` axiom-free with two §3 statements as hypotheses; `lemma_4_1_of_section3` is the paper's lemma, and carries `sorryAx` through those two |
| Lemma 5.1 | `H^j` under endomorphisms, projections, `O_n(ℝ)` | ✅ | `hausdorffMeasure_image_le`, `normDet`, isometry invariance — verified at Mathlib `4.33.1` (§1.1), not re-`#check`ed at the pin |
| §5, before 5.2 | `H^n` = Lebesgue measure on `ℝ^n` | ⚠️ | `μHE[n]` is by construction `c • volume` with `c > 0`; the explicit value of `c` is a `proof_wanted` in Mathlib. Every use in this paper is up to constants, so this is harmless — but it must be stated, not silently assumed |
| **Prop 5.2** | o-minimal dim = Hausdorff dim; `H^d(A) < ∞`; `H^j(A) = 0` for `j > d` | ❌ | needs Cor 3.11 |
| **Lemma 5.3** | `Vol(bd A) = 0`, `Vol(int A) = Vol(A) = Vol(cl A)` | ❌ | needs `dim bd A < n` (lean-OMIN) + Prop 5.2 |
| Lemma 5.4 | `V_j(cl Z_T) = V_j(Z_T)` | ❌ | consequence of 5.3, small |
| Def 5.5, **Prop 5.6** | `j`-rectifiability, `(H^j,j)`-rectifiability of bounded definable sets | 🟡 | definitions and the area formula in TauCeti `Rectifiable/AreaFormula` at rc1; the definable ⇒ Lipschitz-parametrized direction is ours (Cor 3.11) |
| **Thm 5.7** | Federer 3.2.27: `(Σ_I a_I²)^{1/2} ≤ H^j(A) ≤ Σ_I a_I`, `a_I = ∫ N(π_I\|A,y) dy` | 🟡 | TauCeti `AreaFormula/Multiplicity` at rc1 (`lintegral_normDet_fderiv_mul_eq_lintegral_tsum`); the projection inequality itself is a corollary to assemble |
| **Lemma 5.8** | `H^j(S_a) ≤ Σ_I E_I·Vol_j(π_I(S_a))` | ❌ | Thm 5.7 + Cor 3.13 |
| §6 | `O_n(ℝ) ⊂ ℝ^{n²}` is compact and semialgebraic; `(φ,x) ↦ φ x` definable | ❌ | `Matrix.orthogonalGroup` is there, compactness lemma is not; small |
| **Lemma 6.2** | definable section of `{(φ,T,y) : y ∈ φ(Z_T)}` with `dim ≤ j` and `V'_j ≤ sup_φ H^j` | ❌ | definite Skolem (3.14) + dimension bookkeeping, large |
| **Prop 6.1** | `V'_j(cl Z_T) ≤ B_Z·V_j(Z_T)` | ❌ | the paper's core; Lemma 6.2 + 5.8 |
| §7 | the reduction `Z_T → cl(Z_T)`, `bd(Z_T)` and the final assembly | ❌ | statements only, `Section7.lean` |
| **Thm 1.3** | the main theorem | ❌ | statements only, `Theorem13.lean`. The **conditional** form is done: `section2_mainSum_bound` gives the paper's error term and quantifier order for a compact `D` and any lattice, assuming the three numbered lemmas of §2, Cassels and Prop 6.1 |

---

## 3. The missing ingredients

Fourteen items. Sizes are rough Lean line counts for the finished proof, assuming the
foundations from §1 are imported and compile.

### Tier 0 — engineering, blocking, no mathematical content

1. **One pin.** This repository is on Lean `v4.37.0-rc1`/Mathlib `9a422c5b` and is built (§5),
   with a queued return to `v4.37.0-rc2` (§4). **There are no third-party dependencies** (D1),
   so the only pin that matters is ours plus the one for §3's o-minimal content, still at
   lean-OMIN's `v4.30.0-rc1`. A Lean project has exactly one Mathlib. **S** (days, not weeks).

2. **Definitional glue.** lean-OMIN's `OMinStructure`/definability predicates vs the paper's
   set-theoretic `(S_n)` as in Def 1.2, including `S` containing the semialgebraic sets. The
   paper-literal interface now exists in `Basic.lean` (`OMinStructure` with
   `Definable`, `IsDefinableFamily`, `fiber`, `dim`, and the paper's `IsPParameterization`);
   what remains is an **instance bridge** to lean-OMIN, to be written only when §3 actually
   cites it. **M**

### Tier 1 — genuine gaps, no prior art

3. ~~**Davenport's theorem (Thm 1.1).**~~ **Done**, in this repository:
   `Davenport.abs_latticeCount_sub_volume_le` and two variants, plus the convex case, in
   `CountingOMinimal/Davenport/{Defs,OneDim,Mixed,Main,Convex}.lean` (build and axiom sets in
   §5 below). The statement matches the paper's Theorem 1.1 with `IsCompact R` for compactness,
   `Conditions h R` for Davenport's conditions (1) and (2), merged into the single field `line`,
   `latticeCount R` for `|Z_T ∩ ℤ^n|`, `volume.real R` for `Vol`, and `projVolume R m` for
   `V_m`; the paper's `V_0 = 1` convention is the variant `abs_latticeCount_sub_volume_le'`.
   Lemma 2.1 — the transport to an arbitrary lattice — is also proved, axiom-free (`4ac4b04`).

4. **Pila–Wilkie `p`-parameterization (Thm 3.10).** Nothing anywhere; the Yomdin–Gromov
   algebraic lemma is a hard chapter of real algebraic geometry. **XL** if taken head-on.
   *Mitigation, and I recommend it:* the paper uses Thm 3.10 only through Corollary 3.11
   (finitely many Lipschitz maps `(0,1)^d → S` covering a bounded definable `S`). For bounded
   definable sets that is a consequence of **triangulation**, which lean-OMIN Chapter 4
   provides: each simplex is the image of the standard simplex under an affine — hence
   Lipschitz — map. So Cor 3.11 is reachable without Pila–Wilkie. Keep Thm 3.10 as an
   explicitly named hypothesis for the fully general statement, and discharge it for
   the definable/triangulable case. **M** on this route

5. **`dim = dim_H` for definable sets (Prop 5.2).** Both halves need work: o-minimal dimension
   is a cell invariant in lean-OMIN, Hausdorff dimension is `dimH` in Mathlib, and the bridge
   (`dim_H ≤ dim` from Lipschitz images, `dim ≤ dim_H` from a definable set of dimension `d`
   having `H^d > 0`) is not in either library. Also `H^d(A) < ∞`, which is the easy half.
   **M**

6. **Rectifiability of definable sets (Prop 5.6) and Federer 3.2.27 (Thm 5.7).** The
   multiplicity/coarea inequality is the technical heart of §5. TauCeti's
   `AreaFormula/Multiplicity` (985 lines) proves it in the `∫ J = ∫ N`-over-fibres form at rc1,
   and `simongmt` has the Euclidean-domain version — but neither is a dependency, so the
   inequality is **ours to build in Lean from Mathlib**, alongside the chart-level use after
   Cor 3.11 and the countable-cover/integrability bookkeeping. This is the largest single
   increase in cost caused by D1, and it should be re-estimated before S3 is scheduled. **XL**
   on the in-house route.

7. **`Vol(bd A) = 0` and its consequences (Lemma 5.3, 5.4).** Needs Prop 5.2 plus the fact that
   `H^n`-null sets are Lebesgue-null; the constants in `μHE[n] = c • volume` must be carried
   explicitly once. **M**

8. **The core geometric inequality (Prop 6.1, Lemma 6.2).** The paper's own contribution and
   the place where the uniformity in `φ ∈ O_n(ℝ)` lives: a definable Skolem section of the
   family, `dim ≤ j`, `H^j` comparison, then the `E_I` from Lemma 5.8. Nothing reusable;
   and the `sup` over the orthogonal group must be handled as a sup over a definable family,
   not by choosing `φ` externally. **L–XL**

9. ~~**Successive minima and Minkowski's second theorem.**~~ **Done.** Successive minima and
    their elementary properties are in `Basic.lean` and `Section2/Foundation.lean`
    (`successiveMin`, `lambdaProd`, positivity from a Lebesgue number). **Minkowski's second
    theorem is proved with the sharp constant** — `Section2/MinkowskiSharp.lean`, by Davenport's
    folding argument ported from TauCeti (`Section2/FoldingCore.lean` for the `ℤⁿ` coordinate
    form, `Section2/AdaptedBasis.lean` for the `ℤ`-basis adapted to the successive-minima flag) —
    and two-sided for a general convex body in `Section2/MinkowskiSecondUpper.lean` /
    `Section2/MinkowskiSecondLower.lean`. The crude rounding-induction proof was retired: every
    statement it produced was an unspecified `∃ N₀`, hence a corollary (plan.md §5q).
    **Cassels' Lemma 8** (`|v_i| ≤ i·λ_i`) is proved three times over. Neither is assumed
    anywhere: `lemma_2_2`, `lemma_2_4` and `exists_cassels_basis` in `Section2.lean`
    are theorems, and §2 carries no `sorryAx`.

10. ~~**Thunder's Lemmas 2.2 and 2.4 with explicit constants.**~~ **Done.** Lemma 2.4 is proved
    (`lemma_2_4_proof`, axiom-free, `c = n!·n^n·N₀`), including the analytic estimate
    `‖φ^{-1}‖ ≤ j·n!·2^n/B_n` and the Hadamard step via `Matrix.det_le`. Lemma 2.2 is proved with
    the paper's constant `2^j/B_j` as `Statement.lemma_2_2`, from the sharp Minkowski bound;
    `Section2/Lemma22Reduction.lean` machine-checks that the two are *equivalent*, so the constant
    was never avoidable. The cases `j ≤ 4` / `n ≤ 5` that a sharpened `(6/5)^(n(n-1)/2)`
    rounding reached are subsumed by the general theorem, and the measurement that even the
    optimal `2/√3` reaches only `j ≤ 8` is the reason the rounding route was abandoned rather than
    improved.

11. ~~**Uniform Davenport constant (Lemma 4.1).**~~ **Done** (`Section4.lean`, 1014 lines,
    `lemma_4_1_proof`, axiom-free): the line-section family `B_{I,(i₀)}` is built over
    `ℝ^{n²} × ℝ^m × ℝ` — i.e. over *all* endomorphisms, not just orthogonal ones — with
    `definable_lineFam`/`definable_finalSet`, and Cor 3.13 is applied uniformly in `Ψ`. What
    the axiom-clean version still takes as hypotheses are exactly Lemma 3.1(iv) (definability is
    invariant under permutation) and the component clause of Cor 3.13; `lemma_4_1_of_section3`
    discharges them from the `sorry`-ed statement layer and therefore carries `sorryAx`.

12. **Bookkeeping that is easy to underestimate:**
    - ~~`V_j` on coordinate subspaces: indexing `j`-subsets, transporting `Vol_j` to
      `ℝ^I`, and `Vol_j(π_I(D))` as `μHE[j]` of a set in an affine subspace~~ — **done** in
      `Section2/Foundation.lean` (`restrict_image_equivFun`, `V_eq_sum_coordProjection`,
      `volDI_nonneg`) (**S–M**);
    - `|Λ ∩ Z_T|` finite for bounded `Z_T` (discreteness; Mathlib has no packaged lemma) (**S**);
    - definability of `int`/`cl`/`bd` fibers (Lemma 3.15) (**S**);
    - `O_n(ℝ)` compact in `ℝ^{n²}` (no Mathlib lemma; closed + bounded) (**S**);
    - definability of `{(φ,T,x) : φ ∈ O_n, x ∈ φ(Z_T)}`, i.e. pushforward of a definable family
      by the tautological action of `O_n` — the paper uses this silently in (4.1) and Lemma 6.2 (**M**).

### Tier 2 — statement design (decisions, not proofs)

13. **"a constant `c_Z` depending only on the family `Z`"** must be `∃ c ≥ 0, ∀ T, …` — uniform
    in `T`, not `∀ T, ∃ c`. Same for `B_Z` in Prop 6.1 and for `M_Z`/`E_I`. Getting this wrong
    would make the theorem trivially true and formally uninteresting.

14. **Scope of the theorem.** Full generality is "any o-minimal expansion of `ℝ` containing the
    semialgebraic sets"; a semialgebraic-only version is strictly weaker but removes item 4
    entirely and is provable with what lean-OMIN already has. Recommend: state the general
    theorem with the reparameterization lemma as an explicit hypothesis, and ship the
    unconditional semialgebraic theorem first (see §4).

---

## 4. Route, and the pin decision

### The pin decision — settled, then reopened once

A Lean project has one Mathlib. The history, in order, because the present pin is not the
obvious one:

1. **`v4.37.0-rc2` / Mathlib `0c200c9b`** is where Davenport's theorem was developed.
2. **On 2026-12-05 the repository moved to `v4.37.0-rc1` / Mathlib `9a422c5b`** (`02e8833`),
   TauCeti's own pin, so that TauCeti could be a dependency instead of a port. S0
   ([pin-probe.md](pin-probe.md)) had measured the two options: TauCeti's 13 relevant modules
   build 13/13 with 0 errors at rc1, and 6/13 at rc2, where 12 files of TauCeti's tree break.
   The rollback itself cost 33 s for the cache, 8 s for the root build, and left Davenport's
   axiom sets unchanged.
3. **Then D1 was reversed by the author: no TauCeti, and back to `v4.37.0-rc2`.** The move to
   rc1 existed *only* so TauCeti could be a dependency; without it the newer release candidate
   is the right pin, and it is the one Davenport was written against. The repin is **queued
   until two in-house runs (Minkowski's second theorem, Cassels' Lemma 8) finish**, because
   their compile checks run against this repository's manifest (plan.md §5a).

**So the tree is at `v4.37.0-rc1` today** — `lean-toolchain`, `lakefile.toml` and
`lake-manifest.json` agree, and everything in §5 was verified there — **and will move back to
`v4.37.0-rc2`** when the two runs land. Consequences of the decision, which are now the real
content of this section:

- No third-party dependency at all: the geometry of numbers (§1.3, §1.4) and the whole
  measure-theoretic half (§1.5) are ours to prove, in stages, against Mathlib.
- §1.2's lean-OMIN stays the only source for §3's o-minimal content, and it is now also the only
  *pin* risk left: `v4.30.0-rc1` is seven releases behind. The mitigations are unchanged — a
  forward port of the two or three files §3 needs, or a semialgebraic stratification built on
  Mathlib's dimension theory (D3: semialgebraic first).
- The o-minimal interface is stated paper-literally in `Basic.lean` (`OMinStructure`,
  `IsDefinableFamily`, `fiber`, `dim`, `IsPParameterization`), so no statement file depends on
  which library eventually supplies §3.

`normDet` is a convenience (the `j`-dimensional Jacobian) rather than something §5 needs: the
paper's `V_j` is defined through *coordinate* projections, whose Jacobians are ordinary
determinants of `j × j` minors after identifying the coordinate subspace with `ℝ^j`. It is
present at both of our candidate pins; what the older third-party pins lack (`LinearMap.normDet`
is 404 at lean-OMIN's `f8770bc8` and at lvi's `fabf563a7c`) no longer matters, since neither is
a dependency.

What we would *not* do is drop Davenport back to `v4.30.0-rc1`: it is the work that exists, it
is checked, and 4.30 predates several Mathlib measure-theory conveniences used in it.

### Phases

Status as of 2026-12-07; the finer-grained S-labels are in [plan.md](plan.md).

- **P0 — statements first. DONE.** The top level of `CountingOMinimal/` — nine files, the
  paper-literal interface, every numbered statement of the paper, `sorry`-ed where unproved,
  kept out of the root module's import cone.
- **P1 — Theorem 1.3 conditional on Davenport. DONE for §2 and §4; OPEN for §6–§7.** The
  counting framework, `V_j`/`V'_j`, the `Ψ` transport and the numerical chain are proved
  (`section2_mainSum_bound`); the geometric inequality (Prop 6.1, Lemma 6.2) and §7's assembly
  are statements only.
- **P2 — Davenport's theorem (Thm 1.1). DONE.** See `CountingOMinimal/Davenport/`.
- **P3 — semialgebraic case, unconditional.** lean-OMIN supplies §3; triangulation supplies
  Cor 3.11; then Prop 5.2, 5.6, Thm 5.7, Lemmas 5.3/5.4/5.8, Prop 6.1, and Theorem 1.3 for
  semialgebraic families. This is the first release I would publish. **Not started**, and larger
  than it looked before D1: with no third-party dependency, Thm 5.7's area formula is in-house
  work (§3 item 6).
- **P4 — abstract o-minimal structure.** Either port Pila–Wilkie, or state the general theorem
  with the reparameterization lemma as a hypothesis (documented as such in the README).
- **P5 — applications.** The paper's own example (algebraic integers of bounded Weil height)
  is optional and belongs in a separate file, not in the library.

Every phase should end with `#print axioms` on the theorems it claims, reporting only
`propext, Classical.choice, Quot.sound`. There is no CI in this repository (`D4`), so that is a
local check, not an automated one.

---

## 5. Verification log — this repository, at `v4.37.0-rc1`

What has actually been run, as opposed to read off a README.

- **Build.** `lake build` succeeds: `Build completed successfully (18761 jobs)` — one library,
  every module under `CountingOMinimal/`, measured 2026-12-08 after the §2 reorganisation (plan.md
  §5q). `lake build CountingOMinimal` is `5303` jobs: that is Davenport's import cone, which is
  what `import CountingOMinimal` gives; the rest of the tree costs the remainder of Mathlib.
  Mathlib is `9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52`, matching `lean-toolchain`
  (`v4.37.0-rc1`), `lakefile.toml` and `lake-manifest.json`. Incremental rebuilds are seconds,
  so re-checking costs nothing. Toolchains are cached in `.scratch/` (gitignored): rc1 at
  `.scratch/s0/tc1/bin`, rc2 at `.scratch/verify/toolchain/bin` — use the one that matches
  `lean-toolchain`, or `lake` will try to rebuild the dependencies from source.
- **Axioms.** `CountingOMinimal/Davenport/Convex.lean` ends with `#print axioms` on
  `abs_latticeCount_sub_volume_le`, `abs_latticeCount_sub_volume_le'`,
  `abs_latticeCount_sub_volume_le_sum_finset` and `abs_latticeCount_sub_volume_le_of_convex`;
  each reports `[propext, Classical.choice, Quot.sound]`. No `sorryAx`: Davenport's theorem is
  genuinely proved, and a later note calling it `sorry`-ed is simply wrong.
- **Axioms, §2 and §4** (checked 2026-12-06 with one `#print axioms` each, importing both
  libraries):

  | theorem | axioms |
  |---|---|
  | `Statement.lemma_2_1` | `[propext, Classical.choice, Quot.sound]` |
  | `Statement.lemma_2_4_proof` | `[propext, Classical.choice, Quot.sound]` |
  | `Statement.section2_mainSum_bound` | `[propext, Classical.choice, Quot.sound]` |
  | `Statement.section2_mainSum_bound_of_cassels` | `[propext, Classical.choice, Quot.sound]` |
  | `lemma_4_1_proof` | `[propext, Classical.choice, Quot.sound]` |
  | `Statement.section2_mainSum_bound_of_section2` | `[propext, Classical.choice, Quot.sound]` |
  | `lemma_4_1_of_section3` | `[propext, sorryAx, Classical.choice, Quot.sound]` |

  The first six are the §2 and §4 entries; `section2_mainSum_bound_of_section2` used to report
  `sorryAx` and no longer does, because the three statements of §2 it discharges are theorems
  now (`lemma_2_2` was the last). `lemma_4_1_of_section3` is deliberate: it discharges the two
  §3 statements it needs from `Section3.lean`, where they are still `sorry`-ed, so its
  `sorryAx` is a pointer to exactly those two — not a proof that slipped. §2's honest frontier is
  therefore a single named hypothesis left, Prop 6.1's conclusion (`L61`), and the hypothesis
  shapes `hMin`/`hCassels` kept because the paper states them.
- **Statement fidelity**, audited line by line against paper Theorem 1.1: `Conditions.line` is
  the single field: for every finite set `S` of coordinates — proper or all of them — and every
  `i ∈ S`, the section of the projection `S.restrict '' R` along `i` is a union of at most `h`
  intervals. Sections are `lineSection E i x = {t | ∃ y ∈ E, y i = t ∧ ∀ j ≠ i, y j = x j}`,
  which `lineSection_eq_setOf_update` identifies with the earlier `{t | update x i t ∈ E}`, so
  the audit below carries over; `Conditions.line_univ` recovers condition (1),
  `Conditions.proj_line` recovers (2) over *proper* coordinate subspaces, and `Conditions.of_line_proj_line` derives the single field
  from the paper's pair; `Conditions.iff_pair` states the equivalence in one line, so the merge is
  provably neither weaker nor stronger than Davenport's hypotheses. The merge was also checked
  against the *pre-merge two-field structure, copied verbatim* (an audit file from the swarm that
  produced the refactor, not part of the library): `Conditions h R ↔ (old line ∧ old proj_line)`,
  built from the three lemmas above, elaborates with the standard axioms only;
  `Σ_{m<n} h^{n-m}·projVolume R m` is `Σ_{j=0}^{n-1} h^{n-j} V_j`, with
  `projVolume R m = ∑ s ∈ Finset.powersetCard m Finset.univ, volume.real (s.restrict '' R)`;
  `latticeCount R = |R ∩ ℤ^n|`, `volume.real R = Vol(R)`, compactness is `IsCompact R`; the
  paper's convention `V_0 = 1` is carried by the separate variant `…_le'`. Do not redo this
  audit from scratch.

- **Foreign pins: read, and now being probed.** The §1.3–§1.5 claims are read off the sources
  named there; no `#print axioms` was run in those repositories. What *has* been run here: a
  shallow clone of TauCeti at `63a91ec`, checked out under our `v4.37.0-rc2` toolchain with our
  built Mathlib `0c200c9b` reused as `.lake/packages`, builds
  `TauCeti.ModelTheory.OMinimal.Basic` (1792 Lake jobs, the Mathlib imports all cache hits) in
  about two seconds. That is one module, not the cone the paper needs. The **S0 probe**
  ([pin-probe.md](pin-probe.md), raw logs in `.scratch/s0/`) has now built the thirteen modules
  §1.4 and §2 name at both pins: **13/13 with 0 errors** at TauCeti's own `v4.37.0-rc1`, in
  479 s and 11.2 GB; **6/13** at our `v4.37.0-rc2`, where **12 files** of TauCeti's tree break
  (two on the rc1→rc2 structure syntax, one on duplicate declarations, four only on
  deprecations-as-errors, five on real tactic breakage). So depending on TauCeti at our pin
  needs a patched copy; moving this repository to `v4.37.0-rc1` does not. D1 is the author's
  call — **and was made: no TauCeti** (see §4 and plan.md §5a), so those numbers now stand as
  the record of a road not taken rather than as a pending decision. The probe itself is
  [pin-probe.md](pin-probe.md).

### Layout: one library, and where the `sorry`s are

- `CountingOMinimal` is the only library, with glob `CountingOMinimal.*`, so `lake build` compiles
  every module under `CountingOMinimal/` — no module can sit outside the build graph.
- The root module `CountingOMinimal.lean` imports the five `Davenport/` modules and nothing else.
  Its axiom audit is meant to stay clean, so **no statement file is imported there** and `sorryAx`
  never enters the import cone of `import CountingOMinimal`.
- The paper's statements are the top-level files — `Basic`, `Section2`, `Section3`, `Section4`,
  `Section5Sets`, `Section5Area`, `Section6`, `Section7`, `Theorem13` — holding the paper-literal
  interface (`Space`, `Lattice`, `successiveMin`, `V`, `V'`, `mainSum`, `OMinStructure`,
  `fiber`, `IsPParameterization`) and every numbered statement of the paper, `sorry`-ed where
  unproved. Their proofs are in the matching directories (`Section2/`, `Section3/`, `Section4/`).
- §2 and §4 are the sections whose statements are proved, and their statement files
  (`Section2.lean`, `Section4.lean`) import the proofs rather than the other way round.

The 40 remaining `sorry`s, by file, counted from the build's `sorry` warnings at the
reorganization commit:

| file | `sorry`s | what is still open |
|---|---|---|
| `Section2.lean` | 0 | — §2 is complete |
| `Section3.lean` | 22 | the whole o-minimal chapter: Lemma 3.1 (i–vi), 3.4, Thm 3.6, Lemma 3.8 (i–iv), Thm 3.10, Cor 3.11, Prop 3.12 (×2), Cor 3.13 (×2), Prop 3.14 (×2), Lemma 3.15 |
| `Section4.lean` | 0 | — Lemma 4.1 is proved (`Section4/Reduction.lean`, `Section3/CR/Main.lean`) |
| `Section5Sets.lean` | 5 | Lemma 5.1, Prop 5.2, Lemmas 5.3, 5.4, Prop 5.6 |
| `Section5Area.lean` | 5 | `H_coord_subspace`, `H_card_eq_volume`, Thm 5.7, (5.2), Lemma 5.8 |
| `Section6.lean` | 4 | `orthogonalGroup_isDefinable`, `definableSet_6_2`, Lemma 6.2, Prop 6.1 |
| `Section7.lean` | 2 | `theorem_1_3_closed_fibres`, `theorem_1_3_of_closed_fibres` |
| `Theorem13.lean` | 2 | `theorem_1_3`, `theorem_1_3_ominimal` |

§2's proofs are nineteen files under `Section2/` (13 989 lines in all) plus
`Section4/Reduction.lean` (1017: the `ℝ^{n²}` line family, `definable_lineFam`,
`lemma_4_1_proof`). The spine:
`Foundation.lean` (435: `V_j` bookkeeping, covolume, successive minima,
`V_eq_sum_coordProjection`), `Lemma24.lean` (1281: Hadamard, Gram, Cramer, the `G1/G2/G3`
determinant identities, and `lemma_2_4_proof` with `hMin`), `Chain.lean` (543: the numerical
chain, `section2_mainSum_bound`, `…_of_cassels`, `…_of_section2`), and the geometry of numbers:
`MinkowskiSecondUpper`/`Lower`/`Both` (both bounds, general convex body), `MinkowskiSharp.lean` with
`FoldingCore.lean` and `AdaptedBasis.lean` (the sharp constant, by Davenport's folding argument),
`MinkowskiGeneralCorollaries.lean` and `MinkowskiFirst.lean` (the corollary layer),
`SuccMinGen.lean` (successive minima by the gauge of a convex body), `StatementCheck.lean` (the
regression harness), and `Cassels{,Orbit,Induction}.lean` (three
independent proofs of Cassels' Lemma 8).
The two statements of the paper that were once assumed there — **Minkowski's second theorem** and
**Cassels' Lemma 8** — are now proved (`Section2/MinkowskiSharp.lean`,
`Section2/Cassels*.lean`), so §2's statement layer has no `sorry` and the library has no
`sorryAx`. The hypothesis-taking signatures are kept: `lemma_2_4_proof` still takes Minkowski II
as `hMin`, because that is how the paper uses it, and `Chain.lean`'s `L21/L22/L24` still expose
the three lemmas as hypotheses.

### Warning state and module conventions

- ~~Six unused-hypothesis warnings (an unused `[DecidableEq ι]`/`[Fintype ι]`)~~: gone since the
  cleanup of the conditions; with `weak.linter.mathlibStandardSet` *on*, the five files reported
  no warnings at all. It is now `false` in `lakefile.toml` (set in `774161f` along with the
  module-system switch), which also silences the `Copyright too short!` lints while no licence
  exists — a workaround, not a decision (plan.md §5a, D2). Where a
  statement does not mention the finiteness of `ι` but its proof needs a `Fintype` instance
  (`Set.Finite.pi'` in `finite_latticePoints`, `Finset.univ` in `Conditions.line_univ`), the
  lemma is stated with `[Finite ι]` and obtains the instance locally; in `Mixed` the
  measurability lemmas are now proved without any finiteness assumption at all
  (`Finset.measurable_restrict` and `IsBounded.image_eval` replace the appeals to
  `OpensMeasurableSpace (ι → ℝ)` and the sup-norm bornology). `IsCompact` is weakened to
  `IsBounded` in `section_cyl_bounds` and `finite_latticePoints`, and to
  `MeasurableSet (cyl S R)` in `lintegral_const_mul_indicator_cyl`; `mixed_empty_cyl` could be
  weakened the same way, but its measurability obligation would then reappear at every call site
  inside `simp only`, which is not worth it.
- `Conditions` and the three main theorems `abs_latticeCount_sub_volume_le`, `…_le'` and
  `…_of_convex` take no `DecidableEq ι` argument; `…_le_sum_finset` keeps one, because its
  statement filters the subsets `s ≠ univ`.
- The five Davenport modules import only the parts of Mathlib they use (no `import Mathlib`),
  which is why the Davenport-only import cone builds in 5303 jobs. The §2 and §4 modules —
  `Section2.lean`, `Section4/Reduction.lean` and `Section2/*.lean` — do `import Mathlib`, so the
  whole-library build costs the full Mathlib cone (18550 jobs). Narrowing those imports is an easy, purely
  mechanical saving, and nothing else about the build depends on it.
- All five Davenport modules use Lean's module system. They start with `module`, use public imports
  for their public dependency API, and use `@[expose] public section` where downstream modules
  need the definitions and theorems to remain definitionally transparent.
