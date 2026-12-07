/-
Copyright: TBD (the repository has no licence or copyright holder yet).

# §3 of Barroero--Widmer: the statement layer (`Section3.lean`)

Paper: F. Barroero and M. Widmer, *Counting Lattice Points and O-Minimal Structures*,
International Mathematics Research Notices 2014 (18), 4932--4957, §3 (pp. 4941--4945).

Merge-ready assembly of the §3 statement layer, against the interface
`CountingOMinimal/Basic.lean` (which supplies Definition 1.2 `OMinStructure`,
Definition 3.2 `IsDefinableMap`, Definition 3.3 `IsCell`, Definition 3.7 `dim`, Definition 3.9
`IsParameterization`/`IsPParameterization` and Corollary 3.11's `IsLipschitzParameterization`).

Every paper item is `theorem … := by sorry`, with the paper's numbering opening the docstring.

## Provenance (assembled by member m5, board direction d7)

* Definitions 3.5, Theorem 3.6, Proposition 3.12, Corollary 3.13, Proposition 3.14, Lemma 3.15 —
  from `.ultramath/smx9inx6d/m3/Section3Decomp.lean` (member m3), verbatim except for the
  normalisation of the namespace (`CountingOMinimal.Statement` → `CountingOMinimal`), so that every
  item of the layer is `CountingOMinimal.*` like the landed `Section2/4/5/6/7` and `Theorem13`.
* Lemma 3.1 (i)--(vi), Lemma 3.4, Lemma 3.8 (i)--(iv) — from
  `.ultramath/smx9inx6d/m1/Section3Elementary.lean` (member m1), verbatim except that the duplicate
  definition of `graphOnSet` was deleted (m3 declares the same set above, with the equation
  reversed) and the `simp` set of `graphOnSet_univ` therefore gained `eq_comm`, so that the two
  members' vocabulary does not collide.
* Theorem 3.10, Corollary 3.11 — from `.ultramath/smx9inx6d/m5/Section3Parameterization.lean`
  (member m5), verbatim.

The assembly was checked to elaborate: 0 errors, `sorry` warnings only.  `MERGE.md` beside this
file records the assembly, the two edits above, and the remaining interface issue (the missing
continuity hypothesis on `IsCell.ivl`, which makes Lemma 3.4 false for the interface as stated;
see `m1/Counterexample.lean`, `m2/CellDefect.lean`, and the patch in `m2/InterfaceFix.lean`).

## What this file does not contain

`ReparameterizationHypothesis` is **not** declared here: `CountingOMinimal/Theorem13.lean`
declares it, and a second declaration of the same name anywhere in the build is a hard error.  If
the coordinator moves it to `Basic.lean` (as its own MERGE note asks), then this file can prove it
from `corollary_3_11` in one line — the proof is `merged_reparameterizationHypothesis` in
`.ultramath/smx9inx6d/m5/MergeCheck.lean`.

Nothing here cites Theorem 3.10 (Pila--Wilkie): it is stated, never used, as required.
-/
import CountingOMinimal.Basic

/-! ## BEGIN m3/Section3Decomp.lean (Definitions 3.5, 3.6, 3.12, 3.13, 3.14, 3.15) -/

/-!
# Section 3 of Barroero–Widmer (pp. 4941–4945): decompositions, fibres, uniformity, choice

Merge-ready statement layer for the §3 items of

> F. Barroero, M. Widmer, *Counting Lattice Points and O-Minimal Structures*,
> Int. Math. Res. Notices 2014 (18), 4932–4957,

against the interface `CountingOMinimal/Basic.lean`.  That file already has
Definition 3.3 (`IsCell`), Definition 3.7 (`dim`), Definition 3.9, Theorem 3.10 and
Corollary 3.11; the set-theoretic content of Definition 3.5 is added here and marked
`-- MERGE: interface`.

Every paper item is `theorem … := by sorry`, with the paper's numbering opening the docstring.
The only two proofs in the file are soundness checks of Definition 3.5 (`decompEndLeft_lt_decompEndRight`,
`IsDecomposition.exists_isCell`): they are not paper items.

## Contents

* `decompEndLeft`, `decompEndRight`, `cellsOfCut`: the collection displayed in Definition 3.5 (1).
* `IsDecomposition`, `Partitions`: Definition 3.5.  (MERGE: interface.)
* `decompEndLeft_lt_decompEndRight`, `IsDecomposition.exists_isCell`: Definition 3.5's base case
  is a collection of cells of Definition 3.3 (proved; not a paper item).
* `theorem_3_6`: Theorem 3.6 (cell decomposition).
* `fibreDecomp`: the collection `D_a := {C_a : C ∈ D, a ∈ π(C)}` of Proposition 3.12.
  `proposition_3_12_cell`, `proposition_3_12_decomposition`: Proposition 3.12.
* `IsPartitionOf`: "`T` is partitioned into the cells of `D`" (Corollary 3.13).
* `corollary_3_13`: Corollary 3.13, the fibre-uniform `M_S`; `corollary_3_13_decomposition`:
  the stronger form that its proof produces.
* `projSpace`, `graphOnSet`, `proposition_3_14` (and `proposition_3_14_graph`): Proposition 3.14
  (definable Skolem functions).
* `intFamily`, `clFamily`, `bdFamily`, `lemma_3_15`: Lemma 3.15 (fibre-wise interior, closure,
  boundary).

## Fidelity notes

1. **Definition 3.5 is the paper's inductive definition, not a bundle of partition axioms.**
   The paper's `(1)` is the displayed collection `{(-∞,a₁), (a₁,a₂), …, (a_k,∞), {a₁}, …, {a_k}}`
   for `a₁ < ⋯ < a_k ∈ ℝ`; `cellsOfCut a` is that collection (the endpoints `±∞` are `⊥`, `⊤` of
   `EReal`, as in `IsCell.interval`), and `IsDecomposition.cut` says a decomposition of `ℝ` is
   exactly such a collection.  Clause `(2)` is `IsDecomposition.succ`: a finite partition of
   `ℝⁿ⁺¹` into cells whose projections `π(C) = init '' C` to the first `n` coordinates form a
   decomposition of `ℝⁿ`.  "Finite collection" is a `Finset`, so the paper's `|D|` is `D.card`,
   and "partition" is the pair of fields `hcover` (every point lies in a member) and `hdisj`
   (distinct members are disjoint); no uniqueness is assumed, it follows.
2. **The paper's `n ≥ 1` is explicit.**  `IsCell` has no cells in `ℝ⁰` (its base case is `ℝ¹`),
   so `IsDecomposition S 0 D` is empty and Theorem 3.6, Proposition 3.12, Corollary 3.13 and
   `corollary_3_13_decomposition` are *false* as literally written at `n = 0` (`Space 0` is a
   point, `IsCell S 0` is empty).  Those items therefore carry the paper's implicit convention as
   the hypothesis `hn : 0 < n`,
   as `Section7.lean` does for Theorem 1.3.  The paper works with `n ≥ 1` throughout
   §3, so nothing is lost.
3. **Corollary 3.13's uniformity.**  `M_S` is chosen *before* the fibre parameter:
   `∃ M, ∀ a, ∃ D, … ∧ D.card ≤ M`.  The fibre-wise `∀ a, ∃ M` is not stated.  The second
   sentence of the corollary ("in particular … at most `M_S` connected components") is the
   second conjunct, with `ENat.card (ConnectedComponents ↥(fiber Z a))` — `ENat.card`, not
   `Nat.card`, because `Nat.card` is `0` for infinite types and would make "at most `M_S`
   components" true of a fibre with infinitely many components.
4. **Corollary 3.13's cell clause is the paper's sentence, literally.**  "`S_a` can be
   partitioned into at most `M_S` cells" is: there is a finite family `D` of cells of
   Definition 3.3, pairwise disjoint, inside `Z_a`, covering `Z_a`, with `D.card ≤ M_S`
   (`IsPartitionOf`).  The paper requires nothing more, so this is what `corollary_3_13` states.
   The proof, however, produces a *decomposition* of `ℝⁿ` with at most `M_S` cells partitioning
   `Z_a` ("so we can take `M_S = |D|`"), which is strictly stronger; it is stated separately as
   `corollary_3_13_decomposition`, and a downstream consumer that wants the cells of a
   decomposition should use that one.
5. **Proposition 3.14's `f` is carried by a total function.**  The paper's `f : π(S) → ℝⁿ` is a
   total `f : Space m → Space n`; the paper's `Γ(f) ⊆ S` is the second conjunct
   `∀ a ∈ π(S), (a, f a) ∈ S`.  Definability is asserted both ways, in two statements: as
   `S.IsDefinableMap f` (Definition 3.2's notion, definability of the total graph: the strongest
   faithful reading of "`f` is definable", and the interface's own name — `proposition_3_14`),
   and as definability of the paper's restricted graph `graphOnSet f (projSpace Z)`
   (`proposition_3_14_graph`).  The two are equivalent modulo definability of `π(S)`; neither
   drops the definability conjunct.
6. **Lemma 3.15 is fibre-wise.**  `intFamily Z` is `{(T,x) : x ∈ int(Z_T)}` with `int` taken in
   `ℝⁿ`, i.e. `interior (fiber Z T)`, not the interior of `Z` in `ℝ^{m+n}`; likewise `closure`
   and `frontier` (`bd`).  The three sets are subsets of `ℝ^{m+n}`, i.e. definable families in
   the parameter `T`.

## The proofs

The proofs of these items are in `CountingOMinimal/Section3/`, and `lake build` compiles every
module there.  The main groups:

* `Cells`, `Elementary`, `Lemma315`, `CellsDefinable` — Lemmas 3.1, 3.4, 3.8 (i)–(iii) and 3.15,
  the closure and definability properties, from the axioms alone;
* `Ominimal1D`, `FibreCard`, `Continuity`, `Monotonicity` — the one-dimensional o-minimal toolkit:
  finite discontinuity sets, fibre cardinalities, and the local-constancy analysis behind
  monotonicity;
* `Corollary313` — Corollary 3.13 in all fibre dimensions, both clauses, and the paper's Lemma 4.1
  with Theorem 3.6 as its only §3 input;
* `CR/` — the campaign that closes Theorem 3.6's *adapted* form (`IsCellPartitionAdapted`) in
  every dimension, which is what Corollary 3.13 consumes; the paper-literal `theorem_3_6` below,
  with `IsDecomposition`, is a strictly stronger statement and is still open (see
  `Section3/Bridge.lean`, which machine-checks that it does not follow). Cell charts
  (`CellChartDefinable`), cell preservation under images (`IsCell.isCellImg_of`), `CellRefine`, and
  the strong induction `CD ∧ OC ∧ PC ∧ UF` at every positive level.  `CR/Main.lean` carries the
  unconditional targets, including `theorem36Hypothesis_unconditional`,
  `hasUniformFiniteness_all_unconditional` and `lemma_4_1_unconditional`;
* `Capstone`, `Prop312`, `Prop314`, `CellProd`, `DimCell`, `CellIntersect` — the remaining large
  items, plus two machine-checked refutations that constrain any repair of them (the intersection
  of two cells need not be a cell; the level-`0` instances are all false).

Lemma 3.8 (iv) is false as the paper's phrasing suggests: the corrected form (`0 < n`, `0 < k`)
is stated in this file, and `DimCell.lean` carries the refutation `lemma_3_8_iv_false`.  Theorem
3.10 and Corollary 3.11 (Pila–Wilkie reparameterization) are not formalized; they are carried as
`ReparameterizationHypothesis` in `Theorem13.lean`.
-/

open Set Function

namespace CountingOMinimal

noncomputable section

/-! ## Definition 3.5: decompositions of `ℝⁿ` -/

-- MERGE: interface (Definition 3.5, clause (1), needs the endpoints of the displayed intervals).
/-- The left endpoint of the `i`-th interval of Definition 3.5 (1), in the paper's ordering
`-∞ = a_0 < a_1 < ⋯ < a_k < a_{k+1} = +∞`: `-∞` for `i = 0` and `a_i` for `i > 0`. -/
def decompEndLeft {k : ℕ} (a : Fin k → ℝ) (i : Fin (k + 1)) : EReal :=
  if h : (i : ℕ) = 0 then ⊥ else (a ⟨(i : ℕ) - 1, by omega⟩ : EReal)

/-- The right endpoint of the `i`-th interval of Definition 3.5 (1): `a_{i+1}` for `i < k` and
`+∞` for `i = k`. -/
def decompEndRight {k : ℕ} (a : Fin k → ℝ) (i : Fin (k + 1)) : EReal :=
  if h : (i : ℕ) < k then (a ⟨(i : ℕ), h⟩ : EReal) else ⊤

-- MERGE: interface (Definition 3.5, clause (1)).
/-- The collection displayed in Definition 3.5 (1): for `a₁ < ⋯ < a_k` in `ℝ`,
`{(-∞, a₁), (a₁, a₂), …, (a_k, ∞), {a₁}, …, {a_k}}`. -/
def cellsOfCut {k : ℕ} (a : Fin k → ℝ) : Finset (Set (Space 1)) :=
  (Finset.univ.image fun i : Fin (k + 1) =>
      {x : Space 1 | decompEndLeft a i < (x 0 : EReal) ∧ (x 0 : EReal) < decompEndRight a i}) ∪
    Finset.univ.image fun i : Fin k => ({x : Space 1 | x 0 = a i} : Set (Space 1))

-- MERGE: interface (`Basic.lean` has `IsCell` and `dim` but no Definition 3.5).
/-- **Definition 3.5.** A decomposition of `ℝⁿ` is a special kind of partition into finitely many
cells, by induction on `n`:

(1) a decomposition of `ℝ` is the collection
`{(-∞, a₁), (a₁, a₂), …, (a_k, ∞), {a₁}, …, {a_k}}` where `a₁ < ⋯ < a_k` are points in `ℝ`;
(2) a decomposition of `ℝⁿ⁺¹` is a finite partition of `ℝⁿ⁺¹` into cells `A` such that the set of
projections `π(A)` onto the first `n` coordinates is a decomposition of `ℝⁿ`.

The finite collection is a `Finset`, so the paper's `|D|` is `D.card`; "partition" is `hcover`
plus `hdisj`. -/
inductive IsDecomposition (S : OMinStructure) : (n : ℕ) → Finset (Set (Space n)) → Prop
  /-- (1) `{(-∞, a₁), (a₁, a₂), …, (a_k, ∞), {a₁}, …, {a_k}}` for `a₁ < ⋯ < a_k`. -/
  | cut {k : ℕ} (a : Fin k → ℝ) (ha : StrictMono a) : IsDecomposition S 1 (cellsOfCut a)
  /-- (2) a finite partition of `ℝⁿ⁺¹` into cells whose projections are a decomposition of
  `ℝⁿ`. -/
  | succ {n : ℕ} {D : Finset (Set (Space (n + 1)))}
      (hcell : ∀ C ∈ D, ∃ d : ℕ, IsCell S (n + 1) C d)
      (hcover : ∀ p : Space (n + 1), ∃ C ∈ D, p ∈ C)
      (hdisj : ∀ C ∈ D, ∀ C' ∈ D, C ≠ C' → Disjoint C C')
      (hproj : IsDecomposition S n (D.image fun C => init '' C)) :
      IsDecomposition S (n + 1) D

-- MERGE: interface (Definition 3.5, last sentence).
/-- **Definition 3.5**, last sentence.  A decomposition `D` of `ℝⁿ` is said to *partition* a set
`S ⊆ ℝⁿ` if each cell in `D` is either part of `S` or disjoint from `S`. -/
def Partitions {n : ℕ} (D : Finset (Set (Space n))) (A : Set (Space n)) : Prop :=
  ∀ C ∈ D, C ⊆ A ∨ Disjoint C A

-- MERGE: interface (the paper's "partitioned into cells" of Corollary 3.13; the same definition,
-- under the same name, as the referee's proposal in `.ultramath/smx9inx6d/m4/SPEC.md`, so that
-- the two merge cleanly).
/-- `D` is a finite partition of `T`: pairwise disjoint members, all of them inside `T`, covering
`T`.  This is the paper's "`T` can be partitioned into at most `|D|` cells" of Corollary 3.13,
the cell condition `∀ C ∈ D, ∃ d, IsCell S n C d` being kept separate. -/
def IsPartitionOf {α : Type*} (D : Finset (Set α)) (T : Set α) : Prop :=
  (∀ C ∈ D, C ⊆ T) ∧ (∀ C ∈ D, ∀ C' ∈ D, C ≠ C' → Disjoint C C') ∧
    T ⊆ ⋃ C ∈ (D : Set (Set α)), C

-- MERGE: interface (soundness of Definition 3.5's clause (1); not a paper item).
/-- The endpoints of the `i`-th interval of Definition 3.5 (1) are ordered: this is
`-∞ < a₁`, `a_i < a_{i+1}` for `i < k`, `a_k < +∞`. -/
theorem decompEndLeft_lt_decompEndRight {k : ℕ} (a : Fin k → ℝ) (ha : StrictMono a)
    (i : Fin (k + 1)) : decompEndLeft a i < decompEndRight a i := by
  unfold decompEndLeft decompEndRight
  by_cases h0 : (i : ℕ) = 0
  · rw [dite_eq_left h0]
    by_cases hk : (i : ℕ) < k
    · rw [dite_eq_left hk]
      simp
    · rw [dite_eq_right hk]
      simp
  · rw [dite_eq_right h0]
    by_cases hk : (i : ℕ) < k
    · rw [dite_eq_left hk]
      have hlt : (⟨(i : ℕ) - 1, by omega⟩ : Fin k) < ⟨(i : ℕ), hk⟩ := by
        simp only [Fin.lt_def]
        omega
      exact_mod_cast ha hlt
    · rw [dite_eq_right hk]
      exact EReal.coe_lt_top _

-- MERGE: interface (soundness of Definition 3.5: every member of a decomposition is a
-- cell, i.e. a decomposition is a partition into finitely many cells as the paper says).
/-- Every member of a decomposition is a cell (Definition 3.5: a decomposition is a
"partition into finitely many cells").  This is not a paper item: it certifies that the
inductive `IsDecomposition` is inhabited and that its base case is a collection of cells
of Definition 3.3.  Proved, not `sorry`. -/
theorem IsDecomposition.exists_isCell {S : OMinStructure} {n : ℕ}
    {D : Finset (Set (Space n))} (hD : IsDecomposition S n D) :
    ∀ C ∈ D, ∃ d : ℕ, IsCell S n C d := by
  induction hD with
  | cut a ha =>
    intro C hC
    simp only [cellsOfCut, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hC
    rcases hC with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨1, IsCell.interval _ _ (decompEndLeft_lt_decompEndRight a ha i)⟩
    · exact ⟨0, IsCell.point (a i)⟩
  | succ hcell _ _ _ _ => exact hcell

/-! ## Theorem 3.6: cell decomposition -/

/-- **Theorem 3.6** (cell decomposition; [9, Chapter 3, (2.11)] or [11, 4.2]).  Given a definable
set `S ⊆ ℝⁿ`, there is a decomposition of `ℝⁿ` partitioning `S`.

`A` is the paper's `S` (`S` is the o-minimal structure here); `hn` is the paper's implicit
`n ≥ 1`, see fidelity note 2. -/
theorem theorem_3_6 (S : OMinStructure) {n : ℕ} (hn : 0 < n) {A : Set (Space n)}
    (hA : S.IsDefinable n A) :
    ∃ D : Finset (Set (Space n)), IsDecomposition S n D ∧ Partitions D A := by
  sorry

/-! ## Proposition 3.12: fibres of cells and of decompositions -/

-- MERGE: interface (the collection `D_a` of Proposition 3.12).
/-- The collection `D_a := {C_a : C ∈ D, a ∈ π(C)}` of Proposition 3.12, where `C_a = fiber C a`
is the fibre of `C` at `a` and `a ∈ π(C)` means `∃ x, (a, x) ∈ C`.  It is a `Finset`, so that
`|D_a| ≤ |D|` as in the proof of Corollary 3.13. -/
def fibreDecomp {m n : ℕ} (D : Finset (Set (Space (m + n)))) (a : Space m) :
    Finset (Set (Space n)) := by
  classical
  exact (D.filter fun C => ∃ x : Space n, pair a x ∈ C).image fun C => fiber C a

/-- **Proposition 3.12** (Barroero–Widmer), first claim ([9, Chapter 3, (3.5) Proposition]).
Let `π : ℝ^{m+n} → ℝ^m` be the projection on the first `m` coordinates.  If `C` is a cell in
`ℝ^{m+n}` and `a ∈ π(C)`, then `C_a` is a cell in `ℝⁿ`.

The paper does not state the dimension of `C_a` (it is the number of ones among the last `n`
entries of the sequence of `C`), so only the existence of the index is asserted. -/
theorem proposition_3_12_cell (S : OMinStructure) {m n : ℕ} (hn : 0 < n)
    {C : Set (Space (m + n))} {d : ℕ} (hC : IsCell S (m + n) C d) {a : Space m}
    (ha : ∃ x : Space n, pair a x ∈ C) :
    ∃ d' : ℕ, IsCell S n (fiber C a) d' := by
  sorry

/-- **Proposition 3.12** (Barroero–Widmer), second claim ([9, Chapter 3, (3.5) Proposition]).
If `D` is a decomposition of `ℝ^{m+n}` and `a ∈ ℝ^m`, then the collection
`D_a := {C_a : C ∈ D, a ∈ π(C)}` is a decomposition of `ℝⁿ`. -/
theorem proposition_3_12_decomposition (S : OMinStructure) {m n : ℕ} (hn : 0 < n)
    {D : Finset (Set (Space (m + n)))} (hD : IsDecomposition S (m + n) D) (a : Space m) :
    IsDecomposition S n (fibreDecomp D a) := by
  sorry

/-! ## Corollary 3.13: a uniform bound on the number of cells and components -/

/-- **Corollary 3.13** (Barroero–Widmer).  Let `Z ⊆ ℝ^{m+n}` be a definable family.  Then there
exists a number `M_Z ∈ ℕ` such that for each `a ∈ ℝ^m` the set `Z_a ⊆ ℝⁿ` can be partitioned
into at most `M_Z` cells.  In particular, each fibre `Z_a` has at most `M_Z` connected
components.

`Z` is the paper's `S` (`S` is the o-minimal structure here).  The number `M_Z` is chosen before
the parameter `a` (`∃ M, ∀ a`), and the bound on the connected components is `ENat.card`, not
`Nat.card`, so that a fibre with infinitely many components does not satisfy it vacuously; see
fidelity notes 3 and 4.  The cell clause is the paper's sentence literally ("partitioned into at
most `M_Z` cells": a finite family of cells, pairwise disjoint, inside `Z_a`, covering `Z_a`);
the decomposition form that the paper's proof produces is `corollary_3_13_decomposition`. -/
theorem corollary_3_13 (S : OMinStructure) {m n : ℕ} (hn : 0 < n) {Z : Set (Space (m + n))}
    (hZ : S.IsDefinableFamily Z) :
    ∃ M : ℕ,
      ∀ a : Space m,
        (∃ D : Finset (Set (Space n)),
            (∀ C ∈ D, ∃ d : ℕ, IsCell S n C d) ∧ IsPartitionOf D (fiber Z a) ∧
              D.card ≤ M) ∧
          ENat.card (ConnectedComponents ↥(fiber Z a)) ≤ (M : ENat) := by
  sorry

/-- **Corollary 3.13**, the form its proof produces (NOT a separate paper item).  The proof takes
a decomposition `D` of `ℝ^{m+n}` partitioning `Z` (Theorem 3.6); then for each `a` the collection
`D_a` of Proposition 3.12 is a decomposition of `ℝⁿ` with at most `|D|` cells partitioning `Z_a`
("so we can take `M_Z = |D|`").  This is strictly stronger than the cell clause of
`corollary_3_13`, because the cells then come from one decomposition of `ℝⁿ`. -/
theorem corollary_3_13_decomposition (S : OMinStructure) {m n : ℕ} (hn : 0 < n)
    {Z : Set (Space (m + n))} (hZ : S.IsDefinableFamily Z) :
    ∃ M : ℕ,
      ∀ a : Space m,
        ∃ D : Finset (Set (Space n)),
          IsDecomposition S n D ∧ Partitions D (fiber Z a) ∧ D.card ≤ M := by
  sorry

/-! ## Proposition 3.14: definable Skolem functions -/

-- MERGE: interface (the projection `π(S)` of Propositions 3.12 and 3.14).
/-- The projection `π(S) ⊆ ℝ^m` of `S ⊆ ℝ^{m+n}` onto the first `m` coordinates, the paper's
`π(S)` in Proposition 3.14. -/
def projSpace {m n : ℕ} (Z : Set (Space (m + n))) : Set (Space m) :=
  fst '' Z

-- MERGE: interface (the graph of a function over a subset: the paper's `Γ(f)` for a map
-- `f : π(S) → ℝⁿ`, which the total `graphOf` of `Basic.lean` cannot express).
/-- The graph `{(x, f x) : x ∈ A} ⊆ ℝ^{n+k}` of `f` over `A`: the paper's `Γ(f)` when
`A = π(S)`. -/
def graphOnSet {n k : ℕ} (f : Space n → Space k) (A : Set (Space n)) : Set (Space (n + k)) :=
  {p | fst p ∈ A ∧ snd p = f (fst p)}

/-- **Proposition 3.14** (definable Skolem functions; [9, Chapter 6, (1.2) Proposition]).  If
`S ⊆ ℝ^{m+n}` is definable and `π : ℝ^{m+n} → ℝ^m` is the projection on the first `m`
coordinates, then there is a definable map `f : π(S) → ℝⁿ` such that `Γ(f) ⊆ S`.

`Z` is the paper's `S`.  Both halves of the item are present: `S.IsDefinableMap f` is Definition
3.2's definability of `f`, and `∀ a ∈ π(S), (a, f a) ∈ S` is `Γ(f) ⊆ S`.  `f` is total (the
interface's maps are), so its graph is restricted to `π(S)` in the second conjunct; the same item
with definability asserted of the paper's `Γ(f)` itself, rather than of the total graph, is
`proposition_3_14_graph`.  See fidelity note 5. -/
theorem proposition_3_14 (S : OMinStructure) {m n : ℕ} {Z : Set (Space (m + n))}
    (hZ : S.IsDefinableFamily Z) :
    ∃ f : Space m → Space n,
      S.IsDefinableMap f ∧ ∀ a : Space m, a ∈ projSpace Z → pair a (f a) ∈ Z := by
  sorry

/-- **Proposition 3.14**, with the paper's `Γ(f)` literally (NOT a separate paper item): the graph
of `f` *over* `π(S)` — the paper's `Γ(f) = {(a, f a) : a ∈ π(S)}` — is definable, and it lies in
`Z`.  The two statements are equivalent modulo the definability of `π(S)` (which follows from the
interface's `definable_proj` by iterating projections). -/
theorem proposition_3_14_graph (S : OMinStructure) {m n : ℕ} {Z : Set (Space (m + n))}
    (hZ : S.IsDefinableFamily Z) :
    ∃ f : Space m → Space n,
      S.Definable (m + n) (graphOnSet f (projSpace Z)) ∧
        ∀ a : Space m, a ∈ projSpace Z → pair a (f a) ∈ Z := by
  sorry

/-! ## Lemma 3.15: the fibre-wise interior, closure and boundary are definable -/

-- MERGE: interface (the family `{(T, x) : x ∈ int(Z_T)}` of Lemma 3.15).
/-- `{(T, x) : x ∈ int(Z_T)}`, where `int(Z_T)` is the interior of the fibre `Z_T` in `ℝⁿ`. -/
def intFamily {m n : ℕ} (Z : Set (Space (m + n))) : Set (Space (m + n)) :=
  {p | snd p ∈ interior (fiber Z (fst p))}

-- MERGE: interface (the family `{(T, x) : x ∈ cl(Z_T)}` of Lemma 3.15).
/-- `{(T, x) : x ∈ cl(Z_T)}`, where `cl(Z_T)` is the closure of the fibre `Z_T` in `ℝⁿ`. -/
def clFamily {m n : ℕ} (Z : Set (Space (m + n))) : Set (Space (m + n)) :=
  {p | snd p ∈ closure (fiber Z (fst p))}

-- MERGE: interface (the family `{(T, x) : x ∈ bd(Z_T)}` of Lemma 3.15).
/-- `{(T, x) : x ∈ bd(Z_T)}`, where `bd(Z_T) = frontier (Z_T)` is the boundary of the fibre
`Z_T` in `ℝⁿ`. -/
def bdFamily {m n : ℕ} (Z : Set (Space (m + n))) : Set (Space (m + n)) :=
  {p | snd p ∈ frontier (fiber Z (fst p))}

/-- **Lemma 3.15** (Barroero–Widmer).  Suppose that `Z ⊆ ℝ^{m+n}` is definable.  Then
`{(T, x) : x ∈ int(Z_T)}`, `{(T, x) : x ∈ cl(Z_T)}` and `{(T, x) : x ∈ bd(Z_T)}` are definable.

The three sets are definable *families* over the parameter `T ∈ ℝ^m`, i.e. subsets of
`ℝ^{m+n}` definable in `S`; the interior, closure and boundary are taken in `ℝⁿ`
(fidelity note 6). -/
theorem lemma_3_15 (S : OMinStructure) {m n : ℕ} {Z : Set (Space (m + n))}
    (hZ : S.IsDefinableFamily Z) :
    S.IsDefinableFamily (intFamily Z) ∧ S.IsDefinableFamily (clFamily Z) ∧
      S.IsDefinableFamily (bdFamily Z) := by
  sorry

/-- **Lemma 3.15**, first claim, as a separate statement (derived from `lemma_3_15`). -/
theorem lemma_3_15_int (S : OMinStructure) {m n : ℕ} {Z : Set (Space (m + n))}
    (hZ : S.IsDefinableFamily Z) : S.IsDefinableFamily (intFamily Z) :=
  (lemma_3_15 S hZ).1

/-- **Lemma 3.15**, second claim, as a separate statement (derived from `lemma_3_15`). -/
theorem lemma_3_15_cl (S : OMinStructure) {m n : ℕ} {Z : Set (Space (m + n))}
    (hZ : S.IsDefinableFamily Z) : S.IsDefinableFamily (clFamily Z) :=
  (lemma_3_15 S hZ).2.1

/-- **Lemma 3.15**, third claim, as a separate statement (derived from `lemma_3_15`). -/
theorem lemma_3_15_bd (S : OMinStructure) {m n : ℕ} {Z : Set (Space (m + n))}
    (hZ : S.IsDefinableFamily Z) : S.IsDefinableFamily (bdFamily Z) :=
  (lemma_3_15 S hZ).2.2

end

end CountingOMinimal

/-! ## END m3/Section3Decomp.lean (Definitions 3.5, 3.6, 3.12, 3.13, 3.14, 3.15) -/

/-! ## BEGIN m1/Section3Elementary.lean (Lemmas 3.1, 3.4, 3.8) -/

namespace CountingOMinimal

open MeasureTheory Set Function

noncomputable section

/-! ## Definitions added for Lemma 3.1 (iv) and Lemma 3.8 -/

-- MERGE: interface
/-- The action of a permutation of the `n` coordinates on `ℝⁿ`: `(σ • x)_i = x_{σ i}`, the
paper's `σ` acting on points in Lemma 3.1 (iv).  With it, the paper's `σA` is
`permSpace σ '' A = {σ • x : x ∈ A}`. -/
def permSpace {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Space n) : Space n :=
  fun i => x (σ i)

/-- For `A = ℝⁿ` the graph of `f` over `A` is the interface's `graphOf f`, so `IsDefinableOn`
below extends `IsDefinableMap`. -/
@[simp]
theorem graphOnSet_univ {n k : ℕ} (f : Space n → Space k) :
    graphOnSet f univ = graphOf f := by
  ext p
  simp [graphOnSet, graphOf, eq_comm]

namespace OMinStructure

variable (S : OMinStructure)

-- MERGE: interface
/-- **Definition 3.2**, for a partial function.  `f : A → ℝᵏ` is definable (in `S`) if its graph
`Γ(f) = {(x, f(x)) : x ∈ A}` is definable.  This is the paper's Definition 3.2 as stated ("Suppose
that `X ⊆ ℝⁿ` is definable then we say that `f : X → ℝᵐ` is a definable function (in `S`) if its
graph `Γ(f) = {(x, f(x)) : x ∈ X}` is definable"); the interface's `IsDefinableMap` is the total
case `A = univ`, and `graphOnSet_univ` shows the two agree there. -/
def IsDefinableOn {n k : ℕ} (A : Set (Space n)) (f : Space n → Space k) : Prop :=
  S.Definable (n + k) (graphOnSet f A)

end OMinStructure

/-! ## Lemma 3.1: closure properties of definable sets (p. 4941) -/

variable (S : OMinStructure)

/-- **Lemma 3.1 (i).** `A, B ∈ Sₙ ⇒ A ∩ B ∈ Sₙ`. -/
theorem lemma_3_1_i {n : ℕ} {A B : Set (Space n)} (hA : S.Definable n A)
    (hB : S.Definable n B) : S.Definable n (A ∩ B) := by
  sorry

/-- **Lemma 3.1 (ii).** `A ∈ Sₙ, B ∈ Sₘ ⇒ A × B ∈ S_{n+m}`.

`A × B` is `image2 pair A B ⊆ ℝ^{n+m}`: the interface's identification of `ℝⁿ × ℝᵐ` with
`ℝ^{n+m}`, the first `n` coordinates being those of `A` and the last `m` those of `B`. -/
theorem lemma_3_1_ii {n m : ℕ} {A : Set (Space n)} {B : Set (Space m)}
    (hA : S.Definable n A) (hB : S.Definable m B) :
    S.Definable (n + m) (image2 pair A B) := by
  sorry

/-- **Lemma 3.1 (iii).** `A ∈ Sₙ, 1 ≤ k ≤ n ⇒ {(x₁,…,x_k, x₁,…,x_n) : (x₁,…,x_n) ∈ A} ∈
S_{k+n}`. -/
theorem lemma_3_1_iii {n k : ℕ} (hk0 : 1 ≤ k) (hk : k ≤ n) {A : Set (Space n)}
    (hA : S.Definable n A) :
    S.Definable (k + n)
      {p : Space (k + n) | ∃ x ∈ A, p = pair (fun i : Fin k => x (Fin.castLE hk i)) x} := by
  sorry

/-- **Lemma 3.1 (iv).** `A ∈ Sₙ`, `σ` a permutation of the `n` coordinates ⇒ `σA ∈ Sₙ`.

`σA = {σ • x : x ∈ A}` with `(σ • x)_i = x_{σ i}` (`permSpace`). -/
theorem lemma_3_1_iv {n : ℕ} {A : Set (Space n)} (hA : S.Definable n A)
    (σ : Equiv.Perm (Fin n)) : S.Definable n (permSpace σ '' A) := by
  sorry

/-- **Lemma 3.1 (v).** `A ∈ Sₙ ⇒ π_C(A) ∈ Sₙ`, where `C` is a coordinate subspace of `ℝⁿ` and
`π_C` is the orthogonal projection onto `C`.

The coordinate subspace is `s : Finset (Fin n)`: `C` is spanned by the coordinates in `s`, and
`π_C(x)_i = x_i` for `i ∈ s`, `π_C(x)_i = 0` otherwise.  As in the paper, `π_C(A)` is stated as
a subset of `ℝⁿ` (it is contained in `C ⊆ ℝⁿ`). -/
theorem lemma_3_1_v {n : ℕ} {A : Set (Space n)} (hA : S.Definable n A) (s : Finset (Fin n)) :
    S.Definable n {y : Space n | ∃ x ∈ A, ∀ i : Fin n, y i = if i ∈ s then x i else 0} := by
  sorry

/-- **Lemma 3.1 (vi).** `Z ∈ S_{m+n}, a ∈ ℝᵐ ⇒ Z_a = {x ∈ ℝⁿ : (a, x) ∈ Z} ∈ Sₙ`.

`Z_a` is the interface's `fiber Z a`; the parameter `a` occupies the first `m` coordinates of
`ℝ^{m+n}`. -/
theorem lemma_3_1_vi {m n : ℕ} {Z : Set (Space (m + n))} (hZ : S.Definable (m + n) Z)
    (a : Space m) : S.Definable n (fiber Z a) := by
  sorry

/-! ## §3, unnumbered: the graph (3.1) of the action of endomorphisms is definable (p. 4942) -/

/-- §3, unnumbered — display (3.1) (p. 4942): *"Let `φ` be an endomorphism of `ℝⁿ`. Then we will
identify `φ` with the vector `(φ(e₁), …, φ(eₙ)) ∈ ℝ^{n²}` …  A set of the form
`{(φ, x, y) ∈ ℝ^{n²+2n} : y = φ(x)}` is defined by polynomial equalities, and hence is
definable."*

`endGraph n` is exactly that set (the interface's `endGraph`), and its defining equations are the
`n` linear equations `y_i = ∑_j φ_{ij} x_j`, so it is semialgebraic and hence definable in `S`
(`OMinStructure.semialgebraic`).  Unnumbered in the paper, so it is stated here as a service to
later sections; it is the only item of this file that is not a numbered theorem of §3.
(`-- OPTIONAL:` the coordinator may drop it from the merged `Section3.lean`.) -/
theorem endGraph_isDefinable (S : OMinStructure) (n : ℕ) :
    S.Definable (n * n + (n + n)) (endGraph n) := by
  sorry

/-! ## Lemma 3.4: cells are connected (p. 4942) -/

/-- **Lemma 3.4.** Each cell is connected in the usual topological sense.

`IsConnected` is Mathlib's "nonempty and preconnected", which is the paper's "connected": a
cell is nonempty by construction in Definition 3.3 (`{r}`, a nonempty interval `(a,b)` with
`a < b`, `Γ(f)` over a nonempty cell, `(f,g)_X` over a nonempty cell with `f < g`).

**Interface caveat.** The paper's `(…,1)`-cell `(f,g)_X` has `f, g ∈ C_∞(X)`, i.e. definable
and *continuous* on `X` (or identically `±∞`); the interface's `IsCell.ivl` asks only for
`f < g`.  With the interface's `IsCell` this statement is therefore false — `Counterexample.lean`
in this directory proves, without `sorry`, that the `IsCell.ivl` cell over `(0,1)` with `f = 0`,
`g = 1` on `(0,1/2)` and `f = 5`, `g = 6` on `[1/2,1)` is disconnected.  Continuity of `f` and
`g` is exactly what the paper's proof uses (van den Dries, Exercise 7 p. 59), which is why the
statement is the paper's, and not weakened, here. -/
theorem lemma_3_4 {n : ℕ} {C : Set (Space n)} {d : ℕ} (hC : IsCell S n C d) :
    IsConnected C := by
  sorry

/-! ## Lemma 3.8: definable functions (pp. 4943–4944) -/

/-! **Lemma 3.8**, first sentence: `f : A → B` is a definable function in the sense of
Definition 3.2 for the partial map, i.e. `Γ(f) = {(x, f(x)) : x ∈ A}` is definable.

This is the hypothesis shared by (i)–(iv) below; it is the `def IsDefinableOn` above rather than
a restatement here. -/

/-- **Lemma 3.8 (i).** `A` and `f(A)` are definable. -/
theorem lemma_3_8_i {n k : ℕ} {A : Set (Space n)} {f : Space n → Space k}
    (hf : S.IsDefinableOn A f) : S.Definable n A ∧ S.Definable k (f '' A) := by
  sorry

/-- **Lemma 3.8 (ii).** If `C` is a nonempty definable subset of `A`, the restriction
`f|_C : C → B` is definable.

`f|_C` has the same values as `f` on `C`, so its graph is `graphOnSet f C`, and the conclusion is
`S.IsDefinableOn C f`.  (The inclusion `C ⊆ A` and the nonemptiness of `C` are the paper's
hypotheses; only the definability of `Γ(f)` and of `C` are used in the paper's proof.) -/
theorem lemma_3_8_ii {n k : ℕ} {A C : Set (Space n)} {f : Space n → Space k}
    (hf : S.IsDefinableOn A f) (hCne : C.Nonempty) (hC : S.Definable n C) (hCA : C ⊆ A) :
    S.IsDefinableOn C f := by
  sorry

/-- **Lemma 3.8 (iii).** If `f : A → B` is bijective, then `f⁻¹ : B → A` is definable.

`Set.BijOn f A B` is the paper's "`f` is bijective": `f` maps `A` into `B`, is injective on
`A`, and onto `B`.  The paper's inverse `f⁻¹ : B → A` is the *canonical* one — for `y ∈ B`
it returns the unique `x ∈ A` with `f x = y` — and is therefore formalised as
`Function.invFunOn f A`, which chooses its preimage inside `A`.

(Not `Function.invFun f`: that chooses from the whole fibre `{a | f a = y}`, and `BijOn`
gives injectivity only on `A`, so the chosen preimage may lie outside `A`, and its graph is
not determined by `hf`; the statement with `Function.invFun` is not derivable.  The proof of
the form below, and the two conditional versions with `invFun`, are in
`CountingOMinimal/Section3/Elementary.lean` as `lemma_3_8_iii_invFunOn`,
`lemma_3_8_iii_of_mem` and `lemma_3_8_iii_of_injective`.) -/
theorem lemma_3_8_iii {n k : ℕ} {A : Set (Space n)} {B : Set (Space k)}
    {f : Space n → Space k} (hf : S.IsDefinableOn A f) (hbij : BijOn f A B) :
    S.IsDefinableOn B (Function.invFunOn f A) := by
  sorry

/-- **Lemma 3.8 (iv).** If `f : A → B` is bijective, then `dim A = dim B`.

**Correction (found by refutation, not by a failing proof).**  The paper's `dim` is read off
cells of Definition 3.3, and `IsCell` has no cells in `ℝ⁰`, so `dim S 0 A = ⊥` for every
`A ⊆ ℝ⁰`.  The lemma as originally formalised — with no hypothesis on `n`, `k` — is therefore
**false**: at `n = 1, k = 0` a point of `ℝ¹` is definably bijective with all of `ℝ⁰`, but the two
dimensions are `0` and `⊥`.  The hypotheses `0 < n` and `0 < k` are therefore real, not
bookkeeping, and the machine-checked refutation (`lemma_3_8_iv_false`) is in
`CountingOMinimal/Section3/DimCell.lean`, together with the dimension interface
(`dim_cell`: the dimension of a cell is its index) that the corrected proof needs.

`A ⊆ ℝⁿ` and `B ⊆ ℝᵏ`, so the dimension is taken in dimension `n` on the left and `k` on the
right; both values are in `WithBot ℕ` (Definition 3.7), so the statement also covers `A = ∅`
(where `B = ∅` and both sides are `⊥ = -∞`). -/
theorem lemma_3_8_iv {n k : ℕ} (hn : 0 < n) (hk : 0 < k) {A : Set (Space n)}
    {B : Set (Space k)} {f : Space n → Space k} (hf : S.IsDefinableOn A f)
    (hbij : BijOn f A B) : dim S n A = dim S k B := by
  sorry

end

end CountingOMinimal

/-! ## END m1/Section3Elementary.lean (Lemmas 3.1, 3.4, 3.8) -/

/-! ## BEGIN m5/Section3Parameterization.lean (Theorem 3.10, Corollary 3.11) -/

namespace CountingOMinimal

open MeasureTheory Set Function

noncomputable section

/-! ## Theorem 3.10 (Pila and Wilkie) -/

/-- **Theorem 3.10 (Pila and Wilkie).** For any `p ∈ ℕ`, and any bounded definable set `S` of
positive dimension, there exists a `p`-parameterization of `S`.

Paper (p. 4944): "For any `p ∈ N`, and any bounded definable set `S` of positive dimension,
there exists a `p`-parameterization of `S`."

The parameterizing maps have domain `(0,1)^d` where `d = dim S`, as in Definition 3.9
("Let `S ⊆ ℝⁿ` be a definable set of dimension `d > 0`"), so the dimension enters the
statement twice: as the exponent `d` of the cube and through `hdim : dim S = d`.  The
hypothesis `hd : 0 < d` is the paper's "of positive dimension"; with `dim ∅ = ⊥` in
`WithBot ℕ` it also excludes `S = ∅`. -/
theorem theorem_3_10 (𝓢 : OMinStructure) {n : ℕ} (p : ℕ) (S : Set (Space n)) (d : ℕ)
    (hS : 𝓢.IsDefinable n S) (hbdd : Bornology.IsBounded S)
    (hdim : dim 𝓢 n S = (d : WithBot ℕ)) (hd : 0 < d) :
    ∃ P : Finset (Space d → Space n), IsPParameterization 𝓢 p S P := by
  sorry

/-! ## Corollary 3.11 -/

/-- **Corollary 3.11.** Let `S ⊆ ℝⁿ` be bounded and definable, and suppose `dim S = d > 0`.
Then `S` can be parameterized by a finite number of Lipschitz maps `φ : (0,1)^d → S`.

Paper (p. 4944): the preceding unnumbered definition is "Let `D ⊆ ℝⁿ` be nonempty. We say
`f : D → ℝᵐ` is a Lipschitz map if there exists a real constant `L` such that
`|f(x) − f(y)| ≤ L|x − y|` for all `x, y ∈ D`"; the corollary is the statement above, with
that notion applied to `D = (0,1)^d`.

The conclusion is the interface's `IsLipschitzParameterization 𝓢 S P`: a finite set of
definable maps `(0,1)^d → S` covering `S`, all Lipschitz on `(0,1)^d` with one common
constant.  This is the form later sections (§5, §6) use; Theorem 3.10 is not cited by them. -/
theorem corollary_3_11 (𝓢 : OMinStructure) {n : ℕ} (S : Set (Space n)) (d : ℕ)
    (hS : 𝓢.IsDefinable n S) (hbdd : Bornology.IsBounded S)
    (hdim : dim 𝓢 n S = (d : WithBot ℕ)) (hd : 0 < d) :
    ∃ P : Finset (Space d → Space n), IsLipschitzParameterization 𝓢 S P := by
  sorry

end

end CountingOMinimal

/-! ## END m5/Section3Parameterization.lean (Theorem 3.10, Corollary 3.11) -/
