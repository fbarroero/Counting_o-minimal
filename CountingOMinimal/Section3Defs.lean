/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import Mathlib
import CountingOMinimal.Davenport.Defs
import CountingOMinimal.Basic

/-!
# §3 of Barroero--Widmer: the definitions

The definition layer of Section 3 — Definition 3.5 (`IsDecomposition`, with the displayed
decomposition `cellsOfCut` of `ℝ` and the endpoint functions `decompEndLeft`/`decompEndRight`),
`Partitions`, `IsPartitionOf`, `fibreDecomp` (the `D_a` of Proposition 3.12), `projSpace` and
`graphOnSet` (Definition 3.2 and the projection of Proposition 3.14), the families
`intFamily`/`clFamily`/`bdFamily` of Lemma 3.15, `permSpace` (Lemma 3.1 (iv)) and
`OMinStructure.IsDefinableOn` (Definition 3.2 for a partial function).

This file exists for the same reason as `Section2Defs.lean`: the §3 proofs
(`CountingOMinimal/Section3/`) need these definitions, and `Section3.lean` needs the proofs, so
the definitions cannot live in `Section3.lean` without an import cycle.  `Section3.lean` imports
this file and re-exposes every name here, so a reader of `Section3.lean` sees the paper's §3 as
before.

Nothing here is new: the declarations are moved verbatim from `Section3.lean`, where they were
interleaved with the paper's numbered statements.
-/

open Set Function

namespace CountingOMinimal

noncomputable section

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

/-- The collection `D_a := {C_a : C ∈ D, a ∈ π(C)}` of Proposition 3.12, where `C_a = fiber C a`
is the fibre of `C` at `a` and `a ∈ π(C)` means `∃ x, (a, x) ∈ C`.  It is a `Finset`, so that
`|D_a| ≤ |D|` as in the proof of Corollary 3.13. -/
def fibreDecomp {m n : ℕ} (D : Finset (Set (Space (m + n)))) (a : Space m) :
    Finset (Set (Space n)) := by
  classical
  exact (D.filter fun C => ∃ x : Space n, pair a x ∈ C).image fun C => fiber C a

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

end
end CountingOMinimal
