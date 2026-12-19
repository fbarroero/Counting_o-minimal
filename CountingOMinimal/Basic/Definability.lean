/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import Mathlib
import CountingOMinimal.Basic.Space
import CountingOMinimal.Davenport.Defs

/-!
# O-minimal structures, cells and dimension

The field `OMinStructure.semialgebraic` expresses the standing assumption of §1.
The concrete structure on semialgebraic sets is constructed in
`CountingOMinimal.Theorem13.SemialgebraicStructure`.
-/

namespace CountingOMinimal

open MeasureTheory Set Function

open scoped ENNReal

noncomputable section

/-! ## Semialgebraic sets -/

/-- A set is semialgebraic if it belongs to the smallest boolean algebra of subsets of `ℝⁿ`
containing the sets `{x : p(x) = 0}` and `{x : p(x) < 0}` for real polynomials `p`; this is
the paper's first example of an o-minimal structure in §1 (Tarski--Seidenberg then gives
closure under projections). -/
inductive IsSemialgebraic : (n : ℕ) → Set (Space n) → Prop
  | zero {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
      IsSemialgebraic n {x | MvPolynomial.eval x p = 0}
  | lt {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
      IsSemialgebraic n {x | MvPolynomial.eval x p < 0}
  | empty {n : ℕ} : IsSemialgebraic n ∅
  | compl {n : ℕ} {A : Set (Space n)} :
      IsSemialgebraic n A → IsSemialgebraic n Aᶜ
  | union {n : ℕ} {A B : Set (Space n)} :
      IsSemialgebraic n A → IsSemialgebraic n B → IsSemialgebraic n (A ∪ B)

/-! ## O-minimal structures (Definition 1.2) -/

/-- **Definition 1.2.** An o-minimal structure is a sequence `S = (S_n)_{n ∈ ℕ}` of families of
subsets of `ℝⁿ` such that for each `n`:

(1) `S_n` is a boolean algebra of subsets of `ℝⁿ`;
(2) if `A ∈ S_n` then `ℝ × A ∈ S_{n+1}` and `A × ℝ ∈ S_{n+1}`;
(3) `{(x_1, …, x_n) : x_i = x_j} ∈ S_n` for `1 ≤ i < j ≤ n`;
(4) if `π : ℝ^{n+1} → ℝⁿ` is the projection onto the first `n` coordinates and `A ∈ S_{n+1}`,
    then `π(A) ∈ S_n`;
(5) `{r} ∈ S_1` for every `r ∈ ℝ` and `{(x, y) ∈ ℝ² : x < y} ∈ S_2`;
(6) the only sets in `S_1` are the finite unions of intervals and points;

and, as assumed from §1 on in the paper, `S` contains all semialgebraic sets. -/
structure OMinStructure where
  /-- `S_n`: the family of definable subsets of `ℝⁿ`. -/
  Definable : (n : ℕ) → Set (Space n) → Prop
  /-- (1) `∅ ∈ S_n`. -/
  definable_empty : ∀ n : ℕ, Definable n ∅
  /-- (1) `S_n` is closed under complements. -/
  definable_compl : ∀ (n : ℕ) {A : Set (Space n)}, Definable n A → Definable n Aᶜ
  /-- (1) `S_n` is closed under finite unions. -/
  definable_union : ∀ (n : ℕ) {A B : Set (Space n)},
    Definable n A → Definable n B → Definable n (A ∪ B)
  /-- (2) `ℝ × A ∈ S_{n+1}` for `A ∈ S_n`. -/
  definable_cons : ∀ (n : ℕ) {A : Set (Space n)}, Definable n A → Definable (n + 1) {p | init p ∈ A}
  /-- (2) `ℝ × A ∈ S_{n+1}` for `A ∈ S_n` (the first coordinate is free, the last `n` lie in `A`;
  the companion `definable_cons` is the other half of (2), `A × ℝ`). -/
  definable_snoc : ∀ (n : ℕ) {A : Set (Space n)},
    Definable n A → Definable (n + 1) {p | (fun j : Fin n => p (Fin.succ j)) ∈ A}
  /-- (3) the coordinate hyperplane `{x : x_i = x_j}` is in `S_n`. -/
  definable_eq : ∀ (n : ℕ) (i j : Fin n), Definable n {x | x i = x j}
  /-- (4) `S_n` is closed under projection onto the first `n` coordinates. -/
  definable_proj : ∀ (n : ℕ) {A : Set (Space (n + 1))},
    Definable (n + 1) A → Definable n {x | ∃ t : ℝ, snocPt x t ∈ A}
  /-- (5) `{r} ∈ S_1` for every `r ∈ ℝ`. -/
  definable_point : ∀ r : ℝ, Definable 1 {x | x 0 = r}
  /-- (5) `{(x, y) : x < y} ∈ S_2`. -/
  definable_lt : Definable 2 {x | x 0 < x 1}
  /-- (6) o-minimality: every definable subset of `ℝ` is a finite union of intervals and
  points.  (Davenport's `IsUnionOfIntervals h` is "at most `h` intervals".) -/
  ominimal : ∀ A : Set (Space 1), Definable 1 A →
    ∃ h : ℕ, Davenport.IsUnionOfIntervals h {t : ℝ | (fun _ : Fin 1 => t) ∈ A}
  /-- The standing assumption of the paper: every semialgebraic set is definable. -/
  semialgebraic : ∀ (n : ℕ) {A : Set (Space n)}, IsSemialgebraic n A → Definable n A

namespace OMinStructure

variable (S : OMinStructure)

/-- The paper's terminology: `A ⊆ ℝⁿ` is *definable* (in `S`) if `A ∈ S_n`. -/
def IsDefinable (n : ℕ) (A : Set (Space n)) : Prop := S.Definable n A

/-- A subset of `ℝ^{m+n}` is a *definable family* if it is definable (paper §1). -/
def IsDefinableFamily {m n : ℕ} (Z : Set (Space (m + n))) : Prop := S.Definable (m + n) Z

/-- **Definition 3.2.** `f : X → ℝᵏ` is definable if its graph is definable. -/
def IsDefinableMap {n k : ℕ} (f : Space n → Space k) : Prop :=
  S.Definable (n + k) (graphOf f)

/-- The paper's second sentence of Definition 3.2: `f` is bounded if its graph is bounded. -/
def IsBoundedMap {n k : ℕ} (f : Space n → Space k) : Prop :=
  Bornology.IsBounded (graphOf f)

end OMinStructure

/-! ## Cells and dimension (Definitions 3.3 – 3.7) -/

/-- **Definition 3.3.** The cells of `S`, by induction on the dimension, carrying their
dimension `i_1 + ⋯ + i_n` as an index.

* a `(0)`-cell is a point of `ℝ`, a `(1)`-cell is a nonempty open interval of `ℝ`, endpoints
  in `EReal` so that infinite endpoints are allowed as in the paper (`(-∞, b)`, `(a, ∞)`,
  `ℝ = (-∞, ∞)`);
* if `X` is a cell in `ℝⁿ` of dimension `d` and `f : ℝⁿ → ℝ` is definable and continuous on
  `X`, then its graph over `X` is a cell in `ℝⁿ⁺¹` of dimension `d`;
* if moreover `f < g` on `X`, then the region between the graphs of `f` and `g` over `X` is a
  cell in `ℝⁿ⁺¹` of dimension `d + 1`.

In both the graph and the interval case the paper requires `f`, `g ∈ C_∞(X)`, i.e. definable and
continuous on `X` (or identically `±∞`); without the continuity the region `(f, g)_X` need not be
connected, so Lemma 3.4 would be false. The constructors therefore carry `ContinuousOn` and the
definability of the graph (an identically infinite `f` has empty graph, which is definable).

(In the paper `f` and `g` range over `C_∞(X) = C(X) ∪ {±∞}`; the definability requirement on
`f` is recorded in the graph case, the order condition `f < g` in both, and the extended
values are `EReal`.) -/
inductive IsCell (S : OMinStructure) : (n : ℕ) → Set (Space n) → ℕ → Prop
  | point (r : ℝ) : IsCell S 1 {x | x 0 = r} 0
  | interval (a b : EReal) (h : a < b) :
      IsCell S 1 {x | a < (x 0 : EReal) ∧ (x 0 : EReal) < b} 1
  | graph {n : ℕ} {X : Set (Space n)} {d : ℕ} {f : Space n → ℝ} (hX : IsCell S n X d)
      (hf : ContinuousOn f X)
      (hd : S.Definable (n + 1) {p | init p ∈ X ∧ lastCoord p = f (init p)}) :
      IsCell S (n + 1) {p | init p ∈ X ∧ lastCoord p = f (init p)} d
  | ivl {n : ℕ} {X : Set (Space n)} {d : ℕ} {f g : Space n → EReal} (hX : IsCell S n X d)
      (hf : ContinuousOn f X) (hg : ContinuousOn g X)
      (hfd : S.Definable (n + 1) {p | init p ∈ X ∧ f (init p) = (lastCoord p : EReal)})
      (hgd : S.Definable (n + 1) {p | init p ∈ X ∧ g (init p) = (lastCoord p : EReal)})
      (hfg : ∀ x ∈ X, f x < g x) :
      IsCell S (n + 1)
        {p | init p ∈ X ∧ f (init p) < (lastCoord p : EReal) ∧ (lastCoord p : EReal) < g (init p)}
        (d + 1)

/-- **Definition 3.7.** The dimension of a definable set: `max {i_1 + ⋯ + i_n : A contains an
(i_1, …, i_n)-cell}`, and `-∞` (i.e. `⊥` in `WithBot ℕ`) for the empty set.  The supremum ranges over
definable cells contained in `A`, indexed by their dimension. -/
def dim (S : OMinStructure) (n : ℕ) (A : Set (Space n)) : WithBot ℕ :=
  sSup {d : WithBot ℕ | ∃ (C : Set (Space n)) (k : ℕ),
    C ⊆ A ∧ S.Definable n C ∧ IsCell S n C k ∧ (k : WithBot ℕ) = d}

/-- The dimension of `A` as an element of `ℝ≥0∞` (`⊥ = -∞` becomes `0`), so that it can be
compared with the Hausdorff dimension `dimH` (Proposition 5.2). -/
def dimE (S : OMinStructure) (n : ℕ) (A : Set (Space n)) : ℝ≥0∞ :=
  let d : ℕ := (dim S n A).unbotD 0
  (d : ℝ≥0∞)

/-! ## Parameterizations (Definitions 3.9, 3.10, Corollary 3.11) -/

/-- The open unit cube `(0,1)^d ⊆ ℝ^d`, the domain of the parameterizing maps of Definition
3.9. -/
def unitCube (d : ℕ) : Set (Space d) := {x | ∀ i : Fin d, 0 < x i ∧ x i < 1}

/-- **Definition 3.9**, first part.  A parameterization of `A ⊆ ℝⁿ` of dimension `d` is a
finite set `P` of definable functions `φ : (0,1)^d → A` whose images cover `A`. -/
def IsParameterization (S : OMinStructure) {n d : ℕ} (A : Set (Space n))
    (P : Finset (Space d → Space n)) : Prop :=
  (∀ φ ∈ P, S.Definable (d + n) (graphOf φ)) ∧
    (∀ φ ∈ P, MapsTo φ (unitCube d) A) ∧ A ⊆ ⋃ φ ∈ P, φ '' unitCube d

/-- **Definition 3.9**, second part.  `P` is a `p`-parameterization if every `φ ∈ P` is of
class `C^p` and all its partial derivatives of order at most `p` are bounded on `(0,1)^d`. -/
def IsPParameterization (S : OMinStructure) {n d : ℕ} (p : ℕ) (A : Set (Space n))
    (P : Finset (Space d → Space n)) : Prop :=
  IsParameterization S A P ∧
    ∀ φ ∈ P, ContDiffOn ℝ (p : ℕ∞) φ (unitCube d) ∧
      ∀ k ∈ Finset.range (p + 1),
        Bornology.IsBounded ((fun x => iteratedFDeriv ℝ k φ x) '' unitCube d)

/-- A Lipschitz parameterization of `A ⊆ ℝⁿ` by maps `φ : (0,1)^d → A` (Corollary 3.11). -/
def IsLipschitzParameterization (S : OMinStructure) {n d : ℕ} (A : Set (Space n))
    (P : Finset (Space d → Space n)) : Prop :=
  IsParameterization S A P ∧
    ∃ L : NNReal, ∀ φ ∈ P, LipschitzOnWith L φ (unitCube d)

end

end CountingOMinimal
