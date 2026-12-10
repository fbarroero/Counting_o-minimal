/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Paper-literal interface for Barroero--Widmer, *Counting Lattice Points and O-Minimal
Structures*, IMRN 2014.

This file is the single definition layer of the formalization.  Every definition below is the
paper's, with the paper's numbering in the docstring.  Nothing here is proved: the paper's
numbered theorems live in the sibling files `Section2.lean`, ..., `Section7.lean` and
`Theorem13.lean`, as `theorem ... := by sorry` unless the file's own docstring says otherwise
(the proved ones are `Section2.lean` and `Section4.lean`; the status table is in `README.md`).

## Layout

The directory mirrors the paper.  `SectionN.lean` holds §N's paper-literal statements and
`SectionN/` holds their proofs; `Davenport/` is Theorem 1.1, which the rest only uses and which
depends on nothing here.  `Section2.lean` is the one statement file that imports its own proofs
(§2's statements are proved in place, and their objects had to be split off into
`Section2Defs.lean` to keep the imports acyclic); `Section4.lean` imports `Section3/CR/Main.lean`
for the same reason.  Everything is compiled by `lake build`.


## Contents

* `Space`, `pair`, `fiber`: `ℝⁿ`, `(T, x)`, `Z_T`.
* `IsSemialgebraic`: the paper's semialgebraic sets (§1, example (1)).
* `OMinStructure`: Definition 1.2 (an o-minimal structure containing the semialgebraic
  sets, as assumed from §1 on).
* `graphOf`, `graphOn`, `OMinStructure.IsDefinableMap`: Definition 3.2 (definable functions).
* `IsCell`, `dim`: Definitions 3.3 and 3.7 (cells and o-minimal dimension).
* `unitCube`, `IsParameterization`, `IsPParameterization`, `IsLipschitzParameterization`:
  Definition 3.9, Theorem 3.10, Corollary 3.11.
* `Lattice`, `Lattice.covol`, `Lattice.successiveMin`, `Lattice.lambdaProd`: §1, `Λ`,
  `det Λ`, `λ_i`.
* `V`, `V'`: `V_j` of Theorem 1.1 and `V'_j` of Definition 2.3.
* `mainSum`: the error term `∑_{j=0}^{n-1} V_j(Z_T)/(λ_1 ⋯ λ_j)` of Theorem 1.3.
* `End`, `toMatrix`, `ofMatrix`, `endApply`, `endGraph`, `orthogonalGroup`: `ℝ^{n²}`, (3.1)
  and `O_n(ℝ)` (§6).
* `hconst`, `H`: the normalisation constant between `μHE[n]` and Lebesgue measure, and the
  paper's `H^j`.
* `IsJRectifiable`, `IsHJRctifiable`: Definition 5.5.
* `IsDavenportConstant`: §4, "h is a Davenport constant for D".

## Implementation notes

* `ℝⁿ` is `Fin n → ℝ`, so that the coordinate subspaces are `Finset (Fin n)` and Davenport's
  `projVolume` applies verbatim.
* `(T, x) ∈ ℝ^{m+n}` is `Fin.append T x`, so that `T` occupies the first `m` coordinates and
  `x` the last `n`; `fst`/`snd` recover them.  This matches the paper's `(T, x)` and the
  convention of Definition 3.3, where a cell in `ℝⁿ⁺¹` projects onto a cell in `ℝⁿ` along the
  *first* `n` coordinates, the last coordinate being the value of the defining function.
* Constants are never normalised away silently.  `hconst` records the (unknown) ratio
  between Mathlib's `μHE[n]` and Lebesgue measure; see `hconst` below.
-/
import Mathlib
import CountingOMinimal.Davenport.Defs

namespace CountingOMinimal

open MeasureTheory Set Function

open scoped ENNReal

noncomputable section

/-! ## The Euclidean spaces and the coordinate bookkeeping -/

/-- `Space n` is the paper's `ℝⁿ`. -/
abbrev Space (n : ℕ) : Type := Fin n → ℝ

/-- The first `m` coordinates of a point of `ℝ^{m+n}`. -/
def fst {m n : ℕ} (p : Space (m + n)) : Space m := fun i => p (Fin.castAdd n i)

/-- The last `n` coordinates of a point of `ℝ^{m+n}`. -/
def snd {m n : ℕ} (p : Space (m + n)) : Space n := fun j => p (Fin.natAdd m j)

/-- The point `(T, x)` of `ℝ^{m+n}` attached to `T ∈ ℝ^m` and `x ∈ ℝⁿ`, the paper's
notation `(T, x)`. -/
def pair {m n : ℕ} (T : Space m) (x : Space n) : Space (m + n) := Fin.append T x

@[simp]
theorem fst_pair {m n : ℕ} (T : Space m) (x : Space n) : fst (pair T x) = T := by
  funext i
  exact Fin.append_left T x i

@[simp]
theorem snd_pair {m n : ℕ} (T : Space m) (x : Space n) : snd (pair T x) = x := by
  funext j
  exact Fin.append_right T x j

/-- The first `n` coordinates of a point of `ℝⁿ⁺¹`, the projection `ℝⁿ⁺¹ → ℝⁿ` of
Definitions 3.3 and 3.5. -/
def init {n : ℕ} (p : Space (n + 1)) : Space n := fun i => p (Fin.castSucc i)

/-- The last coordinate of a point of `ℝⁿ⁺¹`. -/
def lastCoord {n : ℕ} (p : Space (n + 1)) : ℝ := p (Fin.last n)

/-- The point `(x, t)` of `ℝⁿ⁺¹` attached to `x ∈ ℝⁿ` and `t ∈ ℝ`. -/
def snocPt {n : ℕ} (x : Space n) (t : ℝ) : Space (n + 1) :=
  fun i => if h : (i : ℕ) < n then x ⟨i, h⟩ else t

@[simp]
theorem init_snocPt {n : ℕ} (x : Space n) (t : ℝ) : init (snocPt x t) = x := by
  funext i
  simp only [init, snocPt, Fin.val_castSucc, dite_eq_left i.isLt]

@[simp]
theorem lastCoord_snocPt {n : ℕ} (x : Space n) (t : ℝ) : lastCoord (snocPt x t) = t := by
  simp only [lastCoord, snocPt, Fin.val_last, dite_eq_right (Nat.lt_irrefl n)]

/-- The fiber `Z_T = {x ∈ ℝⁿ : (T, x) ∈ Z}` of the family `Z ⊆ ℝ^{m+n}` (paper §1). -/
def fiber {m n : ℕ} (Z : Set (Space (m + n))) (T : Space m) : Set (Space n) :=
  {x | pair T x ∈ Z}

@[simp]
theorem mem_fiber {m n : ℕ} {Z : Set (Space (m + n))} {T : Space m} {x : Space n} :
    x ∈ fiber Z T ↔ pair T x ∈ Z := Iff.rfl

/-- The paper's hypothesis that the fibers `Z_T` of a family `Z ⊆ ℝ^{m+n}` are bounded. -/
def BoundedFibers {m n : ℕ} (Z : Set (Space (m + n))) : Prop :=
  ∀ T : Space m, Bornology.IsBounded (fiber Z T)

/-- The graph of `f : ℝⁿ → ℝᵏ` as a subset of `ℝ^{n+k}`: the last `k` coordinates are the
values (paper Definition 3.2). -/
def graphOf {n k : ℕ} (f : Space n → Space k) : Set (Space (n + k)) :=
  {p | f (fst p) = snd p}

/-- The graph of a real-valued function as a subset of `ℝⁿ⁺¹` (paper Definition 3.3: the last
coordinate is the value). -/
def graphOn {n : ℕ} (f : Space n → ℝ) : Set (Space (n + 1)) :=
  {p | f (init p) = lastCoord p}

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

-- MERGE: interface (the dimension index `d` of `IsCell` is the encoding of the paper's
-- sequence `(i_1, …, i_n)`: `d = i_1 + … + i_n`, which is all Definition 3.7 uses).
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

-- MERGE: interface (`dim` is the paper's Definition 3.7 read through `IsCell`'s dimension
-- index; `sSup ∅ = ⊥ = -∞` is what makes `dim ∅ = -∞`).
/-- **Definition 3.7.** The dimension of a definable set: `max {i_1 + ⋯ + i_n : S contains an
(i_1, …, i_n)-cell}`, and `-∞` (i.e. `⊥` in `WithBot ℕ`) for the empty set.  On a cell of the
interface's `IsCell` the two notions of dimension agree by construction.  Only *definable*
cells are counted, as in the paper, where every cell is definable by construction (the
interface's `IsCell` records the definability of the defining function only in its `graph`
case). -/
def dim (S : OMinStructure) (n : ℕ) (A : Set (Space n)) : WithBot ℕ :=
  sSup {d : WithBot ℕ | ∃ (C : Set (Space n)) (k : ℕ),
    C ⊆ A ∧ S.Definable n C ∧ IsCell S n C k ∧ (k : WithBot ℕ) = d}

-- MERGE: interface (convenience: the same dimension as an `ℝ≥0∞`, for comparison with
-- Mathlib's Hausdorff dimension `dimH` in Proposition 5.2; `⊥ ↦ 0`).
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

/-! ## Geometry of numbers: lattices, successive minima, covolume (§1, §2) -/

-- MERGE: interface (the paper's `|·|` and its balls `B_0(λ)` are Euclidean, whereas
-- `Space n = Fin n → ℝ` carries the sup norm by default; the Euclidean norm is therefore
-- written out by hand and used in `successiveMin`, `unitBallVolume` and `hconst`).
/-- The Euclidean norm on `ℝⁿ`, the paper's `|·|`. -/
def eucNorm {n : ℕ} (x : Space n) : ℝ := √(∑ i : Fin n, (x i) ^ 2)

/-- `B_j`, the volume of the `j`-dimensional Euclidean unit ball (paper Lemma 2.2). -/
def unitBallVolume (j : ℕ) : ℝ := volume.real {x : Space j | eucNorm x ≤ 1}

-- MERGE: interface (the paper's `Λ` is a full-rank lattice in `ℝⁿ`; the bundled fields
-- `discrete`, `span_top`, `covol_pos` are the content of that phrase, not extra hypotheses).
/-- A lattice `Λ ⊆ ℝⁿ` (paper §1): a discrete `ℤ`-submodule of `ℝⁿ` of full rank (so `Λ` is
closed, and its covolume `det Λ` is finite and positive). -/
structure Lattice (n : ℕ) where
  /-- The underlying `ℤ`-submodule of `ℝⁿ`. -/
  toSubmodule : Submodule ℤ (Space n)
  /-- `Λ` is discrete. -/
  discrete : DiscreteTopology toSubmodule
  /-- `Λ` has full rank: it spans `ℝⁿ` over `ℝ`. -/
  span_top : Submodule.span ℝ (toSubmodule : Set (Space n)) = ⊤
  /-- `det Λ > 0`. -/
  covol_pos : 0 < ZLattice.covolume toSubmodule

attribute [instance] Lattice.discrete

namespace Lattice

variable {n : ℕ}

/-- The covolume `det Λ` of a lattice, the paper's `det Λ` (§1, §2). -/
def covol (Λ : Lattice n) : ℝ := ZLattice.covolume Λ.toSubmodule

/-- The underlying set of the lattice, for the intersections `Λ ∩ Z_T`. -/
def carrier (Λ : Lattice n) : Set (Space n) := Λ.toSubmodule

/-- `|Λ ∩ D|`, the number `|Z_T ∩ Λ|` of points of the lattice in `D` (paper Theorem 1.3);
`0` if `D` is unbounded. -/
def count (Λ : Lattice n) (D : Set (Space n)) : ℕ := (D ∩ Λ.carrier).ncard

/-- The `i`-th successive minimum `λ_{i+1}` of `Λ` with respect to the zero-centred Euclidean
unit ball (paper §1): the infimum of the `λ` such that `B_0(λ) ∩ Λ` contains `i + 1` linearly
independent vectors.  (Indexed by `Fin n`, so `successiveMin Λ i` is the paper's `λ_{i+1}`.) -/
def successiveMin (Λ : Lattice n) (i : Fin n) : ℝ :=
  sInf {lam : ℝ | ∃ v : Fin (i.val + 1) → Space n,
    (∀ k, v k ∈ Λ.toSubmodule) ∧ LinearIndependent ℝ v ∧ ∀ k, eucNorm (v k) ≤ lam}

/-- The product `λ_1 ⋯ λ_j` of the first `j` successive minima, indexed by `Fin n` so that
`lambdaProd Λ i` is `λ_1 ⋯ λ_{i+1}`; for `i = 0` it is the empty product `1`. -/
def lambdaProd (Λ : Lattice n) (i : Fin n) : ℝ :=
  ∏ k : Fin i.val, successiveMin Λ (Fin.castLE (Nat.le_of_lt i.isLt) k)

end Lattice

/-! ## The volumes `V_j` and `V'_j` (Theorem 1.1, Definition 2.3) -/

/-- `V_j(D)`: the sum of the `j`-dimensional volumes of the orthogonal projections of `D` onto
the `j`-dimensional coordinate subspaces of `ℝⁿ` (paper Theorem 1.1), with the paper's
convention `V_0(D) = 1`.

This is Davenport's `projVolume` — the sum over `s : Finset (Fin n)` with `#s = j` of the volume
of the coordinate projection `s.restrict '' D` — with the value at `j = 0` replaced by the
paper's convention (Davenport's `projVolume D 0` is `1` for nonempty `D` and `0` for empty
`D`). -/
def V (n : ℕ) (D : Set (Space n)) (j : ℕ) : ℝ :=
  if j = 0 then 1 else Davenport.projVolume D j

-- MERGE: interface (the orthonormal-system encoding of a `j`-dimensional subspace, used only
-- to define `V'`; see the docstring of `V'`).
/-- An orthonormal system of `j` vectors in `ℝⁿ`: the data of a `j`-dimensional linear subspace
of `ℝⁿ` together with an orthonormal basis of it.  Every `j`-dimensional subspace is the span
of such a system. -/
def OrthonormalSystem (j n : ℕ) (e : Fin j → Space n) : Prop :=
  ∀ k l : Fin j, (∑ i : Fin n, e k i * e l i) = if k = l then 1 else 0

/-- The coefficient vector of the orthogonal projection of `x` onto the span of the
orthonormal system `e`. -/
def projCoeff {j n : ℕ} (e : Fin j → Space n) (x : Space n) : Space j :=
  fun k => ∑ i : Fin n, e k i * x i

-- MERGE: interface (`V'` is Definition 2.3 with "`j`-dimensional linear subspace" encoded as
-- the span of an orthonormal system: Mathlib has no measure on `Submodule ℝ (Fin n → ℝ)`, so
-- the `j`-volume of the projection is the Lebesgue volume of the coefficient vectors).
/-- **Definition 2.3.** `V'_j(D)`: the supremum of the volumes of the orthogonal projections of
`D` onto the `j`-dimensional linear subspaces of `ℝⁿ`, and `V'_0(D) = 1`.

The supremum is taken over orthonormal systems `e : Fin j → ℝⁿ`, i.e. over orthonormal bases of
the `j`-dimensional subspaces; the `j`-volume of the orthogonal projection onto the span of `e`
is the Lebesgue volume in `ℝ^j` of the coefficient vectors `projCoeff e x`, `x ∈ D`, which does
not depend on the choice of orthonormal basis. -/
def V' (n : ℕ) (D : Set (Space n)) (j : ℕ) : ℝ :=
  if j = 0 then 1 else
    sSup {t : ℝ | ∃ e : Fin j → Space n, OrthonormalSystem j n e ∧
      t = volume.real (projCoeff e '' D)}

-- MERGE: interface (convenience: the paper's error term as a single function).
/-- The error term of Theorem 1.3: `∑_{j=0}^{n-1} V_j(Z_T) / (λ_1 ⋯ λ_j)`, indexed by `Fin n`
(`V D 0 = 1` and `lambdaProd Λ 0 = 1` give the term `1` for `j = 0`). -/
def mainSum {n : ℕ} (Λ : Lattice n) (D : Set (Space n)) : ℝ :=
  ∑ i : Fin n, V n D i.val / Lattice.lambdaProd Λ i

/-! ## Endomorphisms and the orthogonal group (§3, §6) -/

-- MERGE: interface (the identification of endomorphisms with `ℝ^{n²}` is the paper's, §3).
/-- The space of endomorphisms of `ℝⁿ`, identified with `ℝ^{n²}` as in §3 (an endomorphism is
identified with the vector of images of the standard basis). -/
abbrev End (n : ℕ) : Type := Space (n * n)

/-- The matrix attached to a point of `ℝ^{n²}`: `toMatrix p i j = p_{ij}`. -/
def toMatrix {n : ℕ} (p : End n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => p (finProdFinEquiv (i, j))

/-- The point of `ℝ^{n²}` attached to a matrix. -/
def ofMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : End n :=
  fun k => A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

@[simp]
theorem toMatrix_ofMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : toMatrix (ofMatrix A) = A := by
  funext i j
  simp [toMatrix, ofMatrix]

/-- The action `(φ, x) ↦ φ(x)` of an endomorphism on a point, as a map `ℝⁿ → ℝⁿ`. -/
def endApply {n : ℕ} (p : End n) (x : Space n) : Space n := (toMatrix p).mulVec x

/-- The graph `{(φ, x, y) : y = φ(x)}` of the action of endomorphisms, the set (3.1) of the
paper: a subset of `ℝ^{n² + 2n}`. -/
def endGraph (n : ℕ) : Set (Space (n * n + (n + n))) :=
  {p | endApply (fst (m := n * n) (n := n + n) p) (fst (m := n) (n := n) (snd (m := n * n) (n := n + n) p))
      = snd (m := n) (n := n) (snd (m := n * n) (n := n + n) p)}

-- MERGE: interface (invented: the paper's `‖φ‖_op` in Lemma 5.1 is the Euclidean operator
-- norm, whereas `Space n` carries the sup norm, for which a Euclidean orthogonal projection
-- can have operator norm > 1.  `eucOpNorm` is the paper's).
-- DEFECT REPAIRED: this was defined with `sSup`, but the defining set `{c | ∀ x, |φ x| ≤ c |x|}`
-- is upward closed (`c` in it implies `c + 1` in it), hence unbounded above, and `Real.sSup` of
-- an unbounded set is `0`.  So the old definition was identically zero and made Lemma 5.1 false
-- (machine-checked refutation: `.ultramath/smxg9uxjw/m3/Lemma51.lean`, swarm `smxg9uxjw` m3).
-- The operator norm is the *infimum* of that set, which is what the `sInf` below computes; the
-- set is nonempty and bounded below because `φ` is a continuous linear map on a finite-dimensional
-- space (`eucOpNorm_eq_opNorm` in `Section5/LinearImageBound.lean`).
/-- The Euclidean operator norm `‖φ‖_op` of an endomorphism (paper Lemma 5.1): the least `c`
with `|φ x| ≤ c |x|` for the Euclidean norm `|·| = eucNorm`. -/
def eucOpNorm {n : ℕ} (p : End n) : ℝ :=
  sInf {c : ℝ | ∀ x : Space n, eucNorm (endApply p x) ≤ c * eucNorm x}

-- MERGE: interface (invented: the paper's "φ is an orthogonal projection" in Lemma 5.1,
-- stated intrinsically as symmetry + idempotence of the matrix, which is norm-independent —
-- the sup-norm condition `‖φ‖ ≤ 1` would not cover every Euclidean orthogonal projection).
/-- `φ : End n` is an orthogonal projection (paper Lemma 5.1, second claim): its matrix is
symmetric and idempotent, i.e. it is the orthogonal projection onto its range for the Euclidean
inner product. -/
def IsOrthogonalProjection {n : ℕ} (p : End n) : Prop :=
  Matrix.transpose (toMatrix p) = toMatrix p ∧ toMatrix p * toMatrix p = toMatrix p

/-- `O_n(ℝ) ⊆ ℝ^{n²}`, the orthogonal group, identified with a subset of `ℝ^{n²}` as in §6;
it is a semialgebraic set, defined by polynomial equalities. -/
def orthogonalGroup (n : ℕ) : Set (End n) :=
  {p | toMatrix p ∈ (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ))}

/-! ## Hausdorff measure and its normalisation (§5) -/

-- MERGE: interface (`H` is invented: the paper's `H^j` is the Hausdorff measure for the
-- EUCLIDEAN metric on `ℝⁿ`, whereas `Space n = Fin n → ℝ` carries the sup metric, whose
-- Hausdorff measure is a different (plane-dependent) multiple.  `H` is therefore the Euclidean
-- Hausdorff measure transported along the identity `EuclideanSpace ℝ (Fin n) ≃ Space n`.)
/-- The paper's `H^j`: the `j`-dimensional Hausdorff measure on `ℝⁿ` for the Euclidean metric,
transported along the identity `EuclideanSpace ℝ (Fin n) ≃ Space n` (so that it applies to
subsets of `Space n`). -/
def H (n j : ℕ) : Measure (Space n) :=
  (MeasureTheory.Measure.euclideanHausdorffMeasure j : Measure (EuclideanSpace ℝ (Fin n))).map
    WithLp.ofLp

-- MERGE: interface (`hconst` is invented: the paper identifies `Hⁿ` with `Vol` on `ℝⁿ` and
-- `H^j` with `Vol^j` on a `j`-plane; Mathlib does not prove that its `μHE[n]` is normalised
-- that way, so the ratio is carried here explicitly, measured on the Euclidean unit ball.)
/-- The normalisation constant between the paper's Euclidean `n`-dimensional Hausdorff measure
and Lebesgue measure on `ℝⁿ`: `H n n = hconst n • volume`.  The paper writes `Hⁿ = Vol` on `ℝⁿ`
(and `H^j = Vol^j` on a `j`-plane); Mathlib's `μHE[n]` is *some* additive Haar measure, whose
normalisation is not a proved value, so the constant is carried explicitly here and no
statement in this development identifies `H^j` with `Vol^j` without it. -/
def hconst (n : ℕ) : ℝ :=
  (H n n {x : Space n | eucNorm x ≤ 1}).toReal / (volume {x : Space n | eucNorm x ≤ 1}).toReal

/-! ## Rectifiability (Definition 5.5) -/

/-- **Definition 5.5**, first part.  `A ⊆ ℝⁿ` is `j`-rectifiable if it is the image `f '' B` of a
bounded set `B ⊆ ℝ^j` under a Lipschitz map `f`. -/
def IsJRectifiable {n : ℕ} (A : Set (Space n)) (j : ℕ) : Prop :=
  ∃ (B : Set (Space j)) (L : NNReal) (f : Space j → Space n),
    Bornology.IsBounded B ∧ LipschitzOnWith L f B ∧ f '' B = A

/-- **Definition 5.5**, second part.  `A ⊆ ℝⁿ` is `(H^j, j)`-rectifiable if countably many
`j`-rectifiable sets cover `A` up to an `H^j`-null set (both differences null), and
`H^j(A) < ∞`. -/
def IsHJRctifiable {n : ℕ} (A : Set (Space n)) (j : ℕ) : Prop :=
  ∃ T : Set (Set (Space n)), T.Countable ∧ (∀ A' ∈ T, IsJRectifiable A' j) ∧
    H n j (A \ ⋃₀ T) = 0 ∧ H n j (⋃₀ T \ A) = 0 ∧ H n j A ≠ ⊤

/-- The paper's “`A` is `j`-Hausdorff measurable”: `A` is Carathéodory measurable for `H n j`
(§5, the measurability hypothesis of Lemma 5.1 and of the repaired Theorem 5.7). -/
def HausdorffMeasurable {n : ℕ} (j : ℕ) (A : Set (Space n)) : Prop :=
  ∀ B : Set (Space n), H n j (B ∩ A) + H n j (B \ A) = H n j B

/-- **Definition 5.5**, in Federer's form: `A` is `(H^j, j)`-rectifiable if it is
`j`-Hausdorff measurable, countably many `j`-rectifiable sets cover it up to an `H^j`-null set
(both differences null), and `H^j(A) < ∞`.

The measurability clause is Federer's (`Geometric Measure Theory`, 3.2.14) and it is **not**
redundant.  `IsHJRctifiable` above is the paper's paraphrase, which drops it; without it the upper
half of Theorem 5.7 is false: for a Vitali set `V ⊆ ℝ`, the diagonal `{(t,t) : t ∈ V}` is
`1`-rectifiable, has `H^1 > 0`, and both coordinate multiplicity integrals vanish, because Lean's
`∫⁻` of a non-measurable function is its *inner* integral.  This is the notion the paper's
Theorem 5.7 has to use; see `docs/plan.md` §5ag. -/
def IsHJRctifiableMeas {n : ℕ} (A : Set (Space n)) (j : ℕ) : Prop :=
  HausdorffMeasurable j A ∧ IsHJRctifiable A j

/-! ## Davenport constants (§4) -/

/-- The paper's §4 terminology: `h` is a *Davenport constant* for `D ⊆ ℝⁿ` if `D` satisfies
conditions (1) and (2) of Theorem 1.1 with `h` intervals (Davenport's `Conditions`). -/
def IsDavenportConstant {n : ℕ} (h : ℕ) (D : Set (Space n)) : Prop :=
  Davenport.Conditions h D

end

end CountingOMinimal
