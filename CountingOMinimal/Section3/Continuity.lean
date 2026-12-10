/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Continuity of definable functions, off a finite set

This file proves the **first half of the monotonicity theorem** (van den Dries, *Tame Topology and
O-Minimal Structures*, Theorem 3.1.2; Marker, *Model Theory*, §3.1): a definable function
`f : ℝ → ℝ` is discontinuous only at **finitely many** points.

The proof uses no cell decomposition and no monotonicity theorem; the only inputs are the
o-minimality axiom (via `definable_finite_of_no_interval` and `exists_interval_of_cover`, see
`Ominimal1D.lean`).

## The idea

Write `c = 1/(n+1)` and call `x` an **up-jump point of size `c`** if

  `∀ δ > 0, ∃ x', |x' - x| < δ ∧ f x + c < f x'`

and a **down-jump point** if the same holds with `f x' < f x - c`.

* If every point of an interval `J` is an up-jump point of size `c > 0`, then `f` is *unbounded
  above* on `J` (given a bound `β = sSup (f '' J)`, a point `x` with `f x > β - c/2` has a point
  `x'` arbitrarily close with `f x' > f x + c > β`).  But o-minimality puts a bound on some
  subinterval of `J` (the definable sets `{f ≤ m}` cover `J`), contradiction.  Symmetrically for
  down-jumps.  Hence no interval consists of jump points.
* The **set of discontinuities is definable**: `f` is discontinuous at `x` iff
  `∃ ε > 0, ∀ δ > 0, ∃ x', |x' - x| < δ ∧ |f x' - f x| ≥ ε` (pure logic, with `ε`, `δ` real
  parameters), and this is a first-order formula over the graph of `f`.
* It is contained in the union over `n` of the *definable* "level-`n` jump" sets, so if it
  contained an interval, one level-`n` set would contain one, hence so would its up- or its down-jump
  part.  Contradiction.
* A definable subset of `ℝ` containing no nondegenerate interval is finite
  (`definable_finite_of_no_interval`).
-/
import CountingOMinimal.Section3.FibreCard

open Set Function
open scoped ENNReal

namespace CountingOMinimal
noncomputable section

variable (S : OMinStructure)

/-! ## 1. Coordinate conditions -/

/-- `{p : Space n | p i < p j}` is definable. -/
theorem def_coord_lt {n : ℕ} (i j : Fin n) : S.Definable n {p : Space n | p i < p j} := by
  have h := S.semialgebraic n
    (IsSemialgebraic.lt (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial (Fin n) ℝ))
  convert h using 2
  ext p
  simp only [MvPolynomial.eval_sub, MvPolynomial.eval_X]
  constructor <;> intro hp <;> linarith

/-- `{p : Space n | p i < p j + p k}` is definable. -/
theorem def_coord_lt_add {n : ℕ} (i j k : Fin n) :
    S.Definable n {p : Space n | p i < p j + p k} := by
  have h := S.semialgebraic n
    (IsSemialgebraic.lt (MvPolynomial.X i - MvPolynomial.X j - MvPolynomial.X k :
      MvPolynomial (Fin n) ℝ))
  convert h using 2
  ext p
  simp only [MvPolynomial.eval_sub, MvPolynomial.eval_X]
  constructor <;> intro hp <;> linarith

/-- `{p : Space n | p i + p j < p k}` is definable. -/
theorem def_coord_add_lt {n : ℕ} (i j k : Fin n) :
    S.Definable n {p : Space n | p i + p j < p k} := by
  have h := S.semialgebraic n
    (IsSemialgebraic.lt (MvPolynomial.X i + MvPolynomial.X j - MvPolynomial.X k :
      MvPolynomial (Fin n) ℝ))
  convert h using 2
  ext p
  simp only [MvPolynomial.eval_sub, MvPolynomial.eval_add, MvPolynomial.eval_X]
  constructor <;> intro hp <;> linarith

/-- `{p : Space n | c < p i}` is definable. -/
theorem def_coord_const_lt {n : ℕ} (c : ℝ) (i : Fin n) :
    S.Definable n {p : Space n | c < p i} := by
  have h := S.semialgebraic n
    (IsSemialgebraic.lt (MvPolynomial.C c - MvPolynomial.X i : MvPolynomial (Fin n) ℝ))
  convert h using 2
  ext p
  simp only [MvPolynomial.eval_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
  constructor <;> intro hp <;> linarith

/-- `{p : Space n | p i < c}` is definable. -/
theorem def_coord_lt_const {n : ℕ} (i : Fin n) (c : ℝ) :
    S.Definable n {p : Space n | p i < c} := by
  have h := S.semialgebraic n
    (IsSemialgebraic.lt (MvPolynomial.X i - MvPolynomial.C c : MvPolynomial (Fin n) ℝ))
  convert h using 2
  ext p
  simp only [MvPolynomial.eval_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
  constructor <;> intro hp <;> linarith

/-! ## 2. The graph of a definable function, at arbitrary coordinates -/

/-- The graph of `f : ℝ → ℝ` as a subset of `Space 2` (first coordinate `x`, second `f x`). -/
def graphF (f : ℝ → ℝ) : Set (Space 2) := {p | p 1 = f (p 0)}

/-- **Any two coordinates of `Space n` can be constrained to lie on the graph of `f`.** -/
theorem def_graph_at {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f)) {n : ℕ} (i j : Fin n) :
    S.Definable n {p : Space n | p j = f (p i)} := by
  classical
  let e : Fin 2 → Fin n := fun k => if k = 0 then i else j
  have he0 : e 0 = i := by simp [e]
  have he1 : e 1 = j := by
    have : (1 : Fin 2) ≠ 0 := by decide
    simp [e, this]
  have h := definable_coordMap_preimage S e hf
  convert h using 2
  ext p
  simp only [graphF, Set.mem_ofPred_eq, coordMap_apply, he0, he1]

/-- `{p : Space n | p i + c < p k}` is definable. -/
theorem def_coord_add_const_lt {n : ℕ} (i : Fin n) (c : ℝ) (k : Fin n) :
    S.Definable n {p : Space n | p i + c < p k} := by
  have h := S.semialgebraic n
    (IsSemialgebraic.lt (MvPolynomial.X i + MvPolynomial.C c - MvPolynomial.X k :
      MvPolynomial (Fin n) ℝ))
  convert h using 2
  ext p
  simp only [MvPolynomial.eval_sub, MvPolynomial.eval_add, MvPolynomial.eval_X,
    MvPolynomial.eval_C]
  constructor <;> intro hp <;> linarith

/-- `{p : Space n | p i < p j + c}` is definable. -/
theorem def_coord_lt_add_const {n : ℕ} (i : Fin n) (j : Fin n) (c : ℝ) :
    S.Definable n {p : Space n | p i < p j + c} := by
  have h := S.semialgebraic n
    (IsSemialgebraic.lt (MvPolynomial.X i - MvPolynomial.X j - MvPolynomial.C c :
      MvPolynomial (Fin n) ℝ))
  convert h using 2
  ext p
  simp only [MvPolynomial.eval_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
  constructor <;> intro hp <;> linarith

/-! ## 3. The generic "arbitrarily close witnesses" construction -/

/-- The set of `(x, y, δ, x', y')` with `(x,y)` and `(x',y')` on the graph of `f`, `δ > 0`,
`|x' - x| < δ`, and the extra condition `K`. -/
def jumpBig (f : ℝ → ℝ) (K : Set (Space 5)) : Set (Space 5) :=
  {p | p 1 = f (p 0)} ∩ {p | p 4 = f (p 3)} ∩ {p | 0 < p 2} ∩
    {p | p 3 < p 0 + p 2} ∩ {p | p 0 < p 3 + p 2} ∩ K

theorem definable_jumpBig {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f)) {K : Set (Space 5)}
    (hK : S.Definable 5 K) : S.Definable 5 (jumpBig f K) := by
  have h1 := def_graph_at S hf (n := 5) 0 1
  have h2 := def_graph_at S hf (n := 5) 3 4
  have h3 := def_coord_const_lt S (n := 5) 0 2
  have h4 := def_coord_lt_add S (n := 5) 3 0 2
  have h5 := def_coord_lt_add S (n := 5) 0 3 2
  have h6 : S.Definable 5 ({p : Space 5 | p 1 = f (p 0)} ∩ {p : Space 5 | p 4 = f (p 3)} ∩
      {p : Space 5 | 0 < p 2} ∩ {p : Space 5 | p 3 < p 0 + p 2} ∩
      {p : Space 5 | p 0 < p 3 + p 2}) :=
    lemma_3_1_i_proof S
      (lemma_3_1_i_proof S (lemma_3_1_i_proof S (lemma_3_1_i_proof S h1 h2) h3)
        h4) h5
  exact lemma_3_1_i_proof S h6 hK

/-- `Space 1` is `ℝ`: a one-tuple is determined by its coordinate. -/
theorem space1_eq (z : Space 1) : z = fun _ : Fin 1 => z 0 := by
  funext i
  rw [Subsingleton.elim i 0]

/-- For a set `K` of "jump conditions" in `Space 5`, the set of `(x,y)` such that for every `δ > 0`
there are `x'`, `y'` with `(x,y,δ,x',y')` satisfying `K` (and the graph/proximity conditions). -/
def forallDelta (f : ℝ → ℝ) (K : Set (Space 5)) : Set (Space 2) :=
  {q : Space 2 | ∀ z : Space 1, 0 < z 0 →
    ∃ w : Space 2, pair (pair q z) w ∈ jumpBig f K}

/-- The last coordinate of `pair q z`. -/
theorem pair_last_cont {m : ℕ} (q : Space m) (z : Space 1) : (pair q z) (Fin.last m) = z 0 := by
  have h : (Fin.last m : Fin (m + 1)) = Fin.natAdd m (0 : Fin 1) := Fin.ext rfl
  rw [pair, h, Fin.append_right]

/-- The complement form of `forallDelta`, as produced by the projections. -/
theorem forallDelta_eq (f : ℝ → ℝ) (K : Set (Space 5)) :
    forallDelta f K = {q : Space 2 | ∃ z : Space 1,
      pair q z ∈ {q : Space 3 | 0 < q 2 ∧
        q ∉ {q : Space 3 | ∃ w : Space 2, pair q w ∈ jumpBig f K}}}ᶜ := by
  ext q
  simp only [forallDelta, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_inter_iff]
  have hcoord : ∀ z : Space 1, (pair q z) 2 = z 0 := fun z => pair_last_cont q z
  constructor
  · rintro h ⟨z, hz, hno⟩
    obtain ⟨w, hw⟩ := h z (by rw [hcoord] at hz; exact hz)
    exact hno ⟨w, hw⟩
  · intro h z hz
    by_contra hcon
    exact h ⟨z, by rw [hcoord]; exact hz, hcon⟩

/-- **`forallDelta` is definable.** -/
theorem definable_forallDelta {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f)) {K : Set (Space 5)}
    (hK : S.Definable 5 K) : S.Definable 2 (forallDelta f K) := by
  have hB : S.Definable 5 (jumpBig f K) := definable_jumpBig S hf hK
  have h1 : S.Definable 3 {q : Space 3 | ∃ w : Space 2, pair q w ∈ jumpBig f K} :=
    definable_projLast S 2 hB
  have h2 : S.Definable 3 {q : Space 3 | 0 < q 2 ∧
      q ∉ {q : Space 3 | ∃ w : Space 2, pair q w ∈ jumpBig f K}} :=
    lemma_3_1_i_proof S (def_coord_const_lt S (n := 3) 0 2) (S.definable_compl 3 h1)
  have h3 : S.Definable 2 {q : Space 2 | ∃ z : Space 1,
      pair q z ∈ {q : Space 3 | 0 < q 2 ∧
        q ∉ {q : Space 3 | ∃ w : Space 2, pair q w ∈ jumpBig f K}}} :=
    definable_projLast S 1 h2
  have h4 := S.definable_compl 2 h3
  rw [forallDelta_eq]
  exact h4

/-! ## 4. The three jump sets in the plane -/

theorem pp0 (q : Space 2) (z : Space 1) (w : Space 2) : (pair (pair q z) w) 0 = q 0 := by
  have h1 : (0 : Fin 5) = Fin.castAdd 2 (0 : Fin 3) := Fin.ext rfl
  have h2 : (0 : Fin 3) = Fin.castAdd 1 (0 : Fin 2) := Fin.ext rfl
  simp only [pair]
  rw [h1, Fin.append_left, h2, Fin.append_left]

theorem pp1 (q : Space 2) (z : Space 1) (w : Space 2) : (pair (pair q z) w) 1 = q 1 := by
  have h1 : (1 : Fin 5) = Fin.castAdd 2 (1 : Fin 3) := Fin.ext rfl
  have h2 : (1 : Fin 3) = Fin.castAdd 1 (1 : Fin 2) := Fin.ext rfl
  simp only [pair]
  rw [h1, Fin.append_left, h2, Fin.append_left]

theorem pp2 (q : Space 2) (z : Space 1) (w : Space 2) : (pair (pair q z) w) 2 = z 0 := by
  have h1 : (2 : Fin 5) = Fin.castAdd 2 (2 : Fin 3) := Fin.ext rfl
  have h2 : (2 : Fin 3) = Fin.natAdd 2 (0 : Fin 1) := Fin.ext rfl
  simp only [pair]
  rw [h1, Fin.append_left, h2, Fin.append_right]

theorem pp3 (q : Space 2) (z : Space 1) (w : Space 2) : (pair (pair q z) w) 3 = w 0 := by
  have h1 : (3 : Fin 5) = Fin.natAdd 3 (0 : Fin 2) := Fin.ext rfl
  simp only [pair]
  rw [h1, Fin.append_right]

theorem pp4 (q : Space 2) (z : Space 1) (w : Space 2) : (pair (pair q z) w) 4 = w 1 := by
  have h1 : (4 : Fin 5) = Fin.natAdd 3 (1 : Fin 2) := Fin.ext rfl
  simp only [pair]
  rw [h1, Fin.append_right]

theorem pair_two_coord0 (a b : Space 1) : (pair a b) 0 = a 0 := by
  have h : (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) := Fin.ext rfl
  simp only [pair]
  rw [h, Fin.append_left]

theorem pair_two_coord1 (a b : Space 1) : (pair a b) 1 = b 0 := by
  have h : (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) := Fin.ext rfl
  simp only [pair]
  rw [h, Fin.append_right]

theorem pair_two_last (q : Space 2) (z : Space 1) : (pair q z) 2 = z 0 := by
  have h : (2 : Fin 3) = Fin.last 2 := Fin.ext rfl
  rw [h, pair_last_cont]

theorem big0 (g h : Space 1) (z : Space 1) (w : Space 2) :
    (pair (pair (pair g h) z) w) 0 = g 0 := by
  rw [pp0, pair_two_coord0]

theorem big1 (g h : Space 1) (z : Space 1) (w : Space 2) :
    (pair (pair (pair g h) z) w) 1 = h 0 := by
  rw [pp1, pair_two_coord1]

theorem big2 (g h : Space 1) (z : Space 1) (w : Space 2) :
    (pair (pair (pair g h) z) w) 2 = z 0 := by
  rw [pp2]

theorem big3 (g h : Space 1) (z : Space 1) (w : Space 2) :
    (pair (pair (pair g h) z) w) 3 = w 0 := by
  rw [pp3]

theorem big4 (g h : Space 1) (z : Space 1) (w : Space 2) :
    (pair (pair (pair g h) z) w) 4 = w 1 := by
  rw [pp4]

/-- Membership in `jumpBig`, in terms of the coordinates of the tuple. -/
theorem mem_jumpBig_iff (f : ℝ → ℝ) (K : Set (Space 5)) (g h z : Space 1) (w : Space 2) :
    pair (pair (pair g h) z) w ∈ jumpBig f K ↔
      (h 0 = f (g 0) ∧ w 1 = f (w 0) ∧ 0 < z 0 ∧ w 0 < g 0 + z 0 ∧ g 0 < w 0 + z 0 ∧
        pair (pair (pair g h) z) w ∈ K) := by
  simp only [jumpBig, Set.mem_inter_iff, Set.mem_ofPred_eq, big0, big1, big2, big3, big4]
  tauto

/-- The jump condition "the value at the second point is above the value at the first by more
than `c`", as a subset of `Space 5`. -/
def upK (c : ℝ) : Set (Space 5) := {p : Space 5 | p 1 + c < p 4}

/-- The jump condition "the value at the second point is below the value at the first by more
than `c`". -/
def downK (c : ℝ) : Set (Space 5) := {p : Space 5 | p 4 + c < p 1}

theorem definable_upK (c : ℝ) : S.Definable 5 (upK c) := def_coord_add_const_lt S 1 c 4

theorem definable_downK (c : ℝ) : S.Definable 5 (downK c) := def_coord_add_const_lt S 4 c 1

/-- The set of `(x,y)` with `y = f x` and: for every `δ > 0` there is `x'` with `|x' - x| < δ`
and `f x + c < f x'`. -/
def upSet (f : ℝ → ℝ) (c : ℝ) : Set (Space 2) := forallDelta f (upK c)

/-- The set of `(x,y)` with `y = f x` and: for every `δ > 0` there is `x'` with `|x' - x| < δ`
and `f x' < f x - c`. -/
def downSet (f : ℝ → ℝ) (c : ℝ) : Set (Space 2) := forallDelta f (downK c)

theorem definable_upSet {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f)) (c : ℝ) :
    S.Definable 2 (upSet f c) :=
  definable_forallDelta S hf (definable_upK S c)

theorem definable_downSet {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f)) (c : ℝ) :
    S.Definable 2 (downSet f c) :=
  definable_forallDelta S hf (definable_downK S c)

/-- The set of up-jump points of `f` of size `c`, as a subset of `Space 1`. -/
def upJumpSet (f : ℝ → ℝ) (c : ℝ) : Set (Space 1) :=
  {x : Space 1 | ∃ z : Space 1, pair x z ∈ upSet f c}

/-- The set of down-jump points of `f` of size `c`, as a subset of `Space 1`. -/
def downJumpSet (f : ℝ → ℝ) (c : ℝ) : Set (Space 1) :=
  {x : Space 1 | ∃ z : Space 1, pair x z ∈ downSet f c}

theorem definable_upJumpSet {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f)) (c : ℝ) :
    S.Definable 1 (upJumpSet f c) :=
  definable_projLast S 1 (definable_upSet S hf c)

theorem definable_downJumpSet {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f)) (c : ℝ) :
    S.Definable 1 (downJumpSet f c) :=
  definable_projLast S 1 (definable_downSet S hf c)

/-! ## 5. The plain-math versions of the jump conditions -/

/-- `x` is an **up-jump point of size `c`** of `f`: arbitrarily close to `x` there are points whose
value exceeds `f x` by more than `c`. -/
def UpJump (f : ℝ → ℝ) (c : ℝ) : Set ℝ :=
  {x | ∀ d : ℝ, 0 < d → ∃ x' : ℝ, |x' - x| < d ∧ f x + c < f x'}

/-- `x` is a **down-jump point of size `c`** of `f`. -/
def DownJump (f : ℝ → ℝ) (c : ℝ) : Set ℝ :=
  {x | ∀ d : ℝ, 0 < d → ∃ x' : ℝ, |x' - x| < d ∧ f x' < f x - c}

theorem mem_upJumpSet {f : ℝ → ℝ} {c x : ℝ} :
    (fun _ : Fin 1 => x) ∈ upJumpSet f c ↔ x ∈ UpJump f c := by
  simp only [upJumpSet, Set.mem_ofPred_eq, upSet, forallDelta, UpJump]
  constructor
  · rintro ⟨z, hz⟩ d hd
    obtain ⟨w, hw⟩ := hz (fun _ : Fin 1 => d) hd
    rw [mem_jumpBig_iff] at hw
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw
    have hK : f x + c < w 1 := by
      simp only [upK, Set.mem_ofPred_eq, big1, big4] at h6
      linarith
    exact ⟨w 0, by rw [abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩, by rw [← h2]; linarith⟩
  · intro h
    refine ⟨fun _ : Fin 1 => f x, ?_⟩
    intro z hz
    obtain ⟨x', hx'⟩ := h (z 0) hz
    refine ⟨pair (fun _ : Fin 1 => x') (fun _ : Fin 1 => f x'), ?_⟩
    rw [mem_jumpBig_iff]
    simp only [pair_two_coord0, pair_two_coord1]
    refine ⟨trivial, trivial, hz, by linarith [abs_sub_lt_iff.mp hx'.1],
      by linarith [abs_sub_lt_iff.mp hx'.1], ?_⟩
    simp only [upK, Set.mem_ofPred_eq, big1, big4, pair_two_coord1]
    linarith [hx'.2]

theorem mem_downJumpSet {f : ℝ → ℝ} {c x : ℝ} :
    (fun _ : Fin 1 => x) ∈ downJumpSet f c ↔ x ∈ DownJump f c := by
  simp only [downJumpSet, Set.mem_ofPred_eq, downSet, forallDelta, DownJump]
  constructor
  · rintro ⟨z, hz⟩ d hd
    obtain ⟨w, hw⟩ := hz (fun _ : Fin 1 => d) hd
    rw [mem_jumpBig_iff] at hw
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw
    have hK : w 1 + c < f x := by
      simp only [downK, Set.mem_ofPred_eq, big1, big4] at h6
      linarith
    exact ⟨w 0, by rw [abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩, by rw [← h2]; linarith⟩
  · intro h
    refine ⟨fun _ : Fin 1 => f x, ?_⟩
    intro z hz
    obtain ⟨x', hx'⟩ := h (z 0) hz
    refine ⟨pair (fun _ : Fin 1 => x') (fun _ : Fin 1 => f x'), ?_⟩
    rw [mem_jumpBig_iff]
    simp only [pair_two_coord0, pair_two_coord1]
    refine ⟨trivial, trivial, hz, by linarith [abs_sub_lt_iff.mp hx'.1],
      by linarith [abs_sub_lt_iff.mp hx'.1], ?_⟩
    simp only [downK, Set.mem_ofPred_eq, big1, big4, pair_two_coord1]
    linarith [hx'.2]

/-! ## 6. The discontinuity set -/

theorem tt0 (g h e z : Space 1) (w : Space 2) :
    (pair (pair (pair (pair g h) e) z) w) 0 = g 0 := by
  have h1 : (0 : Fin 6) = Fin.castAdd 2 (0 : Fin 4) := Fin.ext rfl
  have h2 : (0 : Fin 4) = Fin.castAdd 1 (0 : Fin 3) := Fin.ext rfl
  have h3 : (0 : Fin 3) = Fin.castAdd 1 (0 : Fin 2) := Fin.ext rfl
  have h4 : (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) := Fin.ext rfl
  simp only [pair]
  rw [h1, Fin.append_left, h2, Fin.append_left, h3, Fin.append_left, h4, Fin.append_left]

theorem tt1 (g h e z : Space 1) (w : Space 2) :
    (pair (pair (pair (pair g h) e) z) w) 1 = h 0 := by
  have h1 : (1 : Fin 6) = Fin.castAdd 2 (1 : Fin 4) := Fin.ext rfl
  have h2 : (1 : Fin 4) = Fin.castAdd 1 (1 : Fin 3) := Fin.ext rfl
  have h3 : (1 : Fin 3) = Fin.castAdd 1 (1 : Fin 2) := Fin.ext rfl
  have h4 : (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) := Fin.ext rfl
  simp only [pair]
  rw [h1, Fin.append_left, h2, Fin.append_left, h3, Fin.append_left, h4, Fin.append_right]

theorem tt2 (g h e z : Space 1) (w : Space 2) :
    (pair (pair (pair (pair g h) e) z) w) 2 = e 0 := by
  have h1 : (2 : Fin 6) = Fin.castAdd 2 (2 : Fin 4) := Fin.ext rfl
  have h2 : (2 : Fin 4) = Fin.castAdd 1 (2 : Fin 3) := Fin.ext rfl
  have h3 : (2 : Fin 3) = Fin.natAdd 2 (0 : Fin 1) := Fin.ext rfl
  simp only [pair]
  rw [h1, Fin.append_left, h2, Fin.append_left, h3, Fin.append_right]

theorem tt3 (g h e z : Space 1) (w : Space 2) :
    (pair (pair (pair (pair g h) e) z) w) 3 = z 0 := by
  have h1 : (3 : Fin 6) = Fin.castAdd 2 (3 : Fin 4) := Fin.ext rfl
  have h2 : (3 : Fin 4) = Fin.natAdd 3 (0 : Fin 1) := Fin.ext rfl
  simp only [pair]
  rw [h1, Fin.append_left, h2, Fin.append_right]

theorem tt4 (g h e z : Space 1) (w : Space 2) :
    (pair (pair (pair (pair g h) e) z) w) 4 = w 0 := by
  have h1 : (4 : Fin 6) = Fin.natAdd 4 (0 : Fin 2) := Fin.ext rfl
  simp only [pair]
  rw [h1, Fin.append_right]

theorem tt5 (g h e z : Space 1) (w : Space 2) :
    (pair (pair (pair (pair g h) e) z) w) 5 = w 1 := by
  have h1 : (5 : Fin 6) = Fin.natAdd 4 (1 : Fin 2) := Fin.ext rfl
  simp only [pair]
  rw [h1, Fin.append_right]

/-- The set of `(x, y, e, δ, x', y')` with `(x,y)`, `(x',y')` on the graph of `f`, `e > 0`,
`δ > 0`, `|x' - x| < δ`, and the extra condition `K`. -/
def jumpBig6 (f : ℝ → ℝ) (K : Set (Space 6)) : Set (Space 6) :=
  {p | p 1 = f (p 0)} ∩ {p | p 5 = f (p 4)} ∩ {p | 0 < p 2} ∩ {p | 0 < p 3} ∩
    {p | p 4 < p 0 + p 3} ∩ {p | p 0 < p 4 + p 3} ∩ K

theorem mem_jumpBig6_iff (f : ℝ → ℝ) (K : Set (Space 6)) (g h e z : Space 1) (w : Space 2) :
    pair (pair (pair (pair g h) e) z) w ∈ jumpBig6 f K ↔
      (h 0 = f (g 0) ∧ w 1 = f (w 0) ∧ 0 < e 0 ∧ 0 < z 0 ∧ w 0 < g 0 + z 0 ∧
        g 0 < w 0 + z 0 ∧ pair (pair (pair (pair g h) e) z) w ∈ K) := by
  simp only [jumpBig6, Set.mem_inter_iff, Set.mem_ofPred_eq, tt0, tt1, tt2, tt3, tt4, tt5]
  tauto

/-- For a set `K` of conditions in `Space 6`, the set of `(x,y,e)` such that for every `δ > 0`
there are `x'`, `y'` with `(x,y,e,δ,x',y')` satisfying `K`. -/
def forallDelta6 (f : ℝ → ℝ) (K : Set (Space 6)) : Set (Space 3) :=
  {q : Space 3 | ∀ z : Space 1, 0 < z 0 →
    ∃ w : Space 2, pair (pair q z) w ∈ jumpBig6 f K}

theorem forallDelta6_eq (f : ℝ → ℝ) (K : Set (Space 6)) :
    forallDelta6 f K = {q : Space 3 | ∃ z : Space 1,
      pair q z ∈ {q : Space 4 | 0 < q 3 ∧
        q ∉ {q : Space 4 | ∃ w : Space 2, pair q w ∈ jumpBig6 f K}}}ᶜ := by
  ext q
  simp only [forallDelta6, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_inter_iff]
  have hcoord : ∀ z : Space 1, (pair q z) 3 = z 0 := by
    intro z
    have h1 : (3 : Fin 4) = Fin.natAdd 3 (0 : Fin 1) := Fin.ext rfl
    simp only [pair]
    rw [h1, Fin.append_right]
  constructor
  · rintro h ⟨z, hz, hno⟩
    obtain ⟨w, hw⟩ := h z (by rw [hcoord] at hz; exact hz)
    exact hno ⟨w, hw⟩
  · intro h z hz
    by_contra hcon
    exact h ⟨z, by rw [hcoord]; exact hz, hcon⟩

theorem definable_jumpBig6 {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f)) {K : Set (Space 6)}
    (hK : S.Definable 6 K) : S.Definable 6 (jumpBig6 f K) := by
  have h1 := def_graph_at S hf (n := 6) 0 1
  have h2 := def_graph_at S hf (n := 6) 4 5
  have h3 := def_coord_const_lt S (n := 6) 0 2
  have h4 := def_coord_const_lt S (n := 6) 0 3
  have h5 := def_coord_lt_add S (n := 6) 4 0 3
  have h6 := def_coord_lt_add S (n := 6) 0 4 3
  have h7 : S.Definable 6 ({p : Space 6 | p 1 = f (p 0)} ∩ {p : Space 6 | p 5 = f (p 4)} ∩
      {p : Space 6 | 0 < p 2} ∩ {p : Space 6 | 0 < p 3} ∩
      {p : Space 6 | p 4 < p 0 + p 3} ∩ {p : Space 6 | p 0 < p 4 + p 3}) :=
    lemma_3_1_i_proof S
      (lemma_3_1_i_proof S (lemma_3_1_i_proof S (lemma_3_1_i_proof S
        (lemma_3_1_i_proof S h1 h2) h3) h4) h5) h6
  exact lemma_3_1_i_proof S h7 hK

theorem definable_forallDelta6 {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f)) {K : Set (Space 6)}
    (hK : S.Definable 6 K) : S.Definable 3 (forallDelta6 f K) := by
  have hB : S.Definable 6 (jumpBig6 f K) := definable_jumpBig6 S hf hK
  have h1 : S.Definable 4 {q : Space 4 | ∃ w : Space 2, pair q w ∈ jumpBig6 f K} :=
    definable_projLast S 2 hB
  have h2 : S.Definable 4 {q : Space 4 | 0 < q 3 ∧
      q ∉ {q : Space 4 | ∃ w : Space 2, pair q w ∈ jumpBig6 f K}} :=
    lemma_3_1_i_proof S (def_coord_const_lt S (n := 4) 0 3) (S.definable_compl 4 h1)
  have h3 : S.Definable 3 {q : Space 3 | ∃ z : Space 1,
      pair q z ∈ {q : Space 4 | 0 < q 3 ∧
        q ∉ {q : Space 4 | ∃ w : Space 2, pair q w ∈ jumpBig6 f K}}} :=
    definable_projLast S 1 h2
  have h4 := S.definable_compl 3 h3
  rw [forallDelta6_eq]
  exact h4

/-- The jump condition of the discontinuity set: the value at the second point exceeds the value
at the first by more than `e`, or conversely. -/
def discK : Set (Space 6) := {p : Space 6 | p 1 + p 2 < p 5} ∪ {p : Space 6 | p 5 + p 2 < p 1}

theorem definable_discK : S.Definable 6 discK :=
  S.definable_union 6 (def_coord_add_lt S (n := 6) 1 2 5)
    (def_coord_add_lt S (n := 6) 5 2 1)

/-- The set of `(x,y,e)` with `y = f x` and, for every `δ > 0`, a point `x'` with `|x' - x| < δ`
and a jump of size more than `e`. -/
def discSet (f : ℝ → ℝ) : Set (Space 3) := forallDelta6 f discK

theorem definable_discSet {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f)) :
    S.Definable 3 (discSet f) := definable_forallDelta6 S hf (definable_discK S)

/-- The same, with `e > 0` required. -/
def discSetPos (f : ℝ → ℝ) : Set (Space 3) := {q : Space 3 | 0 < q 2 ∧ q ∈ discSet f}

theorem definable_discSetPos {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f)) :
    S.Definable 3 (discSetPos f) :=
  lemma_3_1_i_proof S (def_coord_const_lt S (n := 3) 0 2) (definable_discSet S hf)

/-- The set of `(x,y)` such that some `e > 0` makes `x` a discontinuity. -/
def discPairs (f : ℝ → ℝ) : Set (Space 2) :=
  {q : Space 2 | ∃ z : Space 1, pair q z ∈ discSetPos f}

theorem definable_discPairs {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f)) :
    S.Definable 2 (discPairs f) := definable_projLast S 1 (definable_discSetPos S hf)

/-- **The set of points of discontinuity of `f`**, as a subset of `Space 1`. -/
def discPoints (f : ℝ → ℝ) : Set (Space 1) :=
  {x : Space 1 | ∃ z : Space 1, pair x z ∈ discPairs f}

theorem definable_discPoints {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f)) :
    S.Definable 1 (discPoints f) := definable_projLast S 1 (definable_discPairs S hf)

/-! ## 7. The plain discontinuity set and its bridge -/

/-- The plain discontinuity set: `x` is a point of discontinuity of `f`. -/
def Disc (f : ℝ → ℝ) : Set ℝ :=
  {x | ∃ e : ℝ, 0 < e ∧
    ∀ d : ℝ, 0 < d → ∃ x' : ℝ, |x' - x| < d ∧ (f x + e < f x' ∨ f x' + e < f x)}

/-! ## 8. The bridge for the discontinuity set -/

theorem mem_discPoints {f : ℝ → ℝ} {x : ℝ} :
    (fun _ : Fin 1 => x) ∈ discPoints f ↔ x ∈ Disc f := by
  simp only [discPoints, Set.mem_ofPred_eq, discPairs, discSetPos, discSet, forallDelta6, Disc]
  constructor
  · rintro ⟨z1, z2, hz2, hz⟩
    obtain ⟨w, hw⟩ := hz (fun _ : Fin 1 => 1) one_pos
    rw [mem_jumpBig6_iff] at hw
    obtain ⟨h1, h2, h3, -, -, -, -⟩ := hw
    have hz2' : 0 < z2 0 := by rwa [pair_two_last] at hz2
    refine ⟨z2 0, hz2', fun d hd => ?_⟩
    obtain ⟨w', hw'⟩ := hz (fun _ : Fin 1 => d) hd
    rw [mem_jumpBig6_iff] at hw'
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hw'
    refine ⟨w' 0, by rw [abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩, ?_⟩
    simp only [discK, Set.mem_union, Set.mem_ofPred_eq, tt1, tt2, tt5] at g7
    rcases g7 with h | h
    · left
      rw [← g1, ← g2]
      exact h
    · right
      rw [← g1, ← g2]
      exact h
  · rintro ⟨e, he, h⟩
    refine ⟨fun _ : Fin 1 => f x, fun _ : Fin 1 => e, ?_, ?_⟩
    · rw [pair_two_last]
      exact he
    · intro z3 hz3
      obtain ⟨x', hx'1, hx'2⟩ := h (z3 0) hz3
      refine ⟨pair (fun _ : Fin 1 => x') (fun _ : Fin 1 => f x'), ?_⟩
      rw [mem_jumpBig6_iff]
      simp only [pair_two_coord0, pair_two_coord1]
      refine ⟨trivial, trivial, he, hz3, by linarith [abs_sub_lt_iff.mp hx'1],
        by linarith [abs_sub_lt_iff.mp hx'1], ?_⟩
      simp only [discK, Set.mem_union, Set.mem_ofPred_eq, tt1, tt2, tt5, pair_two_coord1]
      rcases hx'2 with h' | h'
      · left; linarith
      · right; linarith

/-- `{x | f x ≤ m}` is definable. -/
theorem definable_le_graphF {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f)) (m : ℝ) :
    S.Definable 1 {x : Space 1 | f (x 0) ≤ m} := by
  have hgr := def_graph_at S hf (n := 2) 0 1
  have hle : S.Definable 2 {p : Space 2 | m < p 1} := def_coord_const_lt S (n := 2) m 1
  have h : S.Definable 2 ({p : Space 2 | p 1 = f (p 0)} ∩ {p : Space 2 | m < p 1}ᶜ) :=
    lemma_3_1_i_proof S hgr (S.definable_compl 2 hle)
  have hp := definable_projLast S 1 h
  convert hp using 2
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, pair_two_coord0,
    pair_two_coord1]
  constructor
  · intro hx
    exact ⟨fun _ => f (x 0), rfl, by simpa using hx⟩
  · rintro ⟨z, h1, h2⟩
    rw [← h1]
    exact not_lt.mp h2

/-- `{x | m ≤ f x}` is definable. -/
theorem definable_ge_graphF {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f)) (m : ℝ) :
    S.Definable 1 {x : Space 1 | m ≤ f (x 0)} := by
  have hgr := def_graph_at S hf (n := 2) 0 1
  have hle : S.Definable 2 {p : Space 2 | p 1 < m} := def_coord_lt_const S (n := 2) 1 m
  have h : S.Definable 2 ({p : Space 2 | p 1 = f (p 0)} ∩ {p : Space 2 | p 1 < m}ᶜ) :=
    lemma_3_1_i_proof S hgr (S.definable_compl 2 hle)
  have hp := definable_projLast S 1 h
  convert hp using 2
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, pair_two_coord0,
    pair_two_coord1]
  constructor
  · intro hx
    exact ⟨fun _ => f (x 0), rfl, by simpa using hx⟩
  · rintro ⟨z, h1, h2⟩
    rw [← h1]
    exact not_lt.mp h2

/-- Every nondegenerate interval contains a nondegenerate subinterval on which `f` is bounded
above. -/
theorem exists_bddAbove_subinterval {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f))
    {u v : ℝ} (huv : u < v) :
    ∃ a b : ℝ, u ≤ a ∧ a < b ∧ b ≤ v ∧ ∃ m : ℝ, ∀ x ∈ Set.Ioo a b, f x ≤ m := by
  classical
  set A : ℕ → Set ℝ := fun n => {x : ℝ | f x ≤ n} with hA
  have hAdef : ∀ n, S.Definable 1 {x : Space 1 | x 0 ∈ A n} := by
    intro n
    have h := definable_le_graphF S hf (n : ℝ)
    simpa [hA] using h
  have hcover : Set.Ioo u v ⊆ ⋃ n, A n := by
    intro x hx
    refine mem_iUnion.mpr ⟨⌈f x⌉₊, ?_⟩
    simp only [hA, Set.mem_ofPred_eq]
    exact Nat.le_ceil (f x)
  obtain ⟨n, a, b, ha, hab, hb, hsub⟩ := exists_interval_of_cover' S A hAdef huv hcover
  exact ⟨a, b, ha, hab, hb, n, fun x hx => hsub hx⟩

/-- Every nondegenerate interval contains a nondegenerate subinterval on which `f` is bounded
below. -/
theorem exists_bddBelow_subinterval {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f))
    {u v : ℝ} (huv : u < v) :
    ∃ a b : ℝ, u ≤ a ∧ a < b ∧ b ≤ v ∧ ∃ m : ℝ, ∀ x ∈ Set.Ioo a b, m ≤ f x := by
  classical
  set A : ℕ → Set ℝ := fun n => {x : ℝ | -(n : ℝ) ≤ f x} with hA
  have hAdef : ∀ n, S.Definable 1 {x : Space 1 | x 0 ∈ A n} := by
    intro n
    have h := definable_ge_graphF S hf (-(n : ℝ))
    simpa [hA] using h
  have hcover : Set.Ioo u v ⊆ ⋃ n, A n := by
    intro x hx
    refine mem_iUnion.mpr ⟨⌈-(f x)⌉₊, ?_⟩
    simp only [hA, Set.mem_ofPred_eq]
    have := Nat.le_ceil (-(f x))
    linarith
  obtain ⟨n, a, b, ha, hab, hb, hsub⟩ := exists_interval_of_cover' S A hAdef huv hcover
  exact ⟨a, b, ha, hab, hb, -(n : ℝ), fun x hx => hsub hx⟩

/-! ## 9. An interval of up-jumps (or down-jumps) forces unboundedness -/

theorem not_bddAbove_of_upJump {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c) {a b : ℝ} (hab : a < b)
    (h : Set.Ioo a b ⊆ UpJump f c) : ¬ BddAbove (f '' Set.Ioo a b) := by
  intro hbdd
  have hne : (f '' Set.Ioo a b).Nonempty :=
    ⟨f ((a + b) / 2), (a + b) / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have hle : ∀ x ∈ Set.Ioo a b, f x ≤ sSup (f '' Set.Ioo a b) :=
    fun x hx => le_csSup hbdd ⟨x, hx, rfl⟩
  have hex : ∃ x ∈ Set.Ioo a b, sSup (f '' Set.Ioo a b) - c / 2 < f x := by
    by_contra hcon
    push Not at hcon
    have h1 : sSup (f '' Set.Ioo a b) ≤ sSup (f '' Set.Ioo a b) - c / 2 :=
      csSup_le hne (fun y ⟨x, hx, hxy⟩ => by rw [← hxy]; exact hcon x hx)
    linarith
  obtain ⟨x, hx, hfx⟩ := hex
  have hδpos : 0 < min (x - a) (b - x) := lt_min (by linarith [hx.1]) (by linarith [hx.2])
  obtain ⟨x', hx'1, hx'2⟩ := h hx (min (x - a) (b - x)) hδpos
  have hx'in : x' ∈ Set.Ioo a b := by
    have h1 := abs_sub_lt_iff.mp hx'1
    constructor
    · linarith [h1.2, min_le_left (x - a) (b - x)]
    · linarith [h1.1, min_le_right (x - a) (b - x)]
  have := hle x' hx'in
  linarith

theorem not_bddBelow_of_downJump {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c) {a b : ℝ} (hab : a < b)
    (h : Set.Ioo a b ⊆ DownJump f c) : ¬ BddBelow (f '' Set.Ioo a b) := by
  intro hbdd
  have hne : (f '' Set.Ioo a b).Nonempty :=
    ⟨f ((a + b) / 2), (a + b) / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have hle : ∀ x ∈ Set.Ioo a b, sInf (f '' Set.Ioo a b) ≤ f x :=
    fun x hx => csInf_le hbdd ⟨x, hx, rfl⟩
  have hex : ∃ x ∈ Set.Ioo a b, f x < sInf (f '' Set.Ioo a b) + c / 2 := by
    by_contra hcon
    push Not at hcon
    have h1 : sInf (f '' Set.Ioo a b) + c / 2 ≤ sInf (f '' Set.Ioo a b) :=
      le_csInf hne (fun y ⟨x, hx, hxy⟩ => by rw [← hxy]; exact hcon x hx)
    linarith
  obtain ⟨x, hx, hfx⟩ := hex
  have hδpos : 0 < min (x - a) (b - x) := lt_min (by linarith [hx.1]) (by linarith [hx.2])
  obtain ⟨x', hx'1, hx'2⟩ := h hx (min (x - a) (b - x)) hδpos
  have hx'in : x' ∈ Set.Ioo a b := by
    have h1 := abs_sub_lt_iff.mp hx'1
    constructor
    · linarith [h1.2, min_le_left (x - a) (b - x)]
    · linarith [h1.1, min_le_right (x - a) (b - x)]
  have := hle x' hx'in
  linarith

/-! ## 10. The set of discontinuities contains no interval -/

theorem mem_upJumpSet' {f : ℝ → ℝ} {c : ℝ} (x : Space 1) :
    x ∈ upJumpSet f c ↔ x 0 ∈ UpJump f c := by
  conv_lhs => rw [space1_eq x]
  exact mem_upJumpSet

theorem mem_downJumpSet' {f : ℝ → ℝ} {c : ℝ} (x : Space 1) :
    x ∈ downJumpSet f c ↔ x 0 ∈ DownJump f c := by
  conv_lhs => rw [space1_eq x]
  exact mem_downJumpSet

/-- A point that is a jump point of size `c` in *some* direction is an up-jump or a down-jump
point of size `c`.  (The direction may vary with `δ`; shrinking `δ` settles it.) -/
theorem jump_subset {f : ℝ → ℝ} {c x : ℝ}
    (h : ∀ d : ℝ, 0 < d → ∃ x' : ℝ, |x' - x| < d ∧ (f x + c < f x' ∨ f x' + c < f x)) :
    x ∈ UpJump f c ∨ x ∈ DownJump f c := by
  by_cases hup : x ∈ UpJump f c
  · exact Or.inl hup
  · right
    simp only [UpJump, Set.mem_ofPred_eq, not_forall, not_exists, not_and, not_lt] at hup
    obtain ⟨d0, hd0, hd0'⟩ := hup
    intro d hd
    obtain ⟨x', hx'1, hx'2⟩ := h (min d d0) (lt_min hd hd0)
    refine ⟨x', by linarith [min_le_left d d0], ?_⟩
    rcases hx'2 with hh | hh
    · exact absurd hh (not_lt.mpr (hd0' x' (by linarith [min_le_right d d0])))
    · exact by linarith

theorem disc_no_interval {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f)) {u v : ℝ} (huv : u < v) :
    ¬ (Set.Ioo u v ⊆ Disc f) := by
  intro hsub
  classical
  set c : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hcdef
  have hcpos : ∀ n, 0 < c n := fun n => div_pos one_pos (by positivity)
  set A : ℕ → Set ℝ := fun n =>
    if n % 2 = 0 then UpJump f (c (n / 2)) else DownJump f (c (n / 2)) with hA
  have hAdef : ∀ n, S.Definable 1 {x : Space 1 | x 0 ∈ A n} := by
    intro n
    by_cases hn : n % 2 = 0
    · have h := definable_upJumpSet S hf (c (n / 2))
      have hAn : A n = UpJump f (c (n / 2)) := by simp only [hA, hn, ite_true]
      rw [hAn]
      convert h using 2
      ext x
      exact (mem_upJumpSet' x).symm
    · have h := definable_downJumpSet S hf (c (n / 2))
      have hAn : A n = DownJump f (c (n / 2)) := by simp only [hA, hn, ite_false]
      rw [hAn]
      convert h using 2
      ext x
      exact (mem_downJumpSet' x).symm
  have hcover : Set.Ioo u v ⊆ ⋃ n, A n := by
    intro x hx
    obtain ⟨e, he, hprop⟩ := hsub hx
    have hex : ∃ n : ℕ, c n ≤ e := by
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / e)
      refine ⟨n, ?_⟩
      rw [hcdef, div_le_iff₀ (by positivity : (0:ℝ) < (n : ℝ) + 1)]
      have h2 : 1 < (n : ℝ) * e := by
        have h3 := mul_lt_mul_of_pos_right hn he
        rwa [one_div_mul_cancel (ne_of_gt he)] at h3
      linarith
    obtain ⟨n, hn⟩ := hex
    have hjump : ∀ d : ℝ, 0 < d →
        ∃ x' : ℝ, |x' - x| < d ∧ (f x + c n < f x' ∨ f x' + c n < f x) := by
      intro d hd
      obtain ⟨x', hx'1, hx'2⟩ := hprop d hd
      refine ⟨x', hx'1, ?_⟩
      rcases hx'2 with h | h
      · left; linarith
      · right; linarith
    rcases jump_subset hjump with hup | hdown
    · refine mem_iUnion.mpr ⟨2 * n, ?_⟩
      have h1 : (2 * n) % 2 = 0 := by omega
      have h2 : (2 * n) / 2 = n := by omega
      have hAn : A (2 * n) = UpJump f (c n) := by
        simp only [hA, h1, ite_true, h2]
      rwa [hAn]
    · refine mem_iUnion.mpr ⟨2 * n + 1, ?_⟩
      have h2 : (2 * n + 1) / 2 = n := by omega
      have hne : ¬ ((2 * n + 1) % 2 = 0) := by omega
      have hAn : A (2 * n + 1) = DownJump f (c n) := by
        simp only [hA, h2, hne, ite_false]
      rwa [hAn]
  obtain ⟨n, a, b, hab, hsub'⟩ := exists_interval_of_cover S A hAdef huv hcover
  by_cases hn : n % 2 = 0
  · have hAn : A n = UpJump f (c (n / 2)) := by simp only [hA, hn, ite_true]
    rw [hAn] at hsub'
    obtain ⟨a', b', haa', hab', hbb', m, hm⟩ := exists_bddAbove_subinterval S hf hab
    exact not_bddAbove_of_upJump (hcpos (n / 2)) hab'
      (fun y hy => hsub' ⟨lt_of_le_of_lt haa' hy.1, lt_of_lt_of_le hy.2 hbb'⟩)
      ⟨m, fun y ⟨x, hx, hxy⟩ => by rw [← hxy]; exact hm x hx⟩
  · have hAn : A n = DownJump f (c (n / 2)) := by simp only [hA, hn, ite_false]
    rw [hAn] at hsub'
    obtain ⟨a', b', haa', hab', hbb', m, hm⟩ := exists_bddBelow_subinterval S hf hab
    exact not_bddBelow_of_downJump (hcpos (n / 2)) hab'
      (fun y hy => hsub' ⟨lt_of_le_of_lt haa' hy.1, lt_of_lt_of_le hy.2 hbb'⟩)
      ⟨m, fun y ⟨x, hx, hxy⟩ => by rw [← hxy]; exact hm x hx⟩

/-! ## 11. The discontinuity set of a definable function is finite -/

theorem disc_finite {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f)) : (Disc f).Finite := by
  have hdef : S.Definable 1 {x : Space 1 | x 0 ∈ Disc f} := by
    have h := definable_discPoints S hf
    convert h using 2
    ext x
    have hx : x = fun _ : Fin 1 => x 0 := space1_eq x
    rw [hx]
    exact mem_discPoints.symm
  exact definable_finite_of_no_interval S hdef (fun a b hab h => disc_no_interval S hf hab h)

theorem not_continuousAt_iff {f : ℝ → ℝ} {x : ℝ} : ¬ ContinuousAt f x ↔ x ∈ Disc f := by
  rw [Metric.continuousAt_iff]
  constructor
  · intro h
    push Not at h
    obtain ⟨e, he, hprop⟩ := h
    refine ⟨e / 2, by linarith, fun d hd => ?_⟩
    obtain ⟨x', hx'1, hx'2⟩ := hprop d hd
    rw [Real.dist_eq] at hx'1 hx'2
    refine ⟨x', hx'1, ?_⟩
    rcases le_abs.mp hx'2 with h' | h'
    · left; linarith
    · right; linarith
  · rintro ⟨e, he, h⟩
    push Not
    refine ⟨e / 2, by linarith, fun d hd => ?_⟩
    obtain ⟨x', hx'1, hx'2⟩ := h d hd
    refine ⟨x', by simpa [Real.dist_eq] using hx'1, ?_⟩
    rw [Real.dist_eq]
    rcases hx'2 with h' | h'
    · have h2 : e / 2 ≤ f x' - f x := by linarith
      linarith [le_abs_self (f x' - f x)]
    · have h2 : e / 2 ≤ f x - f x' := by linarith
      rw [abs_sub_comm]
      linarith [le_abs_self (f x - f x')]

/-- **The first half of the monotonicity theorem** (van den Dries, *Tame Topology*, Theorem
3.1.2): a definable `f : ℝ → ℝ` is discontinuous only at finitely many points. -/
theorem finite_discontinuities {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f)) :
    {x : ℝ | ¬ ContinuousAt f x}.Finite := by
  refine (disc_finite S hf).subset ?_
  intro x hx
  exact not_continuousAt_iff.mp hx

/-! ## 12. Local extrema of a definable function -/

/-- The set of `(x, g x, d, y, g y)` with `d > 0`, `|y - x| < d`, and `g x < g y` (a *rise*). -/
def riseBig (g : ℝ → ℝ) : Set (Space 5) := jumpBig g {p : Space 5 | p 1 < p 4}

/-- The set of `(x, g x, d, y, g y)` with `d > 0`, `|y - x| < d`, and `g y < g x` (a *fall*). -/
def fallBig (g : ℝ → ℝ) : Set (Space 5) := jumpBig g {p : Space 5 | p 4 < p 1}

/-- `(x, g x, d)`: some `y` with `|y - x| < d` and `g x < g y`. -/
def riseSet (g : ℝ → ℝ) : Set (Space 3) :=
  {q : Space 3 | ∃ w : Space 2, pair q w ∈ riseBig g}

/-- `(x, g x, d)`: some `y` with `|y - x| < d` and `g y < g x`. -/
def fallSet (g : ℝ → ℝ) : Set (Space 3) :=
  {q : Space 3 | ∃ w : Space 2, pair q w ∈ fallBig g}

theorem definable_riseSet {g : ℝ → ℝ} (hg : S.Definable 2 (graphF g)) :
    S.Definable 3 (riseSet g) :=
  definable_projLast S 2
    (definable_jumpBig S hg (def_coord_lt S (n := 5) 1 4))

theorem definable_fallSet {g : ℝ → ℝ} (hg : S.Definable 2 (graphF g)) :
    S.Definable 3 (fallSet g) :=
  definable_projLast S 2
    (definable_jumpBig S hg (def_coord_lt S (n := 5) 4 1))

/-- `(x, g x, d)` with `d > 0` and no rise within `d`. -/
def noRiseSet (g : ℝ → ℝ) : Set (Space 3) := {q : Space 3 | 0 < q 2 ∧ q ∉ riseSet g}

/-- `(x, g x, d)` with `d > 0` and no fall within `d`. -/
def noFallSet (g : ℝ → ℝ) : Set (Space 3) := {q : Space 3 | 0 < q 2 ∧ q ∉ fallSet g}

theorem definable_noRiseSet {g : ℝ → ℝ} (hg : S.Definable 2 (graphF g)) :
    S.Definable 3 (noRiseSet g) :=
  lemma_3_1_i_proof S (def_coord_const_lt S (n := 3) 0 2)
    (S.definable_compl 3 (definable_riseSet S hg))

theorem definable_noFallSet {g : ℝ → ℝ} (hg : S.Definable 2 (graphF g)) :
    S.Definable 3 (noFallSet g) :=
  lemma_3_1_i_proof S (def_coord_const_lt S (n := 3) 0 2)
    (S.definable_compl 3 (definable_fallSet S hg))

/-- The set of `(x, g x)` such that `g ≤ g x` near `x`. -/
def localMaxSet (g : ℝ → ℝ) : Set (Space 2) :=
  {q : Space 2 | (∃ z : Space 1, pair q z ∈ noRiseSet g) ∧ q 1 = g (q 0)}

/-- The set of `(x, g x)` such that `g x ≤ g` near `x`. -/
def localMinSet (g : ℝ → ℝ) : Set (Space 2) :=
  {q : Space 2 | (∃ z : Space 1, pair q z ∈ noFallSet g) ∧ q 1 = g (q 0)}

theorem definable_localMaxSet {g : ℝ → ℝ} (hg : S.Definable 2 (graphF g)) :
    S.Definable 2 (localMaxSet g) :=
  lemma_3_1_i_proof S (definable_projLast S 1 (definable_noRiseSet S hg))
    (def_graph_at S hg (n := 2) 0 1)

theorem definable_localMinSet {g : ℝ → ℝ} (hg : S.Definable 2 (graphF g)) :
    S.Definable 2 (localMinSet g) :=
  lemma_3_1_i_proof S (definable_projLast S 1 (definable_noFallSet S hg))
    (def_graph_at S hg (n := 2) 0 1)

/-- **The set of local maxima of `g`**, as a subset of `Space 1`. -/
def localMaxPts (g : ℝ → ℝ) : Set (Space 1) :=
  {x : Space 1 | ∃ z : Space 1, pair x z ∈ localMaxSet g}

/-- **The set of local minima of `g`**, as a subset of `Space 1`. -/
def localMinPts (g : ℝ → ℝ) : Set (Space 1) :=
  {x : Space 1 | ∃ z : Space 1, pair x z ∈ localMinSet g}

theorem definable_localMaxPts {g : ℝ → ℝ} (hg : S.Definable 2 (graphF g)) :
    S.Definable 1 (localMaxPts g) := definable_projLast S 1 (definable_localMaxSet S hg)

theorem definable_localMinPts {g : ℝ → ℝ} (hg : S.Definable 2 (graphF g)) :
    S.Definable 1 (localMinPts g) := definable_projLast S 1 (definable_localMinSet S hg)

/-- `x` is a **local maximum** of `g`, in non-strict form. -/
def IsLocalMax (g : ℝ → ℝ) (x : ℝ) : Prop := ∃ d : ℝ, 0 < d ∧ ∀ y : ℝ, |y - x| < d → g y ≤ g x

/-- `x` is a **local minimum** of `g`, in non-strict form. -/
def IsLocalMin (g : ℝ → ℝ) (x : ℝ) : Prop := ∃ d : ℝ, 0 < d ∧ ∀ y : ℝ, |y - x| < d → g x ≤ g y

theorem mem_localMaxPts {g : ℝ → ℝ} {x : ℝ} :
    (fun _ : Fin 1 => x) ∈ localMaxPts g ↔ IsLocalMax g x := by
  simp only [localMaxPts, Set.mem_ofPred_eq, localMaxSet, noRiseSet, riseSet, IsLocalMax]
  constructor
  · intro h
    obtain ⟨z2, ⟨z3, hz3, hno⟩, hgr⟩ := h
    have hz3' : 0 < z3 0 := by rwa [pair_two_last] at hz3
    have hgr' : z2 0 = g x := by
      simpa only [pair_two_coord0, pair_two_coord1] using hgr
    refine ⟨z3 0, hz3', fun y hy => ?_⟩
    rw [abs_sub_lt_iff] at hy
    by_contra hcon
    push Not at hcon
    apply hno
    refine ⟨pair (fun _ : Fin 1 => y) (fun _ : Fin 1 => g y), ?_⟩
    simp only [riseBig]
    rw [mem_jumpBig_iff]
    simp only [pair_two_coord0, pair_two_coord1, Set.mem_ofPred_eq, big1, big4]
    exact ⟨by rw [hgr'], trivial, hz3', by linarith [hy.1], by linarith [hy.2], by linarith⟩
  · rintro ⟨d, hd, hle⟩
    refine ⟨fun _ : Fin 1 => g x, ⟨fun _ : Fin 1 => d, ?_, ?_⟩, ?_⟩
    · rw [pair_two_last]
      exact hd
    · rintro ⟨w, hw⟩
      simp only [riseBig] at hw
      rw [mem_jumpBig_iff] at hw
      simp only [pair_two_coord0, pair_two_coord1, Set.mem_ofPred_eq, big1, big4] at hw
      obtain ⟨-, h2, -, h4, h5, h6⟩ := hw
      have h7 := hle (w 0) (by rw [abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩)
      linarith
    · simp only [pair_two_coord0, pair_two_coord1]

theorem mem_localMinPts {g : ℝ → ℝ} {x : ℝ} :
    (fun _ : Fin 1 => x) ∈ localMinPts g ↔ IsLocalMin g x := by
  simp only [localMinPts, Set.mem_ofPred_eq, localMinSet, noFallSet, fallSet, IsLocalMin]
  constructor
  · intro h
    obtain ⟨z2, ⟨z3, hz3, hno⟩, hgr⟩ := h
    have hz3' : 0 < z3 0 := by rwa [pair_two_last] at hz3
    have hgr' : z2 0 = g x := by
      simpa only [pair_two_coord0, pair_two_coord1] using hgr
    refine ⟨z3 0, hz3', fun y hy => ?_⟩
    rw [abs_sub_lt_iff] at hy
    by_contra hcon
    push Not at hcon
    apply hno
    refine ⟨pair (fun _ : Fin 1 => y) (fun _ : Fin 1 => g y), ?_⟩
    simp only [fallBig]
    rw [mem_jumpBig_iff]
    simp only [pair_two_coord0, pair_two_coord1, Set.mem_ofPred_eq, big1, big4]
    exact ⟨by rw [hgr'], trivial, hz3', by linarith [hy.1], by linarith [hy.2], by linarith⟩
  · rintro ⟨d, hd, hle⟩
    refine ⟨fun _ : Fin 1 => g x, ⟨fun _ : Fin 1 => d, ?_, ?_⟩, ?_⟩
    · rw [pair_two_last]
      exact hd
    · rintro ⟨w, hw⟩
      simp only [fallBig] at hw
      rw [mem_jumpBig_iff] at hw
      simp only [pair_two_coord0, pair_two_coord1, Set.mem_ofPred_eq, big1, big4] at hw
      obtain ⟨-, h2, -, h4, h5, h6⟩ := hw
      have h7 := hle (w 0) (by rw [abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩)
      linarith
    · simp only [pair_two_coord0, pair_two_coord1]

/-! ## 13. No interval consists of local extrema

`x` is **locally constant** for `g` if `g` is constant on a neighbourhood of `x`, and **locally
injective** if `g` is injective on a neighbourhood of `x`. -/

/-- `g` is constant on a neighbourhood of `x`. -/
def IsLocalConst (g : ℝ → ℝ) (x : ℝ) : Prop := ∃ d : ℝ, 0 < d ∧ ∀ y : ℝ, |y - x| < d → g y = g x

/-- `g` is injective on a neighbourhood of `x`. -/
def IsLocalInj (g : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ y z : ℝ, |y - x| < d → |z - x| < d → g y = g z → y = z

/-- A point that is both a local maximum and a local minimum is locally constant. -/
theorem isLocalConst_of_localMax_min {g : ℝ → ℝ} {x : ℝ} (h1 : IsLocalMax g x)
    (h2 : IsLocalMin g x) : IsLocalConst g x := by
  obtain ⟨d1, hd1, hle1⟩ := h1
  obtain ⟨d2, hd2, hle2⟩ := h2
  refine ⟨min d1 d2, lt_min hd1 hd2, fun y hy => ?_⟩
  rw [abs_sub_lt_iff] at hy
  have h3 : |y - x| < d1 := by rw [abs_sub_lt_iff]; exact ⟨by linarith [min_le_left d1 d2], by linarith [min_le_left d1 d2]⟩
  have h4 : |y - x| < d2 := by rw [abs_sub_lt_iff]; exact ⟨by linarith [min_le_right d1 d2], by linarith [min_le_right d1 d2]⟩
  exact le_antisymm (hle1 y h3) (hle2 y h4)

/-- **No interval consists of local maxima** (for a continuous `g` that is nowhere locally
constant). -/
theorem not_interval_localMax {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn g (Set.Ioo a b))
    (hmax : ∀ x ∈ Set.Ioo a b, IsLocalMax g x)
    (hnc : ∀ x ∈ Set.Ioo a b, ¬ IsLocalConst g x) : False := by
  obtain ⟨x1, x2, hx1, hx2, hx12⟩ : ∃ x1 x2, x1 ∈ Set.Ioo a b ∧ x2 ∈ Set.Ioo a b ∧ x1 < x2 :=
    ⟨a + (b - a) / 3, a + 2 * (b - a) / 3, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, by linarith⟩
  have hcont' : ContinuousOn g (Set.Icc x1 x2) :=
    hcont.mono (fun x hx => ⟨lt_of_lt_of_le hx1.1 hx.1, lt_of_le_of_lt hx.2 hx2.2⟩)
  have ha1 : a < x1 := hx1.1
  have h1b : x1 < b := hx1.2
  have ha2 : a < x2 := hx2.1
  have h2b : x2 < b := hx2.2
  obtain ⟨z, hz, hzmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (le_of_lt hx12)) hcont'
  have hxl : (0:ℝ) < x2 - x1 := by linarith
  rcases lt_or_eq_of_le hz.1 with hz1 | hz1
  · rcases lt_or_eq_of_le hz.2 with hz2 | hz2
    · -- the minimum is interior: a local minimum that is also a local maximum
      have hzi : z ∈ Set.Ioo a b := ⟨lt_trans hx1.1 hz1, lt_trans hz2 hx2.2⟩
      have hzmin' : IsLocalMin g z := by
        refine ⟨min (z - x1) (x2 - z), lt_min (by linarith) (by linarith), ?_⟩
        intro y hy
        rw [abs_sub_lt_iff] at hy
        exact hzmin ⟨by linarith [min_le_left (z - x1) (x2 - z)],
          by linarith [min_le_right (z - x1) (x2 - z)]⟩
      exact hnc z hzi (isLocalConst_of_localMax_min (hmax z hzi) hzmin')
    · -- the minimum is at the right end
      subst z
      obtain ⟨d2, hd2, hle2⟩ := hmax x2 hx2
      have hdpos : (0:ℝ) < min d2 (x2 - x1) := lt_min hd2 hxl
      have hle_d : min d2 (x2 - x1) ≤ d2 := min_le_left _ _
      have hle_x : min d2 (x2 - x1) ≤ x2 - x1 := min_le_right _ _
      have hconst : ∀ y : ℝ, y ∈ Set.Icc x1 x2 → |y - x2| < min d2 (x2 - x1) → g y = g x2 := by
        intro y hy hy2
        have hy2' : |y - x2| < d2 := by
          rw [abs_sub_lt_iff] at hy2 ⊢
          constructor <;> linarith [hle_d, hle_x, hdpos, ha1, ha2, h1b, h2b]
        exact le_antisymm (hle2 y hy2') (hzmin hy)
      refine hnc (x2 - min d2 (x2 - x1) / 2) ⟨by linarith [hle_d, hle_x, hdpos, ha1, ha2, h1b, h2b], by linarith [hle_d, hle_x, hdpos, ha1, ha2, h1b, h2b]⟩
        ⟨min d2 (x2 - x1) / 2, by linarith, fun y hy => ?_⟩
      rw [abs_sub_lt_iff] at hy
      have hy1 : y ∈ Set.Icc x1 x2 := ⟨by linarith [hle_d, hle_x, hdpos, ha1, ha2, h1b, h2b], by linarith [hle_d, hle_x, hdpos, ha1, ha2, h1b, h2b]⟩
      have hy2 : |y - x2| < min d2 (x2 - x1) := by
        rw [abs_sub_lt_iff]; constructor <;> linarith [hle_d, hle_x, hdpos, ha1, ha2, h1b, h2b]
      have hy3 : |x2 - min d2 (x2 - x1) / 2 - x2| < min d2 (x2 - x1) := by
        rw [abs_sub_lt_iff]; constructor <;> linarith [hle_d, hle_x, hdpos, ha1, ha2, h1b, h2b]
      have hy4 : x2 - min d2 (x2 - x1) / 2 ∈ Set.Icc x1 x2 := ⟨by linarith [hle_d, hle_x, hdpos, ha1, ha2, h1b, h2b], by linarith [hle_d, hle_x, hdpos, ha1, ha2, h1b, h2b]⟩
      rw [hconst y hy1 hy2, hconst _ hy4 hy3]
  · -- the minimum is at the left end
    subst z
    obtain ⟨d1, hd1, hle1⟩ := hmax x1 hx1
    have hdpos : (0:ℝ) < min d1 (x2 - x1) := lt_min hd1 hxl
    have hle_d : min d1 (x2 - x1) ≤ d1 := min_le_left _ _
    have hle_x : min d1 (x2 - x1) ≤ x2 - x1 := min_le_right _ _
    have hconst : ∀ y : ℝ, y ∈ Set.Icc x1 x2 → |y - x1| < min d1 (x2 - x1) → g y = g x1 := by
      intro y hy hy2
      have hy2' : |y - x1| < d1 := by
        rw [abs_sub_lt_iff] at hy2 ⊢
        constructor <;> linarith [hle_d, hle_x, hdpos, ha1, ha2, h1b, h2b]
      exact le_antisymm (hle1 y hy2') (hzmin hy)
    refine hnc (x1 + min d1 (x2 - x1) / 2) ⟨by linarith [hle_d, hle_x, hdpos, ha1, ha2, h1b, h2b], by linarith [hle_d, hle_x, hdpos, ha1, ha2, h1b, h2b]⟩
      ⟨min d1 (x2 - x1) / 2, by linarith, fun y hy => ?_⟩
    rw [abs_sub_lt_iff] at hy
    have hy1 : y ∈ Set.Icc x1 x2 := ⟨by linarith [hle_d, hle_x, hdpos, ha1, ha2, h1b, h2b], by linarith [hle_d, hle_x, hdpos, ha1, ha2, h1b, h2b]⟩
    have hy2 : |y - x1| < min d1 (x2 - x1) := by
      rw [abs_sub_lt_iff]; constructor <;> linarith [hle_d, hle_x, hdpos, ha1, ha2, h1b, h2b]
    have hy3 : |x1 + min d1 (x2 - x1) / 2 - x1| < min d1 (x2 - x1) := by
      rw [abs_sub_lt_iff]; constructor <;> linarith [hle_d, hle_x, hdpos, ha1, ha2, h1b, h2b]
    have hy4 : x1 + min d1 (x2 - x1) / 2 ∈ Set.Icc x1 x2 := ⟨by linarith [hle_d, hle_x, hdpos, ha1, ha2, h1b, h2b], by linarith [hle_d, hle_x, hdpos, ha1, ha2, h1b, h2b]⟩
    rw [hconst y hy1 hy2, hconst _ hy4 hy3]

/-- **No interval consists of local minima.** -/
theorem not_interval_localMin {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn g (Set.Ioo a b))
    (hmin : ∀ x ∈ Set.Ioo a b, IsLocalMin g x)
    (hnc : ∀ x ∈ Set.Ioo a b, ¬ IsLocalConst g x) : False := by
  obtain ⟨x1, x2, hx1, hx2, hx12⟩ : ∃ x1 x2, x1 ∈ Set.Ioo a b ∧ x2 ∈ Set.Ioo a b ∧ x1 < x2 :=
    ⟨a + (b - a) / 3, a + 2 * (b - a) / 3, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, by linarith⟩
  have hcont' : ContinuousOn g (Set.Icc x1 x2) :=
    hcont.mono (fun x hx => ⟨lt_of_lt_of_le hx1.1 hx.1, lt_of_le_of_lt hx.2 hx2.2⟩)
  have ha1 : a < x1 := hx1.1
  have h1b : x1 < b := hx1.2
  have ha2 : a < x2 := hx2.1
  have h2b : x2 < b := hx2.2
  obtain ⟨z, hz, hzmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (le_of_lt hx12)) hcont'
  have hxl : (0:ℝ) < x2 - x1 := by linarith
  rcases lt_or_eq_of_le hz.1 with hz1 | hz1
  · rcases lt_or_eq_of_le hz.2 with hz2 | hz2
    · have hzi : z ∈ Set.Ioo a b := ⟨lt_trans hx1.1 hz1, lt_trans hz2 hx2.2⟩
      have hzmax' : IsLocalMax g z := by
        refine ⟨min (z - x1) (x2 - z), lt_min (by linarith) (by linarith), ?_⟩
        intro y hy
        rw [abs_sub_lt_iff] at hy
        exact hzmax ⟨by linarith [min_le_left (z - x1) (x2 - z)],
          by linarith [min_le_right (z - x1) (x2 - z)]⟩
      exact hnc z hzi (isLocalConst_of_localMax_min hzmax' (hmin z hzi))
    · subst z
      obtain ⟨d2, hd2, hle2⟩ := hmin x2 hx2
      have hdpos : (0:ℝ) < min d2 (x2 - x1) := lt_min hd2 hxl
      have hle_d : min d2 (x2 - x1) ≤ d2 := min_le_left _ _
      have hle_x : min d2 (x2 - x1) ≤ x2 - x1 := min_le_right _ _
      have hconst : ∀ y : ℝ, y ∈ Set.Icc x1 x2 → |y - x2| < min d2 (x2 - x1) → g y = g x2 := by
        intro y hy hy2
        have hy2' : |y - x2| < d2 := by
          rw [abs_sub_lt_iff] at hy2 ⊢
          constructor <;> linarith [hle_d, hle_x, hdpos, ha1, ha2, h1b, h2b]
        exact le_antisymm (hzmax hy) (hle2 y hy2')
      refine hnc (x2 - min d2 (x2 - x1) / 2) ⟨by linarith [hle_d, hle_x, hdpos, ha1, ha2, h1b, h2b], by linarith [hle_d, hle_x, hdpos, ha1, ha2, h1b, h2b]⟩
        ⟨min d2 (x2 - x1) / 2, by linarith, fun y hy => ?_⟩
      rw [abs_sub_lt_iff] at hy
      have hy1 : y ∈ Set.Icc x1 x2 := ⟨by linarith [hle_d, hle_x, hdpos, ha1, ha2, h1b, h2b], by linarith [hle_d, hle_x, hdpos, ha1, ha2, h1b, h2b]⟩
      have hy2 : |y - x2| < min d2 (x2 - x1) := by
        rw [abs_sub_lt_iff]; constructor <;> linarith [hle_d, hle_x, hdpos, ha1, ha2, h1b, h2b]
      have hy3 : |x2 - min d2 (x2 - x1) / 2 - x2| < min d2 (x2 - x1) := by
        rw [abs_sub_lt_iff]; constructor <;> linarith [hle_d, hle_x, hdpos, ha1, ha2, h1b, h2b]
      have hy4 : x2 - min d2 (x2 - x1) / 2 ∈ Set.Icc x1 x2 := ⟨by linarith [hle_d, hle_x, hdpos, ha1, ha2, h1b, h2b], by linarith [hle_d, hle_x, hdpos, ha1, ha2, h1b, h2b]⟩
      rw [hconst y hy1 hy2, hconst _ hy4 hy3]
  · subst z
    obtain ⟨d1, hd1, hle1⟩ := hmin x1 hx1
    have hdpos : (0:ℝ) < min d1 (x2 - x1) := lt_min hd1 hxl
    have hle_d : min d1 (x2 - x1) ≤ d1 := min_le_left _ _
    have hle_x : min d1 (x2 - x1) ≤ x2 - x1 := min_le_right _ _
    have hconst : ∀ y : ℝ, y ∈ Set.Icc x1 x2 → |y - x1| < min d1 (x2 - x1) → g y = g x1 := by
      intro y hy hy2
      have hy2' : |y - x1| < d1 := by
        rw [abs_sub_lt_iff] at hy2 ⊢
        constructor <;> linarith [hle_d, hle_x, hdpos, ha1, ha2, h1b, h2b]
      exact le_antisymm (hzmax hy) (hle1 y hy2')
    refine hnc (x1 + min d1 (x2 - x1) / 2) ⟨by linarith [hle_d, hle_x, hdpos, ha1, ha2, h1b, h2b], by linarith [hle_d, hle_x, hdpos, ha1, ha2, h1b, h2b]⟩
      ⟨min d1 (x2 - x1) / 2, by linarith, fun y hy => ?_⟩
    rw [abs_sub_lt_iff] at hy
    have hy1 : y ∈ Set.Icc x1 x2 := ⟨by linarith [hle_d, hle_x, hdpos, ha1, ha2, h1b, h2b], by linarith [hle_d, hle_x, hdpos, ha1, ha2, h1b, h2b]⟩
    have hy2 : |y - x1| < min d1 (x2 - x1) := by
      rw [abs_sub_lt_iff]; constructor <;> linarith [hle_d, hle_x, hdpos, ha1, ha2, h1b, h2b]
    have hy3 : |x1 + min d1 (x2 - x1) / 2 - x1| < min d1 (x2 - x1) := by
      rw [abs_sub_lt_iff]; constructor <;> linarith [hle_d, hle_x, hdpos, ha1, ha2, h1b, h2b]
    have hy4 : x1 + min d1 (x2 - x1) / 2 ∈ Set.Icc x1 x2 := ⟨by linarith [hle_d, hle_x, hdpos, ha1, ha2, h1b, h2b], by linarith [hle_d, hle_x, hdpos, ha1, ha2, h1b, h2b]⟩
    rw [hconst y hy1 hy2, hconst _ hy4 hy3]

end
end CountingOMinimal

#print axioms CountingOMinimal.def_coord_lt
#print axioms CountingOMinimal.def_coord_lt_add
#print axioms CountingOMinimal.def_coord_add_lt
#print axioms CountingOMinimal.def_coord_const_lt
#print axioms CountingOMinimal.def_coord_lt_const
#print axioms CountingOMinimal.def_graph_at
#print axioms CountingOMinimal.def_coord_add_const_lt
#print axioms CountingOMinimal.def_coord_lt_add_const
#print axioms CountingOMinimal.definable_jumpBig
#print axioms CountingOMinimal.pair_last_cont
#print axioms CountingOMinimal.forallDelta_eq
#print axioms CountingOMinimal.definable_forallDelta
#print axioms CountingOMinimal.mem_upJumpSet
#print axioms CountingOMinimal.mem_downJumpSet
#print axioms CountingOMinimal.definable_upJumpSet
#print axioms CountingOMinimal.mem_discPoints
#print axioms CountingOMinimal.exists_bddAbove_subinterval
#print axioms CountingOMinimal.not_bddAbove_of_upJump
#print axioms CountingOMinimal.jump_subset
#print axioms CountingOMinimal.disc_no_interval
#print axioms CountingOMinimal.not_continuousAt_iff
#print axioms CountingOMinimal.finite_discontinuities
#print axioms CountingOMinimal.mem_localMaxPts
#print axioms CountingOMinimal.mem_localMinPts
#print axioms CountingOMinimal.definable_localMaxPts
#print axioms CountingOMinimal.isLocalConst_of_localMax_min
#print axioms CountingOMinimal.not_interval_localMax
#print axioms CountingOMinimal.not_interval_localMin
#print axioms CountingOMinimal.disc_finite
#print axioms CountingOMinimal.mem_discPoints
#print axioms CountingOMinimal.mem_upJumpSet
#print axioms CountingOMinimal.definable_discPoints
#print axioms CountingOMinimal.exists_bddBelow_subinterval
#print axioms CountingOMinimal.not_bddBelow_of_downJump
