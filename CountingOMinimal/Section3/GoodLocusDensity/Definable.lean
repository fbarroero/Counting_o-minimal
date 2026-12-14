/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Definability of the normal-point predicate at general base dimension

Follows the argument of `tonysf/lean-OMIN` (v4.30.0-rc1); the Lean code was written for this
repository: see `NOTICE`.
-/
import CountingOMinimal.Section3.GoodLocusDensity.NormalGap

open Set Function
open scoped Topology

namespace CountingOMinimal
namespace GFD

noncomputable section

variable {m : ℕ}
variable {S : OMinStructure}

/-! ## 1. A point of `Space 1` from a real, and block indices -/

/-- The point `fun _ => t` of `Space 1`. -/
def mk1 (t : ℝ) : Space 1 := fun _ => t

@[simp] theorem mk1_apply (t : ℝ) : mk1 t 0 = t := rfl

@[simp] theorem mk1_eta (e : Space 1) : mk1 (e 0) = e := by
  funext i
  rw [Fin.eq_zero i]
  rfl

/-! ## 2. Atom toolkit: families of coordinate inequalities -/

/-- A finite family of coordinate inequalities `|q (f i) - q (g i)| < q h`. -/
theorem definable_abs_sub_lt_family (S : OMinStructure) {n : ℕ} {κ : ℕ}
    (f g : Fin κ → Fin n) (h : Fin n) :
    S.Definable n {q : Space n | ∀ i : Fin κ, |q (f i) - q (g i)| < q h} := by
  have hb := definable_biInter S (Finset.univ : Finset (Fin κ))
    (fun i => {q : Space n | |q (f i) - q (g i)| < q h})
    (fun i _ => definable_abs_sub_lt S (f i) (g i) h)
  convert hb using 2
  ext q
  simp

/-- The same with a coordinate family of radii. -/
theorem definable_abs_sub_lt_family' (S : OMinStructure) {n : ℕ} {κ : ℕ}
    (f g h : Fin κ → Fin n) :
    S.Definable n {q : Space n | ∀ i : Fin κ, |q (f i) - q (g i)| < q (h i)} := by
  have hb := definable_biInter S (Finset.univ : Finset (Fin κ))
    (fun i => {q : Space n | |q (f i) - q (g i)| < q (h i)})
    (fun i _ => definable_abs_sub_lt S (f i) (g i) (h i))
  convert hb using 2
  ext q
  simp

/-! ## 2b. The `(y, u) ↦ snocPt y u` index map -/

/-- The index map sending `Space (m+1)` to the block consisting of the `y`-block followed by the
single coordinate `u`. -/
def vertIdx {n : ℕ} (yb : Fin m → Fin n) (uIdx : Fin n) : Fin (m + 1) → Fin n :=
  Fin.lastCases uIdx yb

@[simp] theorem vertIdx_castSucc {n : ℕ} (yb : Fin m → Fin n) (uIdx : Fin n) (i : Fin m) :
    vertIdx yb uIdx (Fin.castSucc i) = yb i := by
  simp [vertIdx]

@[simp] theorem vertIdx_last {n : ℕ} (yb : Fin m → Fin n) (uIdx : Fin n) :
    vertIdx yb uIdx (Fin.last m) = uIdx := by
  simp [vertIdx]

/-- Reading the `(y, u)` block of a nested point gives back `snocPt`. -/
theorem coordMap_vertIdx {n : ℕ} (yb : Fin m → Fin n) (uIdx : Fin n) (q : Space n) :
    coordMap (vertIdx yb uIdx) q = snocPt (fun i => q (yb i)) (q uIdx) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [coordMap_apply, vertIdx_last, snocPt_last]
  · rw [coordMap_apply, vertIdx_castSucc, snocPt_castSucc]

/-! ## 3. The empty-slab formula

The probe configuration `(p, e, z)` is the nest `pair (pair p (mk1 e)) z` in
`Space ((m+1)+1+(m+1))`: `p` is the point, `e` the box radius, `z` the probe. -/

/-- `(p, e, z)` lives in `Space ((m+1) + 1 + (m+1))`. -/
abbrev PZ (m : ℕ) : ℕ := ((m + 1) + 1) + (m + 1)

/-- The `p`-coordinate in `(p, e, z)`. -/
def pzP (i : Fin (m + 1)) : Fin (PZ m) := Fin.castAdd (m + 1) (Fin.castAdd 1 i)

/-- The `e`-coordinate in `(p, e, z)`. -/
def pzE : Fin (PZ m) := Fin.castAdd (m + 1) (Fin.natAdd (m + 1) (0 : Fin 1))

/-- The `z`-coordinate in `(p, e, z)`. -/
def pzZ (i : Fin (m + 1)) : Fin (PZ m) := Fin.natAdd ((m + 1) + 1) i

@[simp] theorem pzP_apply {q : Space ((m + 1) + 1)} {z : Space (m + 1)}
    (i : Fin (m + 1)) : pair q z (pzP (m := m) i) = q (Fin.castAdd 1 i) := by
  show Fin.append q z (Fin.castAdd (m + 1) (Fin.castAdd 1 i)) = q (Fin.castAdd 1 i)
  rw [Fin.append_left]

@[simp] theorem pzE_apply {q : Space ((m + 1) + 1)} {z : Space (m + 1)} :
    pair q z (pzE (m := m)) = q (Fin.natAdd (m + 1) (0 : Fin 1)) := by
  show Fin.append q z (Fin.castAdd (m + 1) (Fin.natAdd (m + 1) (0 : Fin 1)))
    = q (Fin.natAdd (m + 1) (0 : Fin 1))
  rw [Fin.append_left]

@[simp] theorem pzZ_apply {q : Space ((m + 1) + 1)} {z : Space (m + 1)}
    (i : Fin (m + 1)) : pair q z (pzZ (m := m) i) = z i := by
  show Fin.append q z (Fin.natAdd ((m + 1) + 1) i) = z i
  rw [Fin.append_right]

@[simp] theorem pe_p_apply {p : Space (m + 1)} {e : Space 1} (i : Fin (m + 1)) :
    pair p e (Fin.castAdd 1 i) = p i := Fin.append_left p e i

@[simp] theorem pe_e_apply {p : Space (m + 1)} {e : Space 1} :
    pair p e (Fin.natAdd (m + 1) (0 : Fin 1)) = e 0 := Fin.append_right p e (0 : Fin 1)

/-- The `z`-block of `(p, e, z)` read off as a point of `Space (m+1)`. -/
@[simp] theorem coordMap_pzZ {q : Space ((m + 1) + 1)} {z : Space (m + 1)} :
    coordMap (pzZ (m := m)) (pair q z) = z := by
  funext i
  simp [coordMap]

/-- The body of the empty-slab formula: the probe point `z` is outside the box or outside `A`. -/
theorem definable_emptySlabBody (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) :
    S.Definable (PZ m) {q : Space (PZ m) |
      ¬ ((∀ i : Fin (m + 1), |q (pzZ (m := m) i) - q (pzP (m := m) i)| < q (pzE (m := m))) ∧
        coordMap (pzZ (m := m)) q ∈ A)} := by
  have h1 : S.Definable (PZ m) {q : Space (PZ m) |
      ∀ i : Fin (m + 1), |q (pzZ (m := m) i) - q (pzP (m := m) i)| < q (pzE (m := m))} :=
    definable_abs_sub_lt_family S (pzZ (m := m)) (pzP (m := m)) (pzE (m := m))
  have h2 : S.Definable (PZ m) {q : Space (PZ m) | coordMap (pzZ (m := m)) q ∈ A} :=
    definable_coordMap_preimage S (pzZ (m := m)) hA
  exact S.definable_compl (PZ m) (lemma_3_1_i_proof S h1 h2)

/-- **The set of empty-slab points is definable**, at every base dimension `m`.

lean-OMIN: the first disjunct of `definableNormalFiberPoints`. -/
theorem definable_emptySlab (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) : S.Definable (m + 1) {p : Space (m + 1) | EmptySlab A p} := by
  have hbody := definable_emptySlabBody (S := S) (m := m) hA
  -- eliminate the probe `z` universally
  have h1 : S.Definable ((m + 1) + 1) {q : Space ((m + 1) + 1) |
      ∀ z : Space (m + 1), ¬ ((∀ i : Fin (m + 1),
          |z i - q (Fin.castAdd 1 i)| < q (Fin.natAdd (m + 1) (0 : Fin 1))) ∧ z ∈ A)} := by
    have h := definable_forallBlock S (m + 1) hbody
    have hset : {q : Space ((m + 1) + 1) | ∀ z : Space (m + 1), pair q z ∈
        {q : Space (PZ m) |
          ¬ ((∀ i : Fin (m + 1), |q (pzZ (m := m) i) - q (pzP (m := m) i)| < q (pzE (m := m))) ∧
            coordMap (pzZ (m := m)) q ∈ A)}}
        = {q : Space ((m + 1) + 1) | ∀ z : Space (m + 1), ¬ ((∀ i : Fin (m + 1),
            |z i - q (Fin.castAdd 1 i)| < q (Fin.natAdd (m + 1) (0 : Fin 1))) ∧ z ∈ A)} := by
      ext q
      constructor
      · intro h z hc
        refine h z ⟨?_, ?_⟩
        · intro i
          simpa using hc.1 i
        · simpa using hc.2
      · intro h z hc
        refine h z ⟨?_, ?_⟩
        · intro i
          simpa using hc.1 i
        · simpa using hc.2
    rw [← hset]
    exact h
  -- add `0 < e` and eliminate `e` existentially
  have h2 : S.Definable ((m + 1) + 1) {q : Space ((m + 1) + 1) |
      0 < q (Fin.natAdd (m + 1) (0 : Fin 1))} :=
    definable_pos_coord (S := S) (Fin.natAdd (m + 1) (0 : Fin 1))
  have h3 : S.Definable ((m + 1) + 1) {q : Space ((m + 1) + 1) |
      0 < q (Fin.natAdd (m + 1) (0 : Fin 1)) ∧
      ∀ z : Space (m + 1), ¬ ((∀ i : Fin (m + 1),
          |z i - q (Fin.castAdd 1 i)| < q (Fin.natAdd (m + 1) (0 : Fin 1))) ∧ z ∈ A)} :=
    lemma_3_1_i_proof S h2 h1
  have h4 := definable_projLast S 1 h3
  have hset : {p : Space (m + 1) | ∃ e : Space 1, pair p e ∈ {q : Space ((m + 1) + 1) |
      0 < q (Fin.natAdd (m + 1) (0 : Fin 1)) ∧
      ∀ z : Space (m + 1), ¬ ((∀ i : Fin (m + 1),
          |z i - q (Fin.castAdd 1 i)| < q (Fin.natAdd (m + 1) (0 : Fin 1))) ∧ z ∈ A)}}
      = {p : Space (m + 1) | EmptySlab A p} := by
    ext p
    constructor
    · rintro ⟨e, he, hz⟩
      refine ⟨e 0, ?_, fun z hzz hzA => ?_⟩
      · simpa using he
      · refine hz z ⟨?_, ?_⟩
        · intro i
          simpa using hzz i
        · simpa using hzA
    · rintro ⟨e, he, hz⟩
      refine ⟨mk1 e, ?_, fun z hzz => ?_⟩
      · simpa using he
      · obtain ⟨h1, h2⟩ := hzz
        exact hz z (fun i => by simpa using h1 i) (by simpa using h2)
  rw [← hset]
  exact h4


section GraphPart

/-! ## 5. The `GraphSlab` formula

The common prefix `(p, r, s, d)` sits in `Space (P4 m)`.  Each of the three clauses of
`GraphSlab` appends its own blocks and has its quantifiers eliminated from the inside out;
the block indices are compositions of `Fin.castAdd` (prefix extension) and `Fin.natAdd`
(appending a block), so that each elimination is a literal `definable_forallBlock` /
`definable_projLast` step. -/

/-- `(p, r, s, d)` in `Space (P4 m)`. -/
abbrev P4 (m : ℕ) : ℕ := ((m + 1) + 1 + 1) + 1

/-- The `p`-block of the prefix. -/
def pP4 (i : Fin (m + 1)) : Fin (P4 m) :=
  Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 i))

/-- The `r`-coordinate of the prefix. -/
def rP4 : Fin (P4 m) := Fin.castAdd 1 (Fin.castAdd 1 (Fin.natAdd (m + 1) (0 : Fin 1)))

/-- The `s`-coordinate of the prefix. -/
def sP4 : Fin (P4 m) := Fin.castAdd 1 (Fin.natAdd ((m + 1) + 1) (0 : Fin 1))

/-- The `d`-coordinate of the prefix. -/
def dP4 : Fin (P4 m) := Fin.natAdd (((m + 1) + 1) + 1) (0 : Fin 1)

/-! ### Generic atoms -/

/-- The base box `∀ i, |y i - x i| < d`. -/
theorem definable_baseball_atom (S : OMinStructure) {n : ℕ} (yb : Fin m → Fin n)
    (pb : Fin (m + 1) → Fin n) (db : Fin n) :
    S.Definable n {q : Space n | ∀ i : Fin m, |q (yb i) - q (pb (Fin.castSucc i))| < q db} :=
  definable_abs_sub_lt_family S yb (fun i => pb (Fin.castSucc i)) db

/-- The base distance `∀ i, |y' i - y i| < dd`. -/
theorem definable_basedist_atom (S : OMinStructure) {n : ℕ} (y'b : Fin m → Fin n)
    (yb : Fin m → Fin n) (db : Fin n) :
    S.Definable n {q : Space n | ∀ i : Fin m, |q (y'b i) - q (yb i)| < q db} :=
  definable_abs_sub_lt_family S y'b yb db

/-- The vertical window `|u - t| < rad`. -/
theorem definable_window_atom (S : OMinStructure) {n : ℕ} (ub : Fin n)
    (pb : Fin (m + 1) → Fin n) (rb : Fin n) :
    S.Definable n {q : Space n | |q ub - q (pb (Fin.last m))| < q rb} :=
  definable_abs_sub_lt S ub (pb (Fin.last m)) rb

/-- The membership `(y, u) ∈ A`. -/
theorem definable_inA_atom (S : OMinStructure) {n : ℕ} (yb : Fin m → Fin n) (ub : Fin n)
    {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A) :
    S.Definable n {q : Space n | coordMap (vertIdx yb ub) q ∈ A} :=
  definable_coordMap_preimage S (vertIdx yb ub) hA

/-- The diagonal `u₂ = u`. -/
theorem definable_diag_atom (S : OMinStructure) {n : ℕ} (a b : Fin n) :
    S.Definable n {q : Space n | q a = q b} := S.definable_eq n a b

/-! ### The base box in the two-block space `(p,r,s,d,y)` -/

/-- `(p,r,s,d,y)`. -/
abbrev NY (m : ℕ) : ℕ := P4 m + m

/-- The base box, as a set of `(p,r,s,d,y)`. -/
def boxOK (m : ℕ) : Set (Space (NY m)) :=
  {q | ∀ i : Fin m,
    |q (Fin.natAdd (P4 m) i) - q (Fin.castAdd m (pP4 (m := m) (Fin.castSucc i)))| <
      q (Fin.castAdd m (dP4 (m := m)))}

/-- The complement of the base box. -/
def boxC (m : ℕ) : Set (Space (NY m)) := (boxOK m)ᶜ

theorem definable_boxOK (S : OMinStructure) : S.Definable (NY m) (boxOK m) :=
  definable_baseball_atom S (fun i => Fin.natAdd (P4 m) i)
    (fun i => Fin.castAdd m (pP4 (m := m) i)) (Fin.castAdd m (dP4 (m := m)))

theorem definable_boxC (S : OMinStructure) : S.Definable (NY m) (boxC m) :=
  S.definable_compl (NY m) (definable_boxOK (S := S) (m := m))

/-! ### The `(U)` clause -/

/-- `(p,r,s,d,y,u,u₂)`. -/
abbrev NU (m : ℕ) : ℕ := (NY m + 1) + 1

/-- The prefix inside `NU`. -/
def embU (i : Fin (P4 m)) : Fin (NU m) := Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd m i))

/-- The `y`-block of `NU`. -/
def yU (i : Fin m) : Fin (NU m) := Fin.castAdd 1 (Fin.castAdd 1 (Fin.natAdd (P4 m) i))

/-- The `u`-coordinate of `NU`. -/
def uU : Fin (NU m) := Fin.castAdd 1 (Fin.natAdd (NY m) (0 : Fin 1))

/-- The `u₂`-coordinate of `NU`. -/
def u2U : Fin (NU m) := Fin.natAdd (NY m + 1) (0 : Fin 1)

/-- The uniqueness body of `(U)`: a second point of the window over the same base is `u`. -/
def uniqBodyM (m : ℕ) (A : Set (Space (m + 1))) : Set (Space (NU m)) :=
  {q | ¬ ((|q (u2U (m := m)) - q (embU (pP4 (m := m) (Fin.last m)))| <
        q (embU (rP4 (m := m)))) ∧
      coordMap (vertIdx (yU (m := m)) (u2U (m := m))) q ∈ A) ∨
    q (u2U (m := m)) = q (uU (m := m))}

theorem definable_uniqBodyM (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) : S.Definable (NU m) (uniqBodyM m A) := by
  have h1 : S.Definable (NU m) {q : Space (NU m) |
      |q (u2U (m := m)) - q (embU (pP4 (m := m) (Fin.last m)))| < q (embU (rP4 (m := m)))} :=
    definable_window_atom S (u2U (m := m)) (fun i => embU (pP4 (m := m) i))
      (embU (rP4 (m := m)))
  have h2 : S.Definable (NU m) {q : Space (NU m) |
      coordMap (vertIdx (yU (m := m)) (u2U (m := m))) q ∈ A} :=
    definable_inA_atom S (yU (m := m)) (u2U (m := m)) hA
  have h3 : S.Definable (NU m) {q : Space (NU m) | q (u2U (m := m)) = q (uU (m := m))} :=
    definable_diag_atom S (u2U (m := m)) (uU (m := m))
  exact S.definable_union (NU m) (S.definable_compl (NU m) (lemma_3_1_i_proof S h1 h2)) h3

/-- `(p,r,s,d,y,u)`. -/
abbrev NU1 (m : ℕ) : ℕ := NY m + 1

/-- The prefix inside `NU1`. -/
def embU1 (i : Fin (P4 m)) : Fin (NU1 m) := Fin.castAdd 1 (Fin.castAdd m i)

/-- The `y`-block of `NU1`. -/
def yU1 (i : Fin m) : Fin (NU1 m) := Fin.castAdd 1 (Fin.natAdd (P4 m) i)

/-- The `u`-coordinate of `NU1`. -/
def uU1 : Fin (NU1 m) := Fin.natAdd (NY m) (0 : Fin 1)

/-- The `∀ u₂` part of `(U)`, as a set of `(p,r,s,d,y,u)`. -/
def uniqU (m : ℕ) (A : Set (Space (m + 1))) : Set (Space (NU1 m)) :=
  {q | ∀ z : Space 1, pair q z ∈ uniqBodyM m A}

theorem definable_uniqU (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) : S.Definable (NU1 m) (uniqU m A) :=
  definable_forallBlock S 1 (definable_uniqBodyM (S := S) (m := m) hA)

/-- The `∃ u` part of `(U)`, as a set of `(p,r,s,d,y)`. -/
def exU (m : ℕ) (A : Set (Space (m + 1))) : Set (Space (NY m)) :=
  {q | ∃ u : Space 1, pair q u ∈
    ({q : Space (NU1 m) |
        |q (uU1 (m := m)) - q (embU1 (pP4 (m := m) (Fin.last m)))| < q (embU1 (rP4 (m := m)))} ∩
      {q : Space (NU1 m) | coordMap (vertIdx (yU1 (m := m)) (uU1 (m := m))) q ∈ A} ∩
      uniqU m A)}

theorem definable_exU (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) : S.Definable (NY m) (exU m A) := by
  have hW : S.Definable (NU1 m) {q : Space (NU1 m) |
      |q (uU1 (m := m)) - q (embU1 (pP4 (m := m) (Fin.last m)))| < q (embU1 (rP4 (m := m)))} :=
    definable_window_atom S (uU1 (m := m)) (fun i => embU1 (pP4 (m := m) i))
      (embU1 (rP4 (m := m)))
  have hA1 : S.Definable (NU1 m) {q : Space (NU1 m) |
      coordMap (vertIdx (yU1 (m := m)) (uU1 (m := m))) q ∈ A} :=
    definable_inA_atom S (yU1 (m := m)) (uU1 (m := m)) hA
  have hex := lemma_3_1_i_proof S (lemma_3_1_i_proof S hW hA1)
    (definable_uniqU (S := S) (m := m) hA)
  exact definable_projLast S 1 hex

/-- The `(U)` clause of `GraphSlab`, as a set of `(p,r,s,d)`. -/
def clauseU (m : ℕ) (A : Set (Space (m + 1))) : Set (Space (P4 m)) :=
  {q | ∀ y : Space m, pair q y ∈ (boxC m ∪ exU m A)}

theorem definable_clauseU (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) : S.Definable (P4 m) (clauseU m A) :=
  definable_forallBlock S m
    (S.definable_union (NY m) (definable_boxC (S := S) (m := m))
      (definable_exU (S := S) (m := m) hA))

/-! ### The `(B)` clause -/

/-- The `(B)` clause of `GraphSlab`, as a set of `(p,r,s,d)`. -/
def clauseB (m : ℕ) (A : Set (Space (m + 1))) : Set (Space (P4 m)) :=
  {q | ∀ y : Space m, pair q y ∈ (boxC m ∪
    {q : Space (NY m) | ∀ u : Space 1, pair q u ∈
      (({q : Space (NU1 m) |
          |q (uU1 (m := m)) - q (embU1 (pP4 (m := m) (Fin.last m)))| <
            q (embU1 (rP4 (m := m)))} ∩
        {q : Space (NU1 m) | coordMap (vertIdx (yU1 (m := m)) (uU1 (m := m))) q ∈ A})ᶜ ∪
        {q : Space (NU1 m) |
          |q (uU1 (m := m)) - q (embU1 (pP4 (m := m) (Fin.last m)))| <
            q (embU1 (sP4 (m := m)))})})}

theorem definable_clauseB (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) : S.Definable (P4 m) (clauseB m A) := by
  have hW : S.Definable (NU1 m) {q : Space (NU1 m) |
      |q (uU1 (m := m)) - q (embU1 (pP4 (m := m) (Fin.last m)))| < q (embU1 (rP4 (m := m)))} :=
    definable_window_atom S (uU1 (m := m)) (fun i => embU1 (pP4 (m := m) i))
      (embU1 (rP4 (m := m)))
  have hA1 : S.Definable (NU1 m) {q : Space (NU1 m) |
      coordMap (vertIdx (yU1 (m := m)) (uU1 (m := m))) q ∈ A} :=
    definable_inA_atom S (yU1 (m := m)) (uU1 (m := m)) hA
  have hS : S.Definable (NU1 m) {q : Space (NU1 m) |
      |q (uU1 (m := m)) - q (embU1 (pP4 (m := m) (Fin.last m)))| <
        q (embU1 (sP4 (m := m)))} :=
    definable_window_atom S (uU1 (m := m)) (fun i => embU1 (pP4 (m := m) i))
      (embU1 (sP4 (m := m)))
  have hbody : S.Definable (NU1 m) (({q : Space (NU1 m) |
      |q (uU1 (m := m)) - q (embU1 (pP4 (m := m) (Fin.last m)))| < q (embU1 (rP4 (m := m)))} ∩
      {q : Space (NU1 m) | coordMap (vertIdx (yU1 (m := m)) (uU1 (m := m))) q ∈ A})ᶜ ∪
      {q : Space (NU1 m) |
        |q (uU1 (m := m)) - q (embU1 (pP4 (m := m) (Fin.last m)))| < q (embU1 (sP4 (m := m)))}) :=
    S.definable_union (NU1 m) (S.definable_compl (NU1 m) (lemma_3_1_i_proof S hW hA1)) hS
  have hEx : S.Definable (NY m) {q : Space (NY m) | ∀ u : Space 1, pair q u ∈
      (({q : Space (NU1 m) |
          |q (uU1 (m := m)) - q (embU1 (pP4 (m := m) (Fin.last m)))| <
            q (embU1 (rP4 (m := m)))} ∩
        {q : Space (NU1 m) | coordMap (vertIdx (yU1 (m := m)) (uU1 (m := m))) q ∈ A})ᶜ ∪
        {q : Space (NU1 m) |
          |q (uU1 (m := m)) - q (embU1 (pP4 (m := m) (Fin.last m)))| <
            q (embU1 (sP4 (m := m)))})} :=
    definable_forallBlock S 1 hbody
  exact definable_forallBlock S m
    (S.definable_union (NY m) (definable_boxC (S := S) (m := m)) hEx)
/-! ### The `(C)` clause: continuity of the section

Blocks, from the prefix out: `y (m) | u | e | dd | y' (m) | u'`.  The quantifiers are eliminated
inside out: `∀ u'`, `∀ y'`, `∃ dd`, `∀ e`, `∀ u`, `∀ y`. -/

/-- `(p,r,s,d,y,u,e,dd,y',u')`. -/
abbrev NC (m : ℕ) : ℕ := (((((NY m + 1) + 1) + 1) + m) + 1)

/-- `(p,r,s,d,y,u,e,dd,y')`. -/
abbrev NC5 (m : ℕ) : ℕ := (((NY m + 1) + 1) + 1) + m

/-- `(p,r,s,d,y,u,e,dd)`. -/
abbrev NC4 (m : ℕ) : ℕ := ((NY m + 1) + 1) + 1

/-- `(p,r,s,d,y,u,e)`. -/
abbrev NC3 (m : ℕ) : ℕ := (NY m + 1) + 1

/-- `(p,r,s,d,y,u)`. -/
abbrev NC2 (m : ℕ) : ℕ := NY m + 1

/-- The prefix inside `NC`. -/
def embC (i : Fin (P4 m)) : Fin (NC m) :=
  Fin.castAdd 1 (Fin.castAdd m (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd m i)))))

/-- The `y`-block of `NC`. -/
def yC (i : Fin m) : Fin (NC m) :=
  Fin.castAdd 1 (Fin.castAdd m (Fin.castAdd 1 (Fin.castAdd 1
    (Fin.castAdd 1 (Fin.natAdd (P4 m) i)))))

/-- The `u`-coordinate of `NC`. -/
def uC : Fin (NC m) :=
  Fin.castAdd 1 (Fin.castAdd m (Fin.castAdd 1 (Fin.castAdd 1 (Fin.natAdd (NY m) (0 : Fin 1)))))

/-- The `e`-coordinate of `NC`. -/
def eC : Fin (NC m) :=
  Fin.castAdd 1 (Fin.castAdd m (Fin.castAdd 1 (Fin.natAdd (NY m + 1) (0 : Fin 1))))

/-- The `dd`-coordinate of `NC`. -/
def ddC : Fin (NC m) := Fin.castAdd 1 (Fin.castAdd m (Fin.natAdd ((NY m + 1) + 1) (0 : Fin 1)))

/-- The `y'`-block of `NC`. -/
def y'C (i : Fin m) : Fin (NC m) := Fin.castAdd 1 (Fin.natAdd (((NY m + 1) + 1) + 1) i)

/-- The `u'`-coordinate of `NC`. -/
def u'C : Fin (NC m) := Fin.natAdd ((((NY m + 1) + 1) + 1) + m) (0 : Fin 1)

/-- The innermost body of `(C)`: the section is continuous in the height. -/
def cBody1 (m : ℕ) (A : Set (Space (m + 1))) : Set (Space (NC m)) :=
  {q | ¬ ((|q (u'C (m := m)) - q (embC (pP4 (m := m) (Fin.last m)))| <
        q (embC (sP4 (m := m)))) ∧
      coordMap (vertIdx (y'C (m := m)) (u'C (m := m))) q ∈ A) ∨
    |q (u'C (m := m)) - q (uC (m := m))| < q (eC (m := m))}

theorem definable_cBody1 (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) : S.Definable (NC m) (cBody1 m A) := by
  have h1 : S.Definable (NC m) {q : Space (NC m) |
      |q (u'C (m := m)) - q (embC (pP4 (m := m) (Fin.last m)))| < q (embC (sP4 (m := m)))} :=
    definable_window_atom S (u'C (m := m)) (fun i => embC (pP4 (m := m) i))
      (embC (sP4 (m := m)))
  have h2 : S.Definable (NC m) {q : Space (NC m) |
      coordMap (vertIdx (y'C (m := m)) (u'C (m := m))) q ∈ A} :=
    definable_inA_atom S (y'C (m := m)) (u'C (m := m)) hA
  have h3 : S.Definable (NC m) {q : Space (NC m) |
      |q (u'C (m := m)) - q (uC (m := m))| < q (eC (m := m))} :=
    definable_abs_sub_lt S (u'C (m := m)) (uC (m := m)) (eC (m := m))
  exact S.definable_union (NC m) (S.definable_compl (NC m) (lemma_3_1_i_proof S h1 h2)) h3

/-- The `y'`-block of `NC5`. -/
def y'C5 (i : Fin m) : Fin (NC5 m) := Fin.natAdd (((NY m + 1) + 1) + 1) i

/-- The `y`-block of `NC5`. -/
def yC5 (i : Fin m) : Fin (NC5 m) :=
  Fin.castAdd m (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (Fin.natAdd (P4 m) i))))

/-- The `dd`-coordinate of `NC5`. -/
def ddC5 : Fin (NC5 m) := Fin.castAdd m (Fin.natAdd ((NY m + 1) + 1) (0 : Fin 1))

/-- The prefix inside `NC5`. -/
def embC5 (i : Fin (P4 m)) : Fin (NC5 m) :=
  Fin.castAdd m (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd m i))))

/-- The state after eliminating `u'`. -/
def cStep1 (m : ℕ) (A : Set (Space (m + 1))) : Set (Space (NC5 m)) :=
  {q | ∀ z : Space 1, pair q z ∈ cBody1 m A}

theorem definable_cStep1 (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) : S.Definable (NC5 m) (cStep1 m A) :=
  definable_forallBlock S 1 (definable_cBody1 (S := S) (m := m) hA)

/-- The body for the `∀ y'` elimination. -/
def cBody2 (m : ℕ) (A : Set (Space (m + 1))) : Set (Space (NC5 m)) :=
  {q | ¬ ((∀ i : Fin m, |q (y'C5 (m := m) i) - q (embC5 (pP4 (m := m) (Fin.castSucc i)))| <
        q (embC5 (dP4 (m := m)))) ∧
      (∀ i : Fin m, |q (y'C5 (m := m) i) - q (yC5 (m := m) i)| < q (ddC5 (m := m)))) ∨
    q ∈ cStep1 m A}

/-- The state after eliminating `y'`. -/
def cStep2 (m : ℕ) (A : Set (Space (m + 1))) : Set (Space (NC4 m)) :=
  {q | ∀ z : Space m, pair q z ∈ cBody2 m A}

theorem definable_cStep2 (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) : S.Definable (NC4 m) (cStep2 m A) := by
  have hbox : S.Definable (NC5 m) {q : Space (NC5 m) |
      ∀ i : Fin m, |q (y'C5 (m := m) i) - q (embC5 (pP4 (m := m) (Fin.castSucc i)))| <
        q (embC5 (dP4 (m := m)))} :=
    definable_baseball_atom S (y'C5 (m := m))
      (fun i => embC5 (pP4 (m := m) i)) (embC5 (dP4 (m := m)))
  have hdist : S.Definable (NC5 m) {q : Space (NC5 m) |
      ∀ i : Fin m, |q (y'C5 (m := m) i) - q (yC5 (m := m) i)| < q (ddC5 (m := m))} :=
    definable_basedist_atom S (y'C5 (m := m)) (yC5 (m := m)) (ddC5 (m := m))
  have hbody : S.Definable (NC5 m) {q : Space (NC5 m) |
      ¬ ((∀ i : Fin m, |q (y'C5 (m := m) i) - q (embC5 (pP4 (m := m) (Fin.castSucc i)))| <
          q (embC5 (dP4 (m := m)))) ∧
        (∀ i : Fin m, |q (y'C5 (m := m) i) - q (yC5 (m := m) i)| < q (ddC5 (m := m)))) ∨
      q ∈ cStep1 m A} :=
    S.definable_union (NC5 m)
      (S.definable_compl (NC5 m) (lemma_3_1_i_proof S hbox hdist))
      (definable_cStep1 (S := S) (m := m) hA)
  exact definable_forallBlock S m hbody

/-- The `dd`-coordinate of `NC4`. -/
def ddC4 : Fin (NC4 m) := Fin.natAdd ((NY m + 1) + 1) (0 : Fin 1)

/-- The state after eliminating `dd`. -/
def cStep3 (m : ℕ) (A : Set (Space (m + 1))) : Set (Space (NC3 m)) :=
  {q | ∃ z : Space 1, pair q z ∈ ({q : Space (NC4 m) | 0 < q (ddC4 (m := m))} ∩ cStep2 m A)}

theorem definable_cStep3 (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) : S.Definable (NC3 m) (cStep3 m A) := by
  have hpos : S.Definable (NC4 m) {q : Space (NC4 m) | 0 < q (ddC4 (m := m))} :=
    definable_pos_coord (S := S) (ddC4 (m := m))
  exact definable_projLast S 1 (lemma_3_1_i_proof S hpos (definable_cStep2 (S := S) (m := m) hA))

/-- The `e`-coordinate of `NC3`. -/
def eC3 : Fin (NC3 m) := Fin.natAdd (NY m + 1) (0 : Fin 1)

/-- The state after eliminating `e`. -/
def cStep4 (m : ℕ) (A : Set (Space (m + 1))) : Set (Space (NC2 m)) :=
  {q | ∀ z : Space 1, pair q z ∈ (({q : Space (NC3 m) | 0 < q (eC3 (m := m))})ᶜ ∪ cStep3 m A)}

theorem definable_cStep4 (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) : S.Definable (NC2 m) (cStep4 m A) := by
  have hpos : S.Definable (NC3 m) {q : Space (NC3 m) | 0 < q (eC3 (m := m))} :=
    definable_pos_coord (S := S) (eC3 (m := m))
  have hbody : S.Definable (NC3 m) (({q : Space (NC3 m) | 0 < q (eC3 (m := m))})ᶜ ∪ cStep3 m A) :=
    S.definable_union (NC3 m) (S.definable_compl (NC3 m) hpos)
      (definable_cStep3 (S := S) (m := m) hA)
  exact definable_forallBlock S 1 hbody

/-- The `u`-coordinate of `NC2`. -/
def uC2 : Fin (NC2 m) := Fin.natAdd (NY m) (0 : Fin 1)

/-- The prefix inside `NC2`. -/
def embC2 (i : Fin (P4 m)) : Fin (NC2 m) := Fin.castAdd 1 (Fin.castAdd m i)

/-- The `y`-block of `NC2`. -/
def yC2 (i : Fin m) : Fin (NC2 m) := Fin.castAdd 1 (Fin.natAdd (P4 m) i)

/-- The state after eliminating `u`. -/
def cStep5 (m : ℕ) (A : Set (Space (m + 1))) : Set (Space (NY m)) :=
  {q | ∀ z : Space 1, pair q z ∈
    (({q : Space (NC2 m) |
        |q (uC2 (m := m)) - q (embC2 (pP4 (m := m) (Fin.last m)))| <
          q (embC2 (sP4 (m := m)))} ∩
      {q : Space (NC2 m) | coordMap (vertIdx (yC2 (m := m)) (uC2 (m := m))) q ∈ A})ᶜ ∪
      cStep4 m A)}

theorem definable_cStep5 (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) : S.Definable (NY m) (cStep5 m A) := by
  have hW : S.Definable (NC2 m) {q : Space (NC2 m) |
      |q (uC2 (m := m)) - q (embC2 (pP4 (m := m) (Fin.last m)))| <
        q (embC2 (sP4 (m := m)))} :=
    definable_window_atom S (uC2 (m := m)) (fun i => embC2 (pP4 (m := m) i))
      (embC2 (sP4 (m := m)))
  have hA1 : S.Definable (NC2 m) {q : Space (NC2 m) |
      coordMap (vertIdx (yC2 (m := m)) (uC2 (m := m))) q ∈ A} :=
    definable_inA_atom S (yC2 (m := m)) (uC2 (m := m)) hA
  have hbody : S.Definable (NC2 m)
      (({q : Space (NC2 m) |
        |q (uC2 (m := m)) - q (embC2 (pP4 (m := m) (Fin.last m)))| <
          q (embC2 (sP4 (m := m)))} ∩
      {q : Space (NC2 m) | coordMap (vertIdx (yC2 (m := m)) (uC2 (m := m))) q ∈ A})ᶜ ∪
      cStep4 m A) :=
    S.definable_union (NC2 m) (S.definable_compl (NC2 m) (lemma_3_1_i_proof S hW hA1))
      (definable_cStep4 (S := S) (m := m) hA)
  exact definable_forallBlock S 1 hbody

/-- The `(C)` clause of `GraphSlab`, as a set of `(p,r,s,d)`. -/
def clauseC (m : ℕ) (A : Set (Space (m + 1))) : Set (Space (P4 m)) :=
  {q | ∀ y : Space m, pair q y ∈ (boxC m ∪ cStep5 m A)}

theorem definable_clauseC (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) : S.Definable (P4 m) (clauseC m A) :=
  definable_forallBlock S m
    (S.definable_union (NY m) (definable_boxC (S := S) (m := m))
      (definable_cStep5 (S := S) (m := m) hA))

/-! ### Assembly -/

/-- The core of the graph slab, before the radii are eliminated. -/
def graphCore (m : ℕ) (A : Set (Space (m + 1))) : Set (Space (P4 m)) :=
  {q : Space (P4 m) | coordMap (pP4 (m := m)) q ∈ A} ∩
    {q : Space (P4 m) | 0 < q (sP4 (m := m))} ∩
    {q : Space (P4 m) | q (sP4 (m := m)) < q (rP4 (m := m))} ∩
    {q : Space (P4 m) | 0 < q (dP4 (m := m))} ∩
    clauseU m A ∩ clauseB m A ∩ clauseC m A

theorem definable_graphCore (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) : S.Definable (P4 m) (graphCore m A) := by
  have h1 : S.Definable (P4 m) {q : Space (P4 m) | coordMap (pP4 (m := m)) q ∈ A} :=
    definable_coordMap_preimage S (pP4 (m := m)) hA
  have h2 : S.Definable (P4 m) {q : Space (P4 m) | 0 < q (sP4 (m := m))} :=
    definable_pos_coord (S := S) (sP4 (m := m))
  have h3 : S.Definable (P4 m) {q : Space (P4 m) | q (sP4 (m := m)) < q (rP4 (m := m))} :=
    def_coord_lt S (sP4 (m := m)) (rP4 (m := m))
  have h4 : S.Definable (P4 m) {q : Space (P4 m) | 0 < q (dP4 (m := m))} :=
    definable_pos_coord (S := S) (dP4 (m := m))
  exact lemma_3_1_i_proof S (lemma_3_1_i_proof S (lemma_3_1_i_proof S (lemma_3_1_i_proof S
    (lemma_3_1_i_proof S (lemma_3_1_i_proof S h1 h2) h3) h4)
    (definable_clauseU (S := S) (m := m) hA)) (definable_clauseB (S := S) (m := m) hA))
    (definable_clauseC (S := S) (m := m) hA)

/-- The block form of the radius existentials. -/
theorem graphSlabBlock_iff {A : Set (Space (m + 1))} {p : Space (m + 1)} :
    (∃ r s d : ℝ,
      pair (pair (pair p (mk1 r)) (mk1 s)) (mk1 d) ∈ graphCore m A) ↔
    (∃ z1 z2 z3 : Space 1,
      pair (pair (pair p z1) z2) z3 ∈ graphCore m A) := by
  constructor
  · rintro ⟨r, s, d, h⟩
    exact ⟨mk1 r, mk1 s, mk1 d, h⟩
  · rintro ⟨z1, z2, z3, h⟩
    exact ⟨z1 0, z2 0, z3 0, by simpa using h⟩

/-- **The graph-slab set is definable**: the three radii are eliminated existentially. -/
theorem definable_graphSlabBlock (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) :
    S.Definable (m + 1) {p : Space (m + 1) | ∃ r s d : ℝ,
      pair (pair (pair p (mk1 r)) (mk1 s)) (mk1 d) ∈ graphCore m A} := by
  have h1 := definable_projLast S 1 (definable_graphCore (S := S) (m := m) hA)
  have h2 := definable_projLast S 1 h1
  have h3 := definable_projLast S 1 h2
  convert h3 using 1
  ext p
  exact graphSlabBlock_iff (m := m) (A := A)
/-! ### The bridge from the block form to `GraphSlab` -/

/-- The nested point `(p, r, s, d)` of the block formula. -/
def nested (p : Space (m + 1)) (r s d : ℝ) : Space (P4 m) :=
  pair (pair (pair p (mk1 r)) (mk1 s)) (mk1 d)

@[simp] theorem nested_pP4 (p : Space (m + 1)) (r s d : ℝ) (i : Fin (m + 1)) :
    nested p r s d (pP4 (m := m) i) = p i := by
  simp [nested, pP4, pair]

@[simp] theorem nested_rP4 (p : Space (m + 1)) (r s d : ℝ) :
    nested p r s d (rP4 (m := m)) = r := by
  simp [nested, rP4, pair, mk1]

@[simp] theorem nested_sP4 (p : Space (m + 1)) (r s d : ℝ) :
    nested p r s d (sP4 (m := m)) = s := by
  simp [nested, sP4, pair, mk1]

@[simp] theorem nested_dP4 (p : Space (m + 1)) (r s d : ℝ) :
    nested p r s d (dP4 (m := m)) = d := by
  simp [nested, dP4, pair, mk1]

@[simp] theorem coordMap_pP4_nested (p : Space (m + 1)) (r s d : ℝ) :
    coordMap (pP4 (m := m)) (nested p r s d) = p := by
  funext i
  simp [coordMap]

@[simp] theorem nested_y_pIdx {p : Space (m + 1)} {r s d : ℝ} {y : Space m}
    (i : Fin (m + 1)) : pair (nested p r s d) y (Fin.castAdd m (pP4 (m := m) i)) = p i := by
  show Fin.append (nested p r s d) y (Fin.castAdd m (pP4 (m := m) i)) = p i
  rw [Fin.append_left]
  exact nested_pP4 p r s d i

@[simp] theorem nested_y_yIdx {p : Space (m + 1)} {r s d : ℝ} {y : Space m}
    (i : Fin m) : pair (nested p r s d) y (Fin.natAdd (P4 m) i) = y i := by
  show Fin.append (nested p r s d) y (Fin.natAdd (P4 m) i) = y i
  rw [Fin.append_right]

/-- `boxOK` for the nested point is the base box of `inBall`. -/
theorem boxOK_nested {p : Space (m + 1)} {r s d : ℝ} {y : Space m} :
    pair (nested p r s d) y ∈ boxOK m ↔ inBall y (init p) d := by
  simp [boxOK, inBall, init]

/-- The nested point over `(y, u)` in the `NU1` space. -/
abbrev nestedU (p : Space (m + 1)) (r s d : ℝ) (y : Space m) (u : Space 1) : Space (NU1 m) :=
  pair (pair (nested p r s d) y) u

@[simp] theorem nestedU_uU1 (p : Space (m + 1)) (r s d : ℝ) (y : Space m) (u : Space 1) :
    nestedU p r s d y u (uU1 (m := m)) = u 0 := by
  show Fin.append (pair (nested p r s d) y) u (Fin.natAdd (NY m) (0 : Fin 1)) = u 0
  rw [Fin.append_right]

@[simp] theorem nestedU_pLast (p : Space (m + 1)) (r s d : ℝ) (y : Space m) (u : Space 1) :
    nestedU p r s d y u (embU1 (pP4 (m := m) (Fin.last m))) = lastCoord p := by
  show Fin.append (pair (nested p r s d) y) u
    (Fin.castAdd 1 (Fin.castAdd m (pP4 (m := m) (Fin.last m)))) = lastCoord p
  rw [Fin.append_left]
  show Fin.append (nested p r s d) y (Fin.castAdd m (pP4 (m := m) (Fin.last m))) = lastCoord p
  rw [Fin.append_left]
  exact nested_pP4 p r s d (Fin.last m)

@[simp] theorem nestedU_r (p : Space (m + 1)) (r s d : ℝ) (y : Space m) (u : Space 1) :
    nestedU p r s d y u (embU1 (rP4 (m := m))) = r := by
  show Fin.append (pair (nested p r s d) y) u (Fin.castAdd 1 (Fin.castAdd m (rP4 (m := m)))) = r
  rw [Fin.append_left]
  show Fin.append (nested p r s d) y (Fin.castAdd m (rP4 (m := m))) = r
  rw [Fin.append_left]
  exact nested_rP4 p r s d

@[simp] theorem nestedU_s (p : Space (m + 1)) (r s d : ℝ) (y : Space m) (u : Space 1) :
    nestedU p r s d y u (embU1 (sP4 (m := m))) = s := by
  show Fin.append (pair (nested p r s d) y) u (Fin.castAdd 1 (Fin.castAdd m (sP4 (m := m)))) = s
  rw [Fin.append_left]
  show Fin.append (nested p r s d) y (Fin.castAdd m (sP4 (m := m))) = s
  rw [Fin.append_left]
  exact nested_sP4 p r s d

/-- The vertical coordinate map on the nested point is the `snocPt` of the base and the height. -/
theorem nestedU_vert (p : Space (m + 1)) (r s d : ℝ) (y : Space m) (u : Space 1) :
    coordMap (vertIdx (yU1 (m := m)) (uU1 (m := m))) (nestedU p r s d y u) = snocPt y (u 0) := by
  rw [coordMap_vertIdx, nestedU_uU1]
  congr 1
  funext i
  simp [nestedU, yU1, pair, Fin.append_left]

/-- The `(B)` clause for the nested point. -/
theorem clauseB_nested {A : Set (Space (m + 1))} {p : Space (m + 1)} {r s d : ℝ} :
    nested p r s d ∈ clauseB m A ↔
      ∀ y : Space m, inBall y (init p) d → ∀ u : ℝ,
        |u - lastCoord p| < r → snocPt y u ∈ A → |u - lastCoord p| < s := by
  simp only [clauseB, mem_ofPred_eq, mem_union, mem_compl_iff, boxC, boxOK_nested,
    mem_inter_iff, nestedU_uU1, nestedU_pLast, nestedU_r, nestedU_s, nestedU_vert]
  constructor
  · intro h y hy u hur huA
    rcases h y with hbox | hbody
    · exact absurd hy hbox
    · rcases hbody (mk1 u) with h | h
      · exact absurd ⟨by simpa using hur, by simpa using huA⟩ h
      · simpa using h
  · intro h y
    by_cases hy : inBall y (init p) d
    · refine Or.inr fun u => ?_
      by_cases hwin : |u 0 - lastCoord p| < r ∧ snocPt y (u 0) ∈ A
      · exact Or.inr (by simpa using h y hy (u 0) hwin.1 hwin.2)
      · exact Or.inl fun hc => hwin ⟨hc.1, hc.2⟩
    · exact Or.inl hy

/-- The nested point over `(y, u, u₂)` in `NU`. -/
abbrev nestedUU (p : Space (m + 1)) (r s d : ℝ) (y : Space m) (u u2 : Space 1) : Space (NU m) :=
  pair (nestedU p r s d y u) u2

@[simp] theorem nestedUU_u2 (p : Space (m + 1)) (r s d : ℝ) (y : Space m) (u u2 : Space 1) :
    nestedUU p r s d y u u2 (u2U (m := m)) = u2 0 := by
  show Fin.append (nestedU p r s d y u) u2 (Fin.natAdd (NY m + 1) (0 : Fin 1)) = u2 0
  rw [Fin.append_right]

@[simp] theorem nestedUU_pLast (p : Space (m + 1)) (r s d : ℝ) (y : Space m) (u u2 : Space 1) :
    nestedUU p r s d y u u2 (embU (pP4 (m := m) (Fin.last m))) = lastCoord p := by
  show Fin.append (nestedU p r s d y u) u2
    (Fin.castAdd 1 (embU1 (pP4 (m := m) (Fin.last m)))) = lastCoord p
  rw [Fin.append_left]
  exact nestedU_pLast p r s d y u

@[simp] theorem nestedUU_r (p : Space (m + 1)) (r s d : ℝ) (y : Space m) (u u2 : Space 1) :
    nestedUU p r s d y u u2 (embU (rP4 (m := m))) = r := by
  show Fin.append (nestedU p r s d y u) u2
    (Fin.castAdd 1 (embU1 (rP4 (m := m)))) = r
  rw [Fin.append_left]
  exact nestedU_r p r s d y u

@[simp] theorem nestedUU_u (p : Space (m + 1)) (r s d : ℝ) (y : Space m) (u u2 : Space 1) :
    nestedUU p r s d y u u2 (uU (m := m)) = u 0 := by
  show Fin.append (nestedU p r s d y u) u2
    (Fin.castAdd 1 (Fin.natAdd (NY m) (0 : Fin 1))) = u 0
  rw [Fin.append_left]
  exact nestedU_uU1 p r s d y u

/-- The vertical coordinate map on the `(y,u,u₂)` point. -/
theorem nestedUU_vert (p : Space (m + 1)) (r s d : ℝ) (y : Space m) (u u2 : Space 1) :
    coordMap (vertIdx (yU (m := m)) (u2U (m := m))) (nestedUU p r s d y u u2)
      = snocPt y (u2 0) := by
  rw [coordMap_vertIdx, nestedUU_u2]
  congr 1
  funext i
  simp [nestedUU, nestedU, yU, pair, Fin.append_left]

/-- The `(U)` clause for the nested point: existence and uniqueness of the section value. -/
theorem clauseU_nested {A : Set (Space (m + 1))} {p : Space (m + 1)} {r s d : ℝ} :
    nested p r s d ∈ clauseU m A ↔
      ∀ y : Space m, inBall y (init p) d →
        ∃! u : ℝ, |u - lastCoord p| < r ∧ snocPt y u ∈ A := by
  simp only [clauseU, exU, uniqU, uniqBodyM, mem_ofPred_eq, mem_union, mem_compl_iff, boxC,
    boxOK_nested, mem_inter_iff, nestedU_uU1, nestedU_pLast, nestedU_r, nestedU_vert,
    nestedUU_u2, nestedUU_u, nestedUU_pLast, nestedUU_r, nestedUU_vert]
  constructor
  · intro h y hy
    rcases h y with hbox | ⟨u, ⟨hw, hA⟩, huniq⟩
    · exact absurd hy hbox
    · refine ⟨u 0, ⟨hw, hA⟩, ?_⟩
      intro v hv
      have h1 := huniq (mk1 v)
      rcases h1 with h1 | h1
      · exact absurd ⟨by simpa using hv.1, by simpa using hv.2⟩ h1
      · simpa using h1
  · rintro h y
    by_cases hy : inBall y (init p) d
    · obtain ⟨u, ⟨huw, huA⟩, huniq⟩ := h y hy
      refine Or.inr ⟨mk1 u, ⟨by simpa using huw, by simpa using huA⟩, fun v => ?_⟩
      by_cases hv : |v 0 - lastCoord p| < r ∧ snocPt y (v 0) ∈ A
      · exact Or.inr (by simpa using huniq (v 0) hv)
      · exact Or.inl fun hc => hv ⟨hc.1, hc.2⟩
    · exact Or.inl hy
/-- The nested point `(p,r,s,d,y,u,e,dd,y',u')` of the `(C)` clause. -/
abbrev nestedC (p : Space (m + 1)) (r s d : ℝ) (y : Space m) (u : Space 1) (e : Space 1)
    (dd : Space 1) (y' : Space m) (u' : Space 1) : Space (NC m) :=
  pair (pair (pair (pair (pair (pair (nested p r s d) y) u) e) dd) y') u'

/-- The same nested point without `u'`. -/
abbrev nestedC5 (p : Space (m + 1)) (r s d : ℝ) (y : Space m) (u : Space 1) (e : Space 1)
    (dd : Space 1) (y' : Space m) : Space (NC5 m) :=
  pair (pair (pair (pair (pair (nested p r s d) y) u) e) dd) y'

/-- The same nested point without `y'`, `u'`. -/
abbrev nestedC4 (p : Space (m + 1)) (r s d : ℝ) (y : Space m) (u : Space 1) (e : Space 1)
    (dd : Space 1) : Space (NC4 m) := pair (pair (pair (pair (nested p r s d) y) u) e) dd

/-- The same nested point without `dd`, `y'`, `u'`. -/
abbrev nestedC3 (p : Space (m + 1)) (r s d : ℝ) (y : Space m) (u : Space 1) (e : Space 1) :
    Space (NC3 m) := pair (pair (pair (nested p r s d) y) u) e

theorem vert_pair_near (p : Space (m + 1)) (r s d : ℝ) (y : Space m) (u : Space 1) :
    coordMap (vertIdx (yC2 (m := m)) (uC2 (m := m)))
      (pair (pair (nested p r s d) y) u) = snocPt y (u 0) := by
  rw [coordMap_vertIdx]
  congr 1
  · funext i
    simp only [pair, uC, eC, ddC, u'C, y'C, yC, embC, embC5, embC2, yC5, yC2, y'C5, uC2, eC3, ddC4, ddC5, lastCoord, mk1, Fin.append_left, Fin.append_right]
  · simp only [pair, uC, eC, ddC, u'C, y'C, yC, embC, embC5, embC2, yC5, yC2, y'C5, uC2, eC3, ddC4, ddC5, lastCoord, mk1, Fin.append_left, Fin.append_right]

/-- The vertical coordinate map at the deepest level, in pair form. -/
theorem vert_pair_deep (p : Space (m + 1)) (r s d : ℝ) (y : Space m) (u e dd : Space 1)
    (y' : Space m) (u' : Space 1) :
    coordMap (vertIdx (y'C (m := m)) (u'C (m := m)))
      (pair (pair (pair (pair (pair (pair (nested p r s d) y) u) e) dd) y') u')
      = snocPt y' (u' 0) := by
  rw [coordMap_vertIdx]
  congr 1
  · funext i
    simp only [pair, uC, eC, ddC, u'C, y'C, yC, embC, embC5, embC2, yC5, yC2, y'C5, uC2, eC3, ddC4, ddC5, lastCoord, mk1, Fin.append_left, Fin.append_right]
  · simp only [pair, uC, eC, ddC, u'C, y'C, yC, embC, embC5, embC2, yC5, yC2, y'C5, uC2, eC3, ddC4, ddC5, lastCoord, mk1, Fin.append_left, Fin.append_right]

/-- The `(C)` clause for the nested point: continuity of the section. -/
theorem clauseC_nested {A : Set (Space (m + 1))} {p : Space (m + 1)} {r s d : ℝ} :
    nested p r s d ∈ clauseC m A ↔
      (∀ y : Space m, inBall y (init p) d → ∀ u : ℝ,
        |u - lastCoord p| < s → snocPt y u ∈ A → ∀ e : ℝ, 0 < e → ∃ dd : ℝ, 0 < dd ∧
          ∀ y' : Space m, inBall y' (init p) d → inBall y' y dd → ∀ u' : ℝ,
            |u' - lastCoord p| < s → snocPt y' u' ∈ A → |u' - u| < e) := by
  simp only [clauseC, cStep5, cStep4, cStep3, cStep2, cBody2, cStep1, cBody1, mem_ofPred_eq,
    mem_union, mem_compl_iff, mem_inter_iff, boxC, boxOK_nested]
  simp only [vert_pair_deep, vert_pair_near]
  simp only [inBall, init, lastCoord, nested_pP4, nested_rP4, nested_sP4, nested_dP4, pair, uC,
    eC, ddC, u'C, y'C, yC, embC, embC5, embC2, yC5, yC2, y'C5, uC2, eC3, ddC4, ddC5, mk1,
    Fin.append_left, Fin.append_right]
  constructor
  · intro h y hy u hus huA e he
    rcases h y with hbox | hbody
    · exact absurd hy hbox
    rcases hbody (mk1 u) with h1 | h1
    · exact absurd ⟨by simpa using hus, by simpa using huA⟩ h1
    rcases h1 (mk1 e) with h2 | h2
    · exact absurd (by simpa using he) h2
    rcases h2 with ⟨dd, hdd, hrest⟩
    refine ⟨dd 0, by simpa using hdd, fun y' hy' hyy' u' hu' huA' => ?_⟩
    rcases hrest y' with h3 | h3
    · exact absurd ⟨by simpa using hy', by simpa using hyy'⟩ h3
    rcases h3 (mk1 u') with h4 | h4
    · exact absurd ⟨by simpa using hu', by simpa using huA'⟩ h4
    simpa using h4
  · intro h y
    by_cases hy : inBall y (init p) d
    · refine Or.inr fun u => ?_
      by_cases h1 : |u 0 - lastCoord p| < s ∧ snocPt y (u 0) ∈ A
      · refine Or.inr fun e => ?_
        by_cases h2 : 0 < e 0
        · obtain ⟨dd, hdd, hdd'⟩ := h y hy (u 0) h1.1 h1.2 (e 0) h2
          refine Or.inr ⟨mk1 dd, by simpa using hdd, fun y' => ?_⟩
          by_cases h3 : inBall y' (init p) d ∧ inBall y' y dd
          · refine Or.inr fun u' => ?_
            by_cases h4 : |u' 0 - lastCoord p| < s ∧ snocPt y' (u' 0) ∈ A
            · exact Or.inr (by simpa using hdd' y' h3.1 h3.2 (u' 0) h4.1 h4.2)
            · exact Or.inl fun hc => h4 ⟨hc.1, hc.2⟩
          · exact Or.inl fun hc => h3 ⟨hc.1, hc.2⟩
        · exact Or.inl fun hc => h2 hc
      · exact Or.inl fun hc => h1 ⟨hc.1, hc.2⟩
    · exact Or.inl hy

/-- **The bridge**: `GraphSlab` is exactly the block formula. -/
theorem graphSlab_iff {A : Set (Space (m + 1))} {p : Space (m + 1)} :
    GraphSlab A p ↔ ∃ r s d : ℝ, nested p r s d ∈ graphCore m A := by
  constructor
  · rintro ⟨hpA, r, s, d, hd, hs, hsr, hU, hB, hC⟩
    refine ⟨r, s, d, ?_⟩
    simp only [graphCore, mem_ofPred_eq, mem_inter_iff, and_assoc, nested_pP4, nested_rP4,
      nested_sP4, nested_dP4, coordMap_pP4_nested]
    exact ⟨hpA, hs, hsr, hd, clauseU_nested.mpr hU, clauseB_nested.mpr hB,
      clauseC_nested.mpr hC⟩
  · rintro ⟨r, s, d, h⟩
    simp only [graphCore, mem_ofPred_eq, mem_inter_iff, and_assoc, nested_pP4, nested_rP4,
      nested_sP4, nested_dP4, coordMap_pP4_nested] at h
    obtain ⟨hpA, hs, hsr, hd, hU, hB, hC⟩ := h
    exact ⟨hpA, r, s, d, hd, hs, hsr, clauseU_nested.mp hU, clauseB_nested.mp hB,
      clauseC_nested.mp hC⟩

/-- **The set of graph-slab points is definable at every base dimension `m`.**

lean-OMIN, `definableNormalFiberPoints` (the graph disjunct), at general `m`. -/
theorem definable_graphSlab (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) : S.Definable (m + 1) {p : Space (m + 1) | GraphSlab A p} := by
  convert definable_graphSlabBlock (S := S) (m := m) hA using 1
  ext p
  exact graphSlab_iff

/-- **The set of normal points is definable at every base dimension `m`.**

lean-OMIN, `definableNormalFiberPoints`, in the `NormalPt` form of `NormalPoint.lean`. -/
theorem definable_normalPt (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) : S.Definable (m + 1) {p : Space (m + 1) | NormalPt A p} :=
  S.definable_union (m + 1) (definable_emptySlab (S := S) (m := m) hA)
    (definable_graphSlab (S := S) (m := m) hA)

/-- **The set of non-normal heights is definable**, in the pair form needed for `β`. -/
theorem definable_normalHeightPair (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) :
    S.Definable (m + 1) {p : Space (m + 1) | NormalPt A p} :=
  definable_normalPt (S := S) (m := m) hA

end GraphPart
end
end GFD
end CountingOMinimal
