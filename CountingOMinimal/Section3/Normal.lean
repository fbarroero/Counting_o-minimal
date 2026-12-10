/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Normal points of a definable set in `ℝ²`

Member m2 of swarm smxd1yjce, direction d1.

This file is the first brick of the *normal points* route to uniform finiteness
(van den Dries, *Tame Topology and O-Minimal Structures*, Definition 3.2.9 and the proof of
Theorem 3.2.13; T. Lê Loi, *Lecture 1: O-minimal structures*, Theorem 2.10).

A point `p = (a,b) ∈ A ⊆ ℝ²` is **normal** if some open box `(u1,u2) × (i1,i2)` around `p` meets
`A` in the graph of a continuous function of the first coordinate.  The point of the brick is
that this is a *first-order* condition — the graph is determined by `A` and the box, so the
continuity of the graph can be spelled out in ε-δ form instead of being quantified over
functions — and therefore **the set of normal points is definable**.

## What is in this file

* `Normal` — the definition, and `normal_iff_graph`: it is exactly the textbook definition.
* `definable_normalSet` — **the normal set is definable** (step 1 of the normal-point route).
* `normal_fiber_unique`, `normal_fiber_ncard` — **at a normal point the fibre meets the inner
  interval in exactly one point** (step 2).
* `normalSet_relOpen` — the normal set is relatively open in `A`.
* `FibreCountLocallyConstantOffFinite`, `u1_of_locallyConstant` — the residual step of the
  argument, stated as a Lean `Prop`, together with a machine-checked proof that it implies `U₁`.

No `sorry`, no `axiom`, no `native_decide`; nothing from the statement layer is used
except the definitions (`Space`, `fiber`, `OMinStructure`, ...).
-/
import CountingOMinimal.Section3.Planar
import CountingOMinimal.Section3.Monotonicity

open Set Function
open scoped Topology

namespace CountingOMinimal
noncomputable section

variable (S : OMinStructure)

/-! ## 1. Points of `ℝ¹` and `ℝ²` -/

/-- The point `x` of `ℝ¹ = Space 1`. -/
def sm (x : ℝ) : Space 1 := fun _ => x

@[simp] theorem sm_apply (x : ℝ) (i : Fin 1) : sm x i = x := rfl

theorem sm_injective : Function.Injective sm := by
  intro a b h
  exact congrFun h 0

theorem sm_surjective (p : Space 1) : sm (p 0) = p := by
  funext i
  rw [sm_apply]
  exact congrArg p (Subsingleton.elim 0 i)

@[simp] theorem sm_eq_sm {a b : ℝ} : sm a = sm b ↔ a = b :=
  ⟨fun h => sm_injective h, fun h => by rw [h]⟩

/-- The point `(x,y)` of `ℝ² = Space 2`. -/
def mk (x y : ℝ) : Space 2 := snocPt (sm x) y

theorem mk_eq_pair (x y : ℝ) : mk x y = pair (sm x) (sm y) := by
  rw [mk, ← pair_one_snocPt]
  rfl

@[simp] theorem mk_zero (x y : ℝ) : mk x y 0 = x := by simp [mk, snocPt]

@[simp] theorem mk_one (x y : ℝ) : mk x y 1 = y := by simp [mk, snocPt]

theorem mk_eta (p : Space 2) : mk (p 0) (p 1) = p := by
  funext i
  fin_cases i <;> simp

theorem mk_inj {x y x' y' : ℝ} (h : mk x y = mk x' y') : x = x' ∧ y = y' := by
  rw [mk_eq_pair, mk_eq_pair] at h
  have h1 : sm x = sm x' := by
    have := congrArg (fst (m := 1) (n := 1)) h
    simpa using this
  have h2 : sm y = sm y' := by
    have := congrArg (snd (m := 1) (n := 1)) h
    simpa using this
  exact ⟨congrFun h1 0, congrFun h2 0⟩

theorem mem_fiber_mk {A : Set (Space 2)} {x y : ℝ} :
    (sm y : Space 1) ∈ fiber A (sm x) ↔ mk x y ∈ A := by
  rw [mem_fiber, mk_eq_pair]

theorem mem_vfib_mk {A : Set (Space 2)} {x y : ℝ} : y ∈ vfib A (sm x) ↔ mk x y ∈ A := Iff.rfl

/-- The open interval `(i1,i2)` as a subset of `ℝ¹`. -/
def ivl1 (i1 i2 : ℝ) : Set (Space 1) := {z | i1 < z 0 ∧ z 0 < i2}

@[simp] theorem mem_ivl1 {i1 i2 : ℝ} {z : Space 1} :
    z ∈ ivl1 i1 i2 ↔ i1 < z 0 ∧ z 0 < i2 := Iff.rfl

@[simp] theorem sm_mem_ivl1 {i1 i2 x : ℝ} : sm x ∈ ivl1 i1 i2 ↔ i1 < x ∧ x < i2 := by
  simp [ivl1]

/-! ## 2. Coordinate calculus for the block encodings

The formulas below live in `Space 6`, `Space 7`, …, `Space 12`; coordinates are read off with
`Fin` numerals.  Turning the block-appended point `pair q t` back into `snocPt` form makes every
coordinate computation of the shape `(pair q t) k = q k` or `= t j` close by `simp [snocPt]`. -/

@[simp] theorem pair_eq_snocPt {m : ℕ} (q : Space m) (t : Space 1) :
    pair q t = snocPt q (t 0) := by
  rw [← pair_one_snocPt]
  congr 1
  funext i
  exact congrArg t (Subsingleton.elim i 0)

@[simp] theorem pair_pair_one {m : ℕ} (q : Space m) (z : Space 2) :
    pair q z = snocPt (snocPt q (z 0)) (z 1) := by
  funext i
  refine Fin.addCases (m := m) (n := 2) (motive := fun i => pair q z i =
    snocPt (snocPt q (z 0)) (z 1) i) ?_ ?_ i
  · intro j
    show Fin.append q z (Fin.castAdd 2 j) = _
    rw [Fin.append_left]
    simp [snocPt]
  · intro j
    fin_cases j
    · show Fin.append q z (Fin.natAdd m 0) = _
      rw [Fin.append_right]
      simp [snocPt]
    · show Fin.append q z (Fin.natAdd m 1) = _
      rw [Fin.append_right]
      simp [snocPt]

/-- The index map `Fin 2 → Fin N` picking out the two coordinates `i`, `j`. -/
def idx2 {N : ℕ} (i j : Fin N) : Fin 2 → Fin N := fun k => if k = 0 then i else j

theorem coordMap_idx2 {N : ℕ} (i j : Fin N) (q : Space N) :
    coordMap (idx2 i j) q = mk (q i) (q j) := by
  rw [mk_eq_pair]
  funext k
  rw [coordMap_apply]
  fin_cases k
  · rfl
  · rfl

/-- `{q : Space N | mk (q i) (q j) ∈ A}` is definable. -/
theorem definable_mk_mem {N : ℕ} {A : Set (Space 2)} (hA : S.Definable 2 A) (i j : Fin N) :
    S.Definable N {q : Space N | mk (q i) (q j) ∈ A} := by
  have h := definable_coordMap_preimage S (idx2 i j) hA
  have hset : {q : Space N | coordMap (idx2 i j) q ∈ A}
      = {q : Space N | mk (q i) (q j) ∈ A} := by
    ext q
    simp only [mem_ofPred_eq]
    rw [coordMap_idx2]
  rw [hset] at h
  exact h

/-! ## 3. The normal points -/

/-- **Normal point.**  `p = (a,b) ∈ A ⊆ ℝ²` is normal if there is an open box `(u1,u2) × (i1,i2)`
around `p` such that `A` meets the box in the graph of a continuous function of the first
coordinate.

The condition is written so that it is a formula of first-order logic (with `A` as a parameter):
every vertical line `x ∈ (u1,u2)` meets `A` in exactly one point of `(i1,i2)`, and that point
depends continuously on `x`, in ε-δ form.  `normal_iff_graph` below shows that this is the
textbook definition. -/
def Normal (A : Set (Space 2)) (p : Space 2) : Prop :=
  p ∈ A ∧ ∃ u1 u2 i1 i2 : ℝ,
    u1 < p 0 ∧ p 0 < u2 ∧ i1 < p 1 ∧ p 1 < i2 ∧
    (∀ x : ℝ, u1 < x → x < u2 → ∃! y : ℝ, i1 < y ∧ y < i2 ∧ mk x y ∈ A) ∧
    (∀ x0 : ℝ, u1 < x0 → x0 < u2 → ∀ y0 : ℝ, i1 < y0 → y0 < i2 → mk x0 y0 ∈ A →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x : ℝ, u1 < x → x < u2 → |x - x0| < δ →
          ∀ y : ℝ, i1 < y → y < i2 → mk x y ∈ A → |y - y0| < ε)

/-- The set of normal points of `A`. -/
def normalSet (A : Set (Space 2)) : Set (Space 2) := {p | Normal A p}

/-! ## 4. Definability of the normal set

The formula has the shape

`∃ u1 u2 i1 i2, (box) ∧ (∀ x, … ∃! y, …) ∧ (∀ x0 y0, … ∀ ε, … ∃ δ, … ∀ x y, …)`.

Its truth set is built in `Space 6 = (u1,u2,i1,i2,a,b)` piece by piece: the existentially
quantified box coordinates are eliminated at the very end by `definable_projFirst`, and every
quantifier alternation by `definable_projLast` / `definable_forallBlock`. -/

/-- The box conditions, in `Space 6 = (u1,u2,i1,i2,a,b)`. -/
def boxPiece : Set (Space 6) := {q | q 0 < q 4 ∧ q 4 < q 1 ∧ q 2 < q 5 ∧ q 5 < q 3}

theorem mem_boxPiece {q : Space 6} :
    q ∈ boxPiece ↔ q 0 < q 4 ∧ q 4 < q 1 ∧ q 2 < q 5 ∧ q 5 < q 3 := Iff.rfl

theorem definable_boxPiece : S.Definable 6 (boxPiece) := by
  have h1 := def_coord_lt S (0 : Fin 6) (4 : Fin 6)
  have h2 := def_coord_lt S (4 : Fin 6) (1 : Fin 6)
  have h3 := def_coord_lt S (2 : Fin 6) (5 : Fin 6)
  have h4 := def_coord_lt S (5 : Fin 6) (3 : Fin 6)
  have h := lemma_3_1_i_proof S (lemma_3_1_i_proof S (lemma_3_1_i_proof S h1 h2) h3) h4
  have hset : ({q : Space 6 | q 0 < q 4} ∩ {q : Space 6 | q 4 < q 1} ∩
      {q : Space 6 | q 2 < q 5} ∩ {q : Space 6 | q 5 < q 3}) = boxPiece := by
    ext q
    simp [boxPiece, and_assoc]
  rw [hset] at h
  exact h

/-- "`(x,y) ∈ A` with `y` in the inner interval", in `Space 8 = (…,x,y)`. -/
def exBody (A : Set (Space 2)) : Set (Space 8) :=
  {q | q 2 < q 7 ∧ q 7 < q 3 ∧ mk (q 6) (q 7) ∈ A}

theorem mem_exBody {A : Set (Space 2)} {q : Space 8} :
    q ∈ exBody A ↔ q 2 < q 7 ∧ q 7 < q 3 ∧ mk (q 6) (q 7) ∈ A := Iff.rfl

theorem definable_exBody {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 8 (exBody A) := by
  have h1 := def_coord_lt S (2 : Fin 8) (7 : Fin 8)
  have h2 := def_coord_lt S (7 : Fin 8) (3 : Fin 8)
  have h3 := definable_mk_mem S hA (6 : Fin 8) (7 : Fin 8)
  have h := lemma_3_1_i_proof S (lemma_3_1_i_proof S h1 h2) h3
  have hset : ({q : Space 8 | q 2 < q 7} ∩ {q : Space 8 | q 7 < q 3} ∩
      {q : Space 8 | mk (q 6) (q 7) ∈ A}) = exBody A := by
    ext q
    simp [exBody, and_assoc]
  rw [hset] at h
  exact h

/-- `∃ y`-elimination of `exBody`, in `Space 7 = (…,x)`. -/
def exSet7 (A : Set (Space 2)) : Set (Space 7) := {q | ∃ t : Space 1, pair q t ∈ exBody A}

theorem definable_exSet7 {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 7 (exSet7 A) :=
  definable_projLast S 1 (definable_exBody S hA)

theorem mem_exSet7 {A : Set (Space 2)} {q : Space 7} :
    q ∈ exSet7 A ↔ ∃ y : ℝ, q 2 < y ∧ y < q 3 ∧ mk (q 6) y ∈ A := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t 0, by simpa [exBody, snocPt] using ht⟩
  · rintro ⟨y, h1, h2, h3⟩
    exact ⟨sm y, by simpa [exBody, snocPt] using ⟨h1, h2, h3⟩⟩

/-- "`x` is outside the base interval", in `Space 7`. -/
def xBad7 : Set (Space 7) := {q | ¬ (q 0 < q 6 ∧ q 6 < q 1)}

theorem definable_xBad7 : S.Definable 7 xBad7 := by
  have h1 := def_coord_lt S (0 : Fin 7) (6 : Fin 7)
  have h2 := def_coord_lt S (6 : Fin 7) (1 : Fin 7)
  exact S.definable_compl 7 (lemma_3_1_i_proof S h1 h2)

/-- `∀ x`-elimination of the existence condition, in `Space 6`. -/
def exSet6 (A : Set (Space 2)) : Set (Space 6) :=
  {q | ∀ t : Space 1, pair q t ∈ (xBad7 ∪ exSet7 A)}

theorem definable_exSet6 {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 6 (exSet6 A) :=
  definable_forallBlock S 1 (S.definable_union 7 (definable_xBad7 S) (definable_exSet7 S hA))

theorem mem_exSet6 {A : Set (Space 2)} {q : Space 6} :
    q ∈ exSet6 A ↔ ∀ x : ℝ, q 0 < x → x < q 1 → ∃ y : ℝ, q 2 < y ∧ y < q 3 ∧ mk x y ∈ A := by
  constructor
  · intro h x h1 h2
    have hx := h (sm x)
    rw [mem_union, mem_exSet7] at hx
    rcases hx with hbad | hex
    · have hbad' : ¬ (q 0 < x ∧ x < q 1) := by simpa [xBad7, snocPt] using hbad
      exact absurd ⟨h1, h2⟩ hbad'
    · exact hex
  · intro h t
    rw [mem_union, mem_exSet7]
    by_cases hb : q 0 < t 0 ∧ t 0 < q 1
    · right
      obtain ⟨y, h1, h2, h3⟩ := h (t 0) hb.1 hb.2
      exact ⟨y, h1, h2, h3⟩
    · left
      simpa [xBad7, snocPt] using hb

/-- The uniqueness body, in `Space 9 = (…,x,y1,y2)`. -/
def uniqBody (A : Set (Space 2)) : Set (Space 9) :=
  {q | ¬ (q 2 < q 7 ∧ q 7 < q 3 ∧ mk (q 6) (q 7) ∈ A) ∨
    ¬ (q 2 < q 8 ∧ q 8 < q 3 ∧ mk (q 6) (q 8) ∈ A) ∨ q 7 = q 8}

theorem mem_uniqBody {A : Set (Space 2)} {q : Space 9} :
    q ∈ uniqBody A ↔
      (¬ (q 2 < q 7 ∧ q 7 < q 3 ∧ mk (q 6) (q 7) ∈ A) ∨
        ¬ (q 2 < q 8 ∧ q 8 < q 3 ∧ mk (q 6) (q 8) ∈ A) ∨ q 7 = q 8) := Iff.rfl

theorem definable_uniqBody {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 9 (uniqBody A) := by
  have h1 := def_coord_lt S (2 : Fin 9) (7 : Fin 9)
  have h2 := def_coord_lt S (7 : Fin 9) (3 : Fin 9)
  have h3 := definable_mk_mem S hA (6 : Fin 9) (7 : Fin 9)
  have hA1 : S.Definable 9 {q : Space 9 | ¬ (q 2 < q 7 ∧ q 7 < q 3 ∧ mk (q 6) (q 7) ∈ A)} := by
    have h := lemma_3_1_i_proof S (lemma_3_1_i_proof S h1 h2) h3
    have hset : ({q : Space 9 | q 2 < q 7} ∩ {q : Space 9 | q 7 < q 3} ∩
        {q : Space 9 | mk (q 6) (q 7) ∈ A})
        = {q : Space 9 | (q 2 < q 7 ∧ q 7 < q 3 ∧ mk (q 6) (q 7) ∈ A)} := by
      ext q; simp [and_assoc]
    rw [hset] at h
    exact S.definable_compl 9 h
  have h4 := def_coord_lt S (2 : Fin 9) (8 : Fin 9)
  have h5 := def_coord_lt S (8 : Fin 9) (3 : Fin 9)
  have h6 := definable_mk_mem S hA (6 : Fin 9) (8 : Fin 9)
  have hA2 : S.Definable 9 {q : Space 9 | ¬ (q 2 < q 8 ∧ q 8 < q 3 ∧ mk (q 6) (q 8) ∈ A)} := by
    have h := lemma_3_1_i_proof S (lemma_3_1_i_proof S h4 h5) h6
    have hset : ({q : Space 9 | q 2 < q 8} ∩ {q : Space 9 | q 8 < q 3} ∩
        {q : Space 9 | mk (q 6) (q 8) ∈ A})
        = {q : Space 9 | (q 2 < q 8 ∧ q 8 < q 3 ∧ mk (q 6) (q 8) ∈ A)} := by
      ext q; simp [and_assoc]
    rw [hset] at h
    exact S.definable_compl 9 h
  have h7 : S.Definable 9 {q : Space 9 | q 7 = q 8} := S.definable_eq 9 7 8
  have h := S.definable_union 9 (S.definable_union 9 hA1 hA2) h7
  have hset : ({q : Space 9 | ¬ (q 2 < q 7 ∧ q 7 < q 3 ∧ mk (q 6) (q 7) ∈ A)} ∪
      {q : Space 9 | ¬ (q 2 < q 8 ∧ q 8 < q 3 ∧ mk (q 6) (q 8) ∈ A)} ∪
      {q : Space 9 | q 7 = q 8}) = uniqBody A := by
    ext q
    simp only [uniqBody, mem_ofPred_eq, mem_union]
    tauto
  rw [hset] at h
  exact h

/-- `∀ y1 y2`-elimination of the uniqueness body, in `Space 7`. -/
def uniqSet7 (A : Set (Space 2)) : Set (Space 7) := {q | ∀ t : Space 2, pair q t ∈ uniqBody A}

theorem definable_uniqSet7 {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 7 (uniqSet7 A) :=
  definable_forallBlock S 2 (definable_uniqBody S hA)

theorem mem_uniqSet7 {A : Set (Space 2)} {q : Space 7} :
    q ∈ uniqSet7 A ↔ ∀ y1 : ℝ, q 2 < y1 → y1 < q 3 → mk (q 6) y1 ∈ A →
      ∀ y2 : ℝ, q 2 < y2 → y2 < q 3 → mk (q 6) y2 ∈ A → y1 = y2 := by
  constructor
  · intro h y1 h1 h2 h3 y2 h4 h5 h6
    have hz := h (mk y1 y2)
    rw [mem_uniqBody] at hz
    rcases hz with hz | hz | hz
    · exact absurd ⟨by simpa [snocPt] using h1, by simpa [snocPt] using h2,
        by simpa [snocPt] using h3⟩ hz
    · exact absurd ⟨by simpa [snocPt] using h4, by simpa [snocPt] using h5,
        by simpa [snocPt] using h6⟩ hz
    · simpa [snocPt] using hz
  · intro h t
    rw [mem_uniqBody]
    by_cases h1 : q 2 < t 0 ∧ t 0 < q 3 ∧ mk (q 6) (t 0) ∈ A
    · by_cases h2 : q 2 < t 1 ∧ t 1 < q 3 ∧ mk (q 6) (t 1) ∈ A
      · right; right
        have heq : t 0 = t 1 := h (t 0) h1.1 h1.2.1 h1.2.2 (t 1) h2.1 h2.2.1 h2.2.2
        simpa [snocPt] using heq
      · exact Or.inr (Or.inl (by simpa [snocPt] using h2))
    · exact Or.inl (by simpa [snocPt] using h1)

/-- `∀ x`-elimination of the uniqueness condition, in `Space 6`. -/
def uniqSet6 (A : Set (Space 2)) : Set (Space 6) :=
  {q | ∀ t : Space 1, pair q t ∈ (xBad7 ∪ uniqSet7 A)}

theorem definable_uniqSet6 {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 6 (uniqSet6 A) :=
  definable_forallBlock S 1 (S.definable_union 7 (definable_xBad7 S) (definable_uniqSet7 S hA))

theorem mem_uniqSet6 {A : Set (Space 2)} {q : Space 6} :
    q ∈ uniqSet6 A ↔ ∀ x : ℝ, q 0 < x → x < q 1 → ∀ y1 : ℝ, q 2 < y1 → y1 < q 3 →
      mk x y1 ∈ A → ∀ y2 : ℝ, q 2 < y2 → y2 < q 3 → mk x y2 ∈ A → y1 = y2 := by
  constructor
  · intro h x h1 h2 y1 hy1 hy2 hy3 y2 hz1 hz2 hz3
    have hx := h (sm x)
    rw [mem_union, mem_uniqSet7] at hx
    rcases hx with hbad | hgood
    · have hbad' : ¬ (q 0 < x ∧ x < q 1) := by simpa [xBad7, snocPt] using hbad
      exact absurd ⟨h1, h2⟩ hbad'
    · exact hgood y1 hy1 hy2 hy3 y2 hz1 hz2 hz3
  · intro h t
    rw [mem_union, mem_uniqSet7]
    by_cases hb : q 0 < t 0 ∧ t 0 < q 1
    · right
      intro y1 hy1 hy2 hy3 y2 hz1 hz2 hz3
      exact h (t 0) hb.1 hb.2 y1 hy1 hy2 hy3 y2 hz1 hz2 hz3
    · left
      simpa [xBad7, snocPt] using hb

/-! ### The continuity condition -/

/-- The hypothesis of the inner implication of the ε-δ condition, in
`Space 12 = (u1,u2,i1,i2,a,b,x0,y0,ε,δ,x,y)`. -/
def badBody (A : Set (Space 2)) : Set (Space 12) :=
  {q | (q 0 < q 10 ∧ q 10 < q 1) ∧ |q 10 - q 6| < q 9 ∧
    (q 2 < q 11 ∧ q 11 < q 3) ∧ mk (q 10) (q 11) ∈ A}

theorem mem_badBody {A : Set (Space 2)} {q : Space 12} :
    q ∈ badBody A ↔ (q 0 < q 10 ∧ q 10 < q 1) ∧ |q 10 - q 6| < q 9 ∧
      (q 2 < q 11 ∧ q 11 < q 3) ∧ mk (q 10) (q 11) ∈ A := Iff.rfl

theorem definable_badBody {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 12 (badBody A) := by
  have h1 := def_coord_lt S (0 : Fin 12) (10 : Fin 12)
  have h2 := def_coord_lt S (10 : Fin 12) (1 : Fin 12)
  have h3 := definable_abs_sub_lt S (10 : Fin 12) (6 : Fin 12) (9 : Fin 12)
  have h4 := def_coord_lt S (2 : Fin 12) (11 : Fin 12)
  have h5 := def_coord_lt S (11 : Fin 12) (3 : Fin 12)
  have h6 := definable_mk_mem S hA (10 : Fin 12) (11 : Fin 12)
  have h := lemma_3_1_i_proof S (lemma_3_1_i_proof S
    (lemma_3_1_i_proof S (lemma_3_1_i_proof S (lemma_3_1_i_proof S h1 h2) h3) h4) h5) h6
  have hset : ({q : Space 12 | q 0 < q 10} ∩ {q : Space 12 | q 10 < q 1} ∩
      {q : Space 12 | |q 10 - q 6| < q 9} ∩ {q : Space 12 | q 2 < q 11} ∩
      {q : Space 12 | q 11 < q 3} ∩ {q : Space 12 | mk (q 10) (q 11) ∈ A})
      = badBody A := by
    ext q
    simp [badBody, and_assoc]
  rw [hset] at h
  exact h

/-- The conclusion of the inner implication. -/
def goodBody : Set (Space 12) := {q | |q 11 - q 7| < q 8}

theorem mem_goodBody {q : Space 12} : q ∈ goodBody ↔ |q 11 - q 7| < q 8 := Iff.rfl

theorem definable_goodBody : S.Definable 12 (goodBody) := by
  have h := definable_abs_sub_lt S (11 : Fin 12) (7 : Fin 12) (8 : Fin 12)
  have hset : {q : Space 12 | |q 11 - q 7| < q 8} = goodBody := rfl
  rw [hset] at h
  exact h

/-- The inner implication `(…) → |y - y0| < ε`, in `Space 12`. -/
def innerBody (A : Set (Space 2)) : Set (Space 12) := {q | q ∈ badBody A → q ∈ goodBody}

theorem mem_innerBody {A : Set (Space 2)} {q : Space 12} :
    q ∈ innerBody A ↔ (q ∈ badBody A → q ∈ goodBody) := Iff.rfl

theorem definable_innerBody {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 12 (innerBody A) := by
  have h := S.definable_union 12 (S.definable_compl 12 (definable_badBody S hA))
    (definable_goodBody S)
  have hset : ((badBody A)ᶜ ∪ goodBody) = innerBody A := by
    ext q
    simp only [innerBody, mem_compl_iff, mem_union, mem_ofPred_eq]
    tauto
  rw [hset] at h
  exact h

/-- `∀ x y`-elimination of the inner implication, in
`Space 10 = (u1,u2,i1,i2,a,b,x0,y0,ε,δ)`. -/
def inner10 (A : Set (Space 2)) : Set (Space 10) :=
  {q | ∀ t : Space 2, pair q t ∈ innerBody A}

theorem definable_inner10 {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 10 (inner10 A) :=
  definable_forallBlock S 2 (definable_innerBody S hA)

theorem mem_inner10 {A : Set (Space 2)} {q : Space 10} :
    q ∈ inner10 A ↔ ∀ x : ℝ, ∀ y : ℝ,
      ¬ ((q 0 < x ∧ x < q 1) ∧ |x - q 6| < q 9 ∧ (q 2 < y ∧ y < q 3) ∧ mk x y ∈ A) ∨
        |y - q 7| < q 8 := by
  constructor
  · intro h x y
    have hz := h (mk x y)
    rw [mem_innerBody] at hz
    by_cases hb : (pair q (mk x y)) ∈ badBody A
    · right
      have hg := hz hb
      rw [mem_goodBody] at hg
      simpa [snocPt] using hg
    · left
      intro hcon
      exact hb (by simpa [badBody, snocPt] using hcon)
  · intro h t
    rw [mem_innerBody]
    intro hb
    have hb' : (q 0 < t 0 ∧ t 0 < q 1) ∧ |t 0 - q 6| < q 9 ∧
        (q 2 < t 1 ∧ t 1 < q 3) ∧ mk (t 0) (t 1) ∈ A := by
      simpa [badBody, snocPt] using hb
    rcases h (t 0) (t 1) with hneg | hpos
    · exact absurd hb' hneg
    · rw [mem_goodBody]
      simpa [snocPt] using hpos

/-- `δ > 0`, in `Space 10`. -/
def deltaPos10 : Set (Space 10) := {q | 0 < q 9}

theorem definable_deltaPos10 : S.Definable 10 deltaPos10 := by
  have h := def_coord_const_lt S (0 : ℝ) (9 : Fin 10)
  have hset : {q : Space 10 | (0 : ℝ) < q 9} = deltaPos10 := rfl
  rw [hset] at h
  exact h

/-- `∃ δ`-elimination, in `Space 9 = (u1,u2,i1,i2,a,b,x0,y0,ε)`. -/
def deltaSet9 (A : Set (Space 2)) : Set (Space 9) :=
  {q | ∃ t : Space 1, pair q t ∈ (inner10 A ∩ deltaPos10)}

theorem definable_deltaSet9 {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 9 (deltaSet9 A) :=
  definable_projLast S 1 (lemma_3_1_i_proof S (definable_inner10 S hA) (definable_deltaPos10 S))

theorem mem_deltaSet9 {A : Set (Space 2)} {q : Space 9} :
    q ∈ deltaSet9 A ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, ∀ y : ℝ,
      ¬ ((q 0 < x ∧ x < q 1) ∧ |x - q 6| < δ ∧ (q 2 < y ∧ y < q 3) ∧ mk x y ∈ A) ∨
        |y - q 7| < q 8 := by
  constructor
  · rintro ⟨t, ht1, ht2⟩
    rw [mem_inner10] at ht1
    have ht2' : 0 < t 0 := by simpa [deltaPos10, snocPt] using ht2
    refine ⟨t 0, ht2', fun x y => ?_⟩
    have := ht1 x y
    simpa [snocPt] using this
  · rintro ⟨δ, hδ, h⟩
    refine ⟨sm δ, ?_, ?_⟩
    · rw [mem_inner10]
      intro x y
      simpa [snocPt] using h x y
    · simpa [deltaPos10, snocPt] using hδ

/-- `ε ≤ 0 ∨ ∃ δ > 0, …`, in `Space 9`. -/
def epsSet9 (A : Set (Space 2)) : Set (Space 9) := {q | q 8 ≤ 0} ∪ deltaSet9 A

theorem definable_epsSet9 {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 9 (epsSet9 A) := by
  have hpos := def_coord_const_lt S (0 : ℝ) (8 : Fin 9)
  have hle : S.Definable 9 {q : Space 9 | q 8 ≤ 0} := by
    have h := S.definable_compl 9 hpos
    convert h using 2
    ext q
    simp
  exact S.definable_union 9 hle (definable_deltaSet9 S hA)

/-- `∀ ε`-elimination, in `Space 8 = (u1,u2,i1,i2,a,b,x0,y0)`. -/
def epsSet8 (A : Set (Space 2)) : Set (Space 8) :=
  {q | ∀ t : Space 1, pair q t ∈ epsSet9 A}

theorem definable_epsSet8 {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 8 (epsSet8 A) :=
  definable_forallBlock S 1 (definable_epsSet9 S hA)

theorem mem_epsSet8 {A : Set (Space 2)} {q : Space 8} :
    q ∈ epsSet8 A ↔ ∀ ε : ℝ, ε ≤ 0 ∨ ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, ∀ y : ℝ,
      ¬ ((q 0 < x ∧ x < q 1) ∧ |x - q 6| < δ ∧ (q 2 < y ∧ y < q 3) ∧ mk x y ∈ A) ∨
        |y - q 7| < ε := by
  constructor
  · intro h ε
    have hz : (pair q (sm ε)) 8 ≤ 0 ∨ (pair q (sm ε)) ∈ deltaSet9 A := h (sm ε)
    rcases hz with hle | hdel
    · left
      simpa [snocPt] using hle
    · right
      have hd := (mem_deltaSet9 (A := A) (q := pair q (sm ε))).mp hdel
      simpa [snocPt] using hd
  · intro h t
    rcases h (t 0) with hle | ⟨δ, hδ, hxy⟩
    · left
      simpa [snocPt] using hle
    · right
      have hd := (mem_deltaSet9 (A := A) (q := pair q t)).mpr
        ⟨δ, hδ, fun x y => by have := hxy x y; simpa [snocPt] using this⟩
      simpa [snocPt] using hd

/-- The outer implication of the continuity condition, in `Space 8`. -/
def outerBody (A : Set (Space 2)) : Set (Space 8) :=
  {q | ¬ ((q 0 < q 6 ∧ q 6 < q 1) ∧ (q 2 < q 7 ∧ q 7 < q 3) ∧ mk (q 6) (q 7) ∈ A) ∨
    q ∈ epsSet8 A}

theorem mem_outerBody {A : Set (Space 2)} {q : Space 8} :
    q ∈ outerBody A ↔
      ¬ ((q 0 < q 6 ∧ q 6 < q 1) ∧ (q 2 < q 7 ∧ q 7 < q 3) ∧ mk (q 6) (q 7) ∈ A) ∨
        q ∈ epsSet8 A := Iff.rfl

theorem definable_outerBody {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 8 (outerBody A) := by
  have h1 := def_coord_lt S (0 : Fin 8) (6 : Fin 8)
  have h2 := def_coord_lt S (6 : Fin 8) (1 : Fin 8)
  have h3 := def_coord_lt S (2 : Fin 8) (7 : Fin 8)
  have h4 := def_coord_lt S (7 : Fin 8) (3 : Fin 8)
  have h5 := definable_mk_mem S hA (6 : Fin 8) (7 : Fin 8)
  have hbad : S.Definable 8 {q : Space 8 |
      ¬ ((q 0 < q 6 ∧ q 6 < q 1) ∧ (q 2 < q 7 ∧ q 7 < q 3) ∧ mk (q 6) (q 7) ∈ A)} := by
    have h := lemma_3_1_i_proof S (lemma_3_1_i_proof S
      (lemma_3_1_i_proof S h1 h2) (lemma_3_1_i_proof S h3 h4)) h5
    have hset : ({q : Space 8 | q 0 < q 6} ∩ {q : Space 8 | q 6 < q 1} ∩
        ({q : Space 8 | q 2 < q 7} ∩ {q : Space 8 | q 7 < q 3}) ∩
        {q : Space 8 | mk (q 6) (q 7) ∈ A})
        = {q : Space 8 | ((q 0 < q 6 ∧ q 6 < q 1) ∧ (q 2 < q 7 ∧ q 7 < q 3) ∧
            mk (q 6) (q 7) ∈ A)} := by
      ext q; simp [and_assoc]
    rw [hset] at h
    exact S.definable_compl 8 h
  have h := S.definable_union 8 hbad (definable_epsSet8 S hA)
  have hset : ({q : Space 8 | ¬ ((q 0 < q 6 ∧ q 6 < q 1) ∧ (q 2 < q 7 ∧ q 7 < q 3) ∧
      mk (q 6) (q 7) ∈ A)} ∪ epsSet8 A) = outerBody A := by
    ext q; simp [outerBody]
  rw [hset] at h
  exact h

/-- `∀ x0 y0`-elimination of the continuity condition, in `Space 6`. -/
def contSet6 (A : Set (Space 2)) : Set (Space 6) :=
  {q | ∀ t : Space 2, pair q t ∈ outerBody A}

theorem definable_contSet6 {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 6 (contSet6 A) :=
  definable_forallBlock S 2 (definable_outerBody S hA)

theorem mem_contSet6 {A : Set (Space 2)} {q : Space 6} :
    q ∈ contSet6 A ↔ ∀ x0 : ℝ, q 0 < x0 → x0 < q 1 → ∀ y0 : ℝ, q 2 < y0 → y0 < q 3 →
      mk x0 y0 ∈ A → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x : ℝ, q 0 < x → x < q 1 → |x - x0| < δ →
          ∀ y : ℝ, q 2 < y → y < q 3 → mk x y ∈ A → |y - y0| < ε := by
  constructor
  · intro h x0 h1 h2 y0 h3 h4 h5 ε hε
    have hz := h (mk x0 y0)
    rw [mem_outerBody] at hz
    rcases hz with hbad | hgood
    · exfalso
      have hbad' : ¬ ((q 0 < x0 ∧ x0 < q 1) ∧ (q 2 < y0 ∧ y0 < q 3) ∧ mk x0 y0 ∈ A) := by
        simpa [snocPt] using hbad
      exact hbad' ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
    · rw [mem_epsSet8] at hgood
      rcases hgood ε with hle | ⟨δ, hδ, hxy⟩
      · exact absurd hε (not_lt.mpr hle)
      · refine ⟨δ, hδ, fun x hx1 hx2 hxd y hy1 hy2 hy3 => ?_⟩
        rcases hxy x y with hneg | hpos
        · refine absurd ?_ hneg
          simpa [snocPt] using (⟨⟨hx1, hx2⟩, hxd, ⟨hy1, hy2⟩, hy3⟩ :
            (q 0 < x ∧ x < q 1) ∧ |x - x0| < δ ∧ (q 2 < y ∧ y < q 3) ∧ mk x y ∈ A)
        · simpa [snocPt] using hpos
  · intro h t
    rw [mem_outerBody]
    by_cases hbad : (q 0 < t 0 ∧ t 0 < q 1) ∧ (q 2 < t 1 ∧ t 1 < q 3) ∧ mk (t 0) (t 1) ∈ A
    · right
      rw [mem_epsSet8]
      intro ε
      by_cases hε : 0 < ε
      · right
        obtain ⟨δ, hδ, hxy⟩ :=
          h (t 0) hbad.1.1 hbad.1.2 (t 1) hbad.2.1.1 hbad.2.1.2 hbad.2.2 ε hε
        refine ⟨δ, hδ, fun x y => ?_⟩
        by_cases hb : (q 0 < x ∧ x < q 1) ∧ |x - t 0| < δ ∧ (q 2 < y ∧ y < q 3) ∧ mk x y ∈ A
        · right
          exact hxy x hb.1.1 hb.1.2 hb.2.1 y hb.2.2.1.1 hb.2.2.1.2 hb.2.2.2
        · left
          exact hb
      · left
        linarith
    · left
      exact hbad

/-! ### Assembly -/

/-- The truth set of the (unquantified) formula of `Normal`, in `Space 6 = (u1,u2,i1,i2,a,b)`. -/
def normalBody (A : Set (Space 2)) : Set (Space 6) :=
  boxPiece ∩ exSet6 A ∩ uniqSet6 A ∩ contSet6 A ∩ {q | mk (q 4) (q 5) ∈ A}

theorem mem_normalBody {A : Set (Space 2)} {q : Space 6} :
    q ∈ normalBody A ↔
      (q 0 < q 4 ∧ q 4 < q 1 ∧ q 2 < q 5 ∧ q 5 < q 3) ∧
      (∀ x : ℝ, q 0 < x → x < q 1 → ∃ y : ℝ, q 2 < y ∧ y < q 3 ∧ mk x y ∈ A) ∧
      (∀ x : ℝ, q 0 < x → x < q 1 → ∀ y1 : ℝ, q 2 < y1 → y1 < q 3 → mk x y1 ∈ A →
        ∀ y2 : ℝ, q 2 < y2 → y2 < q 3 → mk x y2 ∈ A → y1 = y2) ∧
      (∀ x0 : ℝ, q 0 < x0 → x0 < q 1 → ∀ y0 : ℝ, q 2 < y0 → y0 < q 3 → mk x0 y0 ∈ A →
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ x : ℝ, q 0 < x → x < q 1 → |x - x0| < δ →
            ∀ y : ℝ, q 2 < y → y < q 3 → mk x y ∈ A → |y - y0| < ε) ∧
      mk (q 4) (q 5) ∈ A := by
  simp only [normalBody, mem_inter_iff, mem_boxPiece, mem_exSet6, mem_uniqSet6, mem_contSet6,
    mem_ofPred_eq]
  tauto

theorem definable_normalBody {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 6 (normalBody A) := by
  have h1 := definable_boxPiece S
  have h2 := definable_exSet6 S hA
  have h3 := definable_uniqSet6 S hA
  have h4 := definable_contSet6 S hA
  have h5 := definable_mk_mem S hA (4 : Fin 6) (5 : Fin 6)
  have h := lemma_3_1_i_proof S (lemma_3_1_i_proof S (lemma_3_1_i_proof S
    (lemma_3_1_i_proof S h1 h2) h3) h4) h5
  have hset : (boxPiece ∩ exSet6 A ∩ uniqSet6 A ∩ contSet6 A ∩
      {q : Space 6 | mk (q 4) (q 5) ∈ A}) = normalBody A := rfl
  rw [hset] at h
  exact h

/-- The formula of `Normal`, read in the coordinates `(u1,u2,i1,i2)` of the box and the point. -/
theorem normal_iff_body {A : Set (Space 2)} {p : Space 2} :
    Normal A p ↔ ∃ z : Space 4, pair z p ∈ normalBody A := by
  constructor
  · rintro ⟨hpA, u1, u2, i1, i2, h1, h2, h3, h4, huniq, hcont⟩
    refine ⟨![u1, u2, i1, i2], (mem_normalBody (A := A)).mpr ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩⟩
    · simpa [snocPt] using h1
    · simpa [snocPt] using h2
    · simpa [snocPt] using h3
    · simpa [snocPt] using h4
    · refine ⟨fun x hx1 hx2 => ?_, fun x hx1 hx2 y1 hy1 hy1' hy1'' y2 hy2 hy2' hy2'' => ?_,
        fun x0 hx1 hx2 y0 hy1 hy1' hy1'' => ?_, ?_⟩
      · obtain ⟨y, hy⟩ := (huniq x hx1 hx2).exists
        exact ⟨y, hy.1, hy.2.1, hy.2.2⟩
      · exact (huniq x hx1 hx2).unique ⟨hy1, hy1', hy1''⟩ ⟨hy2, hy2', hy2''⟩
      · exact hcont x0 hx1 hx2 y0 hy1 hy1' hy1''
      · simpa [snocPt, mk_eta] using hpA
  · rintro ⟨z, hz⟩
    rw [mem_normalBody] at hz
    obtain ⟨⟨hb1, hb2, hb3, hb4⟩, hex, huniq, hcont, hmemA⟩ := hz
    refine ⟨by simpa [snocPt, mk_eta] using hmemA, z 0, z 1, z 2, z 3, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [snocPt] using hb1
    · simpa [snocPt] using hb2
    · simpa [snocPt] using hb3
    · simpa [snocPt] using hb4
    · intro x hx1 hx2
      obtain ⟨y, hy1, hy2, hy3⟩ := hex x hx1 hx2
      exact ⟨y, ⟨hy1, hy2, hy3⟩,
        fun y' hy' => huniq x hx1 hx2 y' hy'.1 hy'.2.1 hy'.2.2 y hy1 hy2 hy3⟩
    · intro x0 hx1 hx2 y0 hy1 hy2 hy3
      exact hcont x0 hx1 hx2 y0 hy1 hy2 hy3

/-- **Step 1 of the normal-point route: the set of normal points of a definable set is
definable.** -/
theorem definable_normalSet {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 2 (normalSet A) := by
  have h := definable_projFirst (S := S) (m := 4) (n := 2) (definable_normalBody S hA)
  have hset : {x : Space 2 | ∃ z : Space 4, pair z x ∈ normalBody A} = normalSet A := by
    ext p
    exact (normal_iff_body (A := A) (p := p)).symm
  rw [hset] at h
  exact h

/-! ## 5. Step 2: at a normal point the fibre meets the inner interval in exactly one point -/

/-- **Step 2 of the normal-point route.**  In a normal box, every vertical line over the base
interval meets `A` in exactly one point of the inner interval. -/
theorem normal_fiber_unique {A : Set (Space 2)} {u1 u2 i1 i2 : ℝ}
    (huniq : ∀ x : ℝ, u1 < x → x < u2 → ∃! y : ℝ, i1 < y ∧ y < i2 ∧ mk x y ∈ A)
    {x : ℝ} (h1 : u1 < x) (h2 : x < u2) :
    ∃! z : Space 1, z ∈ fiber A (sm x) ∧ i1 < z 0 ∧ z 0 < i2 := by
  obtain ⟨y, ⟨hy1, hy2, hy3⟩, hyuniq⟩ := huniq x h1 h2
  refine ⟨sm y, ⟨?_, by simpa using hy1, by simpa using hy2⟩, ?_⟩
  · rw [mem_fiber_mk]
    exact hy3
  · rintro z ⟨hz1, hz2, hz3⟩
    have hzA : mk x (z 0) ∈ A := by
      rw [← mem_fiber_mk, sm_surjective]
      exact hz1
    have hzy : z 0 = y := hyuniq (z 0) ⟨hz2, hz3, hzA⟩
    calc z = sm (z 0) := (sm_surjective z).symm
      _ = sm y := by rw [hzy]

/-- The `ncard` form of step 2: the fibre over a point of the base interval meets the inner
interval in exactly one point. -/
theorem normal_fiber_ncard {A : Set (Space 2)} {u1 u2 i1 i2 : ℝ}
    (huniq : ∀ x : ℝ, u1 < x → x < u2 → ∃! y : ℝ, i1 < y ∧ y < i2 ∧ mk x y ∈ A)
    {x : ℝ} (h1 : u1 < x) (h2 : x < u2) :
    (fiber A (sm x) ∩ ivl1 i1 i2).ncard = 1 := by
  obtain ⟨z, hz, hzuniq⟩ := normal_fiber_unique huniq h1 h2
  have hset : fiber A (sm x) ∩ ivl1 i1 i2 = {z} := by
    ext w
    constructor
    · rintro ⟨hw1, hw2⟩
      exact hzuniq w ⟨hw1, (mem_ivl1).mp hw2⟩
    · rintro rfl
      exact ⟨hz.1, mem_ivl1.mpr ⟨hz.2.1, hz.2.2⟩⟩
  rw [hset, Set.ncard_singleton]

/-- Step 2 for a normal point, in the form in which it is used. -/
theorem normal_fiber_ncard' {A : Set (Space 2)} {p : Space 2} (h : Normal A p) :
    ∃ u1 u2 i1 i2 : ℝ, u1 < p 0 ∧ p 0 < u2 ∧ i1 < p 1 ∧ p 1 < i2 ∧
      ∀ x : ℝ, u1 < x → x < u2 → (fiber A (sm x) ∩ ivl1 i1 i2).ncard = 1 := by
  obtain ⟨-, u1, u2, i1, i2, h1, h2, h3, h4, huniq, -⟩ := h
  exact ⟨u1, u2, i1, i2, h1, h2, h3, h4, fun x hx1 hx2 => normal_fiber_ncard huniq hx1 hx2⟩

/-- The open box `(u1,u2) × (i1,i2)`, as a subset of `ℝ²`. -/
def boxSet (u1 u2 i1 i2 : ℝ) : Set (Space 2) := {q | u1 < q 0 ∧ q 0 < u2 ∧ i1 < q 1 ∧ q 1 < i2}

theorem isOpen_boxSet (u1 u2 i1 i2 : ℝ) : IsOpen (boxSet u1 u2 i1 i2) := by
  have h : boxSet u1 u2 i1 i2 = ((fun q : Space 2 => q 0) ⁻¹' Set.Ioo u1 u2) ∩
      ((fun q : Space 2 => q 1) ⁻¹' Set.Ioo i1 i2) := by
    ext q
    simp [boxSet, and_assoc]
  rw [h]
  exact (isOpen_Ioo.preimage (continuous_apply 0)).inter (isOpen_Ioo.preimage (continuous_apply 1))

/-! ## 5'. The local sheet, and faithfulness of the definition

`normal_iff_graph` shows that `Normal` is exactly the textbook definition: the box meets `A` in
the graph of a continuous function.  The "continuous function" is reconstructed from the
uniqueness and ε-δ conditions as `sheet`. -/

/-- The local sheet of `A` in a normal box: the unique point of the fibre over `x` in the inner
interval (and `0` outside the base interval). -/
def sheet {A : Set (Space 2)} {u1 u2 i1 i2 : ℝ}
    (huniq : ∀ x : ℝ, u1 < x → x < u2 → ∃! y : ℝ, i1 < y ∧ y < i2 ∧ mk x y ∈ A)
    (x : ℝ) : ℝ :=
  if h : u1 < x ∧ x < u2 then (huniq x h.1 h.2).exists.choose else 0

theorem sheet_mem {A : Set (Space 2)} {u1 u2 i1 i2 : ℝ}
    (huniq : ∀ x : ℝ, u1 < x → x < u2 → ∃! y : ℝ, i1 < y ∧ y < i2 ∧ mk x y ∈ A)
    {x : ℝ} (h1 : u1 < x) (h2 : x < u2) :
    i1 < sheet huniq x ∧ sheet huniq x < i2 ∧ mk x (sheet huniq x) ∈ A := by
  have h : ∃ y, i1 < y ∧ y < i2 ∧ mk x y ∈ A := (huniq x h1 h2).exists
  simp only [sheet, dite_eq_left (show u1 < x ∧ x < u2 from ⟨h1, h2⟩)]
  exact h.choose_spec

theorem sheet_unique {A : Set (Space 2)} {u1 u2 i1 i2 : ℝ}
    (huniq : ∀ x : ℝ, u1 < x → x < u2 → ∃! y : ℝ, i1 < y ∧ y < i2 ∧ mk x y ∈ A)
    {x y : ℝ} (h1 : u1 < x) (h2 : x < u2) (hy1 : i1 < y) (hy2 : y < i2)
    (hy3 : mk x y ∈ A) : y = sheet huniq x :=
  (huniq x h1 h2).unique ⟨hy1, hy2, hy3⟩ (sheet_mem huniq h1 h2)

/-- The sheet is continuous on the base interval. -/
theorem sheet_continuousOn {A : Set (Space 2)} {u1 u2 i1 i2 : ℝ}
    (huniq : ∀ x : ℝ, u1 < x → x < u2 → ∃! y : ℝ, i1 < y ∧ y < i2 ∧ mk x y ∈ A)
    (hcont : ∀ x0 : ℝ, u1 < x0 → x0 < u2 → ∀ y0 : ℝ, i1 < y0 → y0 < i2 → mk x0 y0 ∈ A →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x : ℝ, u1 < x → x < u2 → |x - x0| < δ →
          ∀ y : ℝ, i1 < y → y < i2 → mk x y ∈ A → |y - y0| < ε) :
    ContinuousOn (sheet huniq) (Set.Ioo u1 u2) := by
  rw [Metric.continuousOn_iff]
  intro x0 hx0 ε hε
  obtain ⟨hy1, hy2, hy3⟩ := sheet_mem huniq hx0.1 hx0.2
  obtain ⟨δ, hδ, hspec⟩ := hcont x0 hx0.1 hx0.2 (sheet huniq x0) hy1 hy2 hy3 ε hε
  refine ⟨δ, hδ, fun x hx hxd => ?_⟩
  obtain ⟨hz1, hz2, hz3⟩ := sheet_mem huniq hx.1 hx.2
  exact hspec x hx.1 hx.2 (by rwa [Real.dist_eq] at hxd) (sheet huniq x) hz1 hz2 hz3

/-- In a normal box, `A` meets the box exactly in the graph of the sheet. -/
theorem normal_graph_eq {A : Set (Space 2)} {u1 u2 i1 i2 : ℝ}
    (huniq : ∀ x : ℝ, u1 < x → x < u2 → ∃! y : ℝ, i1 < y ∧ y < i2 ∧ mk x y ∈ A) :
    A ∩ boxSet u1 u2 i1 i2
      = {q : Space 2 | q 0 ∈ Set.Ioo u1 u2 ∧ q 1 = sheet huniq (q 0)} := by
  ext q
  constructor
  · rintro ⟨hqA, hq1, hq2, hq3, hq4⟩
    exact ⟨⟨hq1, hq2⟩, sheet_unique huniq hq1 hq2 hq3 hq4 (by rwa [mk_eta])⟩
  · rintro ⟨hq, hqeq⟩
    have hmem := sheet_mem huniq hq.1 hq.2
    have hqA : mk (q 0) (q 1) ∈ A := by
      rw [hqeq]
      exact hmem.2.2
    have hq1 : i1 < q 1 := by rw [hqeq]; exact hmem.1
    have hq2 : q 1 < i2 := by rw [hqeq]; exact hmem.2.1
    rw [← mk_eta q]
    exact ⟨hqA, hq.1, hq.2, by simpa using hq1, by simpa using hq2⟩

/-- **Faithfulness of `Normal`.**  A point of `A` is normal exactly when some open box around it
meets `A` in the graph of a continuous function of the first coordinate — the textbook
definition (van den Dries 3.2.9). -/
theorem normal_iff_graph {A : Set (Space 2)} {p : Space 2} :
    Normal A p ↔ p ∈ A ∧ ∃ (u1 u2 i1 i2 : ℝ) (g : ℝ → ℝ),
      u1 < p 0 ∧ p 0 < u2 ∧ i1 < p 1 ∧ p 1 < i2 ∧
      ContinuousOn g (Set.Ioo u1 u2) ∧
      (∀ x ∈ Set.Ioo u1 u2, i1 < g x ∧ g x < i2) ∧
      A ∩ boxSet u1 u2 i1 i2 = {q : Space 2 | q 0 ∈ Set.Ioo u1 u2 ∧ q 1 = g (q 0)} := by
  constructor
  · rintro ⟨hpA, u1, u2, i1, i2, h1, h2, h3, h4, huniq, hcont⟩
    exact ⟨hpA, u1, u2, i1, i2, sheet huniq, h1, h2, h3, h4,
      sheet_continuousOn huniq hcont,
      fun x hx => ⟨(sheet_mem huniq hx.1 hx.2).1, (sheet_mem huniq hx.1 hx.2).2.1⟩,
      normal_graph_eq huniq⟩
  · rintro ⟨hpA, u1, u2, i1, i2, g, h1, h2, h3, h4, hcont, hrange, hgraph⟩
    refine ⟨hpA, u1, u2, i1, i2, h1, h2, h3, h4, ?_, ?_⟩
    · -- uniqueness of the fibre point in the box
      intro x hx1 hx2
      have hgx : i1 < g x ∧ g x < i2 := hrange x ⟨hx1, hx2⟩
      have hmemA : mk x (g x) ∈ A := by
        have : mk x (g x) ∈ A ∩ boxSet u1 u2 i1 i2 := by
          rw [hgraph]
          exact ⟨⟨hx1, hx2⟩, rfl⟩
        exact this.1
      refine ⟨g x, ⟨hgx.1, hgx.2, hmemA⟩, fun y hy => ?_⟩
      have hybox : mk x y ∈ A ∩ boxSet u1 u2 i1 i2 := ⟨hy.2.2, hx1, hx2, hy.1, hy.2.1⟩
      have hgy : mk x y ∈ {q : Space 2 | q 0 ∈ Set.Ioo u1 u2 ∧ q 1 = g (q 0)} := by
        rw [← hgraph]
        exact hybox
      simpa using hgy.2
    · -- the ε-δ condition
      intro x0 hx1 hx2 y0 hy1 hy2 hy3 ε hε
      have hy0 : y0 = g x0 := by
        have : mk x0 y0 ∈ {q : Space 2 | q 0 ∈ Set.Ioo u1 u2 ∧ q 1 = g (q 0)} := by
          rw [← hgraph]
          exact ⟨hy3, hx1, hx2, hy1, hy2⟩
        simpa using this.2
      rw [Metric.continuousOn_iff] at hcont
      obtain ⟨δ, hδ, hspec⟩ := hcont x0 ⟨hx1, hx2⟩ ε hε
      refine ⟨δ, hδ, fun x hx1' hx2' hxd y hy1' hy2' hy3' => ?_⟩
      have hy : y = g x := by
        have : mk x y ∈ {q : Space 2 | q 0 ∈ Set.Ioo u1 u2 ∧ q 1 = g (q 0)} := by
          rw [← hgraph]
          exact ⟨hy3', hx1', hx2', hy1', hy2'⟩
        simpa using this.2
      rw [hy, hy0, ← Real.dist_eq]
      exact hspec x ⟨hx1', hx2'⟩ (by rw [Real.dist_eq]; exact hxd)

/-! ## 6. The normal set is relatively open in `A` -/

/-- A box witnessing normality at `p` also witnesses normality at every point of `A` in the
same box. -/
theorem normal_of_mem_box {A : Set (Space 2)} {u1 u2 i1 i2 : ℝ}
    (huniq : ∀ x : ℝ, u1 < x → x < u2 → ∃! y : ℝ, i1 < y ∧ y < i2 ∧ mk x y ∈ A)
    (hcont : ∀ x0 : ℝ, u1 < x0 → x0 < u2 → ∀ y0 : ℝ, i1 < y0 → y0 < i2 → mk x0 y0 ∈ A →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x : ℝ, u1 < x → x < u2 → |x - x0| < δ →
          ∀ y : ℝ, i1 < y → y < i2 → mk x y ∈ A → |y - y0| < ε)
    {q : Space 2} (hqA : q ∈ A) (hq : q ∈ boxSet u1 u2 i1 i2) :
    Normal A q :=
  ⟨hqA, u1, u2, i1, i2, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2, huniq, hcont⟩

/-- **The normal set is relatively open in `A`.** -/
theorem normalSet_relOpen {A : Set (Space 2)} {p : Space 2} (h : Normal A p) :
    ∃ V : Set (Space 2), IsOpen V ∧ p ∈ V ∧ V ∩ A ⊆ normalSet A := by
  obtain ⟨-, u1, u2, i1, i2, h1, h2, h3, h4, huniq, hcont⟩ := h
  refine ⟨boxSet u1 u2 i1 i2, isOpen_boxSet u1 u2 i1 i2, ⟨h1, h2, h3, h4⟩, ?_⟩
  rintro q ⟨hq, hqA⟩
  exact normal_of_mem_box huniq hcont hqA hq

/-! ## 6'. Validation: a coincidence point is not normal

The naive definition of normality ("the fibre over nearby base points has a finite and locally
constant cardinality", or "the box meets `A` in a finite union of graphs") would call the
coincidence point `(0,0)` of the crossing `A = {y = 0} ∪ {y = x}` normal.  `Normal` does not:
this is the content of refutation 4 of the task, and `not_normal_crossing` below machine-checks
it.  At `(1,1)`, where the two sheets are separated, normality holds (`normal_crossing`). -/

/-- The crossing `A = {y = 0} ∪ {y = x} ⊆ ℝ²`. -/
def crossing : Set (Space 2) := {p | p 1 = 0 ∨ p 1 = p 0}

theorem definable_crossing : S.Definable 2 crossing := by
  have h1 : S.Definable 2 {p : Space 2 | p 1 = 0} := by
    have h := S.semialgebraic 2
      (IsSemialgebraic.zero (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ))
    convert h using 2
    ext p
    simp
  have h2 : S.Definable 2 {p : Space 2 | p 1 = p 0} := S.definable_eq 2 1 0
  have h := S.definable_union 2 h1 h2
  have hset : ({p : Space 2 | p 1 = 0} ∪ {p : Space 2 | p 1 = p 0}) = crossing := rfl
  rw [hset] at h
  exact h

theorem mem_crossing {x y : ℝ} : mk x y ∈ crossing ↔ y = 0 ∨ y = x := by
  simp [crossing]

/-- **The coincidence point is not normal**: every box around `(0,0)` meets `A` twice over some
vertical line. -/
theorem not_normal_crossing : ¬ Normal crossing (mk 0 0) := by
  rintro ⟨-, u1, u2, i1, i2, h1, h2, h3, h4, huniq, -⟩
  simp only [mk_zero, mk_one] at h1 h2 h3 h4
  -- a small `x > 0` with `x ∈ (u1,u2)` and `x ∈ (i1,i2)`
  have hx1 : u1 < min (u2 / 2) (i2 / 2) := by
    have := lt_min (by linarith : (0 : ℝ) < u2 / 2) (by linarith : (0 : ℝ) < i2 / 2)
    linarith
  have hx2 : min (u2 / 2) (i2 / 2) < u2 := by
    have : min (u2 / 2) (i2 / 2) ≤ u2 / 2 := min_le_left _ _
    linarith
  have hx3 : (0 : ℝ) < min (u2 / 2) (i2 / 2) :=
    lt_min (by linarith) (by linarith)
  have hx4 : min (u2 / 2) (i2 / 2) < i2 := by
    have : min (u2 / 2) (i2 / 2) ≤ i2 / 2 := min_le_right _ _
    linarith
  obtain ⟨y, -, hyuniq⟩ := huniq _ hx1 hx2
  have h0 : (0 : ℝ) = y := by
    refine hyuniq 0 ⟨by linarith, h4, ?_⟩
    rw [mem_crossing]
    exact Or.inl rfl
  have hx : min (u2 / 2) (i2 / 2) = y := by
    refine hyuniq _ ⟨by linarith, hx4, ?_⟩
    rw [mem_crossing]
    exact Or.inr rfl
  linarith

/-- **At a separated point the set is normal**: `(1,1)` has the box `(1/2,3/2)²`, where the only
sheet of `A` is `y = x`. -/
theorem normal_crossing : Normal crossing (mk 1 1) := by
  have hcross : ∀ x y : ℝ, 1 / 2 < y → y < 3 / 2 → (mk x y ∈ crossing ↔ y = x) := by
    intro x y hy1 hy2
    rw [mem_crossing]
    constructor
    · rintro (h | h)
      · linarith
      · exact h
    · exact Or.inr
  refine ⟨by rw [mem_crossing]; exact Or.inr rfl, 1 / 2, 3 / 2, 1 / 2, 3 / 2,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · intro x hx1 hx2
    refine ⟨x, ⟨hx1, hx2, by rw [mem_crossing]; exact Or.inr rfl⟩, fun y hy => ?_⟩
    exact (hcross x y hy.1 hy.2.1).mp hy.2.2
  · intro x0 hx1 hx2 y0 hy1 hy2 hy3 ε hε
    have hy0 : y0 = x0 := (hcross x0 y0 hy1 hy2).mp hy3
    refine ⟨ε, hε, fun x hx1' hx2' hxd y hy1' hy2' hy3' => ?_⟩
    have hy : y = x := (hcross x y hy1' hy2').mp hy3'
    rw [hy, hy0]
    exact hxd

/-! ## 7. The residual step of the normal-point argument

The normal-point proof of uniform finiteness (van den Dries 3.2.13; the seminar proof in
<https://wp.math.berkeley.edu/model-theory/2024/10/30/uniform-finiteness/>) needs one further
statement after steps 1 and 2: the fibre count of a definable family with finite fibres is
*locally constant away from a finite set of base points* — the "bad points" of the proof are
finitely many, and away from them the count is constant on each cell.

We state it (`FibreCountLocallyConstantOffFinite`), state the weaker consequence used to close
`U₁` (`FibreCountBoundedOffFinite`), and prove `FibreCountLocallyConstantOffFinite ⟹ U₁`.  The
proof of `FibreCountLocallyConstantOffFinite ⟹ FibreCountBoundedOffFinite` is the "finite cut"
argument: off the finite exceptional set `B` the count is constant on every connected component
of `ℝ ∖ B`, and each component contains one of the finitely many sample points `sampleSet B`.
-/

/-- The number of points of the vertical fibre of `A` over `t`. -/
def fcount (A : Set (Space 2)) (t : ℝ) : ℕ := (vfib A (sm t)).ncard

/-- **The residual statement of the normal-point route** (the conclusion of the bad-point
analysis): the fibre cardinality of a definable `A ⊆ ℝ²` with finite fibres is locally constant
away from a finite set of base points. -/
def FibreCountLocallyConstantOffFinite (S : OMinStructure) : Prop :=
  ∀ A : Set (Space 2), S.Definable 2 A → (∀ x : Space 1, (vfib A x).Finite) →
    ∃ B : Finset ℝ, ∀ t : ℝ, t ∉ (B : Set ℝ) → ∃ u v : ℝ, u < t ∧ t < v ∧
      ∀ s : ℝ, u < s → s < v → fcount A s = fcount A t

/-- The weaker form of the residual: the fibre cardinality is bounded away from a finite set of
base points. -/
def FibreCountBoundedOffFinite (S : OMinStructure) : Prop :=
  ∀ A : Set (Space 2), S.Definable 2 A → (∀ x : Space 1, (vfib A x).Finite) →
    ∃ (B : Finset ℝ) (M : ℕ), ∀ t : ℝ, t ∉ (B : Set ℝ) → fcount A t ≤ M

/-- **`U₁`**: uniform finiteness of the vertical fibres of a definable `A ⊆ ℝ²`. -/
def U1Norm (S : OMinStructure) : Prop :=
  ∀ A : Set (Space 2), S.Definable 2 A →
    (∀ x : Space 1, (fiber (m := 1) (n := 1) A x).Finite) →
    ∃ M : ℕ, ∀ x : Space 1, (fiber (m := 1) (n := 1) A x).ncard ≤ M

/-! ## 6''. A partial result: the count is locally bounded on a dense open set

The residual statement of §7 is global.  What is unconditional is that the fibre count is bounded
on a nondegenerate interval, and that the set of base points at which it is bounded on a
neighbourhood is open and dense: the "bad set" of the normal-point proof has empty interior.
This uses only the definable Baire category theorem of the repository (`exists_interval_of_cover`). -/

/-- Base points at which the fibre count of `A` is bounded on some neighbourhood. -/
def boundedNhd (A : Set (Space 2)) : Set ℝ :=
  {t : ℝ | ∃ (a b : ℝ) (k : ℕ), a < t ∧ t < b ∧ ∀ s ∈ Set.Ioo a b, fcount A s ≤ k}

theorem isOpen_boundedNhd (A : Set (Space 2)) : IsOpen (boundedNhd A) := by
  rw [isOpen_iff_mem_nhds]
  rintro t ⟨a, b, k, hat, htb, hbdd⟩
  exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨hat, htb⟩)
    (fun s hs => ⟨a, b, k, hs.1, hs.2, hbdd⟩)

/-- **The count is bounded on an interval inside any prescribed interval.** -/
theorem exists_interval_fcount_le_between {A : Set (Space 2)} (hA : S.Definable 2 A)
    (hfin : ∀ x : Space 1, (vfib A x).Finite) {u v : ℝ} (huv : u < v) :
    ∃ (k : ℕ) (a b : ℝ), a < b ∧ Set.Ioo a b ⊆ Set.Ioo u v ∧
      ∀ t ∈ Set.Ioo a b, fcount A t ≤ k := by
  classical
  have hintdef : S.Definable 1 {y : Space 1 | y 0 ∈ Set.Ioo u v} := by
    have h1 : S.Definable 1 {y : Space 1 | u < y 0} := def_coord_const_lt S u 0
    have h2 : S.Definable 1 {y : Space 1 | y 0 < v} := def_coord_lt_const S 0 v
    have h12 := lemma_3_1_i_proof S h1 h2
    convert h12 using 2
    ext y
    simp [Set.mem_Ioo]
  have hdef : ∀ n : ℕ, S.Definable 1 {x : Space 1 |
      x 0 ∈ {t : ℝ | sm t ∈ (countLt A (n + 1) ∩ {y : Space 1 | y 0 ∈ Set.Ioo u v})}} := by
    intro n
    have h := lemma_3_1_i_proof S (definable_countLt S hA (n + 1)) hintdef
    convert h using 2
    ext x
    show sm (x 0) ∈ (countLt A (n + 1) ∩ {y : Space 1 | y 0 ∈ Set.Ioo u v})
      ↔ x ∈ (countLt A (n + 1) ∩ {y : Space 1 | y 0 ∈ Set.Ioo u v})
    rw [sm_surjective]
  have hcover : Set.Ioo u v ⊆ ⋃ n,
      {t : ℝ | sm t ∈ (countLt A (n + 1) ∩ {y : Space 1 | y 0 ∈ Set.Ioo u v})} := by
    intro t ht
    have hlt : (vfib A (sm t)).ncard < (vfib A (sm t)).ncard + 1 := Nat.lt_succ_self _
    have hmem := (countLt_iff (hfin (sm t)) _).2 hlt
    exact Set.mem_iUnion.mpr ⟨_, hmem, by simpa using ht⟩
  obtain ⟨n, a, b, hab, hsub⟩ := exists_interval_of_cover S _ hdef huv hcover
  refine ⟨n, a, b, hab, fun x hx => (hsub hx).2, fun t ht => ?_⟩
  have hmem := (hsub ht).1
  have hlt := (countLt_iff (hfin (sm t)) (n + 1)).1 hmem
  show (vfib A (sm t)).ncard ≤ n
  omega

/-- **The count is bounded on some nondegenerate interval.** -/
theorem exists_interval_fcount_le {A : Set (Space 2)} (hA : S.Definable 2 A)
    (hfin : ∀ x : Space 1, (vfib A x).Finite) :
    ∃ (k : ℕ) (a b : ℝ), a < b ∧ ∀ t ∈ Set.Ioo a b, fcount A t ≤ k := by
  obtain ⟨k, a, b, hab, -, hb⟩ := exists_interval_fcount_le_between S hA hfin zero_lt_one
  exact ⟨k, a, b, hab, hb⟩

/-- **The count is locally bounded on a dense open set.** -/
theorem dense_boundedNhd {A : Set (Space 2)} (hA : S.Definable 2 A)
    (hfin : ∀ x : Space 1, (vfib A x).Finite) : Dense (boundedNhd A) := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨u, huU⟩
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, Set.Ioo (u - ε) (u + ε) ⊆ U := by
    have hu : U ∈ 𝓝 u := hU.mem_nhds huU
    rw [Metric.mem_nhds_iff] at hu
    obtain ⟨ε, hε, hball⟩ := hu
    refine ⟨ε, hε, fun x hx => hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    simp only [Set.mem_Ioo] at hx
    constructor <;> linarith [hx.1, hx.2]
  obtain ⟨k, a, b, hab, hsub, hbdd⟩ :=
    exists_interval_fcount_le_between S hA hfin (u := u - ε) (v := u + ε) (by linarith)
  refine ⟨(a + b) / 2, ⟨hball (hsub ⟨by linarith, by linarith⟩), ?_⟩⟩
  exact ⟨a, b, k, by linarith, by linarith, hbdd⟩

/-! ### A locally constant function on an interval is constant -/

theorem eq_of_locallyConstant_on_Ioo {c : ℝ → ℕ} {u v : ℝ}
    (hloc : ∀ t, u < t → t < v → ∃ a b : ℝ, a < t ∧ t < b ∧
      ∀ s, u < s → s < v → a < s → s < b → c s = c t)
    {x y : ℝ} (hx : u < x) (hxv : x < v) (hy : u < y) (hyv : y < v) : c x = c y := by
  have : PreconnectedSpace ↥(Set.Ioo u v) := Subtype.preconnectedSpace isPreconnected_Ioo
  have hF : IsLocallyConstant (fun z : ↥(Set.Ioo u v) => c (z : ℝ)) := by
    refine (IsLocallyConstant.iff_exists_open _).2 (fun z => ?_)
    obtain ⟨a, b, hza, hzb, hconst⟩ := hloc z.val z.2.1 z.2.2
    refine ⟨Subtype.val ⁻¹' Set.Ioo a b, isOpen_Ioo.preimage continuous_subtypeVal,
      ⟨hza, hzb⟩, ?_⟩
    intro w hw
    exact hconst w.val w.2.1 w.2.2 hw.1 hw.2
  exact hF.apply_eq_of_preconnectedSpace ⟨x, hx, hxv⟩ ⟨y, hy, hyv⟩

/-- On an open interval that avoids the exceptional set, the fibre count is constant. -/
theorem fcount_eq_of_avoid {A : Set (Space 2)} {B : Finset ℝ}
    (hloc : ∀ t : ℝ, t ∉ (B : Set ℝ) → ∃ u v : ℝ, u < t ∧ t < v ∧
      ∀ s : ℝ, u < s → s < v → fcount A s = fcount A t)
    {u v x y : ℝ} (hu : ∀ b ∈ B, ¬ (u < b ∧ b < v))
    (hx : u < x) (hxv : x < v) (hy : u < y) (hyv : y < v) :
    fcount A x = fcount A y := by
  refine eq_of_locallyConstant_on_Ioo (c := fcount A) ?_ hx hxv hy hyv
  intro t htu htv
  have htB : t ∉ (B : Set ℝ) := fun h => hu t h ⟨htu, htv⟩
  obtain ⟨a, b, hta, htb, hconst⟩ := hloc t htB
  exact ⟨a, b, hta, htb, fun s _ _ has hbs => hconst s has hbs⟩

/-- The finite set of sample points attached to the exceptional set `B`. -/
def sampleSet (B : Finset ℝ) : Finset ℝ :=
  insert 0 ((B ∪ B.image (fun b => b - 1)) ∪ B.image (fun b => b + 1) ∪
    (B.product B).image (fun p => (p.1 + p.2) / 2))

theorem subset_sampleSet (B : Finset ℝ) : B ⊆ sampleSet B := by
  intro b hb
  exact Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ hb)))

theorem mem_sampleSet_zero (B : Finset ℝ) : (0 : ℝ) ∈ sampleSet B :=
  Finset.mem_insert_self _ _

theorem mem_sampleSet_sub_one {B : Finset ℝ} {b : ℝ} (hb : b ∈ B) :
    b - 1 ∈ sampleSet B := by
  refine Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ ?_)))
  exact Finset.mem_image.mpr ⟨b, hb, rfl⟩

theorem mem_sampleSet_add_one {B : Finset ℝ} {b : ℝ} (hb : b ∈ B) :
    b + 1 ∈ sampleSet B := by
  refine Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_union_right _ ?_))
  exact Finset.mem_image.mpr ⟨b, hb, rfl⟩

theorem mem_sampleSet_mid {B : Finset ℝ} {a b : ℝ} (ha : a ∈ B) (hb : b ∈ B) :
    (a + b) / 2 ∈ sampleSet B := by
  refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
  exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩

/-- Every point of `ℝ` has the same fibre count as one of the finitely many sample points. -/
theorem exists_sample {A : Set (Space 2)} {B : Finset ℝ}
    (hloc : ∀ t : ℝ, t ∉ (B : Set ℝ) → ∃ u v : ℝ, u < t ∧ t < v ∧
      ∀ s : ℝ, u < s → s < v → fcount A s = fcount A t)
    (t : ℝ) : ∃ s ∈ sampleSet B, fcount A s = fcount A t := by
  by_cases htB : t ∈ B
  · exact ⟨t, subset_sampleSet B htB, rfl⟩
  · by_cases hB : B.Nonempty
    · by_cases hP : (B.filter (fun b => b < t)).Nonempty
      · by_cases hQ : (B.filter (fun b => t < b)).Nonempty
        · -- `t` lies strictly between two elements of `B`
          have huB : (B.filter (fun b => b < t)).max' hP ∈ B :=
            (Finset.mem_filter.mp (Finset.max'_mem _ hP)).1
          have hvB : (B.filter (fun b => t < b)).min' hQ ∈ B :=
            (Finset.mem_filter.mp (Finset.min'_mem _ hQ)).1
          have hu_lt : (B.filter (fun b => b < t)).max' hP < t :=
            (Finset.mem_filter.mp (Finset.max'_mem _ hP)).2
          have ht_v : t < (B.filter (fun b => t < b)).min' hQ :=
            (Finset.mem_filter.mp (Finset.min'_mem _ hQ)).2
          refine ⟨((B.filter (fun b => b < t)).max' hP +
            (B.filter (fun b => t < b)).min' hQ) / 2, mem_sampleSet_mid huB hvB, ?_⟩
          refine (fcount_eq_of_avoid hloc (u := (B.filter (fun b => b < t)).max' hP)
            (v := (B.filter (fun b => t < b)).min' hQ) ?_ hu_lt ht_v ?_ ?_).symm
          · intro b hb hbw
            rcases lt_trichotomy b t with h | h | h
            · exact absurd hbw.1 (not_lt.mpr (Finset.le_max' _
                b (Finset.mem_filter.mpr ⟨hb, h⟩)))
            · exact htB (h ▸ hb)
            · exact absurd hbw.2 (not_lt.mpr (Finset.min'_le _
                b (Finset.mem_filter.mpr ⟨hb, h⟩)))
          · linarith
          · linarith
        · -- `t` lies above every element of `B`
          have hmaxB : B.max' hB ∈ B := Finset.max'_mem B hB
          have ht_gt : B.max' hB < t := by
            rcases lt_trichotomy t (B.max' hB) with h | h | h
            · exfalso
              have hmem : B.max' hB ∈ B.filter (fun b => t < b) :=
                Finset.mem_filter.mpr ⟨hmaxB, h⟩
              rw [Finset.not_nonempty_iff_eq_empty.mp hQ] at hmem
              exact Finset.notMem_empty _ hmem
            · exact absurd (h ▸ hmaxB) htB
            · exact h
          refine ⟨B.max' hB + 1, mem_sampleSet_add_one hmaxB, ?_⟩
          refine (fcount_eq_of_avoid hloc (u := B.max' hB)
            (v := max t (B.max' hB + 1) + 1) ?_ ht_gt ?_ ?_ ?_).symm
          · intro b hb hbw
            exact absurd hbw.1 (not_lt.mpr (Finset.le_max' B b hb))
          · have := le_max_left t (B.max' hB + 1); linarith
          · have := le_max_right t (B.max' hB + 1); linarith
          · have := le_max_right t (B.max' hB + 1); linarith
      · -- `t` lies below every element of `B`
        have hminB : B.min' hB ∈ B := Finset.min'_mem B hB
        have ht_lt : t < B.min' hB := by
          rcases lt_trichotomy t (B.min' hB) with h | h | h
          · exact h
          · exact absurd (h ▸ hminB) htB
          · exfalso
            have hmem : B.min' hB ∈ B.filter (fun b => b < t) :=
              Finset.mem_filter.mpr ⟨hminB, h⟩
            rw [Finset.not_nonempty_iff_eq_empty.mp hP] at hmem
            exact Finset.notMem_empty _ hmem
        refine ⟨B.min' hB - 1, mem_sampleSet_sub_one hminB, ?_⟩
        refine (fcount_eq_of_avoid hloc (u := min t (B.min' hB - 1) - 1) (v := B.min' hB) ?_
          ?_ ht_lt ?_ ?_).symm
        · intro b hb hbw
          exact absurd hbw.2 (not_lt.mpr (Finset.min'_le B b hb))
        · have := min_le_left t (B.min' hB - 1); linarith
        · have := min_le_right t (B.min' hB - 1); linarith
        · linarith
    · -- `B` is empty: the count is locally constant everywhere, hence constant
      have hBempty : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
      have hF : IsLocallyConstant (fcount A) := by
        refine (IsLocallyConstant.iff_exists_open _).2 (fun s => ?_)
        obtain ⟨u, v, hsu, hsv, hconst⟩ := hloc s (by simp [hBempty])
        exact ⟨Set.Ioo u v, isOpen_Ioo, ⟨hsu, hsv⟩, fun w hw => hconst w hw.1 hw.2⟩
      exact ⟨0, mem_sampleSet_zero B, hF.apply_eq_of_preconnectedSpace 0 t⟩

/-- The residual statement implies the weaker "bounded off a finite set" form. -/
theorem boundedOffFinite_of_locallyConstant
    (H : FibreCountLocallyConstantOffFinite S) : FibreCountBoundedOffFinite S := by
  intro A hA hfin
  obtain ⟨B, hloc⟩ := H A hA hfin
  refine ⟨B, (sampleSet B).sup (fun s => fcount A s), fun t _ => ?_⟩
  obtain ⟨s, hs, heq⟩ := exists_sample hloc t
  rw [← heq]
  exact Finset.le_sup (f := fun s => fcount A s) hs

/-- Boundedness off a finite set gives uniform finiteness. -/
theorem u1_of_boundedOffFinite (H : FibreCountBoundedOffFinite S) : U1Norm S := by
  intro A hA hfin
  have hfin' : ∀ x : Space 1, (vfib A x).Finite := fun x => (finite_vfib_iff A x).mpr (hfin x)
  obtain ⟨B, M, hM⟩ := H A hA hfin'
  refine ⟨max M (B.sup (fun b => fcount A b)), fun x => ?_⟩
  have hx : (fiber (m := 1) (n := 1) A x).ncard = fcount A (x 0) := by
    have h1 : fcount A (x 0) = (vfib A x).ncard := by rw [fcount, sm_surjective]
    rw [h1, ncard_vfib_eq]
  rw [hx]
  by_cases hxB : x 0 ∈ (B : Set ℝ)
  · exact le_trans (Finset.le_sup (f := fun b => fcount A b) hxB) (le_max_right _ _)
  · exact le_trans (hM (x 0) hxB) (le_max_left _ _)

/-- **The residual statement of the normal-point route implies `U₁`.** -/
theorem u1_of_locallyConstant (H : FibreCountLocallyConstantOffFinite S) : U1Norm S :=
  u1_of_boundedOffFinite S (boundedOffFinite_of_locallyConstant S H)

/-- Boundedness off a finite set, in the form of a uniform bound on `vfib`. -/
theorem fibreBound_of_boundedOffFinite (H : FibreCountBoundedOffFinite S) :
    ∀ Z : Set (Space 2), S.Definable 2 Z → (∀ x : Space 1, (vfib Z x).Finite) →
      ∃ M : ℕ, ∀ x : Space 1, (vfib Z x).ncard ≤ M := by
  intro Z hZ hfin
  obtain ⟨B, M, hM⟩ := H Z hZ hfin
  refine ⟨max M (B.sup (fun b => (vfib Z (sm b)).ncard)), fun x => ?_⟩
  by_cases hx : x 0 ∈ (B : Set ℝ)
  · rw [← sm_surjective x]
    exact le_trans (Finset.le_sup (f := fun b => (vfib Z (sm b)).ncard) hx) (le_max_right _ _)
  · rw [← sm_surjective x]
    exact le_trans (hM (x 0) hx) (le_max_left _ _)

/-- **The residual statement of the normal-point route yields Theorem 3.6 at `n = 2`**: every
definable `A ⊆ ℝ²` with finite vertical fibres has an adapted cell partition.  This goes through
the repository's `theorem36Hypothesis_two_of_uniform_fin`.  (The adapted-partition form is the
right one: the single-cell form `IntervalLayer` is refuted in this swarm, see the board.) -/
theorem theorem36_two_of_locallyConstant (H : FibreCountLocallyConstantOffFinite S) :
    ∀ A : Set (Space 2), S.Definable 2 A → (∀ x : Space 1, (vfib A x).Finite) →
      ∃ D : Finset (Set (Space 2)), IsCellPartitionAdapted S 2 D A :=
  theorem36Hypothesis_two_of_uniform_fin S
    (fibreBound_of_boundedOffFinite S (boundedOffFinite_of_locallyConstant S H))

end
end CountingOMinimal


/-! ## Axiom audit -/

#print axioms CountingOMinimal.definable_normalSet
#print axioms CountingOMinimal.definable_normalBody
#print axioms CountingOMinimal.normal_iff_body
#print axioms CountingOMinimal.normal_fiber_unique
#print axioms CountingOMinimal.normal_fiber_ncard
#print axioms CountingOMinimal.normal_fiber_ncard'
#print axioms CountingOMinimal.normalSet_relOpen
#print axioms CountingOMinimal.eq_of_locallyConstant_on_Ioo
#print axioms CountingOMinimal.exists_sample
#print axioms CountingOMinimal.boundedOffFinite_of_locallyConstant
#print axioms CountingOMinimal.u1_of_boundedOffFinite
#print axioms CountingOMinimal.u1_of_locallyConstant
#print axioms CountingOMinimal.sheet_mem
#print axioms CountingOMinimal.sheet_unique
#print axioms CountingOMinimal.sheet_continuousOn
#print axioms CountingOMinimal.normal_graph_eq
#print axioms CountingOMinimal.normal_iff_graph
#print axioms CountingOMinimal.fibreBound_of_boundedOffFinite
#print axioms CountingOMinimal.theorem36_two_of_locallyConstant
#print axioms CountingOMinimal.definable_crossing
#print axioms CountingOMinimal.not_normal_crossing
#print axioms CountingOMinimal.normal_crossing
#print axioms CountingOMinimal.isOpen_boundedNhd
#print axioms CountingOMinimal.exists_interval_fcount_le_between
#print axioms CountingOMinimal.exists_interval_fcount_le
#print axioms CountingOMinimal.dense_boundedNhd
