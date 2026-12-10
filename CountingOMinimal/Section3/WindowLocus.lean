/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# The (definable) window locus: a direct route to uniform finiteness

`CountingOMinimal/Section3/GoodDense.lean` reduces `u1` to a single input,
`GoodDefinable S`: for a definable `A ⊆ ℝ²` with finite fibres, the set
`{x | Good A x}` of *good* base points is definable, where

  `Good A x` : the fibre of `A` is, over some open neighbourhood of `x`, exactly the
  range of finitely many pointwise distinct continuous level functions.

The density half of that reduction is already unconditional (`dense_good`), so all
that is missing for `u1` is definability.  This file supplies it by a route that does
*not* need the height-`sInf`/density crux of the reference development: instead of
computing `Good` itself, we exhibit a **definable superset** `windowLocus A` of the good
set which consists only of points with locally constant fibre count.

The definition: `x ∈ windowLocus A` iff there are `M, δ > 0` such that

* the fibre over the ball of radius `δ` around `x` is contained in `[-M, M]`, and
* every height `t ∈ [-M, M]` is *normal at* `x` in the pointwise sense:
  `(x,t) ∉ closure A`, or `(x,t) ∈ A` and `(x,t)` is a normal point of `A`
  (`Normal`, van den Dries 3.2.9, as formalised in `Section3/Normal.lean`).

Both conditions are first-order, hence definable; the height window is compact, so
normality at all its heights together with a local height bound forces the fibre count
to be *locally constant* at `x`: the boxes witnessing normality at the finitely many
fibre heights cover the window, each contributes exactly one point to every nearby
fibre, and the covering-interval count is a constant.

No `sorry`, no `axiom`, no `native_decide`.
-/
import CountingOMinimal.Section3.Normal
import CountingOMinimal.Section3.GoodDense

open Set Function
open scoped Topology

namespace CountingOMinimal
noncomputable section

variable (S : CountingOMinimal.OMinStructure)

/-! ## 1. The closure of a definable subset of `ℝ²` is definable

The `ε`-formula `p ∈ closure A ↔ ∀ ε > 0, ∃ a ∈ A, dist a p < ε`, with the sup metric
written out in coordinates.  Everything lives in `Space 5 = (x, t, ε, y, s)`; the block
`(y, s)` is eliminated existentially, then `ε` universally. -/

/-- The body of the `ε`-formula for the closure, in `Space 5 = (x, t, ε, y, s)`. -/
def clBody2 (A : Set (Space 2)) : Set (Space 5) :=
  {q | ¬ (0 < q 2) ∨ (|q 3 - q 0| < q 2 ∧ |q 4 - q 1| < q 2 ∧ mk (q 3) (q 4) ∈ A)}

theorem mem_clBody2 {A : Set (Space 2)} {q : Space 5} :
    q ∈ clBody2 A ↔
      ¬ (0 < q 2) ∨ (|q 3 - q 0| < q 2 ∧ |q 4 - q 1| < q 2 ∧ mk (q 3) (q 4) ∈ A) :=
  Iff.rfl

theorem definable_clBody2 {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 5 (clBody2 A) := by
  have hpos : S.Definable 5 {q : Space 5 | 0 < q 2} := def_coord_const_lt S (0 : ℝ) (2 : Fin 5)
  have hneg : S.Definable 5 {q : Space 5 | ¬ (0 < q 2)} := S.definable_compl 5 hpos
  have h1 : S.Definable 5 {q : Space 5 | |q 3 - q 0| < q 2} :=
    definable_abs_sub_lt S (3 : Fin 5) (0 : Fin 5) (2 : Fin 5)
  have h2 : S.Definable 5 {q : Space 5 | |q 4 - q 1| < q 2} :=
    definable_abs_sub_lt S (4 : Fin 5) (1 : Fin 5) (2 : Fin 5)
  have h3 : S.Definable 5 {q : Space 5 | mk (q 3) (q 4) ∈ A} :=
    definable_mk_mem S hA (3 : Fin 5) (4 : Fin 5)
  have h23 : S.Definable 5
      {q : Space 5 | |q 3 - q 0| < q 2 ∧ |q 4 - q 1| < q 2 ∧ mk (q 3) (q 4) ∈ A} := by
    have h := lemma_3_1_i_proof S (lemma_3_1_i_proof S h1 h2) h3
    have hset : ({q : Space 5 | |q 3 - q 0| < q 2} ∩ {q : Space 5 | |q 4 - q 1| < q 2} ∩
        {q : Space 5 | mk (q 3) (q 4) ∈ A})
        = {q : Space 5 | |q 3 - q 0| < q 2 ∧ |q 4 - q 1| < q 2 ∧ mk (q 3) (q 4) ∈ A} := by
      ext q
      simp [and_assoc]
    rw [hset] at h
    exact h
  have h := S.definable_union 5 hneg h23
  have hset : ({q : Space 5 | ¬ (0 < q 2)} ∪
      {q : Space 5 | |q 3 - q 0| < q 2 ∧ |q 4 - q 1| < q 2 ∧ mk (q 3) (q 4) ∈ A})
      = clBody2 A := by
    ext q
    simp [clBody2]
  rw [hset] at h
  exact h

/-- `∃ (y,s)`-elimination, in `Space 3 = (x, t, ε)`. -/
def clSet3 (A : Set (Space 2)) : Set (Space 3) := {q | ∃ z : Space 2, pair q z ∈ clBody2 A}

theorem definable_clSet3 {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 3 (clSet3 A) :=
  definable_projLast S 2 (definable_clBody2 S hA)

theorem mem_clSet3 {A : Set (Space 2)} {q : Space 3} :
    q ∈ clSet3 A ↔
      ∃ y s : ℝ, ¬ (0 < q 2) ∨ (|y - q 0| < q 2 ∧ |s - q 1| < q 2 ∧ mk y s ∈ A) := by
  constructor
  · rintro ⟨z, hz⟩
    rw [mem_clBody2] at hz
    refine ⟨z 0, z 1, ?_⟩
    rcases hz with h | h
    · exact Or.inl h
    · refine Or.inr ⟨?_, ?_, ?_⟩
      · simpa [snocPt] using h.1
      · simpa [snocPt] using h.2.1
      · exact h.2.2
  · rintro ⟨y, s, h⟩
    refine ⟨mk y s, ?_⟩
    rw [mem_clBody2]
    rcases h with h | h
    · exact Or.inl h
    · refine Or.inr ⟨?_, ?_, ?_⟩
      · simpa [snocPt] using h.1
      · simpa [snocPt] using h.2.1
      · exact h.2.2

/-- The `ε`-formula of the closure, in `Space 2 = (x, t)`: the universal block `ε`. -/
def clFormSet (A : Set (Space 2)) : Set (Space 2) := {p | ∀ e : Space 1, pair p e ∈ clSet3 A}

theorem definable_clFormSet {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 2 (clFormSet A) :=
  definable_forallBlock S 1 (definable_clSet3 S hA)

theorem mem_clFormSet {A : Set (Space 2)} {p : Space 2} :
    p ∈ clFormSet A ↔
      ∀ e : Space 1, ∃ y s : ℝ,
        ¬ (0 < e 0) ∨ (|y - p 0| < e 0 ∧ |s - p 1| < e 0 ∧ mk y s ∈ A) := by
  constructor
  · intro h e
    obtain ⟨y, s, hys⟩ := (mem_clSet3 (A := A)).mp (h e)
    refine ⟨y, s, ?_⟩
    simpa [snocPt] using hys
  · intro h e
    obtain ⟨y, s, hys⟩ := h e
    exact (mem_clSet3 (A := A)).mpr ⟨y, s, by simpa [snocPt] using hys⟩

theorem clFormSet_eq_closure (A : Set (Space 2)) :
    clFormSet A = {p : Space 2 | p ∈ closure A} := by
  ext p
  rw [mem_clFormSet]
  constructor
  · intro h
    show p ∈ closure A
    rw [Metric.mem_closure_iff]
    intro eps heps
    obtain ⟨y, s, hys⟩ := h (sm eps)
    rw [sm_apply] at hys
    rcases hys with hneg | ⟨h1, h2, h3⟩
    · exact absurd heps hneg
    refine ⟨mk y s, h3, ?_⟩
    rw [dist_pi_lt_iff heps]
    simp only [Fin.forall_fin_two]
    constructor
    · have h0 : (mk y s) 0 = y := by simp [mk, snocPt]
      rw [Real.dist_eq, h0, abs_sub_comm]
      exact h1
    · have h0 : (mk y s) 1 = s := by simp [mk, snocPt]
      rw [Real.dist_eq, h0, abs_sub_comm]
      exact h2
  · intro hclo e
    have hcl : p ∈ closure A := hclo
    rw [Metric.mem_closure_iff] at hcl
    by_cases he : 0 < e 0
    · obtain ⟨a, haA, hdist⟩ := hcl (e 0) he
      rw [dist_pi_lt_iff he] at hdist
      have hd0 : |p 0 - a 0| < e 0 := by
        have h := hdist 0
        rwa [Real.dist_eq] at h
      have hd1 : |p 1 - a 1| < e 0 := by
        have h := hdist 1
        rwa [Real.dist_eq] at h
      exact ⟨a 0, a 1, Or.inr ⟨by rw [abs_sub_comm]; exact hd0,
        by rw [abs_sub_comm]; exact hd1, by rw [mk_eta]; exact haA⟩⟩
    · exact ⟨0, 0, Or.inl he⟩

/-- **The closure of a definable subset of `ℝ²` is definable.** -/
theorem definable_closureSet {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 2 {p : Space 2 | p ∈ closure A} := by
  rw [← clFormSet_eq_closure A]
  exact definable_clFormSet S hA

/-! ## 2. Normal points at arbitrary heights -/

/-- A point `p ∈ ℝ²` is *point-normal* for `A` if it is outside the closure of `A`, or a
point of `A` that is normal there.  This is the height version of `Normal`: the reference
development's `normalFiberPoint A x t`, which is defined for an arbitrary height `t`, not
only for `t` in the fibre. -/
def ptNormal (A : Set (Space 2)) : Set (Space 2) := (closure A)ᶜ ∪ (A ∩ normalSet A)

theorem mem_ptNormal {A : Set (Space 2)} {p : Space 2} :
    p ∈ ptNormal A ↔ p ∉ closure A ∨ (p ∈ A ∧ Normal A p) := by
  simp [ptNormal, normalSet]

theorem definable_ptNormal {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 2 (ptNormal A) := by
  have h1 : S.Definable 2 ((closure A)ᶜ) := S.definable_compl 2 (definable_closureSet S hA)
  have h2 : S.Definable 2 (A ∩ normalSet A) :=
    lemma_3_1_i_proof S hA (definable_normalSet S hA)
  have h : S.Definable 2 ((closure A)ᶜ ∪ (A ∩ normalSet A)) := S.definable_union 2 h1 h2
  simpa [ptNormal] using h

/-- **The height-normal predicate**: the height `t` is normal at the base point `x`. -/
def heightNormal (A : Set (Space 2)) (x : Space 1) (t : ℝ) : Prop :=
  snocPt x t ∈ ptNormal A

theorem heightNormal_iff {A : Set (Space 2)} {x : Space 1} {t : ℝ} :
    heightNormal A x t ↔
      snocPt x t ∉ closure A ∨ (snocPt x t ∈ A ∧ Normal A (snocPt x t)) :=
  mem_ptNormal

/-! ## 3. The window condition: every height in `[-M, M]` is normal at `x`

In `Space 3 = (x, M, t)`; the height block `t` is eliminated universally. -/

theorem definable_coord_le3 (i j : Fin 3) : S.Definable 3 {q : Space 3 | q i ≤ q j} := by
  have h := S.definable_compl 3 (def_coord_lt S j i)
  convert h using 2
  ext q
  simp

theorem definable_neg_coord_le3 (i j : Fin 3) : S.Definable 3 {q : Space 3 | -q i ≤ q j} := by
  have hp := definable_poly_lt S (n := 3) ((MvPolynomial.X j : MvPolynomial (Fin 3) ℝ) +
    (MvPolynomial.X i : MvPolynomial (Fin 3) ℝ))
  have hset : {q : Space 3 | MvPolynomial.eval q
      ((MvPolynomial.X j : MvPolynomial (Fin 3) ℝ) +
        (MvPolynomial.X i : MvPolynomial (Fin 3) ℝ)) < 0}
      = {q : Space 3 | ¬ (-q i ≤ q j)} := by
    ext q
    simp only [MvPolynomial.eval_add, MvPolynomial.eval_X, Set.mem_ofPred_eq,
      not_le]
    constructor <;> intro h <;> linarith
  rw [hset] at hp
  have hc := S.definable_compl 3 hp
  convert hc using 2
  ext q
  simp

/-- The window condition, in `Space 3 = (x, M, t)`. -/
def winSet3 (A : Set (Space 2)) : Set (Space 3) :=
  {q | ¬ (-q 1 ≤ q 2 ∧ q 2 ≤ q 1) ∨ snocPt (sm (q 0)) (q 2) ∈ ptNormal A}

theorem definable_winSet3 {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 3 (winSet3 A) := by
  have hpt := definable_ptNormal S hA
  have hconcl : S.Definable 3 {q : Space 3 | snocPt (sm (q 0)) (q 2) ∈ ptNormal A} := by
    have h := definable_mk_mem S hpt (0 : Fin 3) (2 : Fin 3)
    have hset : {q : Space 3 | mk (q 0) (q 2) ∈ ptNormal A}
        = {q : Space 3 | snocPt (sm (q 0)) (q 2) ∈ ptNormal A} := rfl
    rw [← hset]
    exact h
  have h1 := definable_neg_coord_le3 S (1 : Fin 3) (2 : Fin 3)
  have h2 := definable_coord_le3 S (2 : Fin 3) (1 : Fin 3)
  have habs : S.Definable 3 {q : Space 3 | -q 1 ≤ q 2 ∧ q 2 ≤ q 1} := by
    have h := lemma_3_1_i_proof S h1 h2
    have hset : ({q : Space 3 | -q 1 ≤ q 2} ∩ {q : Space 3 | q 2 ≤ q 1})
        = {q : Space 3 | -q 1 ≤ q 2 ∧ q 2 ≤ q 1} := by
      ext q
      simp
    rw [hset] at h
    exact h
  have h := S.definable_union 3 (S.definable_compl 3 habs) hconcl
  convert h using 2
  ext q
  simp [winSet3]

/-- The window condition, in `Space 2 = (x, M)`: `∀ t ∈ [-M, M]`, the height `t` is normal
at `x`. -/
def winSet (A : Set (Space 2)) : Set (Space 2) :=
  {p | ∀ z : Space 1, pair p z ∈ winSet3 A}

theorem definable_winSet {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 2 (winSet A) :=
  definable_forallBlock S 1 (definable_winSet3 S hA)

theorem mem_winSet_snoc {A : Set (Space 2)} {x : Space 1} {M : ℝ} :
    snocPt x M ∈ winSet A ↔ ∀ t : ℝ, |t| ≤ M → heightNormal A x t := by
  constructor
  · intro h t ht
    have hz := h (sm t)
    rw [winSet3] at hz
    rcases hz with hbad | hgood
    · exfalso
      apply hbad
      have h1 : (pair (snocPt x M) (sm t)) 1 = M := by simp [snocPt]
      have h2 : (pair (snocPt x M) (sm t)) 2 = t := by simp [snocPt]
      rw [← h2, ← h1]
      exact abs_le.mp ht
    · have hx0 : (pair (snocPt x M) (sm t)) 0 = x 0 := by simp [snocPt]
      have h2 : (pair (snocPt x M) (sm t)) 2 = t := by simp [snocPt]
      simpa [heightNormal, mem_ptNormal, hx0, h2, sm_surjective] using hgood
  · intro h z
    rw [winSet3]
    by_cases hb : -(snocPt x M) 1 ≤ z 0 ∧ z 0 ≤ (snocPt x M) 1
    · right
      have hx0 : (pair (snocPt x M) z) 0 = x 0 := by simp [snocPt]
      have h1 : (pair (snocPt x M) z) 1 = M := by simp [snocPt]
      have h2 : (pair (snocPt x M) z) 2 = z 0 := by simp [snocPt]
      have hM1 : (snocPt x M) 1 = M := by simp [snocPt]
      have hb' : |z 0| ≤ M := by
        rw [abs_le, hM1] at *
        exact hb
      have hnorm := h (z 0) hb'
      have hkey : snocPt (sm (pair (snocPt x M) z 0)) (pair (snocPt x M) z 2)
          = snocPt x (z 0) := by
        rw [hx0, h2]
        rw [show sm (x 0) = x from sm_surjective x]
      rw [hkey]
      exact hnorm
    · exact Or.inl hb

end
end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.definable_clBody2
#print axioms CountingOMinimal.definable_clSet3
#print axioms CountingOMinimal.definable_clFormSet
#print axioms CountingOMinimal.clFormSet_eq_closure
#print axioms CountingOMinimal.definable_closureSet
#print axioms CountingOMinimal.definable_ptNormal
#print axioms CountingOMinimal.heightNormal_iff
#print axioms CountingOMinimal.definable_coord_le3
#print axioms CountingOMinimal.definable_neg_coord_le3
#print axioms CountingOMinimal.definable_winSet3
#print axioms CountingOMinimal.definable_winSet
#print axioms CountingOMinimal.mem_winSet_snoc


open Set Function
open scoped Topology

namespace CountingOMinimal
noncomputable section

variable (S : CountingOMinimal.OMinStructure)

/-! ## 4. The local height bound

`(x, M, δ) ∈ locBound A` means: the fibre over the ball of radius `δ` around `x` is
contained in `[-M, M]`.  In the coordinates `(x, M, δ, y, t)` of `Space 5`, the block
`(y, t)` is eliminated universally. -/

/-- The body of the local-bound condition, in `Space 5 = (x, M, δ, y, t)`. -/
def locBody (A : Set (Space 2)) : Set (Space 5) :=
  {q | ¬ (|q 3 - q 0| < q 2) ∨ ¬ (q 1 < q 4 ∨ q 4 < -q 1) ∨ mk (q 3) (q 4) ∉ A}

theorem mem_locBody {A : Set (Space 2)} {q : Space 5} :
    q ∈ locBody A ↔
      ¬ (|q 3 - q 0| < q 2) ∨ ¬ (q 1 < q 4 ∨ q 4 < -q 1) ∨ mk (q 3) (q 4) ∉ A :=
  Iff.rfl

theorem definable_coord_lt5 (i j : Fin 5) : S.Definable 5 {q : Space 5 | q i < q j} :=
  def_coord_lt S i j

theorem definable_locBody {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 5 (locBody A) := by
  have h1 : S.Definable 5 {q : Space 5 | |q 3 - q 0| < q 2} :=
    definable_abs_sub_lt S (3 : Fin 5) (0 : Fin 5) (2 : Fin 5)
  have h1' : S.Definable 5 {q : Space 5 | ¬ (|q 3 - q 0| < q 2)} := S.definable_compl 5 h1
  have h2a : S.Definable 5 {q : Space 5 | q 1 < q 4} := def_coord_lt S (1 : Fin 5) (4 : Fin 5)
  have h2b : S.Definable 5 {q : Space 5 | q 4 < -q 1} := by
    have hp := definable_poly_lt S (n := 5) ((MvPolynomial.X (4 : Fin 5) : MvPolynomial (Fin 5) ℝ) +
      (MvPolynomial.X (1 : Fin 5) : MvPolynomial (Fin 5) ℝ))
    have hset : {q : Space 5 | MvPolynomial.eval q
        ((MvPolynomial.X (4 : Fin 5) : MvPolynomial (Fin 5) ℝ) +
          (MvPolynomial.X (1 : Fin 5) : MvPolynomial (Fin 5) ℝ)) < 0}
        = {q : Space 5 | q 4 < -q 1} := by
      ext q
      simp only [MvPolynomial.eval_add, MvPolynomial.eval_X, Set.mem_ofPred_eq]
      constructor <;> intro h <;> linarith
    rw [hset] at hp
    exact hp
  have h2 : S.Definable 5 {q : Space 5 | q 1 < q 4 ∨ q 4 < -q 1} := by
    have h := S.definable_union 5 h2a h2b
    convert h using 2
    ext q
    simp
  have h3 : S.Definable 5 {q : Space 5 | mk (q 3) (q 4) ∉ A} :=
    S.definable_compl 5 (definable_mk_mem S hA (3 : Fin 5) (4 : Fin 5))
  have h := S.definable_union 5 (S.definable_union 5 h1' (S.definable_compl 5 h2)) h3
  convert h using 2
  ext q
  simp [locBody, or_assoc]

/-- The local-bound condition, in `Space 3 = (x, M, δ)`. -/
def locBound (A : Set (Space 2)) : Set (Space 3) :=
  {q | 0 < q 2 ∧ ∀ z : Space 2, pair q z ∈ locBody A}

theorem definable_locBound {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 3 (locBound A) := by
  have h := definable_forallBlock S 2 (definable_locBody S hA)
  have hpos : S.Definable 3 {q : Space 3 | 0 < q 2} := def_coord_const_lt S (0 : ℝ) (2 : Fin 3)
  have hu := lemma_3_1_i_proof S hpos h
  convert hu using 2
  ext q
  simp [locBound]

theorem mem_locBound {A : Set (Space 2)} {q : Space 3} :
    q ∈ locBound A ↔ 0 < q 2 ∧ ∀ y t : ℝ,
      |y - q 0| < q 2 → (q 1 < t ∨ t < -q 1) → mk y t ∉ A := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := h
    refine ⟨h1, fun y t hy ht => ?_⟩
    have hz := h2 (mk y t)
    rw [mem_locBody] at hz
    rcases hz with hz | hz | hz
    · exfalso
      apply hz
      have e1 : (pair q (mk y t)) 3 = y := by simp [snocPt]
      have e2 : (pair q (mk y t)) 0 = q 0 := by simp [snocPt]
      have e3 : (pair q (mk y t)) 2 = q 2 := by simp [snocPt]
      rw [e1, e2, e3]
      exact hy
    · exfalso
      apply hz
      have e1 : (pair q (mk y t)) 1 = q 1 := by simp [snocPt]
      have e2 : (pair q (mk y t)) 4 = t := by simp [snocPt]
      rw [e1, e2]
      exact ht
    · have e1 : (pair q (mk y t)) 3 = y := by simp [snocPt]
      have e2 : (pair q (mk y t)) 4 = t := by simp [snocPt]
      rw [e1, e2] at hz
      exact hz
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun z => ?_⟩
    rw [mem_locBody]
    by_cases hc : |(z 0) - q 0| < q 2
    · by_cases hc2 : q 1 < z 1 ∨ z 1 < -q 1
      · exact Or.inr (Or.inr (h2 (z 0) (z 1) hc hc2))
      · exact Or.inr (Or.inl hc2)
    · exact Or.inl hc

/-! ## 5. The window locus

`x ∈ windowLocus A` iff there are `M, δ > 0` with the fibre over the ball of radius `δ`
around `x` inside `[-M, M]` and every height in `[-M, M]` normal at `x`. -/

/-- The conjunction, in `Space 3 = (x, M, δ)`. -/
def winBody3 (A : Set (Space 2)) : Set (Space 3) :=
  {q | 0 < q 1 ∧ 0 < q 2 ∧ coordMap (idx2 (0 : Fin 3) (1 : Fin 3)) q ∈ winSet A ∧
    q ∈ locBound A}

theorem definable_winBody3 {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 3 (winBody3 A) := by
  have h1 : S.Definable 3 {q : Space 3 | 0 < q 1} := def_coord_const_lt S (0 : ℝ) (1 : Fin 3)
  have h2 : S.Definable 3 {q : Space 3 | 0 < q 2} := def_coord_const_lt S (0 : ℝ) (2 : Fin 3)
  have h3 : S.Definable 3 {q : Space 3 | coordMap (idx2 (0 : Fin 3) (1 : Fin 3)) q ∈ winSet A} :=
    definable_coordMap_preimage S (idx2 (0 : Fin 3) (1 : Fin 3)) (definable_winSet S hA)
  have h4 : S.Definable 3 (locBound A) := definable_locBound S hA
  have h := lemma_3_1_i_proof S (lemma_3_1_i_proof S (lemma_3_1_i_proof S h1 h2) h3) h4
  convert h using 2
  ext q
  simp [winBody3, and_assoc]

/-- **The window locus**: the definable set of base points at which a bounded height window
of normal heights meets a locally bounded fibre. -/
def windowLocus (A : Set (Space 2)) : Set (Space 1) :=
  {x | ∃ z : Space 2, pair x z ∈ winBody3 A}

theorem definable_windowLocus {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 1 (windowLocus A) :=
  definable_projLast S 2 (definable_winBody3 S hA)

theorem coord_pair3_zero (x : Space 1) (z : Space 2) : (pair x z) 0 = x 0 := by
  simp [snocPt]

theorem coord_pair3_two (x : Space 1) (z : Space 2) : (pair x z) 1 = z 0 := by
  simp [snocPt]

theorem coord_pair3_three (x : Space 1) (z : Space 2) : (pair x z) 2 = z 1 := by
  simp [snocPt]

theorem mem_windowLocus {A : Set (Space 2)} {x : Space 1} :
    x ∈ windowLocus A ↔
      ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧ (∀ t : ℝ, |t| ≤ M → mk (x 0) t ∈ ptNormal A) ∧
        (∀ y t : ℝ, |y - x 0| < δ → (M < t ∨ t < -M) → mk y t ∉ A) := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨hM, hd, hwin, hloc⟩ := hz
    have hq : coordMap (idx2 (0 : Fin 3) (1 : Fin 3)) (pair x z) = mk (x 0) (z 0) := by
      rw [coordMap_idx2, coord_pair3_zero, coord_pair3_two]
    have hw' : mk (x 0) (z 0) ∈ winSet A := by
      rw [← hq]
      exact hwin
    have hw := (mem_winSet_snoc (A := A) (x := sm (x 0)) (M := z 0)).mp
      (show snocPt (sm (x 0)) (z 0) ∈ winSet A from hw')
    have hl := (mem_locBound (A := A) (q := pair x z)).mp hloc
    rw [coord_pair3_zero x z, coord_pair3_two x z, coord_pair3_three x z] at hl
    exact ⟨z 0, z 1, hM, hl.1, fun t ht => show mk (x 0) t ∈ ptNormal A from hw t ht,
      fun y t hy ht => hl.2 y t hy ht⟩
  · rintro ⟨M, δ, hM, hd, hwin, hloc⟩
    have hloc' : ∀ y t : ℝ, |y - x 0| < δ → (M < t ∨ t < -M) → mk y t ∉ A := hloc
    have hwin' : ∀ t : ℝ, |t| ≤ M → mk (x 0) t ∈ ptNormal A := hwin
    have hM0 : (mk M δ) 0 = M := by simp [mk, snocPt]
    have hd0 : (mk M δ) 1 = δ := by simp [mk, snocPt]
    have hq : coordMap (idx2 (0 : Fin 3) (1 : Fin 3)) (pair x (mk M δ)) = mk (x 0) M := by
      rw [coordMap_idx2, coord_pair3_zero, coord_pair3_two, hM0]
    refine ⟨mk M δ, hM, hd, ?_, ?_⟩
    · rw [hq]
      exact (mem_winSet_snoc (A := A) (x := sm (x 0)) (M := M)).mpr
        (fun t ht => show mk (x 0) t ∈ ptNormal A from hwin' t ht)
    · have h0 : (pair x (mk M δ)) 0 = x 0 := coord_pair3_zero x (mk M δ)
      have h1 : (pair x (mk M δ)) 1 = M := by
        rw [coord_pair3_two, hM0]
      have h2 : (pair x (mk M δ)) 2 = δ := by
        rw [coord_pair3_three, hd0]
      refine (mem_locBound (A := A) (q := pair x (mk M δ))).mpr ⟨hd, fun y t hy ht => ?_⟩
      exact hloc' y t hy ht

end
end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.definable_clBody2
#print axioms CountingOMinimal.definable_clSet3
#print axioms CountingOMinimal.definable_clFormSet
#print axioms CountingOMinimal.clFormSet_eq_closure
#print axioms CountingOMinimal.definable_closureSet
#print axioms CountingOMinimal.definable_ptNormal
#print axioms CountingOMinimal.heightNormal_iff
#print axioms CountingOMinimal.definable_coord_le3
#print axioms CountingOMinimal.definable_neg_coord_le3
#print axioms CountingOMinimal.definable_winSet3
#print axioms CountingOMinimal.definable_winSet
#print axioms CountingOMinimal.mem_winSet_snoc


open Set Function
open scoped Topology


variable (S : CountingOMinimal.OMinStructure)


/-! ## Axiom audit, part 2 -/

#print axioms CountingOMinimal.definable_locBody
#print axioms CountingOMinimal.definable_locBound
#print axioms CountingOMinimal.mem_locBound
#print axioms CountingOMinimal.definable_winBody3
#print axioms CountingOMinimal.definable_windowLocus
#print axioms CountingOMinimal.mem_windowLocus
#print axioms CountingOMinimal.coord_pair3_zero
#print axioms CountingOMinimal.coord_pair3_two
#print axioms CountingOMinimal.coord_pair3_three

namespace CountingOMinimal
noncomputable section

/-! ## 6. Every good point is in the window locus

Given the level functions of `Good`, the fibre near `x` is the range of `k` continuous
functions, hence (a) locally bounded in height, and (b) every height in `[-M, M]` is
normal: outside the fibre the level functions are separated from the height, and at a
fibre value the unique nearby sheet is the box witnessing `Normal`. -/

/-- A finite family of positive reals has a positive lower bound. -/
theorem exists_pos_le_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ s, 0 < f i) : ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ s, ε ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    have hfa : 0 < f a := h a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, 0 < f i := fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨ε, hε, hle⟩ := ih hs
    refine ⟨min (f a) ε, lt_min hfa hε, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (hle i hi')

/-- Membership in a ball of `Space 1`, in the single coordinate. -/
theorem mem_ball_spaceOne {x : Space 1} {d : ℝ} (hd : 0 < d) {y : Space 1} :
    y ∈ Metric.ball x d ↔ |y 0 - x 0| < d := by
  rw [Metric.mem_ball, dist_pi_lt_iff hd]
  constructor
  · intro h
    have := h 0
    rwa [Real.dist_eq] at this
  · intro h i
    rw [Subsingleton.elim i 0, Real.dist_eq]
    exact h

/-- Distance in `Space 1`, in the single coordinate. -/
theorem dist_sm_lt {y : ℝ} {x : Space 1} {d : ℝ} (hd : 0 < d) :
    dist (sm y) x < d ↔ |y - x 0| < d := by
  have h := mem_ball_spaceOne hd (x := x) (y := sm y)
  rwa [sm_apply] at h

/-- The base point `sm y` reads off as `y`. -/
theorem mk_snoc (y : Space 1) (s : ℝ) : mk (y 0) s = snocPt y s := by
  rw [show mk (y 0) s = snocPt (sm (y 0)) s from rfl, sm_surjective]

/-- **Every good point lies in the window locus.** -/
theorem good_subset_windowLocus {A : Set (Space 2)} {x : Space 1} (h : Good A x) :
    x ∈ windowLocus A := by
  classical
  obtain ⟨k, tf, U, hUo, hxU, hcont, hfib, hinj⟩ := h
  obtain ⟨d0, hd0, hball0⟩ := Metric.isOpen_iff.mp hUo x hxU
  have hcontAt : ∀ i : Fin k, ContinuousAt (tf i) x :=
    fun i => (hcont i).continuousAt (hUo.mem_nhds hxU)
  have hunif : ∀ c : ℝ, 0 < c → ∃ d : ℝ, 0 < d ∧
      ∀ i : Fin k, ∀ y : Space 1, dist y x < d → |tf i y - tf i x| < c := by
    intro c hc
    have h1 : ∀ i : Fin k, ∃ d : ℝ, 0 < d ∧ ∀ y : Space 1, dist y x < d →
        |tf i y - tf i x| < c := by
      intro i
      obtain ⟨d, hd, hspec⟩ := (Metric.continuousAt_iff.mp (hcontAt i)) c hc
      exact ⟨d, hd, fun y hy => by rw [← Real.dist_eq]; exact hspec hy⟩
    choose dd hddpos hddspec using h1
    obtain ⟨d, hdpos, hdle⟩ := exists_pos_le_finset Finset.univ dd (fun i _ => hddpos i)
    exact ⟨d, hdpos, fun i y hy => hddspec i y (lt_of_lt_of_le hy (hdle i (Finset.mem_univ i)))⟩
  have hfib' : ∀ y : Space 1, dist y x < d0 → vfib A y = Set.range (fun i => tf i y) :=
    fun y hy => hfib y (hball0 hy)
  have hinj' : ∀ y : Space 1, dist y x < d0 → Function.Injective (fun i => tf i y) :=
    fun y hy => hinj y (hball0 hy)
  -- `A`-membership in terms of the level functions
  have hAfib : ∀ (r : ℝ) (s : ℝ), mk r s ∈ A ↔ s ∈ vfib A (sm r) := by
    intro r s
    exact (mem_vfib (A := A) (x := sm r) (y := s)).symm
  have hlev : ∀ (r : ℝ) (s : ℝ) (i : Fin k), dist (sm r) x < d0 → tf i (sm r) = s →
      s ∈ vfib A (sm r) := by
    intro r s i hr hi
    rw [← hi, hfib' (sm r) hr]
    exact ⟨i, rfl⟩
  -- the height bound
  set M : ℝ := 1 + ∑ i : Fin k, |tf i x| with hMdef
  have hMpos : 0 < M := by
    have hnn : 0 ≤ ∑ i : Fin k, |tf i x| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    rw [hMdef]; linarith
  obtain ⟨d1, hd1pos, hd1spec⟩ := hunif 1 one_pos
  have hlevel : ∀ i : Fin k, ∀ y : Space 1, dist y x < d1 → |tf i y| < M := by
    intro i y hy
    have h1 := hd1spec i y hy
    have h2 : |tf i x| ≤ ∑ j : Fin k, |tf j x| :=
      Finset.single_le_sum (f := fun j => |tf j x|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have h3 : |tf i y| ≤ |tf i y - tf i x| + |tf i x| := by
      have h4 := abs_add_le (tf i y - tf i x) (tf i x)
      rwa [sub_add_cancel] at h4
    rw [hMdef]; linarith
  -- the local height bound
  have hloc : ∀ y t : ℝ, |y - x 0| < min d0 d1 → (M < t ∨ t < -M) → mk y t ∉ A := by
    intro y t hy ht hmem
    have hy0 : dist (sm y) x < d0 := by
      rw [dist_sm_lt hd0]; exact lt_of_lt_of_le hy (min_le_left _ _)
    have htv : t ∈ vfib A (sm y) := (hAfib y t).mp hmem
    rw [hfib' (sm y) hy0] at htv
    obtain ⟨i, hi⟩ := htv
    have h5 : dist (sm y) x < d1 := by
      rw [dist_sm_lt hd1pos]; exact lt_of_lt_of_le hy (min_le_right _ _)
    have h6 : |tf i (sm y)| < M := hlevel i (sm y) h5
    have hit : tf i (sm y) = t := hi
    rw [hit] at h6
    rcases ht with ht | ht
    · linarith [abs_lt.mp h6]
    · linarith [abs_lt.mp h6]
  -- the window condition
  have hwin : ∀ t : ℝ, |t| ≤ M → mk (x 0) t ∈ ptNormal A := by
    intro t ht
    rw [mem_ptNormal]
    have hfibx : vfib A x = Set.range (fun i : Fin k => tf i x) := hfib x hxU
    by_cases hmem : t ∈ vfib A x
    · obtain ⟨j, hj⟩ : ∃ j : Fin k, tf j x = t := by
        rw [hfibx] at hmem
        exact hmem
      have hsep : ∀ i ∈ (Finset.univ.filter (fun i : Fin k => i ≠ j)), 0 < |tf i x - t| := by
        intro i hi
        rw [Finset.mem_filter] at hi
        refine abs_pos.mpr (sub_ne_zero.mpr (fun hc => ?_))
        have hxy : tf i x = tf j x := hc.trans hj.symm
        exact hi.2 (hinj x hxU hxy)
      obtain ⟨rho, hrho_pos, hrhole⟩ :=
        exists_pos_le_finset (Finset.univ.filter (fun i : Fin k => i ≠ j))
          (fun i => |tf i x - t|) hsep
      obtain ⟨d2, hd2pos, hd2spec⟩ := hunif (rho / 4) (by linarith)
      have hp0 : (mk (x 0) t) 0 = x 0 := by simp [mk, snocPt]
      have hp1 : (mk (x 0) t) 1 = t := by simp [mk, snocPt]
      have hAmem : mk (x 0) t ∈ A := (hAfib (x 0) t).mpr (by rwa [sm_surjective])
      -- the `j`-th level is close to `t`, every other level is far from it
      have hlev_j : ∀ x' : ℝ, |x' - x 0| < min d0 d2 → |tf j (sm x') - t| < rho / 2 := by
        intro x' hx'
        have h4 : |tf j (sm x') - tf j x| < rho / 4 := by
          refine hd2spec j (sm x') ?_
          rw [dist_sm_lt hd2pos]; exact lt_of_lt_of_le hx' (min_le_right _ _)
        rw [hj] at h4
        linarith [abs_lt.mp h4]
      have hlev_i : ∀ (i : Fin k), i ≠ j → ∀ x' : ℝ, |x' - x 0| < min d0 d2 →
          rho / 2 < |tf i (sm x') - t| := by
        intro i hij x' hx'
        have h5 : |tf i (sm x') - tf i x| < rho / 4 := by
          refine hd2spec i (sm x') ?_
          rw [dist_sm_lt hd2pos]; exact lt_of_lt_of_le hx' (min_le_right _ _)
        have h6 : rho ≤ |tf i x - t| := hrhole i (by
          rw [Finset.mem_filter]; exact ⟨Finset.mem_univ i, hij⟩)
        have h7 : |tf i x - t| ≤ |tf i x - tf i (sm x')| + |tf i (sm x') - t| := by
          have h8 := abs_add_le (tf i x - tf i (sm x')) (tf i (sm x') - t)
          rwa [sub_add_sub_cancel] at h8
        have h9 : |tf i x - tf i (sm x')| = |tf i (sm x') - tf i x| := abs_sub_comm ..
        rw [h9] at h7
        linarith [abs_lt.mp h5]
      right
      refine ⟨hAmem, hAmem, (x 0) - min d0 d2, (x 0) + min d0 d2, t - rho / 2, t + rho / 2,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hp0]; linarith [lt_min hd0 hd2pos]
      · rw [hp0]; linarith [lt_min hd0 hd2pos]
      · rw [hp1]; linarith
      · rw [hp1]; linarith
      · -- uniqueness in the box
        intro x' hx'1 hx'2
        have hx' : |x' - x 0| < min d0 d2 := by
          rw [abs_lt]; constructor <;> linarith
        have hx'd0 : dist (sm x') x < d0 := by
          rw [dist_sm_lt hd0]; exact lt_of_lt_of_le hx' (min_le_left _ _)
        have hmem_j : mk x' (tf j (sm x')) ∈ A :=
          (hAfib x' (tf j (sm x'))).mpr (hlev x' (tf j (sm x')) j hx'd0 rfl)
        refine ⟨tf j (sm x'), ⟨?_, ?_, hmem_j⟩, ?_⟩
        · linarith [abs_lt.mp (hlev_j x' hx')]
        · linarith [abs_lt.mp (hlev_j x' hx')]
        · intro y hy
          obtain ⟨hy1, hy2, hy3⟩ := hy
          have hyv : y ∈ vfib A (sm x') := (hAfib x' y).mp hy3
          rw [hfib' (sm x') hx'd0] at hyv
          obtain ⟨i, hi⟩ := hyv
          by_cases hij : i = j
          · subst hij
            exact hi.symm
          · exfalso
            have h8 := hlev_i i hij x' hx'
            have hiy : tf i (sm x') = y := hi
            rw [hiy] at h8
            have h7 : |y - t| < rho / 2 := by
              rw [abs_lt]; constructor <;> linarith
            linarith
      · -- ε-δ continuity of the sheet
        intro x0 hx01 hx02 y0 hy01 hy02 hy03 eps heps
        have hx0 : |x0 - x 0| < min d0 d2 := by
          rw [abs_lt]; constructor <;> linarith
        have hx0d0 : dist (sm x0) x < d0 := by
          rw [dist_sm_lt hd0]; exact lt_of_lt_of_le hx0 (min_le_left _ _)
        have hy0v : y0 ∈ vfib A (sm x0) := (hAfib x0 y0).mp hy03
        rw [hfib' (sm x0) hx0d0] at hy0v
        obtain ⟨i0, hi0⟩ := hy0v
        have hi0j : i0 = j := by
          by_contra hne
          have h8 := hlev_i i0 hne x0 hx0
          have hi0' : tf i0 (sm x0) = y0 := hi0
          rw [hi0'] at h8
          have h9 : |y0 - t| < rho / 2 := by
            rw [abs_lt]; constructor <;> linarith
          linarith
        have hy0j : y0 = tf j (sm x0) := by rw [← hi0, hi0j]
        have hcontj : ContinuousAt (tf j) (sm x0) :=
          (hcont j).continuousAt (hUo.mem_nhds (hball0 hx0d0))
        obtain ⟨d4, hd4pos, hd4spec⟩ := (Metric.continuousAt_iff.mp hcontj) eps heps
        refine ⟨d4, hd4pos, fun x' hx'1 hx'2 hxd y hy1 hy2 hy3 => ?_⟩
        have hx' : |x' - x 0| < min d0 d2 := by
          rw [abs_lt]; constructor <;> linarith
        have hx'd0 : dist (sm x') x < d0 := by
          rw [dist_sm_lt hd0]; exact lt_of_lt_of_le hx' (min_le_left _ _)
        have hyv : y ∈ vfib A (sm x') := (hAfib x' y).mp hy3
        rw [hfib' (sm x') hx'd0] at hyv
        obtain ⟨i, hi⟩ := hyv
        have hij : i = j := by
          by_contra hne
          have h5 : rho / 2 < |tf i (sm x') - t| := hlev_i i hne x' hx'
          have hiy : tf i (sm x') = y := hi
          rw [hiy] at h5
          have h7 : |y - t| < rho / 2 := by
            rw [abs_lt]; constructor <;> linarith
          linarith
        have hyj : y = tf j (sm x') := by rw [← hi, hij]
        have hxd' : dist (sm x') (sm x0) < d4 := by
          rw [dist_sm_lt hd4pos, sm_apply]
          exact hxd
        rw [hyj, hy0j, ← Real.dist_eq]
        exact hd4spec hxd'
    · -- a non-fibre height: a box around it misses `A`
      left
      have hne : ∀ i : Fin k, tf i x ≠ t := by
        intro i hi
        exact hmem (by rw [hfibx]; exact ⟨i, hi⟩)
      have hpos : ∀ i ∈ (Finset.univ : Finset (Fin k)), 0 < |tf i x - t| := by
        intro i _
        exact abs_pos.mpr (sub_ne_zero.mpr (hne i))
      obtain ⟨rho, hrho_pos, hrhole⟩ := exists_pos_le_finset _ (fun i => |tf i x - t|) hpos
      obtain ⟨d2, hd2pos, hd2spec⟩ := hunif (rho / 4) (by linarith)
      have hempty : ∀ (r : ℝ) (s : ℝ), dist (sm r) x < min d0 d2 → |s - t| < rho / 2 →
          mk r s ∉ A := by
        intro r s hr hs hmemA
        have hsv : s ∈ vfib A (sm r) := (hAfib r s).mp hmemA
        rw [hfib' (sm r) (lt_of_lt_of_le hr (min_le_left _ _))] at hsv
        obtain ⟨i, hi⟩ := hsv
        have h5 : |tf i (sm r) - tf i x| < rho / 4 :=
          hd2spec i (sm r) (lt_of_lt_of_le hr (min_le_right _ _))
        have h6 : rho ≤ |tf i x - t| := hrhole i (Finset.mem_univ i)
        have hit : tf i (sm r) = s := hi
        have h7 : |tf i x - t| ≤ |tf i x - tf i (sm r)| + |tf i (sm r) - t| := by
          have h8 := abs_add_le (tf i x - tf i (sm r)) (tf i (sm r) - t)
          rwa [sub_add_sub_cancel] at h8
        have h9 : |tf i x - tf i (sm r)| = |tf i (sm r) - tf i x| := abs_sub_comm ..
        rw [h9] at h7
        rw [hit] at h5 h7
        linarith [abs_lt.mp h5, abs_lt.mp hs]
      intro hcl
      rw [Metric.mem_closure_iff] at hcl
      set e0 : ℝ := min (min d0 d2) (rho / 2) / 2 with he0def
      have hminpos : 0 < min (min d0 d2) (rho / 2) := lt_min (lt_min hd0 hd2pos) (by linarith)
      have he0pos : 0 < e0 := by rw [he0def]; linarith
      obtain ⟨p, hpA, hpd⟩ := hcl e0 he0pos
      have hp0 : (mk (x 0) t) 0 = x 0 := by simp [mk, snocPt]
      have hp1 : (mk (x 0) t) 1 = t := by simp [mk, snocPt]
      have hpd' : dist p (mk (x 0) t) < e0 := by rw [dist_comm]; exact hpd
      rw [dist_pi_lt_iff he0pos] at hpd'
      have hcoord0 : |p 0 - x 0| < e0 := by
        have h := hpd' 0; rwa [Real.dist_eq, hp0] at h
      have hcoord1 : |p 1 - t| < e0 := by
        have h := hpd' 1; rwa [Real.dist_eq, hp1] at h
      have hy : dist (sm (p 0)) x < min d0 d2 := by
        rw [dist_sm_lt (lt_min hd0 hd2pos)]
        rw [he0def] at hcoord0
        have h1 : e0 ≤ min (min d0 d2) (rho / 2) := by rw [he0def]; linarith
        have h2 : min (min d0 d2) (rho / 2) ≤ min d0 d2 := min_le_left _ _
        linarith [abs_lt.mp hcoord0]
      have hs : |p 1 - t| < rho / 2 := by
        rw [he0def] at hcoord1
        have h1 : e0 ≤ min (min d0 d2) (rho / 2) := by rw [he0def]; linarith
        have h2 : min (min d0 d2) (rho / 2) ≤ rho / 2 := min_le_right _ _
        linarith [abs_lt.mp hcoord1]
      have hpA' : mk (p 0) (p 1) ∈ A := by rwa [mk_eta]
      exact hempty (p 0) (p 1) hy hs hpA'
  exact (mem_windowLocus (A := A) (x := x)).mpr ⟨M, min d0 d1, hMpos, lt_min hd0 hd1pos,
    hwin, hloc⟩

/-! ## 7. The fibre count is locally constant at a window point -/

/-- **At a window point the fibre count is locally constant.**

The fibre `T` over `x` is finite and lies in `[-M, M]`.  Choose a positive separation `ρ` of
`T` and, inside the pairwise disjoint windows `(t - ρ/4, t + ρ/4)`, a normal box over a base
interval around `x` for each `t ∈ T`.  The compact remainder `[-M,M] \\ ⋃_t (i1_t, i2_t)` is
covered by finitely many boxes missing `A` (a non-fibre height lies outside the closure of
`A`), and on the resulting base neighbourhood every fibre has exactly one point in each of
the finitely many windows — so its cardinality is `T.ncard`. -/
theorem windowLocus_subset_locConst {A : Set (Space 2)}
    (hfin : ∀ x : Space 1, (vfib A x).Finite) {x : Space 1} (hw : x ∈ windowLocus A) :
    LocConstCount A x := by
  classical
  obtain ⟨M, dd, hMpos, hddpos, hwin, hloc⟩ := (mem_windowLocus (A := A) (x := x)).mp hw
  -- the fibre over `x`, as a finite set of reals
  set T : Set ℝ := vfib A x with hTdef
  have hTfin : T.Finite := hfin x
  set Tf : Finset ℝ := hTfin.toFinset with hTf
  have hmemTf : ∀ t : ℝ, t ∈ Tf ↔ mk (x 0) t ∈ A := by
    intro t
    rw [hTf, Set.Finite.mem_toFinset, hTdef, mem_vfib, ← mk_snoc]
  have hzero : |(x 0) - x 0| < dd := by rw [sub_self, abs_zero]; exact hddpos
  have hnotA : ∀ (y t : ℝ), |y - x 0| < dd → (M < t ∨ t < -M) → mk y t ∉ A := hloc
  -- the fibre lies in the window
  have hTsub : ∀ t : ℝ, mk (x 0) t ∈ A → |t| ≤ M := by
    intro t ht
    by_contra hcon
    rw [not_le] at hcon
    rcases lt_abs.mp hcon with h | h
    · exact hnotA (x 0) t hzero (Or.inl h) ht
    · exact hnotA (x 0) t hzero (Or.inr (by linarith)) ht
  -- a positive separation of the fibre
  obtain ⟨rho, hrho_pos, hrho_le⟩ := exists_pos_le_finset Tf.offDiag
    (fun p : ℝ × ℝ => |p.1 - p.2|) (by
      intro p hp
      rw [Finset.mem_offDiag] at hp
      exact abs_pos.mpr (sub_ne_zero.mpr hp.2.2))
  -- normal boxes with windows inside the disjoint `(t - ρ/4, t + ρ/4)`
  have hboxExists : ∀ t : ℝ, ∃ u1 u2 i1 i2 : ℝ, u1 < x 0 ∧ x 0 < u2 ∧ (t ∈ Tf →
      i1 < t ∧ t < i2 ∧
      (∀ y : ℝ, u1 < y → y < u2 → ∃! s : ℝ, i1 < s ∧ s < i2 ∧ mk y s ∈ A) ∧
      (∀ y : ℝ, u1 < y → y < u2 → ∀ s : ℝ, mk y s ∈ A → i1 < s → s < i2 →
        t - rho / 4 < s ∧ s < t + rho / 4)) := by
    intro t
    by_cases ht : t ∈ Tf
    · have htA : mk (x 0) t ∈ A := (hmemTf t).mp ht
      have htM : |t| ≤ M := hTsub t htA
      have hpt : mk (x 0) t ∈ ptNormal A := hwin t htM
      rw [mem_ptNormal] at hpt
      have hnorm : Normal A (mk (x 0) t) := by
        rcases hpt with hc | ⟨-, hn⟩
        · exact absurd (subset_closure htA) hc
        · exact hn
      obtain ⟨-, u1, u2, i1, i2, h1, h2, h3, h4, huniq, hcont⟩ := hnorm
      have hp0 : (mk (x 0) t) 0 = x 0 := by simp [mk, snocPt]
      have hp1 : (mk (x 0) t) 1 = t := by simp [mk, snocPt]
      rw [hp0] at h1 h2
      rw [hp1] at h3 h4
      -- the sheet stays inside the window near `x`
      obtain ⟨dd2, hdd2pos, hdd2spec⟩ :=
        hcont (x 0) h1 h2 t h3 h4 htA (rho / 4) (by linarith)
      set j1 : ℝ := max u1 (x 0 - dd2) with hj1
      set j2 : ℝ := min u2 (x 0 + dd2) with hj2
      have hj1x : j1 < x 0 := by
        rw [hj1]; exact max_lt h1 (by linarith)
      have hxj2 : x 0 < j2 := by
        rw [hj2]; exact lt_min h2 (by linarith)
      have hsub1 : ∀ y : ℝ, j1 < y → u1 < y := by
        rw [hj1]; intro y hy; exact lt_of_le_of_lt (le_max_left u1 (x 0 - dd2)) hy
      have hsub2 : ∀ y : ℝ, y < j2 → y < u2 := by
        rw [hj2]; intro y hy; exact lt_of_lt_of_le hy (min_le_left u2 (x 0 + dd2))
      have hwin1 : ∀ y : ℝ, j1 < y → x 0 - dd2 < y := by
        rw [hj1]; intro y hy; exact lt_of_le_of_lt (le_max_right u1 (x 0 - dd2)) hy
      have hwin2 : ∀ y : ℝ, y < j2 → y < x 0 + dd2 := by
        rw [hj2]; intro y hy; exact lt_of_lt_of_le hy (min_le_right u2 (x 0 + dd2))
      refine ⟨j1, j2, i1, i2, hj1x, hxj2, fun _ => ⟨h3, h4, ?_, ?_⟩⟩
      · -- uniqueness in the smaller base interval
        intro y hy1 hy2
        exact huniq y (hsub1 y hy1) (hsub2 y hy2)
      · -- the fibre point of the box lies in the window
        intro y hy1 hy2 s hsA hi1 hi2
        have hd : |y - x 0| < dd2 := by
          rw [abs_lt]
          constructor <;> linarith [hwin1 y hy1, hwin2 y hy2]
        have hlt := hdd2spec y (hsub1 y hy1) (hsub2 y hy2) hd s hi1 hi2 hsA
        rw [abs_lt] at hlt
        exact ⟨by linarith [hlt.1], by linarith [hlt.2]⟩
    · exact ⟨x 0 - 1, x 0 + 1, t - 1, t + 1, by linarith, by linarith, fun h => absurd h ht⟩
  choose U1 U2 I1 I2 hbox using hboxExists
  have hU1 : ∀ t : ℝ, U1 t < x 0 := fun t => (hbox t).1
  have hU2 : ∀ t : ℝ, x 0 < U2 t := fun t => (hbox t).2.1
  have hboxT : ∀ t ∈ Tf, I1 t < t ∧ t < I2 t ∧
      (∀ y : ℝ, U1 t < y → y < U2 t → ∃! s : ℝ, I1 t < s ∧ s < I2 t ∧ mk y s ∈ A) ∧
      (∀ y : ℝ, U1 t < y → y < U2 t → ∀ s : ℝ, mk y s ∈ A → I1 t < s → s < I2 t →
        t - rho / 4 < s ∧ s < t + rho / 4) :=
    fun t ht => (hbox t).2.2 ht
  have hI1t : ∀ t ∈ Tf, I1 t < t := fun t ht => (hboxT t ht).1
  have hI2t : ∀ t ∈ Tf, t < I2 t := fun t ht => (hboxT t ht).2.1
  have huniq : ∀ t ∈ Tf, ∀ y : ℝ, U1 t < y → y < U2 t →
      ∃! s : ℝ, I1 t < s ∧ s < I2 t ∧ mk y s ∈ A :=
    fun t ht => (hboxT t ht).2.2.1
  have hwinPt : ∀ t ∈ Tf, ∀ y : ℝ, U1 t < y → y < U2 t → ∀ s : ℝ, mk y s ∈ A →
      I1 t < s → s < I2 t → t - rho / 4 < s ∧ s < t + rho / 4 :=
    fun t ht => (hboxT t ht).2.2.2
  -- the windows are pairwise disjoint
  have hdisj : ∀ t ∈ Tf, ∀ t' ∈ Tf, t ≠ t' → Disjoint (Ioo (t - rho / 4) (t + rho / 4))
      (Ioo (t' - rho / 4) (t' + rho / 4)) := by
    intro t ht t' ht' hne
    rw [Set.disjoint_left]
    intro u hu hu'
    obtain ⟨hu1, hu2⟩ := hu
    obtain ⟨hu1', hu2'⟩ := hu'
    have hle : rho ≤ |t - t'| := hrho_le (t, t') (by
      rw [Finset.mem_offDiag]; exact ⟨ht, ht', hne⟩)
    have h1 : |t - u| < rho / 4 := by rw [abs_lt]; constructor <;> linarith
    have h2 : |u - t'| < rho / 4 := by rw [abs_lt]; constructor <;> linarith
    have h3 : |t - t'| ≤ |t - u| + |u - t'| := by
      have h4 := abs_add_le (t - u) (u - t')
      rwa [show t - u + (u - t') = t - t' from by ring] at h4
    linarith [abs_lt.mp h1, abs_lt.mp h2]
  -- the compact remainder
  set W : ℝ → Set ℝ := fun t => Ioo (I1 t) (I2 t) with hWdef
  set K : Set ℝ := Icc (-M) M \ ⋃ t ∈ (Tf : Set ℝ), W t with hKdef
  have hKclosed : IsClosed K := by
    have hopenU : IsOpen (⋃ t ∈ (Tf : Set ℝ), W t) :=
      isOpen_iUnion (fun t => isOpen_iUnion (fun _ => isOpen_Ioo))
    rw [hKdef]
    exact IsClosed.inter isClosed_Icc hopenU.isClosed_compl
  have hKcompact : IsCompact K := isCompact_Icc.of_isClosed_subset hKclosed (fun s hs => hs.1)
  -- every point of the remainder has an empty box
  have hemptyK : ∀ p : K, ∃ (b c : ℝ), 0 < b ∧ 0 < c ∧ ∀ r u : ℝ, |r - x 0| < b →
      |u - (p : ℝ)| < c → mk r u ∉ A := by
    intro p
    obtain ⟨hsI, hsW⟩ := p.2
    set s : ℝ := (p : ℝ) with hsp
    have hsM : |s| ≤ M := by rw [abs_le]; exact ⟨hsI.1, hsI.2⟩
    have hsnotT : mk (x 0) s ∉ A := by
      intro hA
      have hst : s ∈ Tf := (hmemTf s).mpr hA
      exact hsW (Set.mem_iUnion₂.mpr ⟨s, hst, hI1t s hst, hI2t s hst⟩)
    have hpt : mk (x 0) s ∈ ptNormal A := hwin s hsM
    rw [mem_ptNormal] at hpt
    have hcl : mk (x 0) s ∉ closure A := by
      rcases hpt with h | ⟨h, -⟩
      · exact h
      · exact absurd h hsnotT
    have hex : ∃ e : ℝ, 0 < e ∧ ∀ p ∈ A, e ≤ dist (mk (x 0) s) p := by
      by_contra hcon
      push_neg at hcon
      exact hcl (Metric.mem_closure_iff.mpr hcon)
    obtain ⟨e, hepos, hspec⟩ := hex
    refine ⟨e / 2, e / 2, by linarith, by linarith, fun r u hr hu hmem => ?_⟩
    have hd1 : |r - x 0| < e := by linarith
    have hd2 : |u - s| < e := by linarith
    have hdist : dist (mk r u) (mk (x 0) s) < e := by
      rw [dist_pi_lt_iff hepos]
      intro i
      rw [Real.dist_eq]
      fin_cases i
      · simpa [mk, snocPt] using hd1
      · simpa [mk, snocPt] using hd2
    rw [dist_comm] at hdist
    exact absurd hdist (not_lt.mpr (hspec (mk r u) hmem))
  choose bb cc hbbc using hemptyK
  have hbpos : ∀ p : K, 0 < bb p := fun p => (hbbc p).1
  have hccpos : ∀ p : K, 0 < cc p := fun p => (hbbc p).2.1
  have hbcspec : ∀ p : K, ∀ r u : ℝ, |r - x 0| < bb p → |u - (p : ℝ)| < cc p →
      mk r u ∉ A := fun p => (hbbc p).2.2
  -- the cover of `K` by empty boxes, made finite
  have hcov : K ⊆ ⋃ p : K, Ioo ((p : ℝ) - cc p) ((p : ℝ) + cc p) := by
    intro s hs
    refine Set.mem_iUnion.mpr ⟨⟨s, hs⟩, ?_⟩
    rw [Set.mem_Ioo]
    exact ⟨by linarith [hccpos ⟨s, hs⟩], by linarith [hccpos ⟨s, hs⟩]⟩
  obtain ⟨K0, hK0cover⟩ := hKcompact.elim_finite_subcover
    (fun p : K => Ioo ((p : ℝ) - cc p) ((p : ℝ) + cc p)) (fun p => isOpen_Ioo) hcov
  -- the base radius
  set rads : Finset ℝ := insert dd ((Tf.image (fun t => min (x 0 - U1 t) (U2 t - x 0))) ∪
    (K0.image (fun p : K => bb p))) with hrads
  have hradspos : ∀ r ∈ rads, 0 < r := by
    intro r hr
    rw [hrads, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hr
    rcases hr with rfl | ⟨t, -, rfl⟩ | ⟨p, -, rfl⟩
    · exact hddpos
    · exact lt_min (by linarith [hU1 t]) (by linarith [hU2 t])
    · exact hbpos p
  obtain ⟨e0, he0pos, he0le⟩ := exists_pos_le_finset rads (fun r => r) hradspos
  have he0dd : e0 ≤ dd := by
    exact he0le dd (by rw [hrads]; exact Finset.mem_insert_self _ _)
  have he0base : ∀ t ∈ Tf, e0 ≤ min (x 0 - U1 t) (U2 t - x 0) := by
    intro t ht
    refine he0le _ ?_
    rw [hrads, Finset.mem_insert, Finset.mem_union]
    exact Or.inr (Or.inl (Finset.mem_image.mpr ⟨t, ht, rfl⟩))
  have he0bb : ∀ p ∈ K0, e0 ≤ bb p := by
    intro p hp
    refine he0le _ ?_
    rw [hrads, Finset.mem_insert, Finset.mem_union]
    exact Or.inr (Or.inr (Finset.mem_image.mpr ⟨p, hp, rfl⟩))
  -- the conclusion
  refine ⟨Tf.card, ?_⟩
  have hball : Metric.ball x e0 ⊆ {y : Space 1 | (fiber (m := 1) (n := 1) A y).ncard = Tf.card} := by
    intro y hy
    show (fiber (m := 1) (n := 1) A y).ncard = Tf.card
    rw [Metric.mem_ball] at hy
    have hyd : |y 0 - x 0| < e0 := by
      rw [← dist_sm_lt he0pos, sm_surjective]
      exact hy
    have hydd : |y 0 - x 0| < dd := lt_of_lt_of_le hyd he0dd
    -- the fibre over `y` is inside the window
    have h1 : ∀ u ∈ vfib A y, |u| ≤ M := by
      intro u hu
      have huy : mk (y 0) u ∈ A := by rw [mk_snoc]; exact mem_vfib.mp hu
      by_contra hcon
      rw [not_le] at hcon
      rcases lt_abs.mp hcon with h | h
      · exact hnotA (y 0) u hydd (Or.inl h) huy
      · exact hnotA (y 0) u hydd (Or.inr (by linarith)) huy
    -- the fibre over `y` is covered by the windows
    have h2 : ∀ u ∈ vfib A y, ∃ t ∈ Tf, u ∈ W t := by
      intro u hu
      have huM := h1 u hu
      by_contra hcon
      push_neg at hcon
      have huK : u ∈ K := by
        refine ⟨?_, ?_⟩
        · rw [Set.mem_Icc]; exact abs_le.mp huM
        · intro hmem
          obtain ⟨t, ht, htu⟩ := Set.mem_iUnion₂.mp hmem
          exact hcon t ht htu
      obtain ⟨p, hp, hpu⟩ := Set.mem_iUnion₂.mp (hK0cover huK)
      rw [Set.mem_Ioo] at hpu
      have hhyd : |y 0 - x 0| < bb p := lt_of_lt_of_le hyd (he0bb p hp)
      have hspec := hbcspec p (y 0) u hhyd (by
        rw [abs_lt]; constructor <;> linarith [hpu.1, hpu.2])
      exact hspec (by rw [mk_snoc]; exact mem_vfib.mp hu)
    -- every `t ∈ T` has its base interval around `y`
    have hbaseOf : ∀ t ∈ Tf, U1 t < y 0 ∧ y 0 < U2 t := by
      intro t ht
      have hlt : |y 0 - x 0| < min (x 0 - U1 t) (U2 t - x 0) :=
        lt_of_lt_of_le hyd (he0base t ht)
      have h1 := (abs_lt.mp hlt).1
      have h2' := (abs_lt.mp hlt).2
      have h3 := min_le_left (x 0 - U1 t) (U2 t - x 0)
      have h4 := min_le_right (x 0 - U1 t) (U2 t - x 0)
      exact ⟨by linarith, by linarith⟩
    -- the unique point in each window, over `y`
    have hg : ∀ t ∈ Tf, ∃ s : ℝ, I1 t < s ∧ s < I2 t ∧ mk (y 0) s ∈ A := by
      intro t ht
      exact (huniq t ht (y 0) (hbaseOf t ht).1 (hbaseOf t ht).2).exists
    have hgTot : ∀ t : ℝ, ∃ s : ℝ, (t ∈ Tf → I1 t < s ∧ s < I2 t ∧ mk (y 0) s ∈ A) := by
      intro t
      by_cases ht : t ∈ Tf
      · obtain ⟨s, hs⟩ := hg t ht
        exact ⟨s, fun _ => hs⟩
      · exact ⟨0, fun h => absurd h ht⟩
    choose g hgspec using hgTot
    have hgg1' : ∀ t ∈ Tf, I1 t < g t := fun t ht => (hgspec t ht).1
    have hgg2' : ∀ t ∈ Tf, g t < I2 t := fun t ht => (hgspec t ht).2.1
    have hgg3' : ∀ t ∈ Tf, mk (y 0) (g t) ∈ A := fun t ht => (hgspec t ht).2.2
    -- the fibre is the image of `Tf` under `g`
    have hset : vfib A y = g '' (Tf : Set ℝ) := by
      ext u
      constructor
      · intro hu
        obtain ⟨t, ht, htu⟩ := h2 u hu
        have hmemU : mk (y 0) u ∈ A := by rw [mk_snoc]; exact mem_vfib.mp hu
        have h5 := huniq t ht (y 0) (hbaseOf t ht).1 (hbaseOf t ht).2
        have h4 : g t = u := by
          rw [hWdef, Set.mem_Ioo] at htu
          exact h5.unique ⟨hgg1' t ht, hgg2' t ht, hgg3' t ht⟩ ⟨htu.1, htu.2, hmemU⟩
        exact ⟨t, ht, h4⟩
      · rintro ⟨t, ht, rfl⟩
        exact mem_vfib.mpr (by rw [← mk_snoc]; exact hgg3' t ht)
    -- and the points `g t` are distinct
    have hinj : ∀ t ∈ (Tf : Set ℝ), ∀ t' ∈ (Tf : Set ℝ), g t = g t' → t = t' := by
      intro t ht t' ht' heq
      by_contra hne
      have h6 : g t ∈ Set.Ioo (t - rho / 4) (t + rho / 4) :=
        hwinPt t ht (y 0) (hbaseOf t ht).1 (hbaseOf t ht).2 (g t) (hgg3' t ht)
          (hgg1' t ht) (hgg2' t ht)
      have h7 : g t' ∈ Set.Ioo (t' - rho / 4) (t' + rho / 4) :=
        hwinPt t' ht' (y 0) (hbaseOf t' ht').1 (hbaseOf t' ht').2 (g t') (hgg3' t' ht')
          (hgg1' t' ht') (hgg2' t' ht')
      have h8 := hdisj t ht t' ht' hne
      rw [Set.disjoint_left] at h8
      exact h8 h6 (by rwa [← heq] at h7)
    rw [← ncard_vfib_eq A y, hset, InjOn.ncard_image hinj, Set.ncard_coe_finset]
  exact Filter.mem_of_superset (Metric.ball_mem_nhds x he0pos) hball


/-! ## 8. Uniform finiteness -/

/-- **Uniform finiteness of finite fibres for a definable `A ⊆ ℝ²`** — the target `u1` of §3.

The proof is the assembly of `GoodDense.lean` with the two transfer lemmas above:
`windowLocus A` is definable, contains every good point (hence is dense, because
`dense_good` is unconditional), and every window point has locally constant fibre count. -/
theorem u1 {A : Set (Space 2)} (hA : S.Definable 2 A)
    (hfin : ∀ x : Space 1, (fiber (m := 1) (n := 1) A x).Finite) :
    ∃ M : ℕ, ∀ x : Space 1, (fiber (m := 1) (n := 1) A x).ncard ≤ M := by
  have hfin' : ∀ x : Space 1, (vfib A x).Finite := fun x => (finite_vfib_iff A x).mpr (hfin x)
  refine u1_of_dense_definable_locConst (S := S) (A := A) (definable_windowLocus S hA) ?_ ?_
  · refine (dense_good S hA hfin').mono ?_
    intro x hx
    exact good_subset_windowLocus hx
  · intro x hx
    exact windowLocus_subset_locConst hfin' hx

/-- `U₁` of the paper, for the interface `S`. -/
theorem u1_norm (S : OMinStructure) : U1Norm S :=
  fun A hA hfin => u1 S hA hfin

/-! ## 9. Statement check against the repository's own target

`U1Norm S` (`Section3/Normal.lean`) is the repository's canonical form of the task's `u1`
(it writes the implicit arguments of `fiber`, which the task abbreviates). -/

example : U1Norm S := u1_norm S

example {A : Set (Space 2)} (hA : S.Definable 2 A)
    (hfin : ∀ x : Space 1, (fiber (m := 1) (n := 1) A x).Finite) :
    ∃ M : ℕ, ∀ x : Space 1, (fiber (m := 1) (n := 1) A x).ncard ≤ M :=
  u1 S hA hfin

end
end CountingOMinimal

#print axioms CountingOMinimal.exists_pos_le_finset
#print axioms CountingOMinimal.good_subset_windowLocus

#print axioms CountingOMinimal.windowLocus_subset_locConst
#print axioms CountingOMinimal.good_subset_windowLocus

#print axioms CountingOMinimal.u1
#print axioms CountingOMinimal.u1_norm
