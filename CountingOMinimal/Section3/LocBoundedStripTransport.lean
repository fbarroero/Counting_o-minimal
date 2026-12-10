/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Transporting a definable family into a bounded strip

A definable family `A ⊆ ℝ × ℝ` of finite fibres may have fibres of unbounded extent, so the
metric analysis of `Separation.lean` (which needs a fixed strip `[c,d]`) does not apply to it
directly.  This file removes that restriction: the *semialgebraic* bijection

  `squash y = y / (1 + |y|) : ℝ → (-1,1)`

is definable in every o-minimal structure (`OMinStructure.semialgebraic`), so applying it to the
fibre coordinate produces a definable family `squashTransport A` whose fibres are the images of
the fibres of `A` and therefore have the same cardinality.  Hence

  **uniform finiteness for all definable families of finite fibres follows from uniform
  finiteness for those whose fibres lie in `(-1,1)`**

(`u1_of_strip_bounded`), and no argument has to treat "escape to `±∞`" separately in the fibre
direction.

No `sorry`, no `axiom`, no `native_decide`.
-/
import CountingOMinimal.Section3.FibreCard

open Set Function
open scoped ENNReal

namespace CountingOMinimal
noncomputable section

variable (S : OMinStructure)

/-! ## 1. The squashing map -/

/-- `squash y = y / (1 + |y|)`: a semialgebraic bijection `ℝ → (-1,1)`. -/
def squash (y : ℝ) : ℝ := y / (1 + |y|)

theorem squash_abs_lt_one (y : ℝ) : |squash y| < 1 := by
  have h1 : (0 : ℝ) < 1 + |y| := by positivity
  rw [squash, abs_div, abs_of_pos h1, div_lt_one h1]
  linarith [abs_nonneg y]

theorem squash_injective : Function.Injective squash := by
  intro y y' h
  have h1 : (0 : ℝ) < 1 + |y| := by positivity
  have h2 : (0 : ℝ) < 1 + |y'| := by positivity
  have h3 : y * (1 + |y'|) = y' * (1 + |y|) := by
    have h' : y / (1 + |y|) = y' / (1 + |y'|) := h
    rw [div_eq_div_iff h1.ne' h2.ne'] at h'
    exact h'
  by_cases hy : 0 ≤ y
  · by_cases hy' : 0 ≤ y'
    · rw [abs_of_nonneg hy, abs_of_nonneg hy'] at h3
      linarith
    · push Not at hy'
      exfalso
      rw [abs_of_nonneg hy, abs_of_neg hy'] at h3
      nlinarith
  · push Not at hy
    by_cases hy' : 0 ≤ y'
    · exfalso
      rw [abs_of_neg hy, abs_of_nonneg hy'] at h3
      nlinarith
    · push Not at hy'
      rw [abs_of_neg hy, abs_of_neg hy'] at h3
      linarith

/-- The semialgebraic description of the graph of `squash`: `z = y/(1+|y|)` equals
`z(1+y) = y` for `y ≥ 0` and `z(1-y) = y` for `y ≤ 0`. -/
theorem squash_eq_iff_semialg {y z : ℝ} :
    z = squash y ↔ (0 ≤ y ∧ z * (1 + y) = y) ∨ (y ≤ 0 ∧ z * (1 - y) = y) := by
  rw [squash]
  constructor
  · intro hz
    subst hz
    by_cases hy : 0 ≤ y
    · left
      refine ⟨hy, ?_⟩
      rw [abs_of_nonneg hy]
      have h1 : (0 : ℝ) < 1 + y := by linarith
      field_simp
    · push Not at hy
      right
      refine ⟨le_of_lt hy, ?_⟩
      rw [abs_of_neg hy]
      have h1 : (0 : ℝ) < 1 - y := by linarith
      have h2 : (1 : ℝ) + -y ≠ 0 := by linarith
      field_simp
      ring
  · rintro (⟨hy, hz⟩ | ⟨hy, hz⟩)
    · rw [abs_of_nonneg hy]
      have h1 : (0 : ℝ) < 1 + y := by linarith
      rw [eq_div_iff h1.ne']
      linarith
    · rw [abs_of_nonpos hy, show (1 : ℝ) + -y = 1 - y from by ring]
      have h1 : (0 : ℝ) < 1 - y := by linarith
      rw [eq_div_iff h1.ne']
      linarith

/-! ## 2. The graph of `squash` is semialgebraic, hence definable -/

/-- The graph of `squash` in `Space 2`, with coordinates `(y, z)`. -/
def squashGraph : Set (Space 2) := {p | p 1 = squash (p 0)}

theorem isSemialgebraic_squashGraph : IsSemialgebraic 2 (squashGraph) := by
  set Q1 : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.X 1 + MvPolynomial.X 1 * MvPolynomial.X 0 - MvPolynomial.X 0 with hQ1
  set Q2 : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.X 1 - MvPolynomial.X 1 * MvPolynomial.X 0 - MvPolynomial.X 0 with hQ2
  have hpos : IsSemialgebraic 2 {p : Space 2 | 0 ≤ p 0} := by
    have h := IsSemialgebraic.compl
      (IsSemialgebraic.lt (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ))
    have hset : ({p : Space 2 | MvPolynomial.eval p (MvPolynomial.X (0 : Fin 2)) < 0})ᶜ
        = {p : Space 2 | 0 ≤ p 0} := by
      ext p
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq, MvPolynomial.eval_X, not_lt]
    rwa [hset] at h
  have hneg : IsSemialgebraic 2 {p : Space 2 | p 0 ≤ 0} := by
    have h := IsSemialgebraic.compl (IsSemialgebraic.lt
      ((MvPolynomial.C (0 : ℝ) - MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ)))
    have hset : ({p : Space 2 | MvPolynomial.eval p
        (MvPolynomial.C (0 : ℝ) - MvPolynomial.X (0 : Fin 2)) < 0})ᶜ
        = {p : Space 2 | p 0 ≤ 0} := by
      ext p
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq, MvPolynomial.eval_sub, MvPolynomial.eval_C,
        MvPolynomial.eval_X, not_lt]
      constructor <;> intro h <;> linarith
    rwa [hset] at h
  have hQ1 : IsSemialgebraic 2 {p : Space 2 | p 1 * (1 + p 0) = p 0} := by
    have h := IsSemialgebraic.zero Q1
    have hset : {p : Space 2 | MvPolynomial.eval p Q1 = 0}
        = {p : Space 2 | p 1 * (1 + p 0) = p 0} := by
      ext p
      simp only [Set.mem_setOf_eq, hQ1, MvPolynomial.eval_sub, MvPolynomial.eval_add,
        MvPolynomial.eval_mul, MvPolynomial.eval_X]
      constructor <;> intro h <;> linarith
    rwa [hset] at h
  have hQ2 : IsSemialgebraic 2 {p : Space 2 | p 1 * (1 - p 0) = p 0} := by
    have h := IsSemialgebraic.zero Q2
    have hset : {p : Space 2 | MvPolynomial.eval p Q2 = 0}
        = {p : Space 2 | p 1 * (1 - p 0) = p 0} := by
      ext p
      simp only [Set.mem_setOf_eq, hQ2, MvPolynomial.eval_sub, MvPolynomial.eval_mul,
        MvPolynomial.eval_X]
      constructor <;> intro h <;> linarith
    rwa [hset] at h
  have hset : squashGraph =
      ({p : Space 2 | 0 ≤ p 0} ∩ {p : Space 2 | p 1 * (1 + p 0) = p 0}) ∪
        ({p : Space 2 | p 0 ≤ 0} ∩ {p : Space 2 | p 1 * (1 - p 0) = p 0}) := by
    ext p
    simp only [squashGraph, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_union]
    rw [squash_eq_iff_semialg]
  have hinter : ∀ {A B : Set (Space 2)}, IsSemialgebraic 2 A → IsSemialgebraic 2 B →
      IsSemialgebraic 2 (A ∩ B) := by
    intro A B hA hB
    have h := IsSemialgebraic.compl
      (IsSemialgebraic.union (IsSemialgebraic.compl hA) (IsSemialgebraic.compl hB))
    simpa only [compl_union, compl_compl] using h
  rw [hset]
  exact IsSemialgebraic.union (hinter hpos hQ1) (hinter hneg hQ2)

theorem definable_squashGraph : S.Definable 2 (squashGraph) :=
  S.semialgebraic 2 isSemialgebraic_squashGraph

/-! ## 3. The transported family -/

theorem snocPt_apply_zero (t z : ℝ) : snocPt (fun _ : Fin 1 => t) z 0 = t := by
  simp [snocPt]

theorem snocPt_apply_one (t z : ℝ) : snocPt (fun _ : Fin 1 => t) z 1 = z := by
  have h := lastCoord_snocPt (fun _ : Fin 1 => t) z
  simpa [lastCoord] using h

/-- Apply `squash` to the fibre coordinate of a family. -/
def squashTransport (A : Set (Space 2)) : Set (Space 2) :=
  {q | ∃ y : ℝ, snocPt (fun _ : Fin 1 => q 0) y ∈ A ∧ q 1 = squash y}

theorem fibSet_squashTransport {A : Set (Space 2)} (t : ℝ) :
    fibSet (Z := squashTransport A) t = squash '' (fibSet (Z := A) t) := by
  ext z
  simp only [fibSet, Set.mem_ofPred_eq, squashTransport, snocPt_apply_zero, snocPt_apply_one,
    Set.mem_image]
  exact ⟨fun ⟨y, hy, hzy⟩ => ⟨y, hy, hzy.symm⟩, fun ⟨y, hy, hyz⟩ => ⟨y, hy, hyz.symm⟩⟩

theorem fibCard_squashTransport {A : Set (Space 2)} (t : ℝ) :
    fibCard (Z := squashTransport A) t = fibCard (Z := A) t := by
  show (fibSet (Z := squashTransport A) t).ncard = (fibSet (Z := A) t).ncard
  rw [fibSet_squashTransport]
  exact Set.ncard_image_of_injective _ squash_injective

/-- **The transport is definable.** -/
theorem definable_squashTransport {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 2 (squashTransport A) := by
  classical
  -- `(x, y) ∈ A` seen in `Space 3` with coordinates `(x, z, y)`
  have hmemA : S.Definable 3 {p : Space 3 | snocPt (fun _ : Fin 1 => p 0) (p 2) ∈ A} := by
    have hset : {p : Space 3 | snocPt (fun _ : Fin 1 => p 0) (p 2) ∈ A}
        = {p : Space 3 | coordMap (fun i : Fin 2 => if i = 0 then (0 : Fin 3) else 2) p ∈ A} := by
      ext p
      have hp : coordMap (fun i : Fin 2 => if i = 0 then (0 : Fin 3) else 2) p
          = snocPt (fun _ : Fin 1 => p 0) (p 2) := by
        funext i
        fin_cases i <;> simp [coordMap, snocPt]
      simp only [Set.mem_ofPred_eq]
      rw [hp]
    rw [hset]
    exact definable_coordMap_preimage S (N := 2) (N' := 3) _ hA
  -- `z = squash y` seen in `Space 3` with coordinates `(x, z, y)`
  have hgraph : S.Definable 3 {p : Space 3 | p 1 = squash (p 2)} := by
    have hset : {p : Space 3 | p 1 = squash (p 2)}
        = {p : Space 3 | coordMap (fun i : Fin 2 => if i = 0 then (2 : Fin 3) else 1) p
            ∈ squashGraph} := by
      ext p
      have hp : coordMap (fun i : Fin 2 => if i = 0 then (2 : Fin 3) else 1) p
          = fun i : Fin 2 => if i = 0 then p 2 else p 1 := by
        funext i
        fin_cases i <;> simp [coordMap]
      simp only [Set.mem_ofPred_eq]
      rw [hp]
      simp [squashGraph]
    rw [hset]
    exact definable_coordMap_preimage S (N := 2) (N' := 3) _ (definable_squashGraph S)
  have hW : S.Definable 3
      {p : Space 3 | snocPt (fun _ : Fin 1 => p 0) (p 2) ∈ A ∧ p 1 = squash (p 2)} :=
    lemma_3_1_i_proof S hmemA hgraph
  have hproj := definable_projLast S 1 hW
  have hset : {q : Space 2 | ∃ z : Space 1,
      pair q z ∈ {p : Space 3 | snocPt (fun _ : Fin 1 => p 0) (p 2) ∈ A ∧ p 1 = squash (p 2)}}
      = squashTransport A := by
    ext q
    simp only [Set.mem_ofPred_eq, squashTransport, pair, Fin.append, Fin.addCases,
      snocPt_apply_zero, snocPt_apply_one, Fin.val_zero, Fin.val_one]
    constructor
    · rintro ⟨z, hy, hzy⟩
      exact ⟨z 0, hy, hzy⟩
    · rintro ⟨y, hy, hzy⟩
      exact ⟨fun _ => y, hy, hzy⟩
  rwa [hset] at hproj

/-! ## 4. Uniform finiteness transfers from the strip -/

/-- **Uniform finiteness for all definable families of finite fibres follows from uniform
finiteness for those whose fibres lie in `(-1,1)`.** -/
theorem u1_of_strip_bounded (S : OMinStructure)
    (H : ∀ (A : Set (Space 2)), S.Definable 2 A → (∀ t : ℝ, (fibSet (Z := A) t).Finite) →
      (∀ t : ℝ, ∀ y : ℝ, y ∈ fibSet (Z := A) t → |y| < 1) →
      ∃ M : ℕ, ∀ t : ℝ, fibCard (Z := A) t ≤ M)
    {A : Set (Space 2)} (hA : S.Definable 2 A)
    (hfin : ∀ t : ℝ, (fibSet (Z := A) t).Finite) :
    ∃ M : ℕ, ∀ t : ℝ, fibCard (Z := A) t ≤ M := by
  have hstrip : ∀ t : ℝ, ∀ y : ℝ, y ∈ fibSet (Z := squashTransport A) t → |y| < 1 := by
    intro t y hy
    rw [fibSet_squashTransport] at hy
    obtain ⟨y', -, rfl⟩ := hy
    exact squash_abs_lt_one y'
  obtain ⟨M, hM⟩ := H (squashTransport A) (definable_squashTransport S hA)
    (fun t => by rw [fibSet_squashTransport]; exact (hfin t).image _) hstrip
  exact ⟨M, fun t => by rw [← fibCard_squashTransport]; exact hM t⟩

/-! ## 5. The same statement in the paper's fibre notation -/

/-- `fibSet Z (x 0)` is the fibre `fiber Z x` read through the bijection `Space 1 → ℝ`. -/
theorem ncard_fiber_eq_fibCard' {Z : Set (Space 2)} (x : Space 1) :
    (fiber (m := 1) (n := 1) Z x).ncard = fibCard (Z := Z) (x 0) := by
  have hx : x = (fun _ : Fin 1 => x 0) := by
    funext i
    rw [Subsingleton.elim i 0]
  rw [fibCard, hx, fibSet_eq_image]
  exact (Set.ncard_image_of_injective (fiber (m := 1) (n := 1) Z fun _ : Fin 1 => x 0)
    (f := fun z : Space 1 => z 0)
    (fun a b hab => by funext i; rw [Subsingleton.elim i 0]; simpa using hab)).symm

/-- **`u1` (the task's statement) follows from its version for families whose fibres lie in the
bounded strip `(-1,1)`** — no definability or finiteness hypothesis is lost. -/
theorem u1_of_strip_bounded_fiber (S : OMinStructure)
    (H : ∀ (A : Set (Space 2)), S.Definable 2 A →
      (∀ x : Space 1, (fiber (m := 1) (n := 1) A x).Finite) →
      (∀ x : Space 1, ∀ y : Space 1, y ∈ fiber (m := 1) (n := 1) A x → |y 0| < 1) →
      ∃ M : ℕ, ∀ x : Space 1, (fiber (m := 1) (n := 1) A x).ncard ≤ M)
    {A : Set (Space 2)} (hA : S.Definable 2 A)
    (hfin : ∀ x : Space 1, (fiber (m := 1) (n := 1) A x).Finite) :
    ∃ M : ℕ, ∀ x : Space 1, (fiber (m := 1) (n := 1) A x).ncard ≤ M := by
  classical
  -- transfer `H` to the `fibSet` language
  have H' : ∀ (B : Set (Space 2)), S.Definable 2 B → (∀ t : ℝ, (fibSet (Z := B) t).Finite) →
      (∀ t : ℝ, ∀ y : ℝ, y ∈ fibSet (Z := B) t → |y| < 1) →
      ∃ M : ℕ, ∀ t : ℝ, fibCard (Z := B) t ≤ M := by
    intro B hB hBfin hBstrip
    have hBfin2 : ∀ x : Space 1, (fiber (m := 1) (n := 1) B x).Finite := by
      intro x
      have hx : x = (fun _ : Fin 1 => x 0) := by
        funext i
        rw [Subsingleton.elim i 0]
      rw [hx]
      refine Set.Finite.of_finite_image (f := fun z : Space 1 => z 0) ?_ ?_
      · rw [← fibSet_eq_image]; exact hBfin (x 0)
      · intro a _ b _ hab
        funext i
        rw [Subsingleton.elim i 0]
        exact hab
    have hBstrip2 : ∀ x : Space 1, ∀ y : Space 1,
        y ∈ fiber (m := 1) (n := 1) B x → |y 0| < 1 := by
      intro x y hy
      have hx : x = (fun _ : Fin 1 => x 0) := by
        funext i
        rw [Subsingleton.elim i 0]
      have hy' : y 0 ∈ fibSet (Z := B) (x 0) := by
        rw [fibSet_eq_image]
        exact ⟨y, by rwa [hx] at hy, rfl⟩
      exact hBstrip (x 0) (y 0) hy'
    obtain ⟨M, hM⟩ := H B hB hBfin2 hBstrip2
    refine ⟨M, fun t => ?_⟩
    have h := hM (fun _ : Fin 1 => t)
    rwa [ncard_fiber_eq_fibCard'] at h
  -- finiteness in the `fibSet` language
  have hAfin : ∀ t : ℝ, (fibSet (Z := A) t).Finite := by
    intro t
    rw [fibSet_eq_image]
    exact (hfin (fun _ : Fin 1 => t)).image _
  obtain ⟨M, hM⟩ := u1_of_strip_bounded S H' hA hAfin
  exact ⟨M, fun x => by rw [ncard_fiber_eq_fibCard']; exact hM (x 0)⟩

/-! ## 6. Squashing the base coordinate -/

/-- Apply `squash` to the *base* coordinate of a family. -/
def squashTransportFst (A : Set (Space 2)) : Set (Space 2) :=
  {q | ∃ x : ℝ, snocPt (fun _ : Fin 1 => x) (q 1) ∈ A ∧ q 0 = squash x}

theorem fibSet_squashTransportFst {A : Set (Space 2)} {x : ℝ} :
    fibSet (Z := squashTransportFst A) (squash x) = fibSet (Z := A) x := by
  ext y
  simp only [fibSet, Set.mem_ofPred_eq, squashTransportFst, snocPt_apply_zero, snocPt_apply_one]
  constructor
  · rintro ⟨x', hx', hs⟩
    have hxx : x = x' := squash_injective hs
    subst hxx
    exact hx'
  · intro hy
    exact ⟨x, hy, rfl⟩

theorem definable_squashTransportFst {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 2 (squashTransportFst A) := by
  classical
  -- `(x, y) ∈ A` in `Space 3` with coordinates `(q 0, q 1, x)`
  have hmemA : S.Definable 3 {p : Space 3 | snocPt (fun _ : Fin 1 => p 2) (p 1) ∈ A} := by
    have hset : {p : Space 3 | snocPt (fun _ : Fin 1 => p 2) (p 1) ∈ A}
        = {p : Space 3 | coordMap (fun i : Fin 2 => if i = 0 then (2 : Fin 3) else 1) p ∈ A} := by
      ext p
      have hp : coordMap (fun i : Fin 2 => if i = 0 then (2 : Fin 3) else 1) p
          = snocPt (fun _ : Fin 1 => p 2) (p 1) := by
        funext i
        fin_cases i <;> simp [coordMap, snocPt]
      simp only [Set.mem_ofPred_eq]
      rw [hp]
    rw [hset]
    exact definable_coordMap_preimage S (N := 2) (N' := 3) _ hA
  -- `q 0 = squash x` in `Space 3`
  have hgraph : S.Definable 3 {p : Space 3 | p 0 = squash (p 2)} := by
    have hset : {p : Space 3 | p 0 = squash (p 2)}
        = {p : Space 3 | coordMap (fun i : Fin 2 => if i = 0 then (2 : Fin 3) else 0) p
            ∈ squashGraph} := by
      ext p
      have hp : coordMap (fun i : Fin 2 => if i = 0 then (2 : Fin 3) else 0) p
          = fun i : Fin 2 => if i = 0 then p 2 else p 0 := by
        funext i
        fin_cases i <;> simp [coordMap]
      simp only [Set.mem_ofPred_eq]
      rw [hp]
      simp [squashGraph]
    rw [hset]
    exact definable_coordMap_preimage S (N := 2) (N' := 3) _ (definable_squashGraph S)
  have hW : S.Definable 3
      {p : Space 3 | snocPt (fun _ : Fin 1 => p 2) (p 1) ∈ A ∧ p 0 = squash (p 2)} :=
    lemma_3_1_i_proof S hmemA hgraph
  have hproj := definable_projLast S 1 hW
  have hset : {q : Space 2 | ∃ z : Space 1,
      pair q z ∈ {p : Space 3 | snocPt (fun _ : Fin 1 => p 2) (p 1) ∈ A ∧ p 0 = squash (p 2)}}
      = squashTransportFst A := by
    ext q
    simp only [Set.mem_ofPred_eq, squashTransportFst, pair, Fin.append, Fin.addCases,
      Fin.val_zero, Fin.val_one]
    constructor
    · rintro ⟨z, hy, hz⟩
      exact ⟨z 0, hy, hz⟩
    · rintro ⟨x, hx, hq⟩
      exact ⟨fun _ => x, hx, hq⟩
  rwa [hset] at hproj

theorem fibCard_squashTransportFst {A : Set (Space 2)} (x : ℝ) :
    fibCard (Z := squashTransportFst A) (squash x) = fibCard (Z := A) x := by
  show (fibSet (Z := squashTransportFst A) (squash x)).ncard = (fibSet (Z := A) x).ncard
  rw [fibSet_squashTransportFst]

/-! ## 7. `u1` reduces completely to local boundedness (no case at infinity) -/

/-- **The task's `u1` follows from local boundedness of the fibre cardinalities at every base
point** — with no separate hypothesis on the behaviour at `±∞` in the base: the unbounded base
is squashed into `(-1,1)`, and unboundedness "at infinity" becomes a peak at the genuine base
point `±1`. -/
theorem u1_of_locallyBounded (S : OMinStructure)
    (h : ∀ (Z : Set (Space 2)), S.Definable 2 Z → (∀ t : ℝ, (fibSet (Z := Z) t).Finite) →
      ∀ x : ℝ, ∃ ε > 0, ∃ N : ℕ, ∀ t : ℝ, |t - x| < ε → fibCard (Z := Z) t ≤ N)
    {A : Set (Space 2)} (hA : S.Definable 2 A)
    (hfin : ∀ t : ℝ, (fibSet (Z := A) t).Finite) :
    ∃ M : ℕ, ∀ t : ℝ, fibCard (Z := A) t ≤ M := by
  classical
  by_contra hunb
  push Not at hunb
  -- squash the base
  set A' : Set (Space 2) := squashTransportFst A with hA'
  have hA'def : S.Definable 2 A' := by
    rw [hA']
    exact definable_squashTransportFst S hA
  have hfin' : ∀ t : ℝ, (fibSet (Z := A') t).Finite := by
    intro t
    by_cases hex : ∃ x : ℝ, squash x = t
    · obtain ⟨x, rfl⟩ := hex
      rw [hA', fibSet_squashTransportFst]
      exact hfin x
    · push Not at hex
      have hemp : fibSet (Z := A') t = ∅ := by
        rw [hA']
        ext y
        simp only [fibSet, Set.mem_ofPred_eq, squashTransportFst, snocPt_apply_zero,
          snocPt_apply_one, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro x _ hxt
        exact hex x hxt.symm
      rw [hemp]
      exact Set.finite_empty
  -- local boundedness, hence a bound on the compact set `[-1,1]`
  obtain ⟨M, hM⟩ := exists_ncard_bound_of_isCompact (Z := A') isCompact_Icc
    (fun x _ => by
      obtain ⟨ε, hε, N, hN⟩ := h A' hA'def hfin' x
      exact ⟨ε, hε, N, fun t _ ht => hN t ht⟩)
  -- but the counts of `A'` inside `(-1,1)` are the counts of `A`, which are unbounded
  obtain ⟨t, ht⟩ := hunb M
  have hmem : squash t ∈ Set.Icc (-1) 1 := by
    have h := squash_abs_lt_one t
    rw [abs_lt] at h
    rw [Set.mem_Icc]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hle : fibCard (Z := A') (squash t) ≤ M := hM (squash t) hmem
  rw [hA', fibCard_squashTransportFst] at hle
  omega

end
end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.squash_abs_lt_one
#print axioms CountingOMinimal.squash_injective
#print axioms CountingOMinimal.squash_eq_iff_semialg
#print axioms CountingOMinimal.isSemialgebraic_squashGraph
#print axioms CountingOMinimal.definable_squashGraph
#print axioms CountingOMinimal.fibSet_squashTransport
#print axioms CountingOMinimal.fibCard_squashTransport
#print axioms CountingOMinimal.definable_squashTransport
#print axioms CountingOMinimal.u1_of_strip_bounded
#print axioms CountingOMinimal.ncard_fiber_eq_fibCard'
#print axioms CountingOMinimal.u1_of_strip_bounded_fiber
#print axioms CountingOMinimal.fibSet_squashTransportFst
#print axioms CountingOMinimal.definable_squashTransportFst
#print axioms CountingOMinimal.fibCard_squashTransportFst
#print axioms CountingOMinimal.u1_of_locallyBounded
