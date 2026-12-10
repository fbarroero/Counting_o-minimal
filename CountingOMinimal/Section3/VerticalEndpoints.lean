/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Definable vertical endpoints (`HasVerticalEndpointsOC m`), for every `m`

Member m5 of swarm `smxd6bnni`, direction `d2`.

lean-OMIN's Chapter 2 induction needs, at each step `m → m+1`, a **definable vertical
endpoint**: for a real-valued definable map on `U × (a,b)` a definable `e : ℝ^m → ℝ` with
`a < e x ≤ b` such that every vertical section `t ↦ f(x,t)` is continuous and monotone on each
initial interval `(a,c)`, `c < e x` (`OMinStructure.HasVerticalEndpointsOC`,
`Chapter2/OpenBoxContinuity.lean:122`).  It is proved there in
`Chapter2/VerticalMonotonicity.lean` from

* `definableVerticalContinuousOnIoo` — definability of `{(x,r) | t ↦ f(x,t)` is continuous on
  `(a,r)}` (`Chapter2/VerticalContinuity.lean`), and
* `definableFiberSup` — definable suprema of bounded-above real fibres (`Sup.lean` here).

This file re-proves the first ingredient directly: the vertical slice is one-dimensional, so the
ε-δ formula for continuity on `(a,r)` involves only linear comparisons between individual
coordinates (`|t'-t| < δ` is `t'-t < δ ∧ t-t' < δ`), and no product metric appears.  The
candidate set of "heights up to which the section is continuous and monotone" is then definable,
nonempty (van den Dries' monotonicity theorem for the one-variable slice, `exists_breakpoints`),
bounded by `b`, and its supremum is the endpoint.

No `sorry`, no `axiom`, no `native_decide`; nothing from the statement layer.
-/
import CountingOMinimal.Section3.VertSup

open Set Function
namespace CountingOMinimal
noncomputable section

variable {S : OMinStructure}

/-! ## 1. Index maps for the continuity body

A point of the continuity body is

`((((((x, r), t), eps), del), t'), s), s')`   in   `Space (m + 7)`,

with `x : Space m` and all other entries reals.  Removing the quantified blocks from the right
(`s'`, `s`, `t'`, `∃ del`, `eps`, `t`) leaves `(x, r)`. -/

/-- The ambient size of the continuity body. -/
abbrev CL (m : ℕ) : ℕ := (((((((m + 1) + 1) + 1) + 1) + 1) + 1) + 1)

abbrev CL6 (m : ℕ) : ℕ := ((((((m + 1) + 1) + 1) + 1) + 1) + 1)
abbrev CL5 (m : ℕ) : ℕ := (((((m + 1) + 1) + 1) + 1) + 1)
abbrev CL4 (m : ℕ) : ℕ := ((((m + 1) + 1) + 1) + 1)
abbrev CL3 (m : ℕ) : ℕ := (((m + 1) + 1) + 1)
abbrev CL2 (m : ℕ) : ℕ := ((m + 1) + 1)
abbrev CL1 (m : ℕ) : ℕ := (m + 1)

/-- The coordinates below are written as chains of `Fin.castAdd`/`Fin.natAdd`, so that the
coordinate-reading lemmas `pair_apply_castAdd`, `pair_apply_natAdd`, `snocPt_apply_castAdd` and
`snocPt_apply_last` fire syntactically.  The chain length records how many `snocPt`s have been
applied above the index. -/

def cX (m : ℕ) (i : Fin m) : Fin (CL m) :=
  Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1
    (Fin.castAdd 1 i))))))
def cR (m : ℕ) : Fin (CL m) :=
  Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1
    (Fin.natAdd m (0 : Fin 1)))))))
def cT (m : ℕ) : Fin (CL m) :=
  Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1
    (Fin.natAdd (m + 1) (0 : Fin 1))))))
def cE (m : ℕ) : Fin (CL m) :=
  Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1
    (Fin.natAdd (m + 2) (0 : Fin 1)))))
def cD (m : ℕ) : Fin (CL m) :=
  Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (Fin.natAdd (m + 3) (0 : Fin 1))))
def cT' (m : ℕ) : Fin (CL m) :=
  Fin.castAdd 1 (Fin.castAdd 1 (Fin.natAdd (m + 4) (0 : Fin 1)))
def cS (m : ℕ) : Fin (CL m) := Fin.castAdd 1 (Fin.natAdd (m + 5) (0 : Fin 1))
def cS' (m : ℕ) : Fin (CL m) := Fin.natAdd (m + 6) (0 : Fin 1)

/-- Reading `(x, t, s)` out of a point of the continuity body. -/
def cGts (m : ℕ) : Fin (m + 2) → Fin (CL m) :=
  Fin.append (fun i : Fin m => cX m i)
    (Fin.append (fun _ : Fin 1 => cT m) (fun _ : Fin 1 => cS m))

/-- Reading `(x, t', s')` out of a point of the continuity body. -/
def cGts' (m : ℕ) : Fin (m + 2) → Fin (CL m) :=
  Fin.append (fun i : Fin m => cX m i)
    (Fin.append (fun _ : Fin 1 => cT' m) (fun _ : Fin 1 => cS' m))

/-! ## 2. The atomic coordinate conditions -/

section Atoms
variable (m : ℕ)

def qT (a : ℝ) : Set (Space (CL m)) := {q | a < q (cT m) ∧ q (cT m) < q (cR m)}
def qE : Set (Space (CL m)) := {q | 0 < q (cE m)}
def qD : Set (Space (CL m)) := {q | 0 < q (cD m)}
def qT' (a : ℝ) : Set (Space (CL m)) := {q | a < q (cT' m) ∧ q (cT' m) < q (cR m)}
def qGts (G : Set (Space (m + 2))) : Set (Space (CL m)) := {q | coordMap (cGts m) q ∈ G}
def qGts' (G : Set (Space (m + 2))) : Set (Space (CL m)) := {q | coordMap (cGts' m) q ∈ G}
def qC1 : Set (Space (CL m)) := {q | q (cT' m) - q (cT m) < q (cD m)}
def qC2 : Set (Space (CL m)) := {q | q (cT m) - q (cT' m) < q (cD m)}
def qF1 : Set (Space (CL m)) := {q | q (cS' m) - q (cS m) < q (cE m)}
def qF2 : Set (Space (CL m)) := {q | q (cS m) - q (cS' m) < q (cE m)}

/-- The hypothesis block of the continuity implication. -/
def qX (G : Set (Space (m + 2))) (a : ℝ) : Set (Space (CL m)) :=
  ((((qT' m a ∩ qGts m G) ∩ qGts' m G) ∩ qC1 m) ∩ qC2 m)

/-- The conclusion block of the continuity implication. -/
def qY : Set (Space (CL m)) := qF1 m ∩ qF2 m

/-- `0 < del` together with the implication. -/
def qZ (G : Set (Space (m + 2))) (a : ℝ) : Set (Space (CL m)) :=
  qD m ∩ ((qX m G a)ᶜ ∪ qY m)

/-- The body of "the vertical section is continuous on `(a,r)`", as a boolean combination of
coordinate conditions. -/
def contBody (G : Set (Space (m + 2))) (a : ℝ) : Set (Space (CL m)) :=
  (qT m a)ᶜ ∪ ((qE m)ᶜ ∪ qZ m G a)

theorem mem_contBody_aux {G : Set (Space (m + 2))} {a : ℝ} {q : Space (CL m)} :
    q ∈ contBody m G a ↔
      ((¬(a < q (cT m) ∧ q (cT m) < q (cR m)) ∨ ¬(0 < q (cE m))) ∨
        (0 < q (cD m) ∧ (¬(a < q (cT' m) ∧ q (cT' m) < q (cR m) ∧
          coordMap (cGts m) q ∈ G ∧ coordMap (cGts' m) q ∈ G ∧
            q (cT' m) - q (cT m) < q (cD m) ∧ q (cT m) - q (cT' m) < q (cD m)) ∨
          (q (cS' m) - q (cS m) < q (cE m) ∧ q (cS m) - q (cS' m) < q (cE m))))) := by
  simp only [contBody, qT, qE, qD, qT', qGts, qGts', qC1, qC2, qF1, qF2, qX, qY, qZ,
    mem_union, mem_compl_iff, mem_inter_iff, mem_ofPred_eq]
  tauto

theorem mem_contBody {G : Set (Space (m + 2))} {a : ℝ} {q : Space (CL m)} :
    q ∈ contBody m G a ↔
      (a < q (cT m) ∧ q (cT m) < q (cR m) → 0 < q (cE m) →
        (0 < q (cD m) ∧ ((a < q (cT' m) ∧ q (cT' m) < q (cR m) ∧
          coordMap (cGts m) q ∈ G ∧ coordMap (cGts' m) q ∈ G ∧
            q (cT' m) - q (cT m) < q (cD m) ∧ q (cT m) - q (cT' m) < q (cD m)) →
          (q (cS' m) - q (cS m) < q (cE m) ∧ q (cS m) - q (cS' m) < q (cE m))))) := by
  rw [mem_contBody_aux]; tauto

end Atoms

/-! ## 3. Definability of the continuity body -/

theorem definable_qT {m : ℕ} {a : ℝ} : S.Definable (CL m) (qT m a) :=
  lemma_3_1_i_proof S (definable_lt_coord_const (S := S) a _) (definable_coordLt S _ _)

theorem definable_qE {m : ℕ} : S.Definable (CL m) (qE m) := definable_pos_coord (S := S) _

theorem definable_qD {m : ℕ} : S.Definable (CL m) (qD m) := definable_pos_coord (S := S) _

theorem definable_qT' {m : ℕ} {a : ℝ} : S.Definable (CL m) (qT' m a) :=
  lemma_3_1_i_proof S (definable_lt_coord_const (S := S) a _) (definable_coordLt S _ _)

theorem definable_qGts {m : ℕ} {G : Set (Space (m + 2))} (hG : S.Definable (m + 2) G) :
    S.Definable (CL m) (qGts m G) := definable_coordMap_preimage S _ hG

theorem definable_qGts' {m : ℕ} {G : Set (Space (m + 2))} (hG : S.Definable (m + 2) G) :
    S.Definable (CL m) (qGts' m G) := definable_coordMap_preimage S _ hG

theorem definable_qC1 {m : ℕ} : S.Definable (CL m) (qC1 m) :=
  definable_coord_sub_lt (S := S) _ _ _

theorem definable_qC2 {m : ℕ} : S.Definable (CL m) (qC2 m) :=
  definable_coord_sub_lt (S := S) _ _ _

theorem definable_qF1 {m : ℕ} : S.Definable (CL m) (qF1 m) :=
  definable_coord_sub_lt (S := S) _ _ _

theorem definable_qF2 {m : ℕ} : S.Definable (CL m) (qF2 m) :=
  definable_coord_sub_lt (S := S) _ _ _

theorem definable_qX {m : ℕ} {G : Set (Space (m + 2))} (hG : S.Definable (m + 2) G) (a : ℝ) :
    S.Definable (CL m) (qX m G a) :=
  lemma_3_1_i_proof S
    (lemma_3_1_i_proof S
      (lemma_3_1_i_proof S (lemma_3_1_i_proof S (definable_qT' (S := S) (a := a))
        (definable_qGts (S := S) hG)) (definable_qGts' (S := S) hG))
      (definable_qC1 (S := S)))
    (definable_qC2 (S := S))

theorem definable_qY {m : ℕ} : S.Definable (CL m) (qY m) :=
  lemma_3_1_i_proof S (definable_qF1 (S := S)) (definable_qF2 (S := S))

theorem definable_qZ {m : ℕ} {G : Set (Space (m + 2))} (hG : S.Definable (m + 2) G) (a : ℝ) :
    S.Definable (CL m) (qZ m G a) :=
  lemma_3_1_i_proof S (definable_qD (S := S))
    (S.definable_union (CL m) (S.definable_compl (CL m) (definable_qX (S := S) hG a))
      (definable_qY (S := S)))

theorem definable_contBody {m : ℕ} {G : Set (Space (m + 2))} (hG : S.Definable (m + 2) G)
    (a : ℝ) : S.Definable (CL m) (contBody m G a) :=
  S.definable_union (CL m) (S.definable_compl (CL m) (definable_qT (S := S) (a := a)))
    (S.definable_union (CL m) (S.definable_compl (CL m) (definable_qE (S := S)))
      (definable_qZ (S := S) hG a))


/-! ## 4. The quantifier tower for the continuity set -/

/-- The point `((((((p, t), e), d), t'), s), s')` of the continuity body. -/
def nest6 {m : ℕ} (p : Space (CL1 m)) (t e d t' s s' : ℝ) : Space (CL m) :=
  snocPt (snocPt (snocPt (snocPt (snocPt (snocPt p t) e) d) t') s) s'

@[simp] theorem nest6_cT {m : ℕ} (p : Space (CL1 m)) (t e d t' s s' : ℝ) :
    nest6 p t e d t' s s' (cT m) = t := by simp [nest6, cT]

@[simp] theorem nest6_cE {m : ℕ} (p : Space (CL1 m)) (t e d t' s s' : ℝ) :
    nest6 p t e d t' s s' (cE m) = e := by simp [nest6, cE]

@[simp] theorem nest6_cD {m : ℕ} (p : Space (CL1 m)) (t e d t' s s' : ℝ) :
    nest6 p t e d t' s s' (cD m) = d := by simp [nest6, cD]

@[simp] theorem nest6_cT' {m : ℕ} (p : Space (CL1 m)) (t e d t' s s' : ℝ) :
    nest6 p t e d t' s s' (cT' m) = t' := by simp [nest6, cT']

@[simp] theorem nest6_cS {m : ℕ} (p : Space (CL1 m)) (t e d t' s s' : ℝ) :
    nest6 p t e d t' s s' (cS m) = s := by simp [nest6, cS]

@[simp] theorem nest6_cS' {m : ℕ} (p : Space (CL1 m)) (t e d t' s s' : ℝ) :
    nest6 p t e d t' s s' (cS' m) = s' := by simp [nest6, cS']

@[simp] theorem nest6_cR {m : ℕ} (p : Space (CL1 m)) (t e d t' s s' : ℝ) :
    nest6 p t e d t' s s' (cR m) = p (Fin.natAdd m (0 : Fin 1)) := by simp [nest6, cR]

@[simp] theorem nest6_cX {m : ℕ} (p : Space (CL1 m)) (t e d t' s s' : ℝ) (i : Fin m) :
    nest6 p t e d t' s s' (cX m i) = p (Fin.castAdd 1 i) := by simp [nest6, cX]

theorem coordMap_cGts_nest6 {m : ℕ} (p : Space (CL1 m)) (t e d t' s s' : ℝ) :
    coordMap (cGts m) (nest6 p t e d t' s s') = snocPt (snocPt (init p) t) s := by
  have e1 : coordMap (fun i : Fin m => cX m i) (nest6 p t e d t' s s') = init p := by
    funext i; simp
  have e2 : coordMap (Fin.append (fun _ : Fin 1 => cT m) (fun _ : Fin 1 => cS m))
      (nest6 p t e d t' s s') = snocPt (fun _ : Fin 1 => t) s := by
    rw [coordMap_append]
    funext i
    refine Fin.addCases (m := 1) (n := 1) (fun j => ?_) (fun j => ?_) i
    · have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      simp [coordMap]
    · have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      simp [coordMap]
  rw [cGts, coordMap_append, e1, e2]
  funext i
  refine Fin.addCases (m := m) (n := 2) (fun j => ?_) (fun j => ?_) i
  · simp [coordMap]
  · fin_cases j
    · simp [coordMap, snocPt]
    · simp [coordMap, snocPt]

theorem coordMap_cGts'_nest6 {m : ℕ} (p : Space (CL1 m)) (t e d t' s s' : ℝ) :
    coordMap (cGts' m) (nest6 p t e d t' s s') = snocPt (snocPt (init p) t') s' := by
  have e1 : coordMap (fun i : Fin m => cX m i) (nest6 p t e d t' s s') = init p := by
    funext i; simp
  have e2 : coordMap (Fin.append (fun _ : Fin 1 => cT' m) (fun _ : Fin 1 => cS' m))
      (nest6 p t e d t' s s') = snocPt (fun _ : Fin 1 => t') s' := by
    rw [coordMap_append]
    funext i
    refine Fin.addCases (m := 1) (n := 1) (fun j => ?_) (fun j => ?_) i
    · have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      simp [coordMap]
    · have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      simp [coordMap]
  rw [cGts', coordMap_append, e1, e2]
  funext i
  refine Fin.addCases (m := m) (n := 2) (fun j => ?_) (fun j => ?_) i
  · simp [coordMap]
  · fin_cases j
    · simp [coordMap, snocPt]
    · simp [coordMap, snocPt]

/-- `(init p, t, s)` below the tower: the hypothesis block of the continuity formula, at the
nested point. -/
theorem mem_contBody_nest6 {m : ℕ} {G : Set (Space (m + 2))} {a : ℝ} {p : Space (CL1 m)}
    {t e d t' s s' : ℝ} :
    nest6 p t e d t' s s' ∈ contBody m G a ↔
      (a < t ∧ t < lastCoord p → 0 < e →
        (0 < d ∧ ((a < t' ∧ t' < lastCoord p ∧
          snocPt (snocPt (init p) t) s ∈ G ∧ snocPt (snocPt (init p) t') s' ∈ G ∧
            t' - t < d ∧ t - t' < d) → (s' - s < e ∧ s - s' < e)))) := by
  rw [mem_contBody, coordMap_cGts_nest6, coordMap_cGts'_nest6]
  simp only [nest6_cT, nest6_cE, nest6_cD, nest6_cT', nest6_cS, nest6_cS', nest6_cR,
    lastCoord_eq_apply]


theorem pair_space1_eq_snocPt {n : ℕ} (u : Space n) (z : Space 1) :
    pair u z = snocPt u (z 0) := by
  funext i
  refine Fin.addCases (m := n) (n := 1) (fun j => ?_) (fun j => ?_) i
  · simp [pair, snocPt]
  · have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    simp [pair, snocPt]

/-- `∀ z : Space 1, P (z 0)` is `∀ t : ℝ, P t`. -/
theorem forall_space1 {P : ℝ → Prop} : (∀ z : Space 1, P (z 0)) ↔ ∀ t : ℝ, P t := by
  constructor
  · intro h t; exact h (fun _ => t)
  · intro h z
    exact h (z 0)

/-- `∃ z : Space 1, P (z 0)` is `∃ t : ℝ, P t`. -/
theorem exists_space1 {P : ℝ → Prop} : (∃ z : Space 1, P (z 0)) ↔ ∃ t : ℝ, P t := by
  constructor
  · rintro ⟨z, hz⟩; exact ⟨z 0, hz⟩
  · rintro ⟨t, ht⟩; exact ⟨fun _ => t, ht⟩


/-! ## 5. The quantifier tower of the continuity set -/

section TowerC
variable (m : ℕ) (G : Set (Space (m + 2))) (a : ℝ)

def cont1 : Set (Space (CL6 m)) := {u | ∀ z : Space 1, pair u z ∈ contBody m G a}
def cont2 : Set (Space (CL5 m)) := {u | ∀ z : Space 1, pair u z ∈ cont1 m G a}
def cont3 : Set (Space (CL4 m)) := {u | ∀ z : Space 1, pair u z ∈ cont2 m G a}
def cont4 : Set (Space (CL3 m)) := {u | ∃ z : Space 1, pair u z ∈ cont3 m G a}
def cont5 : Set (Space (CL2 m)) := {u | ∀ z : Space 1, pair u z ∈ cont4 m G a}
/-- `{(x,r) | t ↦ f(x,t)` is continuous on `(a,r)}`, as a subset of `Space (m+1)`. -/
def contSet : Set (Space (CL1 m)) := {u | ∀ z : Space 1, pair u z ∈ cont5 m G a}

theorem mem_cont1 {u : Space (CL6 m)} :
    u ∈ cont1 m G a ↔ ∀ t : ℝ, snocPt u t ∈ contBody m G a := by
  simp only [cont1, mem_ofPred_eq, pair_space1_eq_snocPt]
  exact forall_space1 (P := fun t => snocPt u t ∈ contBody m G a)

theorem mem_cont2 {u : Space (CL5 m)} :
    u ∈ cont2 m G a ↔ ∀ t : ℝ, snocPt u t ∈ cont1 m G a := by
  simp only [cont2, mem_ofPred_eq, pair_space1_eq_snocPt]
  exact forall_space1 (P := fun t => snocPt u t ∈ cont1 m G a)

theorem mem_cont3 {u : Space (CL4 m)} :
    u ∈ cont3 m G a ↔ ∀ t : ℝ, snocPt u t ∈ cont2 m G a := by
  simp only [cont3, mem_ofPred_eq, pair_space1_eq_snocPt]
  exact forall_space1 (P := fun t => snocPt u t ∈ cont2 m G a)

theorem mem_cont4 {u : Space (CL3 m)} :
    u ∈ cont4 m G a ↔ ∃ t : ℝ, snocPt u t ∈ cont3 m G a := by
  simp only [cont4, mem_ofPred_eq, pair_space1_eq_snocPt]
  exact exists_space1 (P := fun t => snocPt u t ∈ cont3 m G a)

theorem mem_cont5 {u : Space (CL2 m)} :
    u ∈ cont5 m G a ↔ ∀ t : ℝ, snocPt u t ∈ cont4 m G a := by
  simp only [cont5, mem_ofPred_eq, pair_space1_eq_snocPt]
  exact forall_space1 (P := fun t => snocPt u t ∈ cont4 m G a)

theorem mem_contSet {u : Space (CL1 m)} :
    u ∈ contSet m G a ↔ ∀ t : ℝ, snocPt u t ∈ cont5 m G a := by
  simp only [contSet, mem_ofPred_eq, pair_space1_eq_snocPt]
  exact forall_space1 (P := fun t => snocPt u t ∈ cont5 m G a)

/-- **The exact first-order content of `contSet`**: the ε-δ formula for continuity of the
vertical section on `(a,r)`, with the graph of `f` supplying the values. -/
theorem mem_contSet_iff {p : Space (CL1 m)} :
    p ∈ contSet m G a ↔
      ∀ t : ℝ, ∀ e : ℝ, ∃ d : ℝ, ∀ t' : ℝ, ∀ s : ℝ, ∀ s' : ℝ,
        (a < t ∧ t < lastCoord p → 0 < e →
          (0 < d ∧ ((a < t' ∧ t' < lastCoord p ∧
            snocPt (snocPt (init p) t) s ∈ G ∧ snocPt (snocPt (init p) t') s' ∈ G ∧
              t' - t < d ∧ t - t' < d) → (s' - s < e ∧ s - s' < e)))) := by
  rw [mem_contSet]
  have hchain : (∀ t : ℝ, snocPt p t ∈ cont5 m G a) ↔
      (∀ t : ℝ, ∀ e : ℝ, ∃ d : ℝ, ∀ t' : ℝ, ∀ s : ℝ, ∀ s' : ℝ,
        nest6 p t e d t' s s' ∈ contBody m G a) := by
    simp only [mem_cont5, mem_cont4, mem_cont3, mem_cont2, mem_cont1]
    exact Iff.rfl
  rw [hchain]
  simp only [mem_contBody_nest6]

end TowerC

theorem definable_cont1 {m : ℕ} {G : Set (Space (m + 2))} (hG : S.Definable (m + 2) G) (a : ℝ) :
    S.Definable (CL6 m) (cont1 m G a) :=
  definable_forallBlock S 1 (definable_contBody (S := S) hG a)

theorem definable_cont2 {m : ℕ} {G : Set (Space (m + 2))} (hG : S.Definable (m + 2) G) (a : ℝ) :
    S.Definable (CL5 m) (cont2 m G a) :=
  definable_forallBlock S 1 (definable_cont1 (S := S) hG a)

theorem definable_cont3 {m : ℕ} {G : Set (Space (m + 2))} (hG : S.Definable (m + 2) G) (a : ℝ) :
    S.Definable (CL4 m) (cont3 m G a) :=
  definable_forallBlock S 1 (definable_cont2 (S := S) hG a)

theorem definable_cont4 {m : ℕ} {G : Set (Space (m + 2))} (hG : S.Definable (m + 2) G) (a : ℝ) :
    S.Definable (CL3 m) (cont4 m G a) :=
  definable_projLast S 1 (definable_cont3 (S := S) hG a)

theorem definable_cont5 {m : ℕ} {G : Set (Space (m + 2))} (hG : S.Definable (m + 2) G) (a : ℝ) :
    S.Definable (CL2 m) (cont5 m G a) :=
  definable_forallBlock S 1 (definable_cont4 (S := S) hG a)

/-- The continuity set is definable. -/
theorem definable_contSet {m : ℕ} {G : Set (Space (m + 2))} (hG : S.Definable (m + 2) G)
    (a : ℝ) : S.Definable (CL1 m) (contSet m G a) :=
  definable_forallBlock S 1 (definable_cont5 (S := S) hG a)


/-! ## 6. Monotonicity: the same construction in a smaller space

A point of the monotonicity body is `((((x, r), u), v), s), s')` in `Space (m + 5)`. -/

abbrev ML (m : ℕ) : ℕ := (((((m + 1) + 1) + 1) + 1) + 1)
abbrev ML4 (m : ℕ) : ℕ := ((((m + 1) + 1) + 1) + 1)
abbrev ML3 (m : ℕ) : ℕ := (((m + 1) + 1) + 1)
abbrev ML2 (m : ℕ) : ℕ := ((m + 1) + 1)

def dX (m : ℕ) (i : Fin m) : Fin (ML m) :=
  Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 i))))
def dR (m : ℕ) : Fin (ML m) :=
  Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (Fin.natAdd m (0 : Fin 1)))))
def dU (m : ℕ) : Fin (ML m) :=
  Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (Fin.natAdd (m + 1) (0 : Fin 1))))
def dV (m : ℕ) : Fin (ML m) :=
  Fin.castAdd 1 (Fin.castAdd 1 (Fin.natAdd (m + 2) (0 : Fin 1)))
def dS (m : ℕ) : Fin (ML m) := Fin.castAdd 1 (Fin.natAdd (m + 3) (0 : Fin 1))
def dS' (m : ℕ) : Fin (ML m) := Fin.natAdd (m + 4) (0 : Fin 1)

def dGus (m : ℕ) : Fin (m + 2) → Fin (ML m) :=
  Fin.append (fun i : Fin m => dX m i)
    (Fin.append (fun _ : Fin 1 => dU m) (fun _ : Fin 1 => dS m))
def dGvs' (m : ℕ) : Fin (m + 2) → Fin (ML m) :=
  Fin.append (fun i : Fin m => dX m i)
    (Fin.append (fun _ : Fin 1 => dV m) (fun _ : Fin 1 => dS' m))

section MonoAtoms
variable (m : ℕ)

def pU (a : ℝ) : Set (Space (ML m)) := {q | a < q (dU m) ∧ q (dU m) < q (dR m)}
def pV (a : ℝ) : Set (Space (ML m)) := {q | a < q (dV m) ∧ q (dV m) < q (dR m)}
def pUV : Set (Space (ML m)) := {q | q (dU m) ≤ q (dV m)}
def pGus (G : Set (Space (m + 2))) : Set (Space (ML m)) := {q | coordMap (dGus m) q ∈ G}
def pGvs' (G : Set (Space (m + 2))) : Set (Space (ML m)) := {q | coordMap (dGvs' m) q ∈ G}

/-- The "monotone" conclusion `s ≤ s'`. -/
def pConclM : Set (Space (ML m)) := {q | ¬(q (dS' m) < q (dS m))}
/-- The "antitone" conclusion `s' ≤ s`. -/
def pConclA : Set (Space (ML m)) := {q | ¬(q (dS m) < q (dS' m))}

/-- The shared hypothesis of the monotonicity implication. -/
def pHyp (G : Set (Space (m + 2))) (a : ℝ) : Set (Space (ML m)) :=
  ((((pU m a ∩ pV m a) ∩ pUV m) ∩ pGus m G) ∩ pGvs' m G)

def monoBody (G : Set (Space (m + 2))) (a : ℝ) : Set (Space (ML m)) :=
  (pHyp m G a)ᶜ ∪ pConclM m

def antiBody (G : Set (Space (m + 2))) (a : ℝ) : Set (Space (ML m)) :=
  (pHyp m G a)ᶜ ∪ pConclA m

end MonoAtoms

/-- The point `((((p, u), v), s), s')` of the monotonicity body. -/
def mnest4 {m : ℕ} (p : Space (CL1 m)) (u v s s' : ℝ) : Space (ML m) :=
  snocPt (snocPt (snocPt (snocPt p u) v) s) s'

@[simp] theorem mnest4_dU {m : ℕ} (p : Space (CL1 m)) (u v s s' : ℝ) :
    mnest4 p u v s s' (dU m) = u := by simp [mnest4, dU]

@[simp] theorem mnest4_dV {m : ℕ} (p : Space (CL1 m)) (u v s s' : ℝ) :
    mnest4 p u v s s' (dV m) = v := by simp [mnest4, dV]

@[simp] theorem mnest4_dS {m : ℕ} (p : Space (CL1 m)) (u v s s' : ℝ) :
    mnest4 p u v s s' (dS m) = s := by simp [mnest4, dS]

@[simp] theorem mnest4_dS' {m : ℕ} (p : Space (CL1 m)) (u v s s' : ℝ) :
    mnest4 p u v s s' (dS' m) = s' := by simp [mnest4, dS']

@[simp] theorem mnest4_dR {m : ℕ} (p : Space (CL1 m)) (u v s s' : ℝ) :
    mnest4 p u v s s' (dR m) = p (Fin.natAdd m (0 : Fin 1)) := by simp [mnest4, dR]

@[simp] theorem mnest4_dX {m : ℕ} (p : Space (CL1 m)) (u v s s' : ℝ) (i : Fin m) :
    mnest4 p u v s s' (dX m i) = p (Fin.castAdd 1 i) := by simp [mnest4, dX]

theorem coordMap_dGus_mnest4 {m : ℕ} (p : Space (CL1 m)) (u v s s' : ℝ) :
    coordMap (dGus m) (mnest4 p u v s s') = snocPt (snocPt (init p) u) s := by
  have e1 : coordMap (fun i : Fin m => dX m i) (mnest4 p u v s s') = init p := by
    funext i; simp
  have e2 : coordMap (Fin.append (fun _ : Fin 1 => dU m) (fun _ : Fin 1 => dS m))
      (mnest4 p u v s s') = snocPt (fun _ : Fin 1 => u) s := by
    rw [coordMap_append]
    funext i
    refine Fin.addCases (m := 1) (n := 1) (fun j => ?_) (fun j => ?_) i
    · have hj : j = 0 := Subsingleton.elim j 0; subst hj; simp [coordMap]
    · have hj : j = 0 := Subsingleton.elim j 0; subst hj; simp [coordMap]
  rw [dGus, coordMap_append, e1, e2]
  funext i
  refine Fin.addCases (m := m) (n := 2) (fun j => ?_) (fun j => ?_) i
  · simp [coordMap]
  · fin_cases j
    · simp [coordMap, snocPt]
    · simp [coordMap, snocPt]

theorem coordMap_dGvs'_mnest4 {m : ℕ} (p : Space (CL1 m)) (u v s s' : ℝ) :
    coordMap (dGvs' m) (mnest4 p u v s s') = snocPt (snocPt (init p) v) s' := by
  have e1 : coordMap (fun i : Fin m => dX m i) (mnest4 p u v s s') = init p := by
    funext i; simp
  have e2 : coordMap (Fin.append (fun _ : Fin 1 => dV m) (fun _ : Fin 1 => dS' m))
      (mnest4 p u v s s') = snocPt (fun _ : Fin 1 => v) s' := by
    rw [coordMap_append]
    funext i
    refine Fin.addCases (m := 1) (n := 1) (fun j => ?_) (fun j => ?_) i
    · have hj : j = 0 := Subsingleton.elim j 0; subst hj; simp [coordMap]
    · have hj : j = 0 := Subsingleton.elim j 0; subst hj; simp [coordMap]
  rw [dGvs', coordMap_append, e1, e2]
  funext i
  refine Fin.addCases (m := m) (n := 2) (fun j => ?_) (fun j => ?_) i
  · simp [coordMap]
  · fin_cases j
    · simp [coordMap, snocPt]
    · simp [coordMap, snocPt]

theorem mem_monoBody_mnest4 {m : ℕ} {G : Set (Space (m + 2))} {a : ℝ} {p : Space (CL1 m)}
    {u v s s' : ℝ} :
    mnest4 p u v s s' ∈ monoBody m G a ↔
      ((a < u ∧ u < lastCoord p ∧ a < v ∧ v < lastCoord p ∧ u ≤ v ∧
        snocPt (snocPt (init p) u) s ∈ G ∧ snocPt (snocPt (init p) v) s' ∈ G) →
        s ≤ s') := by
  simp only [monoBody, mem_union, mem_compl_iff, mem_inter_iff, mem_ofPred_eq, pHyp, pU, pV, pUV,
    pGus, pGvs', pConclM, coordMap_dGus_mnest4, coordMap_dGvs'_mnest4,
    mnest4_dU, mnest4_dV, mnest4_dS, mnest4_dS', mnest4_dR, lastCoord_eq_apply, and_assoc, not_lt]
  tauto

theorem mem_antiBody_mnest4 {m : ℕ} {G : Set (Space (m + 2))} {a : ℝ} {p : Space (CL1 m)}
    {u v s s' : ℝ} :
    mnest4 p u v s s' ∈ antiBody m G a ↔
      ((a < u ∧ u < lastCoord p ∧ a < v ∧ v < lastCoord p ∧ u ≤ v ∧
        snocPt (snocPt (init p) u) s ∈ G ∧ snocPt (snocPt (init p) v) s' ∈ G) →
        s' ≤ s) := by
  simp only [antiBody, mem_union, mem_compl_iff, mem_inter_iff, mem_ofPred_eq, pHyp, pU, pV, pUV,
    pGus, pGvs', pConclA, coordMap_dGus_mnest4, coordMap_dGvs'_mnest4,
    mnest4_dU, mnest4_dV, mnest4_dS, mnest4_dS', mnest4_dR, lastCoord_eq_apply, and_assoc, not_lt]
  tauto


/-! ## 7. Definability and the quantifier tower for monotonicity -/

theorem definable_pU {m : ℕ} {a : ℝ} : S.Definable (ML m) (pU m a) :=
  lemma_3_1_i_proof S (definable_lt_coord_const (S := S) a _) (definable_coordLt S _ _)

theorem definable_pV {m : ℕ} {a : ℝ} : S.Definable (ML m) (pV m a) :=
  lemma_3_1_i_proof S (definable_lt_coord_const (S := S) a _) (definable_coordLt S _ _)

theorem definable_pUV {m : ℕ} : S.Definable (ML m) (pUV m) := definable_coordLe S _ _

theorem definable_pGus {m : ℕ} {G : Set (Space (m + 2))} (hG : S.Definable (m + 2) G) :
    S.Definable (ML m) (pGus m G) := definable_coordMap_preimage S _ hG

theorem definable_pGvs' {m : ℕ} {G : Set (Space (m + 2))} (hG : S.Definable (m + 2) G) :
    S.Definable (ML m) (pGvs' m G) := definable_coordMap_preimage S _ hG

theorem definable_pConclM {m : ℕ} : S.Definable (ML m) (pConclM m) :=
  S.definable_compl (ML m) (definable_coordLt S _ _)

theorem definable_pConclA {m : ℕ} : S.Definable (ML m) (pConclA m) :=
  S.definable_compl (ML m) (definable_coordLt S _ _)

theorem definable_pHyp {m : ℕ} {G : Set (Space (m + 2))} (hG : S.Definable (m + 2) G) (a : ℝ) :
    S.Definable (ML m) (pHyp m G a) :=
  lemma_3_1_i_proof S
    (lemma_3_1_i_proof S
      (lemma_3_1_i_proof S (lemma_3_1_i_proof S (definable_pU (S := S) (a := a))
        (definable_pV (S := S) (a := a))) (definable_pUV (S := S)))
      (definable_pGus (S := S) hG))
    (definable_pGvs' (S := S) hG)

theorem definable_monoBody {m : ℕ} {G : Set (Space (m + 2))} (hG : S.Definable (m + 2) G)
    (a : ℝ) : S.Definable (ML m) (monoBody m G a) :=
  S.definable_union (ML m) (S.definable_compl (ML m) (definable_pHyp (S := S) hG a))
    (definable_pConclM (S := S))

theorem definable_antiBody {m : ℕ} {G : Set (Space (m + 2))} (hG : S.Definable (m + 2) G)
    (a : ℝ) : S.Definable (ML m) (antiBody m G a) :=
  S.definable_union (ML m) (S.definable_compl (ML m) (definable_pHyp (S := S) hG a))
    (definable_pConclA (S := S))

section TowerM
variable (m : ℕ) (G : Set (Space (m + 2))) (a : ℝ) (X : Set (Space (ML m)))

def tM1 : Set (Space (ML4 m)) := {u | ∀ z : Space 1, pair u z ∈ ((pHyp m G a)ᶜ ∪ X)}
def tM2 : Set (Space (ML3 m)) := {u | ∀ z : Space 1, pair u z ∈ tM1 m G a X}
def tM3 : Set (Space (ML2 m)) := {u | ∀ z : Space 1, pair u z ∈ tM2 m G a X}
def tM4 : Set (Space (CL1 m)) := {u | ∀ z : Space 1, pair u z ∈ tM3 m G a X}

theorem mem_tM1 {u : Space (ML4 m)} :
    u ∈ tM1 m G a X ↔ ∀ t : ℝ, snocPt u t ∈ ((pHyp m G a)ᶜ ∪ X) := by
  simp only [tM1, mem_ofPred_eq, pair_space1_eq_snocPt]
  exact forall_space1 (P := fun t => snocPt u t ∈ ((pHyp m G a)ᶜ ∪ X))

theorem mem_tM2 {u : Space (ML3 m)} :
    u ∈ tM2 m G a X ↔ ∀ t : ℝ, snocPt u t ∈ tM1 m G a X := by
  simp only [tM2, mem_ofPred_eq, pair_space1_eq_snocPt]
  exact forall_space1 (P := fun t => snocPt u t ∈ tM1 m G a X)

theorem mem_tM3 {u : Space (ML2 m)} :
    u ∈ tM3 m G a X ↔ ∀ t : ℝ, snocPt u t ∈ tM2 m G a X := by
  simp only [tM3, mem_ofPred_eq, pair_space1_eq_snocPt]
  exact forall_space1 (P := fun t => snocPt u t ∈ tM2 m G a X)

theorem mem_tM4 {u : Space (CL1 m)} :
    u ∈ tM4 m G a X ↔ ∀ t : ℝ, snocPt u t ∈ tM3 m G a X := by
  simp only [tM4, mem_ofPred_eq, pair_space1_eq_snocPt]
  exact forall_space1 (P := fun t => snocPt u t ∈ tM3 m G a X)

theorem mem_tM4_iff {p : Space (CL1 m)} :
    p ∈ tM4 m G a X ↔ ∀ u : ℝ, ∀ v : ℝ, ∀ s : ℝ, ∀ s' : ℝ,
      mnest4 p u v s s' ∈ ((pHyp m G a)ᶜ ∪ X) := by
  rw [mem_tM4]
  have hchain : (∀ t : ℝ, snocPt p t ∈ tM3 m G a X) ↔
      (∀ u : ℝ, ∀ v : ℝ, ∀ s : ℝ, ∀ s' : ℝ,
        mnest4 p u v s s' ∈ ((pHyp m G a)ᶜ ∪ X)) := by
    simp only [mem_tM3, mem_tM2, mem_tM1]
    exact Iff.rfl
  rw [hchain]

end TowerM

theorem definable_tM1 {m : ℕ} {G : Set (Space (m + 2))} (hG : S.Definable (m + 2) G) (a : ℝ)
    {X : Set (Space (ML m))} (hX : S.Definable (ML m) X) :
    S.Definable (ML4 m) (tM1 m G a X) :=
  definable_forallBlock S 1
    (S.definable_union (ML m) (S.definable_compl (ML m) (definable_pHyp (S := S) hG a)) hX)

theorem definable_tM2 {m : ℕ} {G : Set (Space (m + 2))} (hG : S.Definable (m + 2) G) (a : ℝ)
    {X : Set (Space (ML m))} (hX : S.Definable (ML m) X) :
    S.Definable (ML3 m) (tM2 m G a X) :=
  definable_forallBlock S 1 (definable_tM1 (S := S) hG a hX)

theorem definable_tM3 {m : ℕ} {G : Set (Space (m + 2))} (hG : S.Definable (m + 2) G) (a : ℝ)
    {X : Set (Space (ML m))} (hX : S.Definable (ML m) X) :
    S.Definable (ML2 m) (tM3 m G a X) :=
  definable_forallBlock S 1 (definable_tM2 (S := S) hG a hX)

theorem definable_tM4 {m : ℕ} {G : Set (Space (m + 2))} (hG : S.Definable (m + 2) G) (a : ℝ)
    {X : Set (Space (ML m))} (hX : S.Definable (ML m) X) :
    S.Definable (CL1 m) (tM4 m G a X) :=
  definable_forallBlock S 1 (definable_tM3 (S := S) hG a hX)

/-- The monotonicity set: `{(x,r) | t ↦ f(x,t)` is monotone on `(a,r)}`. -/
def monoSet (m : ℕ) (G : Set (Space (m + 2))) (a : ℝ) : Set (Space (CL1 m)) :=
  tM4 m G a (pConclM m)

/-- The antitonicity set: `{(x,r) | t ↦ f(x,t)` is antitone on `(a,r)}`. -/
def antiSet (m : ℕ) (G : Set (Space (m + 2))) (a : ℝ) : Set (Space (CL1 m)) :=
  tM4 m G a (pConclA m)

theorem definable_monoSet {m : ℕ} {G : Set (Space (m + 2))} (hG : S.Definable (m + 2) G)
    (a : ℝ) : S.Definable (CL1 m) (monoSet m G a) :=
  definable_tM4 (S := S) hG a (definable_pConclM (S := S))

theorem definable_antiSet {m : ℕ} {G : Set (Space (m + 2))} (hG : S.Definable (m + 2) G)
    (a : ℝ) : S.Definable (CL1 m) (antiSet m G a) :=
  definable_tM4 (S := S) hG a (definable_pConclA (S := S))

theorem mem_monoSet_iff {m : ℕ} {G : Set (Space (m + 2))} {a : ℝ} {p : Space (CL1 m)} :
    p ∈ monoSet m G a ↔
      ∀ u : ℝ, ∀ v : ℝ, ∀ s : ℝ, ∀ s' : ℝ,
        ((a < u ∧ u < lastCoord p ∧ a < v ∧ v < lastCoord p ∧ u ≤ v ∧
          snocPt (snocPt (init p) u) s ∈ G ∧ snocPt (snocPt (init p) v) s' ∈ G) → s ≤ s') := by
  rw [monoSet, mem_tM4_iff]
  simp only [mem_union, mem_compl_iff, mem_inter_iff, mem_ofPred_eq, pHyp, pU, pV, pUV,
    pGus, pGvs', pConclM, coordMap_dGus_mnest4, coordMap_dGvs'_mnest4,
    mnest4_dU, mnest4_dV, mnest4_dS, mnest4_dS', mnest4_dR, lastCoord_eq_apply, and_assoc,
    not_lt, imp_iff_not_or]

theorem mem_antiSet_iff {m : ℕ} {G : Set (Space (m + 2))} {a : ℝ} {p : Space (CL1 m)} :
    p ∈ antiSet m G a ↔
      ∀ u : ℝ, ∀ v : ℝ, ∀ s : ℝ, ∀ s' : ℝ,
        ((a < u ∧ u < lastCoord p ∧ a < v ∧ v < lastCoord p ∧ u ≤ v ∧
          snocPt (snocPt (init p) u) s ∈ G ∧ snocPt (snocPt (init p) v) s' ∈ G) → s' ≤ s) := by
  rw [antiSet, mem_tM4_iff]
  simp only [mem_union, mem_compl_iff, mem_inter_iff, mem_ofPred_eq, pHyp, pU, pV, pUV,
    pGus, pGvs', pConclA, coordMap_dGus_mnest4, coordMap_dGvs'_mnest4,
    mnest4_dU, mnest4_dV, mnest4_dS, mnest4_dS', mnest4_dR, lastCoord_eq_apply, and_assoc,
    not_lt, imp_iff_not_or]


/-! ## 8. The graph of `f` over the slab, and from continuity to the sets -/

/-- The graph of `f` over `U × (a,b)`, as a subset of `Space (m+2)`. -/
def graphOver (m : ℕ) (U : Set (Space m)) (a b : ℝ) (f : Space (m + 1) → ℝ) :
    Set (Space ((m + 1) + 1)) :=
  {p | init p ∈ slab U (Ioo a b) ∧ f (init p) = lastCoord p}

theorem mem_graphOver {m : ℕ} {U : Set (Space m)} {a b : ℝ} {f : Space (m + 1) → ℝ}
    {p : Space ((m + 1) + 1)} :
    p ∈ graphOver m U a b f ↔ init p ∈ slab U (Ioo a b) ∧ f (init p) = lastCoord p := Iff.rfl

theorem mem_graphOver_snocPt {m : ℕ} {U : Set (Space m)} {a b : ℝ}
    {f : Space (m + 1) → ℝ} {x : Space m} {t s : ℝ} :
    snocPt (snocPt x t) s ∈ graphOver m U a b f ↔ (x ∈ U ∧ t ∈ Ioo a b) ∧ f (snocPt x t) = s := by
  rw [mem_graphOver, init_snocPt, lastCoord_snocPt, slab]
  simp [slab, and_assoc]

/-- `ContinuousOn` of `realFun f` gives `ContinuousOn f` on the corresponding set of `Space 1`. -/
theorem continuousOn_of_continuousOn_realFun {f : Space 1 → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (h : ContinuousOn (realFun f) s) :
    ContinuousOn f {u : Space 1 | u 0 ∈ s} := by
  intro x hx
  exact (continuousAt_of_continuousAt_realFun
    ((h (x 0) hx).continuousAt (hs.mem_nhds hx))).continuousWithinAt

/-- `MonotoneOn (realFun f) s` gives `MonotoneOn f` on the corresponding set. -/
theorem monotoneOn_of_monotoneOn_realFun {f : Space 1 → ℝ} {s : Set ℝ}
    (h : MonotoneOn (realFun f) s) : MonotoneOn f {u : Space 1 | u 0 ∈ s} := by
  intro x hx y hy hxy
  have := h hx hy (hxy 0)
  simpa [realFun, spaceOne_const] using this

theorem antitoneOn_of_antitoneOn_realFun {f : Space 1 → ℝ} {s : Set ℝ}
    (h : AntitoneOn (realFun f) s) : AntitoneOn f {u : Space 1 | u 0 ∈ s} := by
  intro x hx y hy hxy
  have := h hx hy (hxy 0)
  simpa [realFun, spaceOne_const] using this

/-- **Continuity gives membership in `contSet`.** -/
theorem mem_contSet_of_continuousOn {m : ℕ} {U : Set (Space m)} {a b : ℝ}
    {f : Space (m + 1) → ℝ} {p : Space (m + 1)} (hpU : init p ∈ U)
    (hpr : lastCoord p ∈ Ioc a b)
    (hcont : ContinuousOn (fun t : ℝ => f (snocPt (init p) t)) (Ioo a (lastCoord p))) :
    p ∈ contSet m (graphOver m U a b f) a := by
  rw [mem_contSet_iff]
  intro t e
  by_cases ht : (a < t ∧ t < lastCoord p) ∧ 0 < e
  · obtain ⟨⟨hat, htr⟩, hepos⟩ := ht
    have htI : t ∈ Ioo a (lastCoord p) := ⟨hat, htr⟩
    have htIb : t ∈ Ioo a b := ⟨hat, htr.trans_le hpr.2⟩
    have htcont : ContinuousAt (fun t : ℝ => f (snocPt (init p) t)) t :=
      (hcont t htI).continuousAt (isOpen_Ioo.mem_nhds htI)
    obtain ⟨d, hd, hdprop⟩ := Metric.continuousWithinAt_iff.mp
      htcont.continuousWithinAt e hepos
    refine ⟨d, ?_⟩
    intro t' s s' hA hB
    refine ⟨hd, ?_⟩
    rintro ⟨ht'A, ht'r, hGs, hGs', hdist⟩
    obtain ⟨⟨hxU, ht'Ib⟩, hfs⟩ := mem_graphOver_snocPt.mp hGs
    obtain ⟨⟨-, ht''Ib⟩, hfs'⟩ := mem_graphOver_snocPt.mp hGs'
    have ht'I : t' ∈ Ioo a (lastCoord p) := ⟨ht'A, ht'r⟩
    have hdist' : dist t' t < d := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hdist.2], by linarith [hdist.1]⟩
    have := hdprop (x := t') ht'I hdist'
    rw [Real.dist_eq, abs_lt] at this
    constructor <;> linarith [this.1, this.2]
  · refine ⟨1, ?_⟩
    intro t' s s' hA hB
    exact absurd ⟨hA, hB⟩ ht

/-- **Monotonicity gives membership in `monoSet`.** -/
theorem mem_monoSet_of_monotoneOn {m : ℕ} {U : Set (Space m)} {a b : ℝ}
    {f : Space (m + 1) → ℝ} {p : Space (m + 1)}
    (hmono : MonotoneOn (fun t : ℝ => f (snocPt (init p) t)) (Ioo a (lastCoord p))) :
    p ∈ monoSet m (graphOver m U a b f) a := by
  rw [mem_monoSet_iff]
  intro u v s s' h
  obtain ⟨huA, hur, hvA, hvr, huv, hGs, hGs'⟩ := h
  obtain ⟨⟨-, -⟩, hfs⟩ := mem_graphOver_snocPt.mp hGs
  obtain ⟨⟨-, -⟩, hfs'⟩ := mem_graphOver_snocPt.mp hGs'
  have := hmono ⟨huA, hur⟩ ⟨hvA, hvr⟩ huv
  linarith

/-- **Antitonicity gives membership in `antiSet`.** -/
theorem mem_antiSet_of_antitoneOn {m : ℕ} {U : Set (Space m)} {a b : ℝ}
    {f : Space (m + 1) → ℝ} {p : Space (m + 1)}
    (hanti : AntitoneOn (fun t : ℝ => f (snocPt (init p) t)) (Ioo a (lastCoord p))) :
    p ∈ antiSet m (graphOver m U a b f) a := by
  rw [mem_antiSet_iff]
  intro u v s s' h
  obtain ⟨huA, hur, hvA, hvr, huv, hGs, hGs'⟩ := h
  obtain ⟨⟨-, -⟩, hfs⟩ := mem_graphOver_snocPt.mp hGs
  obtain ⟨⟨-, -⟩, hfs'⟩ := mem_graphOver_snocPt.mp hGs'
  have := hanti ⟨huA, hur⟩ ⟨hvA, hvr⟩ huv
  linarith


/-- **Membership in `contSet` gives continuity of the section.** -/
theorem continuousOn_of_mem_contSet {m : ℕ} {U : Set (Space m)} {a b : ℝ}
    {f : Space (m + 1) → ℝ} {p : Space (m + 1)} (hpU : init p ∈ U)
    (hpr : lastCoord p ∈ Ioc a b)
    (hp : p ∈ contSet m (graphOver m U a b f) a) :
    ContinuousOn (fun t : ℝ => f (snocPt (init p) t)) (Ioo a (lastCoord p)) := by
  rw [mem_contSet_iff] at hp
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro e he
  obtain ⟨d, hprop⟩ := hp t e
  have hAt : a < t ∧ t < lastCoord p := ⟨ht.1, ht.2⟩
  have hd : 0 < d := (hprop t (f (snocPt (init p) t)) (f (snocPt (init p) t)) hAt he).1
  refine ⟨d, hd, ?_⟩
  intro t' ht' hdist
  have hAB := (hprop t' (f (snocPt (init p) t)) (f (snocPt (init p) t')) hAt he).2
  have hgt : snocPt (snocPt (init p) t) (f (snocPt (init p) t)) ∈ graphOver m U a b f :=
    mem_graphOver_snocPt.mpr ⟨⟨hpU, ⟨ht.1, ht.2.trans_le hpr.2⟩⟩, rfl⟩
  have hgt' : snocPt (snocPt (init p) t') (f (snocPt (init p) t')) ∈ graphOver m U a b f :=
    mem_graphOver_snocPt.mpr ⟨⟨hpU, ⟨ht'.1, ht'.2.trans_le hpr.2⟩⟩, rfl⟩
  have hdist' : t' - t < d ∧ t - t' < d := by
    rw [Real.dist_eq, abs_lt] at hdist
    exact ⟨by linarith [hdist.1], by linarith [hdist.2]⟩
  have hconcl := hAB ⟨ht'.1, ht'.2, hgt, hgt', hdist'⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hconcl.1, hconcl.2]

/-- **Membership in `monoSet` gives monotonicity of the section.** -/
theorem monotoneOn_of_mem_monoSet {m : ℕ} {U : Set (Space m)} {a b : ℝ}
    {f : Space (m + 1) → ℝ} {p : Space (m + 1)} (hpU : init p ∈ U)
    (hpr : lastCoord p ∈ Ioc a b) (hp : p ∈ monoSet m (graphOver m U a b f) a) :
    MonotoneOn (fun t : ℝ => f (snocPt (init p) t)) (Ioo a (lastCoord p)) := by
  rw [mem_monoSet_iff] at hp
  intro u hu v hv huv
  have hAB := hp u v (f (snocPt (init p) u)) (f (snocPt (init p) v))
  exact hAB ⟨hu.1, hu.2, hv.1, hv.2, huv,
    mem_graphOver_snocPt.mpr ⟨⟨hpU, ⟨hu.1, hu.2.trans_le hpr.2⟩⟩, rfl⟩,
    mem_graphOver_snocPt.mpr ⟨⟨hpU, ⟨hv.1, hv.2.trans_le hpr.2⟩⟩, rfl⟩⟩

/-- **Membership in `antiSet` gives antitonicity of the section.** -/
theorem antitoneOn_of_mem_antiSet {m : ℕ} {U : Set (Space m)} {a b : ℝ}
    {f : Space (m + 1) → ℝ} {p : Space (m + 1)} (hpU : init p ∈ U)
    (hpr : lastCoord p ∈ Ioc a b) (hp : p ∈ antiSet m (graphOver m U a b f) a) :
    AntitoneOn (fun t : ℝ => f (snocPt (init p) t)) (Ioo a (lastCoord p)) := by
  rw [mem_antiSet_iff] at hp
  intro u hu v hv huv
  have hAB := hp u v (f (snocPt (init p) u)) (f (snocPt (init p) v))
  exact hAB ⟨hu.1, hu.2, hv.1, hv.2, huv,
    mem_graphOver_snocPt.mpr ⟨⟨hpU, ⟨hu.1, hu.2.trans_le hpr.2⟩⟩, rfl⟩,
    mem_graphOver_snocPt.mpr ⟨⟨hpU, ⟨hv.1, hv.2.trans_le hpr.2⟩⟩, rfl⟩⟩


/-- **The pointwise characterisation of the supremal graph**, which is what lets the
definability be used only over the base set `U` where the fibre is known to be nonempty and
bounded above. -/
theorem mem_supGraph_iff {m : ℕ} {A : Set (Space (m + 1))} {p : Space (m + 1)}
    (hne : (rfibVC A (init p)).Nonempty) (hbdd : BddAbove (rfibVC A (init p))) :
    lastCoord p = sSup (rfibVC A (init p)) ↔ p ∈ ubSet A ∧ p ∉ smallSet A := by
  have hlub : IsLUB (rfibVC A (init p)) (sSup (rfibVC A (init p))) := isLUB_csSup hne hbdd
  constructor
  · intro h
    have hIsLub : IsLUB (rfibVC A (init p)) (lastCoord p) := by rw [h]; exact hlub
    refine ⟨?_, ?_⟩
    · simp only [mem_ubSet_iff]
      intro t ht
      exact mem_upperBounds.1 hIsLub.1 t ht
    · rw [mem_smallSet_iff]
      rintro ⟨t, ht, htl⟩
      simp only [mem_ubSet_iff, init_snocPt, lastCoord_snocPt] at ht
      have hle := hIsLub.2 (mem_upperBounds.2 fun s hs => ht s hs)
      linarith
  · intro h
    obtain ⟨hup, hmin⟩ := h
    rw [mem_smallSet_iff] at hmin
    simp only [mem_ubSet_iff] at hup
    have hIsLub : IsLUB (rfibVC A (init p)) (lastCoord p) := by
      refine ⟨?_, ?_⟩
      · rw [mem_upperBounds]
        intro t ht
        exact hup t ht
      · intro r hr
        by_contra hlt
        rw [not_le] at hlt
        apply hmin
        refine ⟨r, ?_, hlt⟩
        simp only [mem_ubSet_iff, init_snocPt, lastCoord_snocPt]
        intro t ht
        exact mem_upperBounds.1 hr t ht
    exact (hlub.unique hIsLub).symm

/-- The supremal graph is definable **over a definable base set** on which the fibres are known
to be nonempty and bounded above. -/
theorem DRealOn.rfib_sSup_on {m : ℕ} {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A)
    {U : Set (Space m)} (hU : S.Definable m U)
    (hne : ∀ x ∈ U, (rfibVC A x).Nonempty) (hbdd : ∀ x ∈ U, BddAbove (rfibVC A x)) :
    DRealOn S m U (fun x => sSup (rfibVC A x)) := by
  have hub := definable_ubSet (S := S) hA
  have hsm := definable_smallSet (S := S) hA
  have h1 : S.Definable (m + 1) {p : Space (m + 1) | init p ∈ U} := S.definable_cons m hU
  have h2 : S.Definable (m + 1) (ubSet A ∩ (smallSet A)ᶜ) :=
    lemma_3_1_i_proof S hub (S.definable_compl (m + 1) hsm)
  have h := lemma_3_1_i_proof S h1 h2
  have hset : ({p : Space (m + 1) | init p ∈ U} ∩ (ubSet A ∩ (smallSet A)ᶜ))
      = {p : Space (m + 1) | init p ∈ U ∧ sSup (rfibVC A (init p)) = lastCoord p} := by
    ext p
    simp only [mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hpU, hup, hsm'⟩
      exact ⟨hpU, ((mem_supGraph_iff (hne (init p) hpU) (hbdd (init p) hpU)).mpr ⟨hup, hsm'⟩).symm⟩
    · rintro ⟨hpU, hval⟩
      have := (mem_supGraph_iff (hne (init p) hpU) (hbdd (init p) hpU)).mp hval.symm
      exact ⟨hpU, this⟩
  rwa [hset] at h

/-! ## 9. The candidate set and the endpoint -/

section Candidates

variable {m : ℕ}

/-- The candidate set of heights: `r ∈ (a,b]` such that the vertical section is continuous and
monotone on `(a,r)`. -/
def Candidates (U : Set (Space m)) (a b : ℝ) (f : Space (m + 1) → ℝ) : Set (Space (m + 1)) :=
  {p | init p ∈ U ∧ lastCoord p ∈ Ioc a b ∧ p ∈ contSet m (graphOver m U a b f) a ∧
    (p ∈ monoSet m (graphOver m U a b f) a ∨ p ∈ antiSet m (graphOver m U a b f) a)}

theorem definable_Ioc_one {c d : ℝ} : S.Definable 1 {t : Space 1 | t 0 ∈ Ioc c d} := by
  have h1 : S.Definable 1 {t : Space 1 | c < t 0} := definable_lt_coord_const (S := S) c 0
  have h2 : S.Definable 1 {t : Space 1 | ¬(d < t 0)} :=
    S.definable_compl 1 (definable_lt_coord_const (S := S) d 0)
  have h := lemma_3_1_i_proof S h1 h2
  convert h using 2
  ext t; simp [Ioc]

theorem definable_Candidates {U : Set (Space m)} {a b : ℝ} {f : Space (m + 1) → ℝ}
    (hU : S.Definable m U) (hf : DRealOn S (m + 1) (slab U (Ioo a b)) f) :
    S.Definable (m + 1) (Candidates U a b f) := by
  have h1 : S.Definable (m + 1) {p : Space (m + 1) | init p ∈ U} := S.definable_cons m hU
  have h2 : S.Definable (m + 1) (slab U (Ioc a b)) :=
    slab_definable (S := S) hU (definable_Ioc_one (S := S))
  have h3 : S.Definable (m + 1) (contSet m (graphOver m U a b f) a) :=
    definable_contSet (S := S) hf a
  have h4 : S.Definable (m + 1) (monoSet m (graphOver m U a b f) a) :=
    definable_monoSet (S := S) hf a
  have h5 : S.Definable (m + 1) (antiSet m (graphOver m U a b f) a) :=
    definable_antiSet (S := S) hf a
  have h6 : S.Definable (m + 1) ((monoSet m (graphOver m U a b f) a) ∪
      (antiSet m (graphOver m U a b f) a)) := S.definable_union (m + 1) h4 h5
  have h7 : S.Definable (m + 1) (({p : Space (m + 1) | init p ∈ U} ∩ slab U (Ioc a b)) ∩
      contSet m (graphOver m U a b f) a) :=
    lemma_3_1_i_proof S (lemma_3_1_i_proof S h1 h2) h3
  have h8 := lemma_3_1_i_proof S h7 h6
  convert h8 using 2
  ext p
  simp only [mem_inter_iff, mem_union, mem_ofPred_eq, Candidates, slab]
  tauto

end Candidates

/-! ## 10. Nonemptiness of the candidate set -/

section Nonempty

variable {m : ℕ} {U : Set (Space m)} {a b : ℝ} {f : Space (m + 1) → ℝ}

theorem slice_mem_slab {x : Space m} {t : ℝ} (hx : x ∈ U) :
    snocPt x t ∈ slab U (Ioo a b) ↔ t ∈ Ioo a b := by
  simp [slab, hx]

theorem realFun_extendReal_slice {x : Space m} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Ioo a b) :
    realFun (extendReal {u : Space 1 | snocPt x (u 0) ∈ slab U (Ioo a b)}
      (fun u : Space 1 => f (snocPt x (u 0)))) t = f (snocPt x t) := by
  have hJt : (fun _ : Fin 1 => t) ∈
      {u : Space 1 | snocPt x (u 0) ∈ slab U (Ioo a b)} := by
    simp only [mem_ofPred_eq]
    rw [slice_mem_slab hx]
    exact ht
  rw [realFun, extendReal_of_mem hJt]

/-- **The candidate set is nonempty**: van den Dries' monotonicity theorem for the vertical
section gives a first height up to which it is continuous and monotone. -/
theorem exists_mem_Candidates (hU : S.Definable m U) (hab : a < b)
    (hf : DRealOn S (m + 1) (slab U (Ioo a b)) f) {x : Space m} (hx : x ∈ U) :
    ∃ r : ℝ, snocPt x r ∈ Candidates U a b f := by
  classical
  set J : Set (Space 1) := {u : Space 1 | snocPt x (u 0) ∈ slab U (Ioo a b)} with hJdef
  set g : Space 1 → ℝ := fun u => f (snocPt x (u 0)) with hgdef
  have hslice : DRealOn S 1 J g := DRealOn.slice hf x
  have hJ : S.Definable 1 J := definable_of_DRealOn hslice
  have hgraph : S.Definable 2 (graphOn (extendReal J g)) :=
    definable_graphOn_extendReal (S := S) hJ hslice
  have hgrF : S.Definable 2 (graphF (realFun (extendReal J g))) := by
    rw [graphF_realFun_eq_graphOn]; exact hgraph
  obtain ⟨F, hFsub, hFprop⟩ := exists_breakpoints S hgrF hab
  set r : ℝ := if h : F.Nonempty then F.min' h else b with hrdef
  have har : a < r := by
    by_cases h : F.Nonempty
    · rw [hrdef, dif_pos h]
      exact (hFsub _ (F.min'_mem h)).1
    · rw [hrdef, dif_neg h]; exact hab
  have hrb : r ≤ b := by
    by_cases h : F.Nonempty
    · rw [hrdef, dif_pos h]
      exact le_of_lt (hFsub _ (F.min'_mem h)).2
    · rw [hrdef, dif_neg h]
  have havoid : ∀ z ∈ F, ¬(a < z ∧ z < r) := by
    intro z hz hcon
    by_cases h : F.Nonempty
    · rw [hrdef, dif_pos h] at hcon
      have hmin : F.min' h ≤ z := F.min'_le z hz
      linarith [hcon.2]
    · exact h ⟨z, hz⟩
  obtain ⟨hcontF, hmonoF⟩ := hFprop a r (le_refl a) har hrb havoid
  -- transfer from the extension to the slice
  have hcont : ContinuousOn (fun t : ℝ => f (snocPt x t)) (Ioo a r) := by
    refine hcontF.congr (fun t ht => ?_)
    exact (realFun_extendReal_slice (a := a) (b := b) (f := f) hx ⟨ht.1, ht.2.trans_le hrb⟩).symm
  have hreg : ContinuousOn (fun t : ℝ => f (snocPt (init (snocPt x r)) t)) (Ioo a (lastCoord (snocPt x r))) := by
    rw [init_snocPt, lastCoord_snocPt]
    exact hcont
  refine ⟨r, ?_⟩
  have hmonoG : MonotoneOn (fun t : ℝ => f (snocPt x t)) (Ioo a r) ∨
      AntitoneOn (fun t : ℝ => f (snocPt x t)) (Ioo a r) := by
    have key : ∀ t ∈ Ioo a r, realFun (extendReal J g) t = f (snocPt x t) :=
      fun t ht => realFun_extendReal_slice (a := a) (b := b) (f := f) hx ⟨ht.1, ht.2.trans_le hrb⟩
    rcases hmonoF with hc | hs | hs
    · left
      intro u hu v hv huv
      show f (snocPt x u) ≤ f (snocPt x v)
      rw [← key u hu, ← key v hv]
      exact le_of_eq (hc u hu v hv)
    · left
      intro u hu v hv huv
      rcases lt_or_eq_of_le huv with hlt | heq
      · show f (snocPt x u) ≤ f (snocPt x v)
        rw [← key u hu, ← key v hv]
        exact le_of_lt (hs hu hv hlt)
      · rw [heq]
    · right
      intro u hu v hv huv
      rcases lt_or_eq_of_le huv with hlt | heq
      · show f (snocPt x v) ≤ f (snocPt x u)
        rw [← key u hu, ← key v hv]
        exact le_of_lt (hs hu hv hlt)
      · rw [heq]
  refine ⟨by simpa using hx, by simpa using ⟨har, hrb⟩,
    mem_contSet_of_continuousOn (p := snocPt x r) (by simpa using hx)
      (by simpa using ⟨har, hrb⟩) hreg, ?_⟩
  rcases hmonoG with h | h
  · left
    refine mem_monoSet_of_monotoneOn (p := snocPt x r) ?_
    simpa using h
  · right
    refine mem_antiSet_of_antitoneOn (p := snocPt x r) ?_
    simpa using h

end Nonempty


/-! ## 11. `HasVerticalEndpointsOC`, for every `m` -/

/-- **Definable vertical endpoints.**  For a real-valued definable map on `U × (a,b)` there is a
definable `e : ℝ^m → ℝ` with `a < e x ≤ b` such that every vertical section is continuous and
monotone on each initial interval `(a,c)`, `c < e x`.

This is `OMinStructure.HasVerticalEndpointsOC` of lean-OMIN (`Chapter2/OpenBoxContinuity.lean:122`);
their `chapter2WithSharedPrefixes` consumes it as
`exists_definableVerticalEndpoint`.  Here the endpoint is the supremum of the definable candidate
set `Candidates`, whose nonemptiness is van den Dries 3.1.2 for the one-variable slice. -/
theorem hasVerticalEndpoints (S : OMinStructure) (m : ℕ) : HasVerticalEndpointsOC S m := by
  intro U a b f hU hab hf
  have hne : ∀ x ∈ U, (rfibVC (Candidates U a b f) x).Nonempty := by
    intro x hx
    obtain ⟨r, hr⟩ := exists_mem_Candidates (S := S) (a := a) (b := b) (f := f) hU hab hf hx
    exact ⟨r, hr⟩
  have hbdd : ∀ x ∈ U, BddAbove (rfibVC (Candidates U a b f) x) := by
    intro x hx
    refine ⟨b, ?_⟩
    rintro t ht
    simpa using ht.2.1.2
  have hdef : S.Definable (m + 1) (Candidates U a b f) := definable_Candidates (S := S) hU hf
  refine ⟨fun x => sSup (rfibVC (Candidates U a b f) x),
    DRealOn.rfib_sSup_on (S := S) hdef hU hne hbdd, ?_⟩
  intro x hx
  obtain ⟨r₀, hr₀⟩ := hne x hx
  have hane : (rfibVC (Candidates U a b f) x).Nonempty := ⟨r₀, hr₀⟩
  refine ⟨?_, ?_, ?_⟩
  · have h1 : r₀ ≤ sSup (rfibVC (Candidates U a b f) x) := le_csSup (hbdd x hx) hr₀
    have h2 : a < r₀ := by simpa using hr₀.2.1.1
    linarith
  · exact csSup_le hane (fun t ht => by simpa using ht.2.1.2)
  · intro c hc
    obtain ⟨v, hv, hcv⟩ := exists_lt_of_lt_csSup hane hc.2
    have hcontv : ContinuousOn (fun t : ℝ => f (snocPt x t)) (Ioo a v) := by
      simpa using continuousOn_of_mem_contSet (p := snocPt x v) hv.1 hv.2.1 hv.2.2.1
    have hmonov : MonotoneOn (fun t : ℝ => f (snocPt x t)) (Ioo a v) ∨
        AntitoneOn (fun t : ℝ => f (snocPt x t)) (Ioo a v) := by
      rcases hv.2.2.2 with h | h
      · exact Or.inl (by simpa using monotoneOn_of_mem_monoSet (p := snocPt x v) hv.1 hv.2.1 h)
      · exact Or.inr (by simpa using antitoneOn_of_mem_antiSet (p := snocPt x v) hv.1 hv.2.1 h)
    have hsub : Ioo a c ⊆ Ioo a v := Ioo_subset_Ioo_right hcv.le
    exact ⟨hcontv.mono hsub, hmonov.imp (fun h => h.mono hsub) (fun h => h.mono hsub)⟩

end
end CountingOMinimal

/-! ## 12. Axiom audit -/

#print axioms CountingOMinimal.mem_contBody
#print axioms CountingOMinimal.definable_contBody
#print axioms CountingOMinimal.mem_contSet_iff
#print axioms CountingOMinimal.definable_contSet
#print axioms CountingOMinimal.mem_monoSet_iff
#print axioms CountingOMinimal.mem_antiSet_iff
#print axioms CountingOMinimal.definable_monoSet
#print axioms CountingOMinimal.definable_antiSet
#print axioms CountingOMinimal.mem_contSet_of_continuousOn
#print axioms CountingOMinimal.continuousOn_of_mem_contSet
#print axioms CountingOMinimal.mem_monoSet_of_monotoneOn
#print axioms CountingOMinimal.monotoneOn_of_mem_monoSet
#print axioms CountingOMinimal.definable_Candidates
#print axioms CountingOMinimal.exists_mem_Candidates
#print axioms CountingOMinimal.hasVerticalEndpoints
