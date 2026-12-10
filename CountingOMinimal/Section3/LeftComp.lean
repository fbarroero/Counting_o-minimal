/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# The fibre-wise leftmost component of a definable family of subsets of the line

For a definable family `Z ⊆ ℝ^{m+1}` (points `(a, t)`, fibre `Z_a ⊆ ℝ`), this file defines the
family of *leftmost components*

  `{(a, y) : y lies in the leftmost component of Z_a}`

and proves it definable, together with its characteristic first-order formula

  `y ∈ leftmost(Z_a) ↔ (a,y) ∈ Z ∧ ∀ z w, (a,z) ∈ Z → z < y → z < w → w < y → (a,w) ∈ Z`.

This is the definability ingredient of definable choice (the paper's Proposition 3.14) in the
one-dimensional fibre case: a section of `Z` can be built from the leftmost component (a
definable interval), while the infimum/supremum of the *whole* fibre are not enough — for
`Z_a = (0,1) ∪ (2,3)` the midpoint of `(inf, sup)` is not in the fibre.

Everything is first-order expressibility: no o-minimality, no monotonicity, no choice.
-/
import CountingOMinimal.Section3.Elementary

open Set Function
namespace CountingOMinimal
noncomputable section

variable (S : OMinStructure)

/-- `coordMap` of an appended index map is the pair of the two `coordMap`s. -/
theorem coordMap_finAppend {m n N : ℕ} (e1 : Fin m → Fin N) (e2 : Fin n → Fin N)
    (q : Space N) : coordMap (Fin.append e1 e2) q = pair (coordMap e1 q) (coordMap e2 q) := by
  funext i
  refine Fin.addCases (motive := fun i => coordMap (Fin.append e1 e2) q i
    = pair (coordMap e1 q) (coordMap e2 q) i) (fun l => ?_) (fun r => ?_) i
  · simp [coordMap, pair]
  · simp [coordMap, pair]

/-! ## 1. Index calculus for the four-variable formula

The formula `∃ z w, (a,z) ∈ Z ∧ z < y ∧ z < w ∧ w < y ∧ (a,w) ∉ Z` lives in
`ℝ^{(m+1)+2}`, written as the nest `pair (pair a ε) v` with `v : Space 2` the `(z,w)` block. -/

/-- The `i`-th coordinate of `a` inside `ℝ^{(m+1)+2}`. -/
def cIdxA (m : ℕ) (i : Fin m) : Fin ((m + 1) + 2) := Fin.castAdd 2 (Fin.castAdd 1 i)

/-- The coordinate `y` inside `ℝ^{(m+1)+2}`. -/
def cIdxY (m : ℕ) : Fin ((m + 1) + 2) := Fin.castAdd 2 (Fin.natAdd m (0 : Fin 1))

/-- The coordinate `z` inside `ℝ^{(m+1)+2}` (first coordinate of the `(z,w)` block). -/
def cIdxZ (m : ℕ) : Fin ((m + 1) + 2) := Fin.natAdd (m + 1) (0 : Fin 2)

/-- The coordinate `w` inside `ℝ^{(m+1)+2}` (second coordinate of the `(z,w)` block). -/
def cIdxW (m : ℕ) : Fin ((m + 1) + 2) := Fin.natAdd (m + 1) (1 : Fin 2)

/-- `z` as a one-coordinate block inside `ℝ^{(m+1)+2}`. -/
def cIdxZ1 (m : ℕ) : Fin 1 → Fin ((m + 1) + 2) := fun _ => cIdxZ m

/-- `w` as a one-coordinate block inside `ℝ^{(m+1)+2}`. -/
def cIdxW1 (m : ℕ) : Fin 1 → Fin ((m + 1) + 2) := fun _ => cIdxW m

/-- The pair `(a, z)` inside `ℝ^{(m+1)+2}`. -/
def cIdxAZ (m : ℕ) : Fin (m + 1) → Fin ((m + 1) + 2) :=
  Fin.append (cIdxA m) (cIdxZ1 m)

/-- The pair `(a, w)` inside `ℝ^{(m+1)+2}`. -/
def cIdxAW (m : ℕ) : Fin (m + 1) → Fin ((m + 1) + 2) :=
  Fin.append (cIdxA m) (cIdxW1 m)

theorem cIdxA_val (m : ℕ) (i : Fin m) : (cIdxA m i : ℕ) = i.val := rfl
theorem cIdxY_val (m : ℕ) : (cIdxY m : ℕ) = m := rfl
theorem cIdxZ_val (m : ℕ) : (cIdxZ m : ℕ) = m + 1 := rfl
theorem cIdxW_val (m : ℕ) : (cIdxW m : ℕ) = m + 2 := rfl

/-- Coordinates of `(a, y, z, w)`. -/
theorem cpt_A {m : ℕ} (a : Space m) (y : ℝ) (v : Space 2) (i : Fin m) :
    pair (pair a (fun _ : Fin 1 => y)) v (cIdxA m i) = a i := by
  simp [cIdxA, pair]

theorem cpt_Y {m : ℕ} (a : Space m) (y : ℝ) (v : Space 2) :
    pair (pair a (fun _ : Fin 1 => y)) v (cIdxY m) = y := by
  simp [cIdxY, pair]

theorem cpt_Z {m : ℕ} (a : Space m) (y : ℝ) (v : Space 2) :
    pair (pair a (fun _ : Fin 1 => y)) v (cIdxZ m) = v 0 := by
  simp [cIdxZ, pair]

theorem cpt_W {m : ℕ} (a : Space m) (y : ℝ) (v : Space 2) :
    pair (pair a (fun _ : Fin 1 => y)) v (cIdxW m) = v 1 := by
  simp [cIdxW, pair]

/-- Reading the `a`-block of `ℝ^{(m+1)+2}`. -/
theorem cpt_coordA {m : ℕ} (q : Space ((m + 1) + 2)) :
    coordMap (cIdxA m) q = fun i => q (cIdxA m i) := rfl

/-! ## 2. The bad set: `z ∈ Z_a`, `z < w < y`, `w ∉ Z_a` -/

/-- `{(a,y,z,w) : (a,z) ∈ Z ∧ z < y ∧ z < w ∧ w < y ∧ (a,w) ∉ Z}`: the witnesses showing
that `y` is *not* in the leftmost component of `Z_a`. -/
def badSet {m : ℕ} (Z : Set (Space (m + 1))) : Set (Space ((m + 1) + 2)) :=
  {q | coordMap (cIdxAZ m) q ∈ Z ∧ q (cIdxZ m) < q (cIdxY m) ∧
       q (cIdxZ m) < q (cIdxW m) ∧ q (cIdxW m) < q (cIdxY m) ∧
       coordMap (cIdxAW m) q ∉ Z}

/-- Membership in `badSet` in the coordinates `(a, y, z, w)`. -/
theorem mem_badSet_iff {m : ℕ} {Z : Set (Space (m + 1))} {a : Space m} {y z w : ℝ} :
    pair (pair a (fun _ : Fin 1 => y)) (![z, w] : Space 2) ∈ badSet Z ↔
      pair a (fun _ : Fin 1 => z) ∈ Z ∧ z < y ∧ z < w ∧ w < y ∧
        pair a (fun _ : Fin 1 => w) ∉ Z := by
  have hAZ : coordMap (cIdxAZ m) (pair (pair a (fun _ : Fin 1 => y)) (![z, w] : Space 2))
      = pair a (fun _ : Fin 1 => z) := by
    rw [cIdxAZ, coordMap_finAppend]
    congr 1
    · funext i
      simp [cIdxA, coordMap, pair]
    · funext i
      simp [cIdxZ1, cIdxZ, coordMap, pair]
  have hAW : coordMap (cIdxAW m) (pair (pair a (fun _ : Fin 1 => y)) (![z, w] : Space 2))
      = pair a (fun _ : Fin 1 => w) := by
    rw [cIdxAW, coordMap_finAppend]
    congr 1
    · funext i
      simp [cIdxA, coordMap, pair]
    · funext i
      simp [cIdxW1, cIdxW, coordMap, pair]
  simp only [badSet, mem_ofPred_eq, hAZ, hAW, cpt_Y, cpt_Z, cpt_W]
  simp

/-- `badSet Z` is definable. -/
theorem definable_badSet {m : ℕ} {Z : Set (Space (m + 1))} (hZ : S.Definable (m + 1) Z) :
    S.Definable ((m + 1) + 2) (badSet Z) := by
  -- `(a,z) ∈ Z`
  have h1 : S.Definable ((m + 1) + 2) {q : Space ((m + 1) + 2) | coordMap (cIdxAZ m) q ∈ Z} :=
    definable_coordMap_preimage S (cIdxAZ m) hZ
  -- `(a,w) ∉ Z`
  have h5 : S.Definable ((m + 1) + 2) {q : Space ((m + 1) + 2) | coordMap (cIdxAW m) q ∉ Z} :=
    S.definable_compl ((m + 1) + 2) (definable_coordMap_preimage S (cIdxAW m) hZ)
  -- `z < y`
  have h2 : S.Definable ((m + 1) + 2) {q : Space ((m + 1) + 2) | q (cIdxZ m) < q (cIdxY m)} := by
    refine S.semialgebraic _ ?_
    have hp := IsSemialgebraic.lt (n := (m + 1) + 2)
      (MvPolynomial.X (cIdxZ m) - MvPolynomial.X (cIdxY m) :
        MvPolynomial (Fin ((m + 1) + 2)) ℝ)
    have hset : {q : Space ((m + 1) + 2) |
        MvPolynomial.eval q (MvPolynomial.X (cIdxZ m) - MvPolynomial.X (cIdxY m)) < 0}
        = {q : Space ((m + 1) + 2) | q (cIdxZ m) < q (cIdxY m)} := by
      ext q
      simp
    rwa [hset] at hp
  -- `z < w`
  have h3 : S.Definable ((m + 1) + 2) {q : Space ((m + 1) + 2) | q (cIdxZ m) < q (cIdxW m)} := by
    refine S.semialgebraic _ ?_
    have hp := IsSemialgebraic.lt (n := (m + 1) + 2)
      (MvPolynomial.X (cIdxZ m) - MvPolynomial.X (cIdxW m) :
        MvPolynomial (Fin ((m + 1) + 2)) ℝ)
    have hset : {q : Space ((m + 1) + 2) |
        MvPolynomial.eval q (MvPolynomial.X (cIdxZ m) - MvPolynomial.X (cIdxW m)) < 0}
        = {q : Space ((m + 1) + 2) | q (cIdxZ m) < q (cIdxW m)} := by
      ext q
      simp
    rwa [hset] at hp
  -- `w < y`
  have h4 : S.Definable ((m + 1) + 2) {q : Space ((m + 1) + 2) | q (cIdxW m) < q (cIdxY m)} := by
    refine S.semialgebraic _ ?_
    have hp := IsSemialgebraic.lt (n := (m + 1) + 2)
      (MvPolynomial.X (cIdxW m) - MvPolynomial.X (cIdxY m) :
        MvPolynomial (Fin ((m + 1) + 2)) ℝ)
    have hset : {q : Space ((m + 1) + 2) |
        MvPolynomial.eval q (MvPolynomial.X (cIdxW m) - MvPolynomial.X (cIdxY m)) < 0}
        = {q : Space ((m + 1) + 2) | q (cIdxW m) < q (cIdxY m)} := by
      ext q
      simp
    rwa [hset] at hp
  have h12 := lemma_3_1_i_proof S h1 h2
  have h123 := lemma_3_1_i_proof S h12 h3
  have h1234 := lemma_3_1_i_proof S h123 h4
  have hAll := lemma_3_1_i_proof S h1234 h5
  have hset : badSet Z
      = (((({q : Space ((m + 1) + 2) | coordMap (cIdxAZ m) q ∈ Z}
            ∩ {q : Space ((m + 1) + 2) | q (cIdxZ m) < q (cIdxY m)})
          ∩ {q : Space ((m + 1) + 2) | q (cIdxZ m) < q (cIdxW m)})
          ∩ {q : Space ((m + 1) + 2) | q (cIdxW m) < q (cIdxY m)})
          ∩ {q : Space ((m + 1) + 2) | coordMap (cIdxAW m) q ∉ Z}) := by
    ext q
    simp only [badSet, mem_ofPred_eq, mem_inter_iff]
    tauto
  rw [hset]
  exact hAll

/-! ## 3. The leftmost component -/

/-- `{(a,y) : y lies in the leftmost component of Z_a}`. -/
def leftComp {m : ℕ} (Z : Set (Space (m + 1))) : Set (Space (m + 1)) :=
  Z ∩ {p : Space (m + 1) | ∃ v : Space 2, pair p v ∈ badSet Z}ᶜ

/-- The characteristic formula of the leftmost component. -/
theorem mem_leftComp_iff {m : ℕ} {Z : Set (Space (m + 1))} {a : Space m} {y : ℝ} :
    pair a (fun _ : Fin 1 => y) ∈ leftComp Z ↔
      pair a (fun _ : Fin 1 => y) ∈ Z ∧
        ∀ z w : ℝ, pair a (fun _ : Fin 1 => z) ∈ Z → z < y → z < w → w < y →
          pair a (fun _ : Fin 1 => w) ∈ Z := by
  simp only [leftComp, mem_inter_iff, mem_ofPred_eq, mem_compl_iff, not_exists]
  constructor
  · rintro ⟨hZ, hbad⟩
    refine ⟨hZ, fun z w hz hzy hzw hwy => ?_⟩
    by_contra hw
    exact hbad (![z, w] : Space 2) (by
      rw [mem_badSet_iff]
      exact ⟨hz, hzy, hzw, hwy, hw⟩)
  · rintro ⟨hZ, hbad⟩
    refine ⟨hZ, fun v hv => ?_⟩
    have hveq : (![v 0, v 1] : Space 2) = v := by
      funext i
      fin_cases i <;> simp
    rw [← hveq, mem_badSet_iff] at hv
    exact hv.2.2.2.2 (hbad (v 0) (v 1) hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1)

/-- **The fibre-wise leftmost component is definable.** -/
theorem definable_leftComp {m : ℕ} {Z : Set (Space (m + 1))} (hZ : S.Definable (m + 1) Z) :
    S.Definable (m + 1) (leftComp Z) := by
  have hbad := definable_badSet S hZ
  have hex : S.Definable (m + 1) {p : Space (m + 1) | ∃ v : Space 2, pair p v ∈ badSet Z} :=
    definable_projLast S 2 hbad
  have hset : leftComp Z = Z ∩ {p : Space (m + 1) | ∃ v : Space 2, pair p v ∈ badSet Z}ᶜ :=
    rfl
  rw [hset]
  exact lemma_3_1_i_proof S hZ (S.definable_compl (m + 1) hex)

end
end CountingOMinimal

namespace CountingOMinimal
noncomputable section

variable (S : OMinStructure)

/-! ## 4. The leftmost component is fibrewise an interval -/

/-- `Space 1` points as real numbers. -/
theorem fun_one_eq (y : Space 1) : y = fun _ : Fin 1 => y 0 := by
  funext i
  fin_cases i
  rfl

/-- **The leftmost component is order-convex within the fibre.**

No o-minimality is used: this is the order-theoretic content of the defining formula. -/
theorem leftComp_fiber_ordConnected {m : ℕ} (Z : Set (Space (m + 1))) (a : Space m) :
    (fiber (leftComp Z) a).OrdConnected := by
  refine ⟨fun y1 hy1 y2 hy2 t ht => ?_⟩
  simp only [fiber, mem_ofPred_eq] at hy1 hy2 ⊢
  rw [fun_one_eq y1] at hy1
  rw [fun_one_eq y2] at hy2
  rw [mem_leftComp_iff] at hy1 hy2
  obtain ⟨hZy1, hP1⟩ := hy1
  obtain ⟨hZy2, hP2⟩ := hy2
  rw [fun_one_eq t, mem_leftComp_iff]
  obtain ⟨h1t, ht2⟩ := ht
  have h1 : y1 0 ≤ t 0 := by simpa using h1t 0
  have h2 : t 0 ≤ y2 0 := by simpa using ht2 0
  have key : ∀ w : ℝ, y1 0 ≤ w → w ≤ y2 0 → pair a (fun _ : Fin 1 => w) ∈ Z := by
    intro w hw1 hw2
    rcases lt_or_eq_of_le hw1 with hlt | heq
    · rcases lt_or_eq_of_le hw2 with hlt' | heq'
      · exact hP2 (y1 0) w hZy1 (by linarith) hlt hlt'
      · rw [heq']; exact hZy2
    · rw [← heq]; exact hZy1
  refine ⟨key (t 0) h1 h2, ?_⟩
  intro z w hz hzt hzw hwt
  by_cases hA : z < y1 0
  · by_cases hB : w < y1 0
    · exact hP1 z w hz hA hzw hB
    · rcases lt_or_eq_of_le (not_lt.mp hB) with hlt | heq
      · exact hP2 (y1 0) w hZy1 (by linarith) hlt (by linarith)
      · rw [← heq]; exact hZy1
  · exact hP2 z w hz (by linarith [not_lt.mp hA]) hzw (by linarith)

end
end CountingOMinimal

namespace CountingOMinimal
noncomputable section

variable (S : OMinStructure)

/-! ## 5. The leftmost component is nonempty when the fibre is

This is the only step that uses the o-minimality axiom: a nonempty definable subset of `ℝ` is a
*finite* union of order-convex pieces, so one of them is the leftmost one. -/

/-- A finite union of sets bounded below is bounded below. -/
theorem bddBelow_biUnion_finset {ι : Type*} (s : Finset ι) (J : ι → Set ℝ)
    (h : ∀ k ∈ s, BddBelow (J k)) : BddBelow (⋃ k ∈ s, J k) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.set_biUnion_insert]
      exact (h a (Finset.mem_insert_self a s)).union
        (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

/-- **If the fibre is nonempty, its leftmost component is nonempty.** -/
theorem exists_mem_leftComp {m : ℕ} {Z : Set (Space (m + 1))} (hZ : S.Definable (m + 1) Z)
    {a : Space m} (hne : (fiber Z a).Nonempty) :
    ∃ y : ℝ, pair a (fun _ : Fin 1 => y) ∈ leftComp Z := by
  classical
  set F : Set ℝ := {t | (fun _ : Fin 1 => t) ∈ fiber Z a} with hF
  have hmemF : ∀ t : ℝ, t ∈ F ↔ pair a (fun _ : Fin 1 => t) ∈ Z := fun t => Iff.rfl
  have hneF : F.Nonempty := by
    obtain ⟨y, hy⟩ := hne
    refine ⟨y 0, ?_⟩
    rw [hmemF]
    rwa [← fun_one_eq y]
  have hFd : S.Definable 1 (fiber Z a) := lemma_3_1_vi_proof S hZ a
  obtain ⟨h, I, hIoc, hIun⟩ := S.ominimal (fiber Z a) hFd
  have hcover : ∀ t : ℝ, t ∈ F ↔ ∃ k : Fin h, t ∈ I k := by
    intro t
    show (fun _ : Fin 1 => t) ∈ fiber Z a ↔ ∃ k : Fin h, t ∈ I k
    have key : (t ∈ (⋃ k, I k)) ↔ (fun _ : Fin 1 => t) ∈ fiber Z a := by
      rw [← hIun]
      simp
    exact key.symm.trans Set.mem_iUnion
  have main : ∃ y ∈ F, ∀ w : ℝ, (∃ z ∈ F, z < w) → w ≤ y → w ∈ F := by
    by_cases hbdd : BddBelow F
    · -- F is bounded below: take a piece of minimal infimum
      set T := Finset.univ.filter (fun k : Fin h => (I k).Nonempty) with hT
      have hTne : T.Nonempty := by
        obtain ⟨t, ht⟩ := hneF
        obtain ⟨k, hk⟩ := (hcover t).mp ht
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨t, hk⟩⟩⟩
      obtain ⟨k₀, hk₀T, hk₀min⟩ := Finset.exists_min_image T (fun k => sInf (I k)) hTne
      have hsub : (I k₀) ⊆ F := fun x hx => (hcover x).mpr ⟨k₀, hx⟩
      obtain ⟨y₀, hy₀⟩ : (I k₀).Nonempty := (Finset.mem_filter.mp hk₀T).2
      refine ⟨y₀, hsub hy₀, ?_⟩
      intro w hw hwy
      obtain ⟨z, hzF, hzw⟩ := hw
      obtain ⟨k, hk⟩ := (hcover z).mp hzF
      have h1 : sInf (I k) ≤ z :=
        csInf_le (hbdd.mono (fun x hx => (hcover x).mpr ⟨k, hx⟩)) hk
      have h2 : sInf (I k₀) ≤ sInf (I k) :=
        hk₀min k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨z, hk⟩⟩)
      have h3 : sInf (I k₀) < w := lt_of_le_of_lt (le_trans h2 h1) hzw
      obtain ⟨c, hc, hcw⟩ := exists_lt_of_csInf_lt
        (show (I k₀).Nonempty from (Finset.mem_filter.mp hk₀T).2) h3
      exact (hcover w).mpr ⟨k₀, (hIoc k₀).out' hc hy₀ ⟨le_of_lt hcw, hwy⟩⟩
    · -- F is unbounded below: a piece unbounded below works directly
      have hex : ∃ k : Fin h, ¬ BddBelow (I k) := by
        by_contra hcon
        push_neg at hcon
        refine hbdd ?_
        have hEq : F = ⋃ k ∈ (Finset.univ : Finset (Fin h)), I k := by
          have h1 : F = ⋃ k, I k := by
            ext t
            rw [hcover t]
            simp only [Set.mem_iUnion]
          rw [h1]
          ext t
          simp
        rw [hEq]
        exact bddBelow_biUnion_finset Finset.univ I (fun k _ => hcon k)
      obtain ⟨k₀, hk₀⟩ := hex
      have hne0 : (I k₀).Nonempty := by
        rcases Set.eq_empty_or_nonempty (I k₀) with hemp | hne'
        · exfalso
          exact hk₀ (by rw [hemp]; exact bddBelow_empty)
        · exact hne'
      have hsub : (I k₀) ⊆ F := fun x hx => (hcover x).mpr ⟨k₀, hx⟩
      obtain ⟨y₀, hy₀⟩ := hne0
      refine ⟨y₀, hsub hy₀, ?_⟩
      intro w _ hwy
      have hex' : ∃ c ∈ I k₀, c < w := by
        by_contra hcon
        push_neg at hcon
        exact hk₀ ⟨w, fun x hx => hcon x hx⟩
      obtain ⟨c, hc, hcw⟩ := hex'
      exact (hcover w).mpr ⟨k₀, (hIoc k₀).out' hc hy₀ ⟨le_of_lt hcw, hwy⟩⟩
  obtain ⟨y, hyF, hy⟩ := main
  refine ⟨y, ?_⟩
  rw [mem_leftComp_iff]
  refine ⟨hmemF y |>.mp hyF, ?_⟩
  intro z w hz hzy hzw hwy
  exact hmemF w |>.mp (hy w ⟨z, hmemF z |>.mpr hz, hzw⟩ (le_of_lt hwy))

end
end CountingOMinimal


namespace CountingOMinimal
noncomputable section

variable (S : OMinStructure)

/-! ## 7. Basic structural corollaries -/

/-- The leftmost component lies in the fibre. -/
theorem leftComp_subset {m : ℕ} (Z : Set (Space (m + 1))) : leftComp Z ⊆ Z :=
  inter_subset_left

/-- Each fibre of the leftmost component is connected (it is an interval). -/
theorem isPreconnected_leftComp_fiber {m : ℕ} (Z : Set (Space (m + 1))) (a : Space m) :
    IsPreconnected {y : ℝ | pair a (fun _ : Fin 1 => y) ∈ leftComp Z} := by
  have h := leftComp_fiber_ordConnected Z a
  have h' : ({y : ℝ | pair a (fun _ : Fin 1 => y) ∈ leftComp Z}).OrdConnected := by
    refine ⟨fun x hx y hy z hz => ?_⟩
    obtain ⟨hxz, hzy⟩ := hz
    have hmem : (fun _ : Fin 1 => z) ∈ Set.Icc (fun _ : Fin 1 => x) (fun _ : Fin 1 => y) :=
      ⟨fun _ => hxz, fun _ => hzy⟩
    exact h.out' (x := fun _ : Fin 1 => x) hx (y := fun _ : Fin 1 => y) hy hmem
  exact h'.isPreconnected

/-- The leftmost component is nonempty exactly when the fibre is. -/
theorem leftComp_fiber_nonempty_iff {m : ℕ} {Z : Set (Space (m + 1))}
    (hZ : S.Definable (m + 1) Z) (a : Space m) :
    (fiber (leftComp Z) a).Nonempty ↔ (fiber Z a).Nonempty := by
  constructor
  · intro ⟨y, hy⟩
    exact ⟨y, leftComp_subset Z hy⟩
  · intro hne
    obtain ⟨y, hy⟩ := exists_mem_leftComp S hZ hne
    exact ⟨fun _ => y, hy⟩

end
end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.mem_leftComp_iff
#print axioms CountingOMinimal.definable_leftComp
#print axioms CountingOMinimal.leftComp_fiber_ordConnected
#print axioms CountingOMinimal.exists_mem_leftComp
#print axioms CountingOMinimal.isPreconnected_leftComp_fiber
#print axioms CountingOMinimal.leftComp_fiber_nonempty_iff
