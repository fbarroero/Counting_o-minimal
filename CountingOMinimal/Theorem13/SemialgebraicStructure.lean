/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Basic
import CountingOMinimal.Davenport.Convex
import CountingOMinimal.TarskiSeidenberg.Bridge

/-!
# The semialgebraic sets form an o-minimal structure

`semialgebraicStructure : OMinStructure` is Definition 1.2's structure with
`Definable n A := IsSemialgebraic n A`, so `Nonempty OMinStructure` holds.  Together with
`theorem_1_3_of_nonempty_structure` (`CountingOMinimal/Theorem13.lean`) this closes the paper's
Theorem 1.3 in its semialgebraic form.

Of the six closure axioms, four are immediate (`empty`, `compl`, `union` are the constructors of
`IsSemialgebraic`, `semialgebraic` is the identity), and the remaining ones are:

* `definable_proj` — Tarski--Seidenberg, `CountingOMinimal.isSemialgebraic_proj`, proved in
  `CountingOMinimal/TarskiSeidenberg/Bridge.lean` from the ported prior-art development;
* `definable_cons`, `definable_snoc`, `definable_eq`, `definable_point`, `definable_lt` —
  preimages of semialgebraic sets under polynomial maps (`IsSemialgebraic.preimage_polyMap`),
  coordinate hyperplanes, points and the order relation;
* `ominimal` — a semialgebraic subset of `ℝ` is a finite union of intervals
  (`exists_isUnionOfIntervals_of_isSemialgebraic`).  That is proved here from scratch: for a
  single polynomial the sign set is a finite union of intervals by induction on the degree (split
  off one real root, `{sign (t - c) = σ}` is a point or a half line), and a semialgebraic set is a
  finite union of sign cells of finitely many polynomials (`TS.Semialg.exists_cells`).

Axiom print: `[propext, Classical.choice, Quot.sound]`.
-/

/-! ## Finite unions of intervals, and the one-dimensional sign sets -/

noncomputable section

open Set Polynomial

namespace CountingOMinimal

/-- `FUI S` says that `S ⊆ ℝ` is a finite union of intervals (possibly of points, and of the
empty set).  This is `Davenport.IsUnionOfIntervals` without the numerical bound, which is what the
closure properties below are naturally stated for. -/
def FUI (S : Set ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (I : ι → Set ℝ), (∀ i, (I i).OrdConnected) ∧ S = ⋃ i, I i

theorem fui_empty : FUI ∅ :=
  ⟨Empty, inferInstance, isEmptyElim, fun i => i.elim, by simp⟩

theorem fui_of_ordConnected {S : Set ℝ} (h : S.OrdConnected) : FUI S :=
  ⟨PUnit, inferInstance, fun _ => S, fun _ => h, (iUnion_const S).symm⟩

theorem fui_univ : FUI (univ : Set ℝ) :=
  fui_of_ordConnected ordConnected_univ

theorem FUI.union {S T : Set ℝ} (hS : FUI S) (hT : FUI T) : FUI (S ∪ T) := by
  obtain ⟨ι, hι, I, hI, rfl⟩ := hS
  obtain ⟨κ, hκ, J, hJ, rfl⟩ := hT
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim I J, fun k => ?_, ?_⟩
  · rcases k with i | j
    · exact hI i
    · exact hJ j
  · ext x
    simp only [Set.mem_union, Set.mem_iUnion, Sum.exists]
    tauto

theorem FUI.inter {S T : Set ℝ} (hS : FUI S) (hT : FUI T) : FUI (S ∩ T) := by
  obtain ⟨ι, hι, I, hI, rfl⟩ := hS
  obtain ⟨κ, hκ, J, hJ, rfl⟩ := hT
  refine ⟨ι × κ, inferInstance, fun p => I p.1 ∩ J p.2, fun p => (hI p.1).inter (hJ p.2), ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iUnion, Prod.exists]
  tauto

theorem FUI.iUnion_finset {ι : Type*} (t : Finset ι) {S : ι → Set ℝ}
    (h : ∀ i ∈ t, FUI (S i)) : FUI (⋃ i ∈ t, S i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using fui_empty
  | insert a t ha ih =>
      have h1 : FUI (S a) := h a (Finset.mem_insert_self a t)
      have h2 : FUI (⋃ i ∈ t, S i) := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
      have h3 := h1.union h2
      rwa [Finset.set_biUnion_insert]

/-- A finite union of intervals is a `Davenport.IsUnionOfIntervals` for a suitable bound. -/
theorem FUI.exists_isUnionOfIntervals {S : Set ℝ} (hS : FUI S) :
    ∃ h : ℕ, Davenport.IsUnionOfIntervals h S := by
  obtain ⟨ι, hι, I, hI, rfl⟩ := hS
  let := hι
  refine ⟨Fintype.card ι, fun k => I ((Fintype.equivFin ι).symm k), fun k => hI _, ?_⟩
  exact (Equiv.iSup_comp (g := I) (Fintype.equivFin ι).symm).symm

end CountingOMinimal

/-! ### Sign sets of a single real polynomial -/

namespace CountingOMinimal

/-- The sign set of `t ↦ t - c` is a point or a half line. -/
theorem fui_sign_sub (c : ℝ) (σ : SignType) : FUI {t : ℝ | SignType.sign (t - c) = σ} := by
  rcases σ with _ | _ | _
  · have h1 : {t : ℝ | SignType.sign (t - c) = SignType.zero} = {c} := by
      ext t
      rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, show SignType.zero = (0 : SignType) from rfl,
        sign_eq_zero_iff]
      constructor <;> intro h <;> linarith
    rw [h1]
    exact fui_of_ordConnected ordConnected_singleton
  · have h1 : {t : ℝ | SignType.sign (t - c) = SignType.neg} = Iio c := by
      ext t
      rw [Set.mem_ofPred_eq, Set.mem_Iio, show SignType.neg = (-1 : SignType) from rfl,
        sign_eq_neg_one_iff]
      constructor <;> intro h <;> linarith
    rw [h1]
    exact fui_of_ordConnected ordConnected_Iio
  · have h1 : {t : ℝ | SignType.sign (t - c) = SignType.pos} = Ioi c := by
      ext t
      rw [Set.mem_ofPred_eq, Set.mem_Ioi, show SignType.pos = (1 : SignType) from rfl,
        sign_eq_one_iff]
      constructor <;> intro h <;> linarith
    rw [h1]
    exact fui_of_ordConnected ordConnected_Ioi

/-- The sign set `{t | sign (q.eval t) = σ}` of a real polynomial is a finite union of
intervals.  Induction on the degree, splitting off one real root when there is one. -/
theorem exists_fui_sign_set (q : ℝ[X]) (σ : SignType) :
    FUI {t : ℝ | SignType.sign (q.eval t) = σ} := by
  have key : ∀ N (q : ℝ[X]), q.natDegree ≤ N → ∀ σ, FUI {t : ℝ | SignType.sign (q.eval t) = σ} := by
    intro N
    induction N with
    | zero =>
        intro q hq σ
        have hconst : ∀ t : ℝ, q.eval t = q.eval 0 := by
          have hq' : q = C (q.coeff 0) := by
            ext i
            rcases Nat.eq_zero_or_pos i with rfl | hi
            · simp
            · rw [Polynomial.coeff_C, if_neg (by omega),
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          intro t
          rw [hq']
          simp
        by_cases h : SignType.sign (q.eval 0) = σ
        · have : {t : ℝ | SignType.sign (q.eval t) = σ} = univ := by
            ext t; simp [hconst t, h]
          rw [this]; exact fui_univ
        · have : {t : ℝ | SignType.sign (q.eval t) = σ} = ∅ := by
            ext t; simp [hconst t, h]
          rw [this]; exact fui_empty
    | succ N ih =>
        intro q hq σ
        rcases eq_or_ne q 0 with rfl | hq0
        · by_cases h : SignType.sign ((0 : ℝ[X]).eval 0) = σ
          · have h' : (0 : SignType) = σ := by simpa using h
            have : {t : ℝ | SignType.sign ((0 : ℝ[X]).eval t) = σ} = univ := by
              ext t; simp [Polynomial.eval_zero, h']
            rw [this]; exact fui_univ
          · have : {t : ℝ | SignType.sign ((0 : ℝ[X]).eval t) = σ} = ∅ := by
              ext t; simpa using h
            rw [this]; exact fui_empty
        · rcases em (∃ c : ℝ, q.eval c = 0) with ⟨c, hc⟩ | hno
          · obtain ⟨q₂, hq₂⟩ := Polynomial.dvd_iff_isRoot.mpr hc
            have hq₂0 : q₂ ≠ 0 := by
              rintro rfl
              rw [mul_zero] at hq₂
              exact hq0 hq₂
            have hdeg : q₂.natDegree ≤ N := by
              have h1 : q.natDegree = (X - C c).natDegree + q₂.natDegree := by
                rw [hq₂, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hq₂0]
              rw [Polynomial.natDegree_X_sub_C] at h1
              omega
            have hset : {t : ℝ | SignType.sign (q.eval t) = σ}
                = ⋃ p ∈ (Finset.univ.filter (fun p : SignType × SignType => p.1 * p.2 = σ)),
                    ({t : ℝ | SignType.sign (t - c) = p.1}
                      ∩ {t : ℝ | SignType.sign (q₂.eval t) = p.2}) := by
              ext t
              simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
                true_and, Set.mem_inter_iff]
              constructor
              · intro ht
                refine ⟨(SignType.sign (t - c), SignType.sign (q₂.eval t)), ?_, rfl, rfl⟩
                rw [← ht, hq₂, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
                  Polynomial.eval_C, sign_mul]
              · rintro ⟨⟨σ₁, σ₂⟩, hσ, h₁, h₂⟩
                have hval : q.eval t = (t - c) * q₂.eval t := by
                  rw [hq₂, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
                    Polynomial.eval_C]
                rw [hval, sign_mul, h₁, h₂, hσ]
            rw [hset]
            refine FUI.iUnion_finset _ fun p _ => FUI.inter (fui_sign_sub c p.1) (ih q₂ hdeg p.2)
          · have hsign : ∀ t : ℝ, SignType.sign (q.eval t) = SignType.sign (q.eval 0) := by
              intro t
              exact TS.sign_eq_of_no_root isPreconnected_univ
                (fun s _ hs => hno ⟨s, hs⟩) (mem_univ 0) (mem_univ t)
            by_cases h : SignType.sign (q.eval 0) = σ
            · have : {t : ℝ | SignType.sign (q.eval t) = σ} = univ := by
                ext t; simp [hsign t, h]
              rw [this]; exact fui_univ
            · have : {t : ℝ | SignType.sign (q.eval t) = σ} = ∅ := by
                ext t; simp [hsign t, h]
              rw [this]; exact fui_empty
  exact key q.natDegree q le_rfl σ

end CountingOMinimal

/-! ### Sign cells of a finite family of one-variable polynomials -/

namespace CountingOMinimal

/-- The one-variable polynomial attached to a polynomial in one variable. -/
noncomputable def toPoly (p : MvPolynomial (Fin 1) ℝ) : ℝ[X] :=
  MvPolynomial.aeval (fun _ : Fin 1 => Polynomial.X) p

theorem toPoly_C (r : ℝ) : toPoly (MvPolynomial.C r) = Polynomial.C r := by
  simp [toPoly]

theorem toPoly_add (p q : MvPolynomial (Fin 1) ℝ) :
    toPoly (p + q) = toPoly p + toPoly q := by
  simp [toPoly]

theorem toPoly_mul_X (p : MvPolynomial (Fin 1) ℝ) (i : Fin 1) :
    toPoly (p * MvPolynomial.X i) = toPoly p * Polynomial.X := by
  simp [toPoly]

theorem eval_toPoly (p : MvPolynomial (Fin 1) ℝ) (t : ℝ) :
    (toPoly p).eval t = MvPolynomial.eval (fun _ : Fin 1 => t) p := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [toPoly_C, Polynomial.eval_C, MvPolynomial.eval_C]
  | add p q hp hq => rw [toPoly_add, Polynomial.eval_add, hp, hq, MvPolynomial.eval_add]
  | mul_X p i hp =>
      rw [toPoly_mul_X, Polynomial.eval_mul, hp, Polynomial.eval_X, MvPolynomial.eval_mul,
        MvPolynomial.eval_X]

/-- A set of points with prescribed signs on a finite family of one-variable polynomials is a
finite union of intervals. -/
theorem fui_cell : ∀ (L : Finset (MvPolynomial (Fin 1) ℝ)) (ε : L → SignType),
    FUI {t : ℝ | ∀ p : L, SignType.sign ((toPoly p.1).eval t) = ε p} := by
  intro L
  induction L using Finset.induction_on with
  | empty =>
      intro ε
      have h : {t : ℝ | ∀ p : ↥(∅ : Finset (MvPolynomial (Fin 1) ℝ)),
          SignType.sign ((toPoly p.1).eval t) = ε p} = univ := by
        ext t; simp
      rw [h]; exact fui_univ
  | insert a s ha ih =>
      intro ε
      have hset : {t : ℝ | ∀ p : ↥(insert a s),
            SignType.sign ((toPoly p.1).eval t) = ε p}
          = {t : ℝ | SignType.sign ((toPoly a).eval t)
                = ε ⟨a, Finset.mem_insert_self a s⟩}
            ∩ {t : ℝ | ∀ p : ↥s,
                SignType.sign ((toPoly p.1).eval t) = ε ⟨p.1, Finset.mem_insert_of_mem p.2⟩} := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Subtype.forall, Finset.mem_insert]
        constructor
        · rintro h
          exact ⟨h a (Or.inl rfl), fun p hp => h p (Or.inr hp)⟩
        · rintro ⟨h1, h2⟩ p (rfl | hp)
          · exact h1
          · exact h2 p hp
      rw [hset]
      exact FUI.inter (exists_fui_sign_set (toPoly a) _) (ih _)

/-- A semialgebraic subset of `ℝ` is a finite union of intervals. -/
theorem fui_of_isSemialgebraic {A : Set (Space 1)} (hA : IsSemialgebraic 1 A) :
    FUI {t : ℝ | (fun _ : Fin 1 => t) ∈ A} := by
  classical
  obtain ⟨L, E, hAeq⟩ := TS.Semialg.exists_cells (TS.mvEv (Fin 1)) (tsSemialgebraic_of_isSemialgebraic hA)
  have hset : {t : ℝ | TS.cellOf (TS.mvEv (Fin 1)) L (fun _ : Fin 1 => t) ∈ E}
      = ⋃ ε ∈ (Finset.univ.filter (fun ε : L → SignType => ε ∈ E)),
          {t : ℝ | ∀ p : L, SignType.sign ((toPoly p.1).eval t) = ε p} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact ⟨TS.cellOf (TS.mvEv (Fin 1)) L (fun _ : Fin 1 => t), h, fun p => by
        simp [TS.cellOf, TS.mvEv, eval_toPoly]⟩
    · rintro ⟨ε, hε, hEq⟩
      have hcell : TS.cellOf (TS.mvEv (Fin 1)) L (fun _ : Fin 1 => t) = ε := by
        funext p
        simpa [TS.cellOf, TS.mvEv, ← eval_toPoly] using hEq p
      rw [hcell]
      exact hε
  have hgoal : {t : ℝ | (fun _ : Fin 1 => t) ∈ A}
      = {t : ℝ | TS.cellOf (TS.mvEv (Fin 1)) L (fun _ : Fin 1 => t) ∈ E} := by
    rw [hAeq]
    rfl
  rw [hgoal, hset]
  exact FUI.iUnion_finset _ fun ε _ => fui_cell L ε

/-- **The `ominimal` field**: a semialgebraic subset of `ℝ` is a finite union of intervals. -/
theorem exists_isUnionOfIntervals_of_isSemialgebraic {A : Set (Space 1)}
    (hA : IsSemialgebraic 1 A) :
    ∃ h : ℕ, Davenport.IsUnionOfIntervals h {t : ℝ | (fun _ : Fin 1 => t) ∈ A} :=
  (fui_of_isSemialgebraic hA).exists_isUnionOfIntervals

end CountingOMinimal

/-! ### The semialgebraic o-minimal structure -/

namespace CountingOMinimal

/-- Evaluation of a substituted polynomial. -/
theorem eval_aeval {m n : ℕ} (Q : Fin n → MvPolynomial (Fin m) ℝ) (x : Space m)
    (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval x (MvPolynomial.aeval Q p)
      = MvPolynomial.eval (fun i => MvPolynomial.eval x (Q i)) p :=
  MvPolynomial.comp_aeval_apply (MvPolynomial.aeval x) (f := Q) p

/-- The semialgebraic sets are closed under preimages of polynomial maps. -/
theorem IsSemialgebraic.preimage_polyMap {m n : ℕ} {A : Set (Space n)}
    (hA : IsSemialgebraic n A) (Q : Fin n → MvPolynomial (Fin m) ℝ) :
    IsSemialgebraic m ((fun x : Space m => fun i => MvPolynomial.eval x (Q i)) ⁻¹' A) := by
  induction hA with
  | zero p =>
      refine IsSemialgebraic.of_eq (IsSemialgebraic.zero (MvPolynomial.aeval Q p)) ?_
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, eval_aeval]
  | lt p =>
      refine IsSemialgebraic.of_eq (IsSemialgebraic.lt (MvPolynomial.aeval Q p)) ?_
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, eval_aeval]
  | empty => exact IsSemialgebraic.of_eq IsSemialgebraic.empty (by simp)
  | compl _ ih => exact IsSemialgebraic.of_eq ih.compl (by simp)
  | union _ _ ih₁ ih₂ => exact IsSemialgebraic.of_eq (ih₁.union ih₂) (by simp)

/-- The semialgebraic sets form an o-minimal structure. -/
noncomputable def semialgebraicStructure : OMinStructure where
  Definable := fun n A => IsSemialgebraic n A
  definable_empty := fun n => IsSemialgebraic.empty
  definable_compl := fun n _A hA => hA.compl
  definable_union := fun n _A _B hA hB => hA.union hB
  definable_cons := fun n _A hA =>
    IsSemialgebraic.of_eq (hA.preimage_polyMap (fun i => MvPolynomial.X (Fin.castSucc i)))
      (by
        ext p
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        have h : (fun i : Fin n => MvPolynomial.eval p (MvPolynomial.X (Fin.castSucc i)))
            = init p := by
          funext i; simp [init]
        rw [h])
  definable_snoc := fun n _A hA =>
    IsSemialgebraic.of_eq (hA.preimage_polyMap (fun j => MvPolynomial.X (Fin.succ j)))
      (by ext p; simp)
  definable_eq := fun n i j =>
    IsSemialgebraic.of_eq (IsSemialgebraic.zero (MvPolynomial.X i - MvPolynomial.X j))
      (by ext x; simp [sub_eq_zero])
  definable_proj := fun n _A hA => isSemialgebraic_proj hA
  definable_point := fun r =>
    IsSemialgebraic.of_eq
      (IsSemialgebraic.zero (MvPolynomial.X (0 : Fin 1) - MvPolynomial.C r))
      (by ext x; simp [sub_eq_zero])
  definable_lt :=
    IsSemialgebraic.of_eq
      (IsSemialgebraic.lt (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X (1 : Fin 2)))
      (by ext x; simp)
  ominimal := fun A hA => exists_isUnionOfIntervals_of_isSemialgebraic hA
  semialgebraic := fun n _A hA => hA

instance : Nonempty OMinStructure := ⟨semialgebraicStructure⟩

end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.isSemialgebraic_proj
#print axioms CountingOMinimal.exists_isUnionOfIntervals_of_isSemialgebraic
#print axioms CountingOMinimal.semialgebraicStructure
