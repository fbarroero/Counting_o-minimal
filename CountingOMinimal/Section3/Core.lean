/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Uniform finiteness over `ℝ` is a *local* statement at one base point

Member m6 of swarm `smxd1yjce`, direction d7.
-/
import CountingOMinimal.Section3.Planar

open Set Function
namespace CountingOMinimal
noncomputable section

variable (S : OMinStructure)

/-! ## 1. Coordinates -/

@[simp] theorem snocPt1_apply_zero (x : Space 1) (t : ℝ) : snocPt x t 0 = x 0 := rfl

@[simp] theorem snocPt1_apply_one (x : Space 1) (t : ℝ) : snocPt x t 1 = t := rfl

@[simp] theorem snocPt2_apply_zero (x : Space 2) (t : ℝ) : snocPt x t 0 = x 0 := rfl

@[simp] theorem snocPt2_apply_one (x : Space 2) (t : ℝ) : snocPt x t 1 = x 1 := rfl

@[simp] theorem snocPt2_apply_two (x : Space 2) (t : ℝ) : snocPt x t 2 = t := rfl

theorem init2_eq (p : Space 2) : init p = fun _ : Fin 1 => p 0 := by
  funext i
  exact congrArg (init p) (Subsingleton.elim i 0)

theorem lastCoord2_eq' (p : Space 2) : lastCoord p = p 1 := rfl

theorem spaceOne_extCore (x : Space 1) : x = fun _ : Fin 1 => x 0 := by
  funext i
  exact congrArg x (Subsingleton.elim i 0)

/-- Reading the coordinates `(0, 2)` of `ℝ³`. -/
theorem coordMap02 (r : Space 3) :
    coordMap (fun i : Fin 2 => if i = 0 then (0 : Fin 3) else (2 : Fin 3)) r
      = snocPt (fun _ : Fin 1 => r 0) (r 2) := by
  funext i
  fin_cases i <;> simp [coordMap, snocPt]

/-- Reading the coordinates `(2, 1)` of `ℝ³`. -/
theorem coordMap21 (r : Space 3) :
    coordMap (fun i : Fin 2 => if i = 0 then (2 : Fin 3) else (1 : Fin 3)) r
      = snocPt (fun _ : Fin 1 => r 2) (r 1) := by
  funext i
  fin_cases i <;> simp [coordMap, snocPt]

/-! ## 2. Reparametrising the base along a definable relation -/

/-- `basePull R A` is the family whose fibre over `u` is the union of the fibres of `A` over the
`x` with `R u x`: `t ∈ (basePull R A)_u ↔ ∃ x, R u x ∧ t ∈ A_x`. -/
def basePull (R A : Set (Space 2)) : Set (Space 2) :=
  {p | ∃ x : ℝ, snocPt (init p) x ∈ R ∧ snocPt (fun _ : Fin 1 => x) (lastCoord p) ∈ A}

theorem mem_basePull {R A : Set (Space 2)} {p : Space 2} :
    p ∈ basePull R A ↔
      ∃ x : ℝ, snocPt (init p) x ∈ R ∧ snocPt (fun _ : Fin 1 => x) (lastCoord p) ∈ A :=
  Iff.rfl

/-- The fibre of a relational pullback is the union of the fibres it relates. -/
theorem vfib_basePull {R A : Set (Space 2)} (u : Space 1) :
    vfib (basePull R A) u
      = {t : ℝ | ∃ x : ℝ, snocPt u x ∈ R ∧ t ∈ vfib A (fun _ : Fin 1 => x)} := by
  ext t
  rw [mem_vfib]
  show (∃ x : ℝ, snocPt (init (snocPt u t)) x ∈ R ∧
      snocPt (fun _ : Fin 1 => x) (lastCoord (snocPt u t)) ∈ A) ↔
    ∃ x : ℝ, snocPt u x ∈ R ∧ t ∈ vfib A (fun _ : Fin 1 => x)
  rw [init_snocPt, lastCoord_snocPt]
  exact ⟨fun ⟨x, h1, h2⟩ => ⟨x, h1, mem_vfib.mpr h2⟩,
    fun ⟨x, h1, h2⟩ => ⟨x, h1, mem_vfib.mp h2⟩⟩

/-- **Relational pullback of definable sets.**  If `R, A ⊆ ℝ²` are definable then so is
`{(u,t) | ∃ x, R u x ∧ (x,t) ∈ A}`. -/
theorem basePull_definable {R A : Set (Space 2)} (hR : S.Definable 2 R) (hA : S.Definable 2 A) :
    S.Definable 2 (basePull R A) := by
  classical
  have hR3 : S.Definable 3 {r : Space 3 | snocPt (fun _ : Fin 1 => r 0) (r 2) ∈ R} := by
    have h := definable_coordMap_preimage S
      (fun i : Fin 2 => if i = 0 then (0 : Fin 3) else (2 : Fin 3)) hR
    have hset : {r : Space 3 | coordMap (fun i : Fin 2 => if i = 0 then (0 : Fin 3) else (2 : Fin 3)) r
        ∈ R} = {r : Space 3 | snocPt (fun _ : Fin 1 => r 0) (r 2) ∈ R} := by
      ext r
      simp only [Set.mem_ofPred_eq, coordMap02]
    rwa [hset] at h
  have hA3 : S.Definable 3 {r : Space 3 | snocPt (fun _ : Fin 1 => r 2) (r 1) ∈ A} := by
    have h := definable_coordMap_preimage S
      (fun i : Fin 2 => if i = 0 then (2 : Fin 3) else (1 : Fin 3)) hA
    have hset : {r : Space 3 | coordMap (fun i : Fin 2 => if i = 0 then (2 : Fin 3) else (1 : Fin 3)) r
        ∈ A} = {r : Space 3 | snocPt (fun _ : Fin 1 => r 2) (r 1) ∈ A} := by
      ext r
      simp only [Set.mem_ofPred_eq, coordMap21]
    rwa [hset] at h
  have hD : S.Definable 3 {r : Space 3 | snocPt (fun _ : Fin 1 => r 0) (r 2) ∈ R ∧
      snocPt (fun _ : Fin 1 => r 2) (r 1) ∈ A} := by
    have h := lemma_3_1_i_proof S hR3 hA3
    have hset : {r : Space 3 | snocPt (fun _ : Fin 1 => r 0) (r 2) ∈ R} ∩
        {r : Space 3 | snocPt (fun _ : Fin 1 => r 2) (r 1) ∈ A}
        = {r : Space 3 | snocPt (fun _ : Fin 1 => r 0) (r 2) ∈ R ∧
            snocPt (fun _ : Fin 1 => r 2) (r 1) ∈ A} := by
      ext r
      exact Iff.rfl
    rwa [hset] at h
  have hproj := S.definable_proj 2 hD
  have hmain : {p : Space 2 | ∃ t : ℝ, snocPt p t ∈ {r : Space 3 |
      snocPt (fun _ : Fin 1 => r 0) (r 2) ∈ R ∧ snocPt (fun _ : Fin 1 => r 2) (r 1) ∈ A}}
      = basePull R A := by
    ext p
    simp only [Set.mem_ofPred_eq, snocPt2_apply_zero, snocPt2_apply_two, snocPt2_apply_one,
      init2_eq, lastCoord2_eq', basePull]
  rwa [hmain] at hproj

/-! ## 3. The two reparametrisations: translation and inversion -/

/-- The graph of `x ↦ x + a`, as a relation on the base. -/
def shiftRel (a : Space 1) : Set (Space 2) :=
  {p | lastCoord p = init p 0 + a 0}

/-- The graph of `x ↦ x⁻¹`, as a relation on the base. -/
def mobiusRel : Set (Space 2) :=
  {p | init p 0 * lastCoord p = 1}

theorem shiftRel_definable (a : Space 1) : S.Definable 2 (shiftRel a) := by
  have h := S.semialgebraic 2 (IsSemialgebraic.zero
    (MvPolynomial.X 1 - MvPolynomial.X 0 - MvPolynomial.C (a 0) : MvPolynomial (Fin 2) ℝ))
  convert h using 2
  ext p
  simp only [MvPolynomial.eval_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
    shiftRel, lastCoord2_eq', init2_eq]
  constructor <;> intro hp <;> linarith

theorem mobiusRel_definable : S.Definable 2 mobiusRel := by
  have h := S.semialgebraic 2 (IsSemialgebraic.zero
    (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C 1 : MvPolynomial (Fin 2) ℝ))
  convert h using 2
  ext p
  simp only [MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_X,
    MvPolynomial.eval_C, mobiusRel, init2_eq, lastCoord2_eq']
  constructor <;> intro hp <;> linarith

/-- The fibre of the translated family over `u` is the fibre of `A` over `u + a`. -/
theorem vfib_basePull_shift (a : Space 1) (A : Set (Space 2)) (u : Space 1) :
    vfib (basePull (shiftRel a) A) u = vfib A (fun _ : Fin 1 => u 0 + a 0) := by
  rw [vfib_basePull]
  ext t
  simp only [Set.mem_ofPred_eq, shiftRel, init2_eq, lastCoord2_eq', snocPt1_apply_zero]
  constructor
  · rintro ⟨x, hx, ht⟩
    have hx' : (fun _ : Fin 1 => x) = (fun _ : Fin 1 => u 0 + a 0) := by
      rw [show x = u 0 + a 0 from hx]
    rwa [hx'] at ht
  · intro ht
    exact ⟨u 0 + a 0, rfl, ht⟩

/-- The fibre of the inverted family over `u ≠ 0` is the fibre of `A` over `u⁻¹`. -/
theorem vfib_basePull_mobius {A : Set (Space 2)} {u : Space 1} (hu : u 0 ≠ 0) :
    vfib (basePull mobiusRel A) u = vfib A (fun _ : Fin 1 => (u 0)⁻¹) := by
  rw [vfib_basePull]
  ext t
  simp only [Set.mem_ofPred_eq, mobiusRel, init2_eq, lastCoord2_eq', snocPt1_apply_zero]
  constructor
  · rintro ⟨x, hx, ht⟩
    have hx' : (fun _ : Fin 1 => x) = (fun _ : Fin 1 => (u 0)⁻¹) := by
      rw [show x = (u 0)⁻¹ from eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hx)]
    rwa [hx'] at ht
  · intro ht
    exact ⟨(u 0)⁻¹, mul_inv_cancel₀ hu, ht⟩

/-- The inverted family has empty fibre over the origin. -/
theorem vfib_basePull_mobius_zero (A : Set (Space 2)) :
    vfib (basePull mobiusRel A) (fun _ : Fin 1 => (0 : ℝ)) = ∅ := by
  ext t
  rw [vfib_basePull]
  constructor
  · rintro ⟨x, hx, -⟩
    have hx' : (0 : ℝ) * x = 1 := by simpa [mobiusRel, init2_eq, lastCoord2_eq'] using hx
    rw [zero_mul] at hx'
    exact absurd hx' zero_ne_one
  · intro ht
    exact ht.elim

/-! ## 4. Finite fibres are preserved by the two reparametrisations -/

theorem finite_vfib_basePull_shift (a : Space 1) {A : Set (Space 2)}
    (hfin : ∀ x : Space 1, (vfib A x).Finite) :
    ∀ u : Space 1, (vfib (basePull (shiftRel a) A) u).Finite := by
  intro u
  rw [vfib_basePull_shift]
  exact hfin _

theorem finite_vfib_basePull_mobius {A : Set (Space 2)}
    (hfin : ∀ x : Space 1, (vfib A x).Finite) :
    ∀ u : Space 1, (vfib (basePull mobiusRel A) u).Finite := by
  intro u
  by_cases hu : u 0 = 0
  · have hu' : u = fun _ : Fin 1 => (0 : ℝ) := by
      funext i
      rw [Subsingleton.elim i 0]
      exact hu
    rw [hu', vfib_basePull_mobius_zero]
    exact Set.finite_empty
  · rw [vfib_basePull_mobius hu]
    exact hfin _

/-! ## 5. The local statement at one base point -/

/-- `LocalBoundAt S A a`: the fibre cardinalities of `A` are bounded in a neighbourhood of `a`. -/
def LocalBoundAt (A : Set (Space 2)) (a : Space 1) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ M : ℕ, ∀ x : Space 1, |x 0 - a 0| < ε → (vfib A x).ncard ≤ M

/-- **The local statement at the origin**: the whole content of uniform finiteness, concentrated
at a single base point. -/
def CORE0 (S : OMinStructure) : Prop :=
  ∀ A : Set (Space 2), S.Definable 2 A → (∀ x : Space 1, (vfib A x).Finite) →
    LocalBoundAt A (fun _ : Fin 1 => (0 : ℝ))

/-- Uniform finiteness of the vertical fibre cardinalities. -/
def U1 (S : OMinStructure) : Prop :=
  ∀ A : Set (Space 2), S.Definable 2 A → (∀ x : Space 1, (vfib A x).Finite) →
    ∃ M : ℕ, ∀ x : Space 1, (vfib A x).ncard ≤ M

/-- **Translation moves local boundedness to an arbitrary base point.** -/
theorem localBoundAt_of_core0 (hcore : CORE0 S) {A : Set (Space 2)}
    (hA : S.Definable 2 A) (hfin : ∀ x : Space 1, (vfib A x).Finite) (a : Space 1) :
    LocalBoundAt A a := by
  obtain ⟨ε, hε, M, hM⟩ := hcore (basePull (shiftRel a) A)
    (basePull_definable S (shiftRel_definable S a) hA) (finite_vfib_basePull_shift a hfin)
  refine ⟨ε, hε, M, fun y hy => ?_⟩
  have h := hM (fun _ : Fin 1 => y 0 - a 0) (by simpa using hy)
  rw [vfib_basePull_shift] at h
  have hy' : (fun _ : Fin 1 => (y 0 - a 0) + a 0) = y := by
    funext i
    rw [Subsingleton.elim i 0]
    ring
  rwa [hy'] at h

/-- **Compactness: local boundedness everywhere bounds the count on a compact interval.** -/
theorem ncard_bound_on_Icc_of_core0 (hcore : CORE0 S) {A : Set (Space 2)}
    (hA : S.Definable 2 A) (hfin : ∀ x : Space 1, (vfib A x).Finite) (R : ℝ) :
    ∃ M : ℕ, ∀ x : Space 1, |x 0| ≤ R → (vfib A x).ncard ≤ M := by
  have hK : IsCompact (Set.Icc (-R) R) := isCompact_Icc
  have hloc : ∀ t ∈ Set.Icc (-R) R, ∃ δ > 0, ∃ N : ℕ, ∀ s ∈ Set.Icc (-R) R,
      |s - t| < δ → fibCard (Z := A) s ≤ N := by
    intro t _
    obtain ⟨δ, hδ, N, hN⟩ := localBoundAt_of_core0 S hcore hA hfin (fun _ : Fin 1 => t)
    refine ⟨δ, hδ, N, fun s _ hs => ?_⟩
    have h := hN (fun _ : Fin 1 => s) (by simpa using hs)
    simpa [fibCard, vfib] using h
  obtain ⟨M, hM⟩ := exists_ncard_bound_of_isCompact hK hloc
  refine ⟨M, fun x hx => ?_⟩
  exact hM (x 0) (by rw [Set.mem_Icc]; exact abs_le.mp hx)

/-- **The local statement implies uniform finiteness.**  The tail `|x| > ε⁻¹` is pulled back to
the neighbourhood `|u| < ε` of the origin by the definable inversion `u ↦ u⁻¹`. -/
theorem u1_of_core0 (hcore : CORE0 S) : U1 S := by
  intro A hA hfin
  obtain ⟨ε, hε, N, hN⟩ := hcore (basePull mobiusRel A)
    (basePull_definable S (mobiusRel_definable S) hA) (finite_vfib_basePull_mobius hfin)
  obtain ⟨M, hM⟩ := ncard_bound_on_Icc_of_core0 S hcore hA hfin ε⁻¹
  refine ⟨max M N, fun x => ?_⟩
  by_cases hx : |x 0| ≤ ε⁻¹
  · exact le_trans (hM x hx) (le_max_left _ _)
  · have hεpos : 0 < ε := hε
    have h2 : ε⁻¹ < |x 0| := lt_of_not_ge hx
    have hxpos : 0 < |x 0| := lt_trans (inv_pos.mpr hεpos) h2
    have hx0 : x 0 ≠ 0 := by
      intro h
      rw [h, abs_zero] at hxpos
      exact lt_irrefl 0 hxpos
    have h4 : 1 < ε * |x 0| := by
      have h3 := mul_lt_mul_of_pos_left h2 hεpos
      rwa [mul_inv_cancel₀ (ne_of_gt hεpos)] at h3
    have hinv : |(x 0)⁻¹| < ε := by
      rw [abs_inv, inv_lt_iff_one_lt_mul₀ hxpos]
      simpa only [mul_comm] using h4
    have h1 := hN (fun _ : Fin 1 => (x 0)⁻¹) (by simpa using hinv)
    rw [vfib_basePull_mobius (A := A) (u := fun _ : Fin 1 => (x 0)⁻¹) (by simpa using hx0)] at h1
    have hx' : (fun _ : Fin 1 => ((x 0)⁻¹)⁻¹) = x := by
      funext i
      rw [Subsingleton.elim i 0, inv_inv]
    rw [hx'] at h1
    exact le_trans h1 (le_max_right _ _)

/-- Uniform finiteness gives the local statement. -/
theorem core0_of_u1 (h : U1 S) : CORE0 S := by
  intro A hA hfin
  obtain ⟨M, hM⟩ := h A hA hfin
  exact ⟨1, one_pos, M, fun x _ => hM x⟩

/-- **Uniform finiteness over `ℝ` is equivalent to local boundedness at the origin.** -/
theorem u1_iff_core0 : U1 S ↔ CORE0 S :=
  ⟨core0_of_u1 S, u1_of_core0 S⟩

/-! ## 6. The statement of the target, in terms of `fiber` -/

/-- Membership in the `Space 1`-valued fibre agrees with membership in the `ℝ`-valued one. -/
theorem mem_fiber_iff (A : Set (Space 2)) (x : Space 1) (t : Space 1) :
    t ∈ fiber (m := 1) (n := 1) A x ↔ t 0 ∈ vfib A x := by
  rw [mem_vfib]
  show pair x t ∈ A ↔ snocPt x (t 0) ∈ A
  rw [show pair x t = snocPt x (t 0) from by rw [spaceOne_extCore t, pair_one_snocPt]]

theorem ncard_fiber_eq_ncard_vfib (A : Set (Space 2)) (x : Space 1) :
    (fiber (m := 1) (n := 1) A x).ncard = (vfib A x).ncard := by
  refine Set.ncard_congr (s := fiber (m := 1) (n := 1) A x) (t := vfib A x) (fun t _ => t 0) ?_ ?_ ?_
  · intro t ht
    exact (mem_fiber_iff A x t).mp ht
  · intro t₁ t₂ _ _ h
    rw [spaceOne_extCore t₁, spaceOne_extCore t₂, h]
  · intro y hy
    exact ⟨fun _ : Fin 1 => y, (mem_fiber_iff A x _).mpr (by simpa using hy), rfl⟩

theorem finite_fiber_iff_finite_vfib (A : Set (Space 2)) (x : Space 1) :
    (fiber (m := 1) (n := 1) A x).Finite ↔ (vfib A x).Finite := by
  have himg : (vfib A x) = (fun t : Space 1 => t 0) '' (fiber (m := 1) (n := 1) A x) := by
    ext y
    constructor
    · intro hy
      exact ⟨fun _ : Fin 1 => y, (mem_fiber_iff A x _).mpr (by simpa using hy), rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact (mem_fiber_iff A x t).mp ht
  have himg2 : (fiber (m := 1) (n := 1) A x) = (fun y : ℝ => (fun _ : Fin 1 => y)) '' (vfib A x) := by
    ext t
    constructor
    · intro ht
      exact ⟨t 0, (mem_fiber_iff A x t).mp ht, by rw [spaceOne_extCore t]⟩
    · rintro ⟨y, hy, rfl⟩
      exact (mem_fiber_iff A x _).mpr (by simpa using hy)
  constructor
  · intro h
    rw [himg]
    exact h.image _
  · intro h
    rw [himg2]
    exact h.image _

/-- **The target statement of the swarm is equivalent to `CORE0`.** -/
theorem u1_iff_core0_fiber :
    (∀ A : Set (Space 2), S.Definable 2 A → (∀ x : Space 1, (fiber (m := 1) (n := 1) A x).Finite) →
        ∃ M : ℕ, ∀ x : Space 1, (fiber (m := 1) (n := 1) A x).ncard ≤ M) ↔ CORE0 S := by
  have hU : (∀ A : Set (Space 2), S.Definable 2 A → (∀ x : Space 1, (fiber (m := 1) (n := 1) A x).Finite) →
        ∃ M : ℕ, ∀ x : Space 1, (fiber (m := 1) (n := 1) A x).ncard ≤ M) ↔ U1 S := by
    constructor
    · intro h A hA hfin
      obtain ⟨M, hM⟩ := h A hA (fun x => (finite_fiber_iff_finite_vfib A x).mpr (hfin x))
      exact ⟨M, fun x => by rw [← ncard_fiber_eq_ncard_vfib]; exact hM x⟩
    · intro h A hA hfin
      obtain ⟨M, hM⟩ := h A hA (fun x => (finite_fiber_iff_finite_vfib A x).mp (hfin x))
      exact ⟨M, fun x => by rw [ncard_fiber_eq_ncard_vfib]; exact hM x⟩
  rw [hU, u1_iff_core0]

/-! ## 7. Two further forms of the residual statement -/

/-- Uniform finiteness is equivalent to local boundedness at *every* base point. -/
theorem u1_iff_localBound :
    U1 S ↔ ∀ A : Set (Space 2), S.Definable 2 A → (∀ x : Space 1, (vfib A x).Finite) →
      ∀ a : Space 1, LocalBoundAt A a := by
  constructor
  · intro h A hA hfin a
    obtain ⟨M, hM⟩ := h A hA hfin
    exact ⟨1, one_pos, M, fun x _ => hM x⟩
  · intro h
    exact u1_of_core0 S (fun A hA hfin => h A hA hfin _)

/-- **It suffices to bound the fibre cardinalities on the unit interval** `|x| ≤ 1`: the
remaining tail `|x| > 1` is the unit interval of the inverted family `{(x⁻¹, t) | (x,t) ∈ A}`. -/
theorem u1_of_boundedOn_unit
    (h : ∀ A : Set (Space 2), S.Definable 2 A → (∀ x : Space 1, (vfib A x).Finite) →
      ∃ M : ℕ, ∀ x : Space 1, |x 0| ≤ 1 → (vfib A x).ncard ≤ M) : U1 S := by
  intro A hA hfin
  obtain ⟨M₁, hM₁⟩ := h A hA hfin
  obtain ⟨M₂, hM₂⟩ := h (basePull mobiusRel A)
    (basePull_definable S (mobiusRel_definable S) hA) (finite_vfib_basePull_mobius hfin)
  refine ⟨max M₁ M₂, fun x => ?_⟩
  by_cases hx : |x 0| ≤ 1
  · exact le_trans (hM₁ x hx) (le_max_left _ _)
  · have h2 : 1 < |x 0| := lt_of_not_ge hx
    have hxpos : 0 < |x 0| := lt_trans one_pos h2
    have hx0 : x 0 ≠ 0 := by
      intro hh
      rw [hh, abs_zero] at hxpos
      exact lt_irrefl 0 hxpos
    have hinv : |(x 0)⁻¹| ≤ 1 := by
      rw [abs_inv]
      exact inv_le_one_of_one_le₀ (le_of_lt h2)
    have h1 := hM₂ (fun _ : Fin 1 => (x 0)⁻¹) (by simpa using hinv)
    rw [vfib_basePull_mobius (A := A) (u := fun _ : Fin 1 => (x 0)⁻¹) (by simpa using hx0)] at h1
    have hx' : (fun _ : Fin 1 => ((x 0)⁻¹)⁻¹) = x := by
      funext i
      rw [Subsingleton.elim i 0, inv_inv]
    rw [hx'] at h1
    exact le_trans h1 (le_max_right _ _)

/-- The converse is immediate. -/
theorem boundedOn_unit_of_u1 (h : U1 S) :
    ∀ A : Set (Space 2), S.Definable 2 A → (∀ x : Space 1, (vfib A x).Finite) →
      ∃ M : ℕ, ∀ x : Space 1, |x 0| ≤ 1 → (vfib A x).ncard ≤ M := by
  intro A hA hfin
  obtain ⟨M, hM⟩ := h A hA hfin
  exact ⟨M, fun x _ => hM x⟩

/-- **Uniform finiteness is equivalent to a bound on the unit interval.** -/
theorem u1_iff_boundedOn_unit :
    U1 S ↔ ∀ A : Set (Space 2), S.Definable 2 A → (∀ x : Space 1, (vfib A x).Finite) →
      ∃ M : ℕ, ∀ x : Space 1, |x 0| ≤ 1 → (vfib A x).ncard ≤ M :=
  ⟨boundedOn_unit_of_u1 S, u1_of_boundedOn_unit S⟩

/-! ## 8. The finite-slope case of `CORE0` -/

/-- The *slope image* of `A`: the set of slopes `t/x` of points `(x,t) ∈ A` with `x ≠ 0`. -/
def slopeSet (A : Set (Space 2)) : Set ℝ :=
  {s : ℝ | ∃ p : Space 2, p ∈ A ∧ p 0 ≠ 0 ∧ p 1 / p 0 = s}

/-- **`CORE0` holds when the slope image is finite.**  If the fibre over `x ≠ 0` is injectively
mapped into `slopeSet A` by `t ↦ t/x`, the fibre has at most `#(slopeSet A)` points.  So the only
case of `CORE0` that remains is that of *infinitely many* slopes at the origin, i.e. of infinitely
many sheets accumulating there. -/
theorem core0_of_finite_slopes {A : Set (Space 2)} (hSlope : (slopeSet A).Finite) :
    LocalBoundAt A (fun _ : Fin 1 => (0 : ℝ)) := by
  refine ⟨1, one_pos, max (slopeSet A).ncard (vfib A (fun _ : Fin 1 => (0:ℝ))).ncard,
    fun x hx => ?_⟩
  by_cases hx0 : x 0 = 0
  · have hx' : x = fun _ : Fin 1 => (0 : ℝ) := by
      funext i
      rw [Subsingleton.elim i 0]
      exact hx0
    rw [hx']
    exact le_trans (le_max_right _ _) (le_refl _)
  · have himage : (fun t : ℝ => t / x 0) '' (vfib A x) ⊆ slopeSet A := by
      rintro s ⟨t, ht, rfl⟩
      exact ⟨snocPt x t, mem_vfib.mp ht, by simpa using hx0, by simp⟩
    have hinj : Set.InjOn (fun t : ℝ => t / x 0) (vfib A x) := by
      intro a _ b _ hab
      have h := congrArg (fun z => z * x 0) hab
      simpa [div_mul_cancel₀, hx0] using h
    have hcard : (vfib A x).ncard = ((fun t : ℝ => t / x 0) '' (vfib A x)).ncard :=
      hinj.ncard_image.symm
    calc (vfib A x).ncard = ((fun t : ℝ => t / x 0) '' (vfib A x)).ncard := hcard
      _ ≤ (slopeSet A).ncard := Set.ncard_le_ncard himage hSlope
      _ ≤ max (slopeSet A).ncard (vfib A (fun _ : Fin 1 => (0:ℝ))).ncard := le_max_left _ _

/-- **The punctured form**: the fibre cardinality at the origin itself is irrelevant; only the
behaviour in a punctured neighbourhood has to be controlled. -/
theorem core0_iff_punctured :
    CORE0 S ↔ ∀ A : Set (Space 2), S.Definable 2 A → (∀ x : Space 1, (vfib A x).Finite) →
      ∃ ε : ℝ, 0 < ε ∧ ∃ M : ℕ, ∀ x : Space 1, x 0 ≠ 0 → |x 0| < ε → (vfib A x).ncard ≤ M := by
  constructor
  · intro hcore A hA hfin
    obtain ⟨ε, hε, M, hM⟩ := hcore A hA hfin
    exact ⟨ε, hε, M, fun x _ hx => hM x (by simpa using hx)⟩
  · intro h A hA hfin
    obtain ⟨ε, hε, M, hM⟩ := h A hA hfin
    refine ⟨ε, hε, max M (vfib A (fun _ : Fin 1 => (0 : ℝ))).ncard, fun x hx => ?_⟩
    by_cases hx0 : x 0 = 0
    · have hx' : x = fun _ : Fin 1 => (0 : ℝ) := by
        funext i
        rw [Subsingleton.elim i 0]
        exact hx0
      rw [hx']
      exact le_max_right _ _
    · exact le_trans (hM x hx0 (by simpa using hx)) (le_max_left _ _)

/-- **In the vocabulary of `FibreCard.lean`**: local boundedness at `a` is the negation of `a`
being a *peak point* of the family.  `exists_peak_of_unbounded` and
`exists_ncard_bound_of_isCompact` give this only on a compact interval; the statement here is
pointwise, and `u1_iff_core0` turns "no peak point at the origin" into the global bound. -/
theorem peak_iff_not_localBound (A : Set (Space 2)) (a : Space 1) :
    (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ x : Space 1, |x 0 - a 0| < ε ∧ N < (vfib A x).ncard)
      ↔ ¬ LocalBoundAt A a := by
  constructor
  · rintro h ⟨ε, hε, M, hM⟩
    obtain ⟨x, hx, hbad⟩ := h ε hε M
    exact absurd (hM x hx) (not_le.mpr hbad)
  · intro h ε hε N
    by_contra hcon
    push Not at hcon
    exact h ⟨ε, hε, N, hcon⟩

/-- **The residual case of `CORE0` is the case of infinitely many slopes.**  Since a finite slope
set already gives `CORE0` (`core0_of_finite_slopes`), the local statement is equivalent to its
restriction to the families whose slope image is infinite — by 1D o-minimality the same as those
whose slope image contains a nondegenerate interval, i.e. the families with infinitely many sheets
through the origin. -/
theorem core0_iff_core0_infinite_slopes :
    CORE0 S ↔ ∀ A : Set (Space 2), S.Definable 2 A → (∀ x : Space 1, (vfib A x).Finite) →
      (slopeSet A).Infinite → LocalBoundAt A (fun _ : Fin 1 => (0 : ℝ)) := by
  constructor
  · intro h A hA hfin _
    exact h A hA hfin
  · intro h A hA hfin
    by_cases hS : (slopeSet A).Finite
    · exact core0_of_finite_slopes hS
    · exact h A hA hfin (Set.not_finite.mp hS)

end
end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.basePull_definable
#print axioms CountingOMinimal.vfib_basePull_shift
#print axioms CountingOMinimal.vfib_basePull_mobius
#print axioms CountingOMinimal.localBoundAt_of_core0
#print axioms CountingOMinimal.ncard_bound_on_Icc_of_core0
#print axioms CountingOMinimal.u1_of_core0
#print axioms CountingOMinimal.core0_of_u1
#print axioms CountingOMinimal.u1_iff_core0
#print axioms CountingOMinimal.u1_iff_core0_fiber
#print axioms CountingOMinimal.u1_iff_localBound
#print axioms CountingOMinimal.u1_iff_boundedOn_unit
#print axioms CountingOMinimal.core0_of_finite_slopes
#print axioms CountingOMinimal.core0_iff_punctured
#print axioms CountingOMinimal.peak_iff_not_localBound
#print axioms CountingOMinimal.core0_iff_core0_infinite_slopes
