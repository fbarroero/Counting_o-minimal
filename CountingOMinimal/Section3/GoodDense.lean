/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Uniform finiteness of finite fibres: the assembly half of Lê Loi's proof

Member m8 of swarm `smxd1yjce`, direction `d9`.

Lê Loi, *Lecture 1: O-minimal structures*, Theorem 2.10, proof of `(U_n)`, part 1
(`2.10.1`), final step: once the *good* points of the base are known to be definable and
dense, decompose the base into finitely many cells compatible with the good set.  Every open
cell meets the good set (density), hence is contained in it (compatibility), and at a good
point the fibre count is locally constant; an interval cell is connected, so the count is
constant on it.  The remaining cells are points, on which the count is bounded by its own
value.  Finitely many cells therefore give a uniform bound.

This file formalises that step.  Its only inputs are

* `D` — a definable set of base points, dense in `Space 1`,
* `LocConstCount A x` for `x ∈ D` — the fibre count of `A` is locally constant at `x`.

The two inputs on the other side (definability and density of the good set) are Lê Loi's
Claims 1 and 2.

No `sorry`, no `axiom`, no `native_decide`; nothing from the statement layer.
-/
import CountingOMinimal.Section3.BaseCase36
import CountingOMinimal.Section3.Obstructions
import CountingOMinimal.Section3.Planar
import CountingOMinimal.Section3.FibreCard

open Set Function
open scoped Topology

namespace CountingOMinimal
noncomputable section

variable {S : OMinStructure}

/-! ## 1. The fibre of `A ⊆ Space 2` over `x : Space 1` -/

/-- The vertical fibre of `A ⊆ ℝ²` over `x`, as a subset of `Space 1`. -/
abbrev fibOne (A : Set (Space 2)) (x : Space 1) : Set (Space 1) := fiber (m := 1) (n := 1) A x

/-! ## 2. Local constancy of the fibre count -/

/-- **The fibre count is locally constant at `x`**: some neighbourhood of `x` has constant
fibre cardinality. -/
def LocConstCount (A : Set (Space 2)) (x : Space 1) : Prop :=
  ∃ k : ℕ, ∀ᶠ x' in 𝓝 x, (fibOne A x').ncard = k

/-- If over a neighbourhood of `x` the fibre is exactly the range of `k` pointwise distinct
level functions, then the fibre count is locally constant at `x`.  This is the form in which
Lê Loi's *good* points (a fan of level functions covering the trace over a box) feed the
assembly. -/
theorem locConstCount_of_fan {A : Set (Space 2)} {x : Space 1} {k : ℕ}
    {t : Fin k → Space 1 → Space 1} {U : Set (Space 1)} (hU : U ∈ 𝓝 x)
    (hfib : ∀ x' ∈ U, fibOne A x' = Set.range (fun i => t i x'))
    (hinj : ∀ x' ∈ U, Function.Injective (fun i => t i x')) :
    LocConstCount A x := by
  classical
  refine ⟨k, ?_⟩
  filter_upwards [hU] with x' hx'
  rw [hfib x' hx']
  have himg : Set.range (fun i => t i x') = (fun i => t i x') '' (univ : Set (Fin k)) := by
    rw [Set.image_univ]
  rw [himg, Set.ncard_image_of_injective _ (hinj x' hx'), Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- **A locally constant count is constant on a connected set of base points.** -/
theorem locConstCount_eq_of_isPreconnected {A : Set (Space 2)} {C : Set (Space 1)}
    (hC : IsPreconnected C) (hlc : ∀ x ∈ C, LocConstCount A x)
    {x y : Space 1} (hx : x ∈ C) (hy : y ∈ C) :
    (fibOne A x).ncard = (fibOne A y).ncard := by
  classical
  have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp hC
  have hLCl : IsLocallyConstant (fun z : C => (fibOne A (z : Space 1)).ncard) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    obtain ⟨k, hk⟩ := hlc z z.2
    have hkz : (fibOne A (z : Space 1)).ncard = k := hk.self_of_nhds
    have hpre : ∀ᶠ w : C in 𝓝 z, (fibOne A (w : Space 1)).ncard = k :=
      Filter.Tendsto.eventually ((continuous_subtypeVal (p := fun w : Space 1 => w ∈ C)).tendsto z) hk
    filter_upwards [hpre] with w hw
    rw [show (fibOne A (w : Space 1)).ncard = k from hw, hkz]
  exact hLCl.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

/-! ## 3. The open interval cell of `Space 1` is open -/

theorem isOpen_eivl (l u : EReal) : IsOpen (eivl l u) := by
  have h : eivl l u = (fun x : Space 1 => ((x 0 : ℝ) : EReal)) ⁻¹' (Ioo l u) := rfl
  rw [h]
  exact isOpen_Ioo.preimage (continuous_coe_real_ereal.comp (continuous_apply 0))

/-! ## 4. The assembly -/

/-- **Assembly of uniform finiteness from a dense definable set of locally constant points.**

If `D` is a definable set of base points, dense in `Space 1`, and the fibre count of `A` is
locally constant at every point of `D`, then the fibre count of `A` is uniformly bounded. -/
theorem u1_of_dense_definable_locConst {A : Set (Space 2)} {D : Set (Space 1)}
    (hD : S.Definable 1 D) (hdense : Dense D) (hlc : ∀ x ∈ D, LocConstCount A x) :
    ∃ M : ℕ, ∀ x : Space 1, (fibOne A x).ncard ≤ M := by
  classical
  -- a cell partition of the base compatible with `D`
  obtain ⟨Dc, hcell, hdisj, hcov, hpart⟩ :=
    theorem36_one_family S (fun _ : Unit => D) (fun _ => hD)
  have hpartD : Partitions Dc D := hpart ()
  -- every cell carries a bound
  have hbdd : ∀ C ∈ Dc, ∃ M : ℕ, ∀ x ∈ C, (fibOne A x).ncard ≤ M := by
    intro C hC
    obtain ⟨d, hd⟩ := hcell C hC
    rcases isCell_one_cases hd with ⟨r, rfl⟩ | ⟨l, u, hlu, rfl⟩
    · -- a point cell
      refine ⟨(fibOne A (fun _ : Fin 1 => r)).ncard, ?_⟩
      intro x hx
      have hxr : x = (fun _ : Fin 1 => r) := by
        have hx0 : x 0 = r := by simpa [singl] using hx
        funext i
        rw [Subsingleton.elim i 0]
        exact hx0
      rw [hxr]
    · -- an interval cell meets `D` by density, so lies in `D`; it is connected
      have hopen : IsOpen (eivl l u) := isOpen_eivl l u
      obtain ⟨x₀, hx₀, -⟩ := eivl_two_points hlu
      have hne : (eivl l u).Nonempty := ⟨x₀, hx₀⟩
      have hsub : eivl l u ⊆ D := by
        rcases hpartD (eivl l u) hC with hsub | hdis
        · exact hsub
        · exfalso
          obtain ⟨z, hzD, hzC⟩ := hdense.exists_mem_open hopen hne
          exact Set.disjoint_left.mp hdis hzC hzD
      refine ⟨(fibOne A x₀).ncard, fun x hx => ?_⟩
      have hpre : IsPreconnected (eivl l u) := IsCell.isPreconnected hd
      exact le_of_eq (locConstCount_eq_of_isPreconnected hpre (fun z hz => hlc z (hsub hz)) hx hx₀)
  choose M hM using hbdd
  refine ⟨Dc.sup (fun C => if h : C ∈ Dc then M C h else 0), fun x => ?_⟩
  obtain ⟨C, hC, hxC⟩ := hcov x
  have hval : (if h : C ∈ Dc then M C h else 0) = M C hC := dite_eq_left hC
  refine le_trans (hM C hC x hxC) ?_
  rw [← hval]
  exact Finset.le_sup (f := fun C => if h : C ∈ Dc then M C h else 0) hC

/-! ## 5. Good points (Lê Loi, Theorem 2.10, part `2.10.1`) -/

/-- **A good base point**: over some open neighbourhood the fibre of `A` is exactly the range of
finitely many continuous real-valued level functions which are pointwise distinct.  This is
Lê Loi's notion in the proof of `(U_n)`. -/
def Good (A : Set (Space 2)) (x : Space 1) : Prop :=
  ∃ (k : ℕ) (t : Fin k → Space 1 → ℝ) (U : Set (Space 1)),
    IsOpen U ∧ x ∈ U ∧ (∀ i, ContinuousOn (t i) U) ∧
      (∀ y ∈ U, vfib A y = Set.range (fun i => t i y)) ∧
        (∀ y ∈ U, Function.Injective (fun i => t i y))

/-- A good point has locally constant fibre count. -/
theorem locConstCount_of_good {A : Set (Space 2)} {x : Space 1} (h : Good A x) :
    LocConstCount A x := by
  obtain ⟨k, t, U, hUo, hxU, hcont, hfib, hinj⟩ := h
  refine ⟨k, ?_⟩
  filter_upwards [hUo.mem_nhds hxU] with y hy
  have h1 : (vfib A y).ncard = k := by
    rw [hfib y hy, Set.ncard_range_of_injective (hinj y hy), Nat.card_eq_fintype_card,
      Fintype.card_fin]
  rwa [← ncard_vfib_eq]

/-! ## 6. The count strata and their level functions -/

/-- The parameters at which the `j`-th level function of the `m`-th stratum is discontinuous. -/
def levelDisc (S : OMinStructure) {A : Set (Space 2)} (hA : S.Definable 2 A) (m : ℕ) (j : Fin m) :
    Set (Space 1) :=
  (fun t : ℝ => (fun _ : Fin 1 => t)) '' {t : ℝ | ¬ ContinuousAt (levelReal S hA m j) t}

theorem finite_levelDisc (S : OMinStructure) {A : Set (Space 2)} (hA : S.Definable 2 A) (m : ℕ)
    (j : Fin m) : (levelDisc S hA m j).Finite :=
  (levelReal_finite_disc S hA m j).image _

theorem mem_levelDisc {S : OMinStructure} {A : Set (Space 2)} {hA : S.Definable 2 A} {m : ℕ}
    {j : Fin m} {x : Space 1} :
    x ∈ levelDisc S hA m j ↔ ¬ ContinuousAt (levelReal S hA m j) (x 0) := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    simpa using ht
  · intro hx
    exact ⟨x 0, by simpa using hx, spaceOne_const x⟩

/-- The open piece of the `m`-th stratum on which every level function is continuous. -/
def goodCore (S : OMinStructure) {A : Set (Space 2)} (hA : S.Definable 2 A) (m : ℕ) :
    Set (Space 1) :=
  interior (countEq A m) ∩ (⋃ j : Fin m, levelDisc S hA m j)ᶜ

theorem finite_iUnion_levelDisc (S : OMinStructure) {A : Set (Space 2)} (hA : S.Definable 2 A)
    (m : ℕ) : (⋃ j : Fin m, levelDisc S hA m j).Finite :=
  Set.finite_iUnion (fun j => finite_levelDisc S hA m j)

theorem isOpen_goodCore (S : OMinStructure) {A : Set (Space 2)} (hA : S.Definable 2 A) (m : ℕ) :
    IsOpen (goodCore S hA m) :=
  isOpen_interior.inter (finite_iUnion_levelDisc S hA m).isClosed.isOpen_compl

/-- **Every point of the core is good.**  On the core the count is exactly `m`, the `m` level
functions enumerate the fibre, and they are continuous there. -/
theorem good_of_mem_goodCore (S : OMinStructure) {A : Set (Space 2)} (hA : S.Definable 2 A)
    (hfin : ∀ x : Space 1, (vfib A x).Finite) {m : ℕ} {x : Space 1}
    (hx : x ∈ goodCore S hA m) : Good A x := by
  refine ⟨m, fun j y => levelFun S hA m j y, goodCore S hA m, isOpen_goodCore S hA m, hx, ?_, ?_, ?_⟩
  · -- continuity of every level function on the core
    intro j y hy
    have hy2 : y ∉ ⋃ j : Fin m, levelDisc S hA m j := hy.2
    have hcont : ContinuousAt (levelReal S hA m j) (y 0) := by
      by_contra h
      exact hy2 (Set.mem_iUnion.mpr ⟨j, mem_levelDisc.mpr h⟩)
    have h1 : ContinuousAt (fun z : Space 1 => levelReal S hA m j (z 0)) y :=
      ContinuousAt.comp (f := fun z : Space 1 => z 0) (x := y) hcont
        (continuous_apply (0 : Fin 1)).continuousAt
    have h2 : ContinuousAt (fun z : Space 1 => levelFun S hA m j z) y := by
      simpa [levelReal, levelFun, spaceOne_const] using h1
    exact h2.continuousWithinAt
  · -- the fibre is the range of the level functions
    intro y hy
    have hyc : y ∈ countEq A m := interior_subset hy.1
    have hcard : (vfib A y).ncard = m := (countEq_iff (hfin y) m).mp hyc
    rw [← (enumFun_spec S hA m (hfin y) hcard).2]
    rfl
  · -- pointwise injectivity
    intro y hy
    have hyc : y ∈ countEq A m := interior_subset hy.1
    have hcard : (vfib A y).ncard = m := (countEq_iff (hfin y) m).mp hyc
    exact (enumFun_spec S hA m (hfin y) hcard).1.injective
/-! ## 7. Good points are dense -/

theorem isOpen_realView {W : Set (Space 1)} (h : IsOpen W) : IsOpen (realView W) := by
  have himg : spaceOneHomeo '' W = realView W := by
    ext t
    constructor
    · rintro ⟨p, hp, rfl⟩
      show (fun _ : Fin 1 => p 0) ∈ W
      rwa [spaceOne_const]
    · intro ht
      exact ⟨fun _ => t, by simpa [realView] using ht, by simp [spaceOneHomeo_apply]⟩
  rw [← himg]
  exact spaceOneHomeo.isOpen_image.mpr h

theorem finite_realView {F : Set (Space 1)} (h : F.Finite) : (realView F).Finite := by
  have himg : realView F = (fun x : Space 1 => x 0) '' F := by
    ext t
    constructor
    · intro ht
      exact ⟨fun _ => t, by simpa [realView] using ht, by simp⟩
    · rintro ⟨x, hx, rfl⟩
      show (fun _ : Fin 1 => x 0) ∈ F
      rwa [spaceOne_const]
  rw [himg]
  exact h.image _

theorem eivl_subset_of_Ioo_subset_realView {A : Set (Space 1)} {a b : ℝ}
    (h : Set.Ioo a b ⊆ realView A) : eivl (a : EReal) (b : EReal) ⊆ A := by
  intro x hx
  have hx' : x 0 ∈ Set.Ioo a b := by simpa [eivl, EReal.coe_lt_coe_iff] using hx
  have h2 : (fun _ : Fin 1 => x 0) ∈ A := h hx'
  rwa [show (fun _ : Fin 1 => x 0) = x from spaceOne_const x] at h2

/-- **The good points are dense.**  Lê Loi's Claim 2 (`2.10.1`), here obtained from the
one-dimensional Baire property (`exists_interval_of_cover`) and the finiteness of the
discontinuity set of each level function (`finite_discontinuities`): the strata on which the
fibre count is locally constant cover a dense open set, and off the finitely many
discontinuities of the `m` level functions every point of such a stratum is good. -/
theorem dense_iUnion_goodCore (S : OMinStructure) {A : Set (Space 2)} (hA : S.Definable 2 A)
    (hfin : ∀ x : Space 1, (vfib A x).Finite) :
    Dense (⋃ m, goodCore S hA m) := by
  rw [dense_iff_inter_open]
  rintro W hWo ⟨x₀, hx₀W⟩
  have hRo : IsOpen (realView W) := isOpen_realView hWo
  have hRne : (realView W).Nonempty :=
    ⟨x₀ 0, by show (fun _ : Fin 1 => x₀ 0) ∈ W; rwa [spaceOne_const]⟩
  obtain ⟨t₀, ht₀⟩ := hRne
  obtain ⟨u, v, huv, huvsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hRo.mem_nhds ht₀)
  -- the count strata cover the interval
  have hBdef : ∀ m : ℕ,
      S.Definable 1 {x : Space 1 | x 0 ∈ realView (countEq A m) ∩ Set.Ioo u v} := by
    intro m
    have h := S.definable_inter (definable_countEq S hA m) (definable_Ioo S u v)
    convert h using 2
    ext x
    simp only [mem_ofPred_eq, Set.mem_inter_iff, realView]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rwa [spaceOne_const] at h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rwa [spaceOne_const], h2⟩
  have hcover : Set.Ioo u v ⊆ ⋃ m, (realView (countEq A m) ∩ Set.Ioo u v) := by
    intro t ht
    have hcard := hfin (fun _ : Fin 1 => t)
    refine Set.mem_iUnion.mpr ⟨(vfib A (fun _ : Fin 1 => t)).ncard, ?_⟩
    refine ⟨?_, ht⟩
    show (fun _ : Fin 1 => t) ∈ countEq A (vfib A (fun _ : Fin 1 => t)).ncard
    exact (countEq_iff hcard _).mpr rfl
  obtain ⟨m, a, b, hab, habsub⟩ :=
    exists_interval_of_cover S (fun m => realView (countEq A m) ∩ Set.Ioo u v) hBdef
      (huv.1.trans huv.2) hcover
  -- a point of `(a,b)` avoiding the finitely many discontinuities of the level functions
  have hFin : (realView (⋃ j : Fin m, levelDisc S hA m j)).Finite :=
    finite_realView (finite_iUnion_levelDisc S hA m)
  obtain ⟨t, htI, htF⟩ := (Set.Ioo_infinite hab).sdiff hFin |>.nonempty
  refine ⟨fun _ : Fin 1 => t, ⟨?_, ?_⟩⟩
  · have h2 : t ∈ Set.Ioo u v := (habsub htI).2
    have h3 : t ∈ realView W := huvsub h2
    simpa [realView] using h3
  · refine Set.mem_iUnion.mpr ⟨m, ?_⟩
    have hsub : eivl (a : EReal) (b : EReal) ⊆ countEq A m :=
      eivl_subset_of_Ioo_subset_realView (fun z hz => (habsub hz).1)
    refine ⟨interior_maximal hsub (isOpen_eivl _ _) ?_, ?_⟩
    · simpa [eivl, EReal.coe_lt_coe_iff] using htI
    · intro hmem
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
      refine htF ?_
      show (fun _ : Fin 1 => t) ∈ (⋃ j : Fin m, levelDisc S hA m j)
      exact Set.mem_iUnion.mpr ⟨j, hj⟩

/-- **The good points are dense** — Lê Loi's Claim 2. -/
theorem dense_good (S : OMinStructure) {A : Set (Space 2)} (hA : S.Definable 2 A)
    (hfin : ∀ x : Space 1, (vfib A x).Finite) : Dense {x : Space 1 | Good A x} :=
  (dense_iUnion_goodCore S hA hfin).mono (fun x hx => by
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
    exact good_of_mem_goodCore S hA hfin hm)

/-! ## 8. Uniform finiteness from a definable dense set of good points -/

/-- **U₁ from "the good set is definable and dense"** (Lê Loi's two claims, Theorem 2.10,
part `2.10.1`, assembled).  The density half is `dense_good` and needs nothing beyond
one-dimensional o-minimality; the definability half is Lê Loi's Claim 1, which is where the
normal points of van den Dries 3.2.12 enter. -/
theorem u1_of_good_definable_dense
    (h : ∀ (A : Set (Space 2)), S.Definable 2 A → (∀ x : Space 1, (vfib A x).Finite) →
      ∃ D : Set (Space 1), S.Definable 1 D ∧ Dense D ∧ ∀ x ∈ D, Good A x) :
    ∀ (A : Set (Space 2)), S.Definable 2 A →
      (∀ x : Space 1, (fiber (m := 1) (n := 1) A x).Finite) →
      ∃ M : ℕ, ∀ x : Space 1, (fiber (m := 1) (n := 1) A x).ncard ≤ M := by
  intro A hA hfin
  have hfin' : ∀ x : Space 1, (vfib A x).Finite := fun x => (finite_vfib_iff A x).mpr (hfin x)
  obtain ⟨D, hD, hdense, hgood⟩ := h A hA hfin'
  exact u1_of_dense_definable_locConst hD hdense
    (fun x hx => locConstCount_of_good (hgood x hx))
/-! ## 9. The good set is open, and the single remaining definability input -/

theorem isOpen_goodSet {A : Set (Space 2)} : IsOpen {x : Space 1 | Good A x} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨k, t, U, hUo, hxU, hcont, hfib, hinj⟩
  refine Filter.mem_of_superset (hUo.mem_nhds hxU) ?_
  intro y hy
  exact ⟨k, t, U, hUo, hy, hcont, hfib, hinj⟩

/-- **The single remaining definability input** (Lê Loi's Claim 1, `2.10.1`): the set of good
points of a definable family with finite fibres is definable.  In Lê Loi's proof this is where
the *normal* points of van den Dries 3.2.12 enter: the index of the first bad sheet is replaced
by the topological condition "some point of the fibre closure is not normal". -/
def GoodDefinable (S : OMinStructure) : Prop :=
  ∀ (A : Set (Space 2)), S.Definable 2 A → (∀ x : Space 1, (vfib A x).Finite) →
    S.Definable 1 {x : Space 1 | Good A x}

/-- **`GoodDefinable` puts the count locally constant off a finite set** — the residual statement
of the normal-points direction (`FibreCountLocallyConstantOffFinite`): the good set is open and
dense, so its complement is a definable closed set with empty interior, hence finite in one
dimension. -/
theorem locConstCount_off_finite_of_goodDefinable (h : GoodDefinable S) :
    ∀ (A : Set (Space 2)), S.Definable 2 A → (∀ x : Space 1, (vfib A x).Finite) →
      ∃ F : Set (Space 1), S.Definable 1 F ∧ F.Finite ∧
        ∀ x : Space 1, x ∉ F → LocConstCount A x := by
  intro A hA hfin
  have hGdef : S.Definable 1 {x : Space 1 | Good A x} := h A hA hfin
  have hGdense : Dense {x : Space 1 | Good A x} := dense_good S hA hfin
  have hFdef : S.Definable 1 {x : Space 1 | ¬ Good A x} := S.definable_compl 1 hGdef
  have hFint : interior {x : Space 1 | ¬ Good A x} = ∅ := hGdense.interior_compl
  -- the real view of the bad set contains no nondegenerate interval
  have hFRdef : S.Definable 1
      {x : Space 1 | x 0 ∈ realView {y : Space 1 | ¬ Good A y}} := by
    convert hFdef using 2
    ext x
    simp only [mem_ofPred_eq, realView]
    rw [spaceOne_const]
  have hFR : (realView {y : Space 1 | ¬ Good A y}).Finite := by
    refine definable_finite_of_no_interval S hFRdef ?_
    intro a b hab hsub
    have hsubF : eivl (a : EReal) (b : EReal) ⊆ {y : Space 1 | ¬ Good A y} := by
      intro x hx
      have hx' : x 0 ∈ Set.Ioo a b := by simpa [eivl, EReal.coe_lt_coe_iff] using hx
      have h2 : (fun _ : Fin 1 => x 0) ∈ {y : Space 1 | ¬ Good A y} := hsub hx'
      rwa [spaceOne_const] at h2
    have hm : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
    have hmem : (fun _ : Fin 1 => (a + b) / 2) ∈ eivl (a : EReal) (b : EReal) := by
      simpa [eivl, EReal.coe_lt_coe_iff] using hm
    have hne : (interior {y : Space 1 | ¬ Good A y}).Nonempty :=
      ⟨_, interior_maximal hsubF (isOpen_eivl (a : EReal) (b : EReal)) hmem⟩
    rw [hFint] at hne
    exact hne.ne_empty rfl
  refine ⟨{y : Space 1 | ¬ Good A y}, hFdef, ?_, fun x hx => locConstCount_of_good ?_⟩
  · -- finiteness transfers back through the coordinate bijection
    have himg : realView {y : Space 1 | ¬ Good A y} = (fun x : Space 1 => x 0) ''
        {y : Space 1 | ¬ Good A y} := by
      ext t
      constructor
      · intro ht
        exact ⟨fun _ => t, by simpa [realView] using ht, by simp⟩
      · rintro ⟨x, hx, rfl⟩
        show (fun _ : Fin 1 => x 0) ∈ {y : Space 1 | ¬ Good A y}
        rwa [spaceOne_const]
    rw [himg] at hFR
    exact Set.Finite.of_finite_image hFR (fun x _ y _ hxy => by
      have h1 : x = (fun _ : Fin 1 => x 0) := (spaceOne_const x).symm
      rw [h1, hxy, spaceOne_const])
  · exact Classical.not_not.mp hx

/-- **`U₁` from the single remaining input `GoodDefinable`.**  This is Lê Loi's Theorem 2.10,
part `2.10.1`: the density half (`dense_good`) and the assembly
(`u1_of_dense_definable_locConst`) are proved here, and only the definability of the good set is
assumed. -/
theorem u1_of_goodDefinable (h : GoodDefinable S) :
    ∀ (A : Set (Space 2)), S.Definable 2 A →
      (∀ x : Space 1, (fiber (m := 1) (n := 1) A x).Finite) →
      ∃ M : ℕ, ∀ x : Space 1, (fiber (m := 1) (n := 1) A x).ncard ≤ M :=
  u1_of_good_definable_dense (fun A hA hfin =>
    ⟨_, h A hA hfin, dense_good S hA hfin, fun x hx => hx⟩)

/-! ## 9'. Two corollaries of density that need no definability -/

/-- Good points have locally constant count (restated as a subset). -/
theorem good_subset_locConst {A : Set (Space 2)} :
    {x : Space 1 | Good A x} ⊆ {x : Space 1 | LocConstCount A x} :=
  fun x hx => locConstCount_of_good hx

/-- **The fibre count is locally constant on a dense set of base points**, unconditionally for
every definable family with finite fibres.  This is the strongest unconditional form of the
`FibreCountLocallyConstantOffFinite` residual: only "off a finite set" is still missing. -/
theorem dense_locConstCount (S : OMinStructure) {A : Set (Space 2)} (hA : S.Definable 2 A)
    (hfin : ∀ x : Space 1, (vfib A x).Finite) :
    Dense {x : Space 1 | LocConstCount A x} :=
  (dense_good S hA hfin).mono good_subset_locConst

/-- The bad set is closed. -/
theorem isClosed_notGood {A : Set (Space 2)} : IsClosed {x : Space 1 | ¬ Good A x} :=
  isOpen_goodSet.isClosed_compl

/-- The bad set has empty interior. -/
theorem interior_notGood (S : OMinStructure) {A : Set (Space 2)} (hA : S.Definable 2 A)
    (hfin : ∀ x : Space 1, (vfib A x).Finite) :
    interior {x : Space 1 | ¬ Good A x} = ∅ :=
  (dense_good S hA hfin).interior_compl

/-! ## 10. The paper's Theorem 3.6 at `n = 2` from the same input -/

/-- **Theorem 3.6 at `n = 2`** (Barroero–Widmer) from `GoodDefinable`, through the uniform fibre
bound `u1_of_goodDefinable` and the already verified `Planar.theorem36_two_of_fibre_bound`. -/
theorem theorem36_two_of_goodDefinable (h : GoodDefinable S) {A : Set (Space 2)}
    (hA : S.Definable 2 A) (hfin : ∀ x : Space 1, (vfib A x).Finite) :
    ∃ D : Finset (Set (Space 2)), IsCellPartitionAdapted S 2 D A := by
  obtain ⟨M, hM⟩ := u1_of_goodDefinable (S := S) h A hA
    (fun x => (finite_vfib_iff A x).mp (hfin x))
  exact theorem36_two_of_fibre_bound S hA hfin
    (fun x => by rw [ncard_vfib_eq]; exact hM x)

/-! ## 11. Axiom audit -/

#print axioms CountingOMinimal.locConstCount_of_fan
#print axioms CountingOMinimal.u1_of_dense_definable_locConst
#print axioms CountingOMinimal.locConstCount_of_good
#print axioms CountingOMinimal.good_of_mem_goodCore
#print axioms CountingOMinimal.dense_iUnion_goodCore
#print axioms CountingOMinimal.dense_good
#print axioms CountingOMinimal.u1_of_good_definable_dense
#print axioms CountingOMinimal.isOpen_goodSet
#print axioms CountingOMinimal.locConstCount_off_finite_of_goodDefinable
#print axioms CountingOMinimal.u1_of_goodDefinable
#print axioms CountingOMinimal.theorem36_two_of_goodDefinable
#print axioms CountingOMinimal.dense_locConstCount
#print axioms CountingOMinimal.isClosed_notGood
#print axioms CountingOMinimal.interior_notGood

end
end CountingOMinimal
