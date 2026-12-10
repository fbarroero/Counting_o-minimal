/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# The unconditional base of the uniform component bound (Barroero--Widmer §3, Cor. 3.13, n = 1)

Member m3 of swarm smxbt84c6, direction d4.

What is here (all machine checked, no `sorry`, no statement-layer theorem used):

* `components_card_le_of_preconnected_cover` (any topological space):
  a set covered by `h` preconnected pieces has at most `h` connected components.
* `card_le_card_components_of_finite` (any T1 space):
  a finite set has as many points as connected components.
* `spaceOneHomeo`, `spaceOneHomeo_apply`, `fun_fin_one_ext`: `Space 1 = Fin 1 → ℝ` is `ℝ`.
* `components_card_le_of_definable_one`: a *definable* subset of `Space 1` has at most `h`
  components, `h` the o-minimality bound.  This is the `k = 0` case of the headline with the
  explicit bound.
* `finite_components_fiber`: **every fibre of a definable family has finitely many components**.
  This is the hypothesis d1's reduction (`uniform bound on the boundary fibres`) needs.
* `uniform_component_bound_k0`: the headline at `k = 0`, unconditionally.
* `definable_subset_nat_finite`, `not_definable_nat`: the obstruction — a definable subset of
  `ℕ ⊆ ℝ` is finite, so no definable "count/cardinality" function can take infinitely many
  values.  The tempting shortcut "the image of `a ↦ #components(W_a)` is definable in `ℝ`,
  hence a finite union of intervals, hence finite" is therefore not available.
* `uf_of_uniform_component_bound`: the headline implies uniform finiteness of finite fibres
  (the converse is d1's reduction), so the two are *equivalent* and neither is the easier one.
-/
import CountingOMinimal.Section3.Elementary

open Set Function
namespace CountingOMinimal
noncomputable section

variable (S : OMinStructure)

/-! ## 1. Finitely many components from finitely many preconnected pieces -/

/-- **General.**  If `s` is covered by `h` preconnected pieces then `s` has at most `h`
connected components.  (A preconnected set lies in a single component, so each component
meets at least one piece and the assignment piece ↦ component is onto.) -/
theorem components_card_le_of_preconnected_cover {X : Type*} [TopologicalSpace X] {s : Set X}
    {h : ℕ} (J : Fin h → Set X) (hpre : ∀ k, IsPreconnected (J k)) (hs : s = ⋃ k, J k) :
    ENat.card (ConnectedComponents ↥s) ≤ (h : ENat) := by
  classical
  have hsub : ∀ k, J k ⊆ s := fun k x hx => hs.symm ▸ mem_iUnion.mpr ⟨k, hx⟩
  have hkey : ∀ (k : Fin h) (x y : ↥s), (x : X) ∈ J k → (y : X) ∈ J k →
      (x : ConnectedComponents ↥s) = (y : ConnectedComponents ↥s) := by
    intro k x y hx hy
    have hmem : (y : X) ∈ connectedComponentIn s (x : X) :=
      (hpre k).subset_connectedComponentIn hx (hsub k) hy
    rw [connectedComponentIn_eq_image (F := s) x.2] at hmem
    obtain ⟨z, hz, hzy⟩ := hmem
    have hzy' : z = y := Subtype.ext hzy
    subst hzy'
    exact (ConnectedComponents.coe_eq_coe'.mpr hz).symm
  by_cases hsne : s.Nonempty
  · haveI : Nonempty ↥s := ⟨⟨hsne.some, hsne.some_mem⟩⟩
    set g : Fin h → ConnectedComponents ↥s := fun k =>
      if hk : (J k).Nonempty then
        ConnectedComponents.mk ⟨Classical.choose hk, hsub k (Classical.choose_spec hk)⟩
      else Classical.arbitrary _ with hg
    have hsurj : Surjective g := by
      intro c
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      have hx : (x : X) ∈ ⋃ k, J k := hs ▸ x.2
      obtain ⟨k, hk⟩ := mem_iUnion.mp hx
      refine ⟨k, ?_⟩
      have hne : (J k).Nonempty := ⟨x.1, hk⟩
      have hgk : g k = ConnectedComponents.mk
          ⟨Classical.choose hne, hsub k (Classical.choose_spec hne)⟩ := by
        rw [hg]
        exact dif_pos hne
      rw [hgk]
      exact hkey k _ x (Classical.choose_spec hne) hk
    have hinj : Function.Injective (fun c => Classical.choose (hsurj c)) := by
      intro b1 b2 h
      have h1 : g (Classical.choose (hsurj b1)) = b1 := Classical.choose_spec (hsurj b1)
      have h2 : g (Classical.choose (hsurj b2)) = b2 := Classical.choose_spec (hsurj b2)
      rw [← h1, ← h2]
      exact congrArg g h
    calc ENat.card (ConnectedComponents ↥s) ≤ ENat.card (Fin h) :=
          ENat.card_le_card_of_injective hinj
      _ = (h : ENat) := by simp
  · have hE : s = ∅ := Set.not_nonempty_iff_eq_empty.mp hsne
    haveI : IsEmpty ↥s := by rw [hE]; infer_instance
    haveI : IsEmpty (ConnectedComponents ↥s) :=
      ConnectedComponents.isEmpty_iff_isEmpty.mpr ‹IsEmpty ↥s›
    have h0 : ENat.card (ConnectedComponents ↥s) = 0 :=
      (ENat.card_eq_zero_iff_empty (ConnectedComponents ↥s)).mpr inferInstance
    rw [h0]
    exact bot_le

/-- **General.**  A finite subset of a `T1` space has as many points as connected components:
the subspace is finite, hence discrete, hence its components are the singletons, so `x ↦ [x]`
is injective. -/
theorem card_le_card_components_of_finite {X : Type*} [TopologicalSpace X] [T1Space X] {s : Set X}
    (hs : s.Finite) : ENat.card ↥s ≤ ENat.card (ConnectedComponents ↥s) := by
  haveI : Finite ↥s := hs.to_subtype
  haveI : DiscreteTopology ↥s := Finite.instDiscreteTopology
  haveI : TotallyDisconnectedSpace ↥s := inferInstance
  refine ENat.card_le_card_of_injective
    (f := fun x : ↥s => (x : ConnectedComponents ↥s)) ?_
  intro x y hxy
  have hx : x ∈ connectedComponent y := ConnectedComponents.coe_eq_coe'.mp hxy
  rw [connectedComponent_eq_singleton] at hx
  simpa using hx

/-! ## 2. `Space 1 = Fin 1 → ℝ` is `ℝ` -/

/-- A point of `Space 1` is its value at `0`. -/
theorem fun_fin_one_ext {x : Space 1} : (fun _ : Fin 1 => x 0) = x := by
  funext i
  rw [Subsingleton.elim i 0]

/-- `Space 1` is homeomorphic to `ℝ` (evaluation at the unique index). -/
def spaceOneHomeo : Space 1 ≃ₜ ℝ := Homeomorph.funUnique (Fin 1) ℝ

@[simp] theorem spaceOneHomeo_apply (x : Space 1) : spaceOneHomeo x = x 0 := by
  simp [spaceOneHomeo]

theorem spaceOneHomeo_symm_apply (t : ℝ) : spaceOneHomeo.symm t = fun _ : Fin 1 => t := rfl

theorem spaceOneHomeo_symm_spaceOneHomeo (r : Space 1) :
    spaceOneHomeo.symm (spaceOneHomeo r) = r := by
  rw [spaceOneHomeo_symm_apply, spaceOneHomeo_apply, fun_fin_one_ext]

theorem spaceOneHomeo_spaceOneHomeo_symm (t : ℝ) :
    spaceOneHomeo (spaceOneHomeo.symm t) = t := by
  rw [spaceOneHomeo_symm_apply, spaceOneHomeo_apply]

/-- **A definable subset of `ℝ¹` has at most `h` components**, `h` the o-minimality bound of
the axiom `ominimal`.  This is the `k = 0` case of Corollary 3.13 with its explicit constant. -/
theorem components_card_le_of_definable_one (A : Set (Space 1)) (hA : S.Definable 1 A) :
    ∃ h : ℕ, ENat.card (ConnectedComponents ↥A) ≤ (h : ENat) := by
  classical
  obtain ⟨h, I, hI, hIeq⟩ := S.ominimal A hA
  -- the o-minimality pieces of `A`, pulled back to `Space 1` along the homeomorphism
  have hAeq : A = ⋃ k, spaceOneHomeo ⁻¹' (I k) := by
    ext x
    simp only [mem_iUnion, mem_preimage]
    constructor
    · intro hx
      have hx' : spaceOneHomeo x ∈ ({t : ℝ | (fun _ : Fin 1 => t) ∈ A}) := by
        show (fun _ : Fin 1 => spaceOneHomeo x) ∈ A
        rw [spaceOneHomeo_apply, fun_fin_one_ext]
        exact hx
      rw [hIeq] at hx'
      obtain ⟨k, hk⟩ := mem_iUnion.mp hx'
      exact ⟨k, hk⟩
    · rintro ⟨k, hk⟩
      have hx' : spaceOneHomeo x ∈ ({t : ℝ | (fun _ : Fin 1 => t) ∈ A}) := by
        rw [hIeq]
        exact mem_iUnion.mpr ⟨k, hk⟩
      have hx'' : (fun _ : Fin 1 => spaceOneHomeo x) ∈ A := hx'
      rw [spaceOneHomeo_apply, fun_fin_one_ext] at hx''
      exact hx''
  refine ⟨h, components_card_le_of_preconnected_cover _ (fun k => ?_) hAeq⟩
  have himg : spaceOneHomeo ⁻¹' (I k) = spaceOneHomeo.symm '' (I k) := by
    ext r
    constructor
    · intro hr
      exact ⟨spaceOneHomeo r, hr, spaceOneHomeo_symm_spaceOneHomeo r⟩
    · rintro ⟨t, ht, rfl⟩
      simpa [spaceOneHomeo_spaceOneHomeo_symm] using ht
  rw [himg]
  exact (hI k).isPreconnected.image _ spaceOneHomeo.symm.continuous.continuousOn

/-- **Every fibre of a definable family of subsets of `ℝ` has finitely many components.**
Lemma 3.1 (vi) plus the `k = 0` case.  This is the hypothesis of d1's reduction. -/
theorem finite_components_fiber {k : ℕ} {W : Set (Space (k + 1))} (hW : S.Definable (k + 1) W)
    (a : Space k) : ENat.card (ConnectedComponents ↥(fiber W a)) < ⊤ := by
  obtain ⟨h, hh⟩ := components_card_le_of_definable_one S (fiber W a) (lemma_3_1_vi_proof S hW a)
  exact lt_of_le_of_lt hh (by simp)

/-- **The headline at `k = 0`**, unconditionally: a definable subset of `ℝ` has a bounded
number of components (there is only one value of the parameter). -/
theorem uniform_component_bound_k0 {W : Set (Space (0 + 1))} (hW : S.Definable (0 + 1) W) :
    ∃ M : ℕ, ∀ a : Space 0, ENat.card (ConnectedComponents ↥(fiber W a)) ≤ (M : ENat) := by
  obtain ⟨h, hh⟩ := components_card_le_of_definable_one S (fiber W default)
    (lemma_3_1_vi_proof S hW default)
  refine ⟨h, fun a => ?_⟩
  have ha : a = default := Subsingleton.elim _ _
  rw [ha]
  exact hh

/-! ## 3. Uniform finiteness of finite fibres is *equivalent* to the headline -/

/-- The canonical map from a finite set to its set of components is injective. -/
theorem ncard_le_toNat_card_components_of_finite {X : Type*} [TopologicalSpace X] [T1Space X]
    {s : Set X} (hs : s.Finite) :
    s.ncard ≤ (ENat.card (ConnectedComponents ↥s)).toNat := by
  haveI : Finite ↥s := hs.to_subtype
  haveI : Finite (ConnectedComponents ↥s) :=
    Finite.of_surjective _ ConnectedComponents.surjective_coe
  have h := card_le_card_components_of_finite hs
  have htop : ENat.card (ConnectedComponents ↥s) ≠ ⊤ :=
    (ENat.card_lt_top.mpr inferInstance).ne
  calc s.ncard = (ENat.card ↥s).toNat := rfl
    _ ≤ (ENat.card (ConnectedComponents ↥s)).toNat := ENat.toNat_le_toNat h htop

/-- **The headline implies uniform finiteness of finite fibres.**  A finite set has exactly as
many components as points, so a uniform bound on the number of components of the fibres is in
particular a uniform bound on the number of points of the fibres.  Together with d1's reduction
(`uniform finiteness ⟹ headline` for the boundary fibres), this shows the two statements are
*equivalent*: neither is the easier half. -/
theorem uf_of_uniform_component_bound
    (H : ∀ {k : ℕ} {W : Set (Space (k + 1))}, S.Definable (k + 1) W →
      ∃ M : ℕ, ∀ a : Space k, ENat.card (ConnectedComponents ↥(fiber W a)) ≤ (M : ENat))
    {k : ℕ} {Z : Set (Space (k + 1))} (hZ : S.Definable (k + 1) Z)
    (hfin : ∀ a : Space k, (fiber Z a).Finite) :
    ∃ M : ℕ, ∀ a : Space k, (fiber Z a).ncard ≤ M := by
  obtain ⟨M, hM⟩ := H hZ
  refine ⟨M, fun a => ?_⟩
  have h1 : (fiber Z a).ncard ≤ (ENat.card (ConnectedComponents ↥(fiber Z a))).toNat :=
    ncard_le_toNat_card_components_of_finite (hfin a)
  have h2 : (ENat.card (ConnectedComponents ↥(fiber Z a))).toNat ≤ M := by
    simpa using ENat.toNat_le_toNat (hM a) (by simp : (M : ℕ∞) ≠ ⊤)
  omega

/-! ## 4. The obstruction: no definable count function

The most tempting shortcut to the headline is: "the map `a ↦ #components(W_a)` is a definable
function `ℝᵏ → ℕ`; its image is then a definable subset of `ℝ`, hence a finite union of
intervals, hence finite, hence the values are bounded."  The step that fails is the *first*
one: there is no definable relation `{(a, m) : m = #components(W_a)}`, and more basically
`ℕ` is not a definable subset of `ℝ`.  The lemmas below make that precise. -/

/-- An order-convex set of real numbers all of which are natural numbers has at most one
element: between two distinct naturals `k < m` the point `k + 1/2` lies in the interval and is
not a natural number. -/
theorem subsingleton_of_ordConnected_nat {C : Set ℝ} (hC : C.OrdConnected)
    (hC' : ∀ x ∈ C, ∃ n : ℕ, x = (n : ℝ)) : C.Subsingleton := by
  intro x hx y hy
  obtain ⟨k, rfl⟩ := hC' x hx
  obtain ⟨m, rfl⟩ := hC' y hy
  by_contra hne
  have hkm : k ≠ m := fun h => hne (by rw [h])
  have key : ∀ k m : ℕ, k < m → ¬ (Set.Icc ((k : ℝ)) ((m : ℝ)) ⊆ C) := by
    intro k m hkm hsub
    have hz : ((k : ℝ) + 1 / 2) ∈ C := hsub (Set.mem_Icc.mpr ⟨by linarith, by
      have h : ((k : ℝ) + 1) ≤ ((m : ℝ)) := by exact_mod_cast hkm
      linarith⟩)
    obtain ⟨n, hn⟩ := hC' _ hz
    have h2 : (2 * n : ℕ) = 2 * k + 1 := by
      have h3 : ((2 * n : ℕ) : ℝ) = ((2 * k + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h3
    omega
  rcases lt_or_gt_of_ne hkm with hlt | hlt
  · exact absurd (hC.out' hx hy) (key k m hlt)
  · exact absurd (hC.out' hy hx) (key m k hlt)

/-- A union of `h` order-convex sets of naturals is finite. -/
theorem finite_of_isUnionOfIntervals_nat {A : Set ℝ} {h : ℕ} (I : Fin h → Set ℝ)
    (hI : ∀ k, (I k).OrdConnected) (hA : A = ⋃ k, I k)
    (hnat : ∀ x ∈ A, ∃ n : ℕ, x = (n : ℝ)) : A.Finite := by
  rw [hA]
  refine Set.finite_iUnion (fun k => ?_)
  refine Set.Subsingleton.finite (fun x hx y hy => ?_)
  exact subsingleton_of_ordConnected_nat (hI k)
    (fun z hz => hnat z (by rw [hA]; exact mem_iUnion.mpr ⟨k, hz⟩)) hx hy

/-- **A definable subset of `ℕ ⊆ ℝ` is finite.**  (With the explicit bound: at most `h`, the
number of intervals the o-minimality axiom provides.) -/
theorem definable_subset_nat_finite {A : Set (Space 1)} (hA : S.Definable 1 A)
    (hnat : ∀ x ∈ A, ∃ n : ℕ, x 0 = (n : ℝ)) : A.Finite := by
  obtain ⟨h, I, hI, hIeq⟩ := S.ominimal A hA
  have hA' : ({t : ℝ | (fun _ : Fin 1 => t) ∈ A}).Finite :=
    finite_of_isUnionOfIntervals_nat I hI hIeq (fun t ht => hnat _ ht)
  have himg : A = spaceOneHomeo.symm '' {t : ℝ | (fun _ : Fin 1 => t) ∈ A} := by
    ext x
    constructor
    · intro hx
      refine ⟨spaceOneHomeo x, ?_, spaceOneHomeo_symm_spaceOneHomeo x⟩
      show (fun _ : Fin 1 => spaceOneHomeo x) ∈ A
      rw [spaceOneHomeo_apply, fun_fin_one_ext]
      exact hx
    · rintro ⟨t, ht, rfl⟩
      simpa [spaceOneHomeo_symm_apply] using ht
  rw [himg]
  exact hA'.image _

/-- **`ℕ` is not a definable subset of `ℝ`** (in any o-minimal structure).  Hence no definable
"cardinality", "count" or "number of components" function can exist, and the shortcut described
at the head of this section is unavailable: the uniformity in the headline cannot be obtained
from definability of `a ↦ #components(W_a)`. -/
theorem not_definable_nat :
    ¬ S.Definable 1 {x : Space 1 | ∃ n : ℕ, x 0 = (n : ℝ)} := by
  intro hA
  have hfin : ({x : Space 1 | ∃ n : ℕ, x 0 = (n : ℝ)}).Finite :=
    definable_subset_nat_finite S hA (fun x hx => hx)
  have hinj : Function.Injective (fun n : ℕ => (fun _ : Fin 1 => (n : ℝ))) := by
    intro m n h
    have h' := congrFun h 0
    simpa using h'
  have hrange : Set.range (fun n : ℕ => (fun _ : Fin 1 => (n : ℝ))) ⊆
      {x : Space 1 | ∃ n : ℕ, x 0 = (n : ℝ)} := by
    rintro _ ⟨n, rfl⟩
    exact ⟨n, rfl⟩
  exact (Set.infinite_range_of_injective hinj).mono hrange hfin

/-! ## 5. The globalization step of any *local* strategy

Cell decomposition, monotonicity and every other local analysis of a definable family produce
bounds *near a point*.  The lemma below is the step that turns such local information into the
headline: a uniform bound on a compact box plus a uniform bound outside the box is a uniform
bound everywhere.  Nothing here is o-minimality specific. -/

/-- **General compactness step.**  If a `ℕ∞`-valued function is bounded on a neighbourhood of
every point of a compact set and off that compact set, it is bounded everywhere. -/
theorem exists_uniform_bound_of_local_compact {X : Type*} [TopologicalSpace X] {c : X → ℕ∞}
    {K : Set X} (hK : IsCompact K)
    (hloc : ∀ x ∈ K, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ M : ℕ, ∀ y ∈ U, c y ≤ (M : ℕ∞))
    (hout : ∃ M : ℕ, ∀ y : X, y ∉ K → c y ≤ (M : ℕ∞)) :
    ∃ M : ℕ, ∀ y : X, c y ≤ (M : ℕ∞) := by
  classical
  have hloc' : ∀ x : ↥K, ∃ U : Set X, IsOpen U ∧ (x : X) ∈ U ∧
      ∃ M : ℕ, ∀ y ∈ U, c y ≤ (M : ℕ∞) := fun x => hloc x x.2
  choose U hUo hxU M hM using hloc'
  have hcover : K ⊆ ⋃ x : ↥K, U x := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hUo hcover
  obtain ⟨Mout, hMout⟩ := hout
  refine ⟨t.sup M + Mout, fun y => ?_⟩
  by_cases hy : y ∈ K
  · obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp (ht hy)
    have h1 : c y ≤ (M x : ℕ∞) := hM x y hxy
    have h2 : M x ≤ t.sup M := Finset.le_sup (f := M) hx
    have h3 : ((t.sup M : ℕ) : ℕ∞) ≤ ((t.sup M + Mout : ℕ) : ℕ∞) := by
      exact_mod_cast Nat.le_add_right _ _
    exact le_trans h1 (le_trans (by exact_mod_cast h2) h3)
  · have h1 := hMout y hy
    have h3 : ((Mout : ℕ) : ℕ∞) ≤ ((t.sup M + Mout : ℕ) : ℕ∞) := by
      exact_mod_cast Nat.le_add_left _ _
    exact le_trans h1 h3

/-- **The globalization step for the headline, base `ℝᵏ`.**  The fibre count is bounded
everywhere as soon as it is bounded near every point of the box `[-R,R]ᵏ` and outside that box.
(For the base `ℝᵏ` the box is compact but `ℝᵏ` is not, which is why the "outside the box"
hypothesis — the behaviour at infinity — is not dispensable here.) -/
theorem uniform_component_bound_of_local {k : ℕ} {W : Set (Space (k + 1))} (R : ℝ)
    (hloc : ∀ a₀ : Space k, (∀ i : Fin k, |a₀ i| ≤ R) →
      ∃ U : Set (Space k), IsOpen U ∧ a₀ ∈ U ∧
        ∃ M : ℕ, ∀ a ∈ U, ENat.card (ConnectedComponents ↥(fiber W a)) ≤ (M : ENat))
    (hout : ∃ M : ℕ, ∀ a : Space k, (∃ i : Fin k, R < |a i|) →
      ENat.card (ConnectedComponents ↥(fiber W a)) ≤ (M : ENat)) :
    ∃ M : ℕ, ∀ a : Space k, ENat.card (ConnectedComponents ↥(fiber W a)) ≤ (M : ENat) := by
  classical
  set K : Set (Space k) := Set.univ.pi (fun _ : Fin k => Set.Icc (-R) R) with hKdef
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hmem : ∀ x : Space k, x ∈ K ↔ ∀ i : Fin k, |x i| ≤ R := by
    intro x
    simp only [hKdef, mem_univ_pi, mem_Icc, abs_le]
  refine exists_uniform_bound_of_local_compact hK (c := fun a => ENat.card
    (ConnectedComponents ↥(fiber W a))) (fun x hx => hloc x ((hmem x).mp hx)) ?_
  obtain ⟨M, hM⟩ := hout
  refine ⟨M, fun y hy => hM y ?_⟩
  by_contra hcon
  exact hy ((hmem y).mpr (fun i => by
    by_contra hle
    exact hcon ⟨i, lt_of_not_ge hle⟩))
