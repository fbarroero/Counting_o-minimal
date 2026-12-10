import CountingOMinimal.Section3.Theorem36Induction
import CountingOMinimal.Section3.GoodDense
/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# The `OpenSubsetContinuity` engine, and simultaneous piecewise continuity

Coste's *open-subset consequence of piecewise continuity* (Coste, *An Introduction to
O-Minimal Geometry*, Exercise 2.13) is the step that the density proof of Coste 2.9 iterates:
from a definable, nonempty open `U` and a definable `f : ℝ → ℝ` one passes to a definable,
nonempty open `V ⊆ U` on which `f` is continuous, and then feeds `V` to the next function.

lean-OMIN states it as `OMinStructure.OpenSubsetContinuity m` (in `GoodFiberDensity.lean`) and
obtains it from piecewise continuity on recursive cylindrical cells.  In the one-dimensional
case we are in here (`m = 1`, i.e. families `A ⊆ Space 2` over the base `Space 1`) it is a
direct consequence of the first half of van den Dries 3.1.2 --- `finite_discontinuities` --- and
needs no cell decomposition at all: the discontinuity set of `f` is finite, so `U` minus it is
still open and still nonempty.

## Contents

* `mem_discPoints_iff`, `discPoints_finite`: the discontinuity set of a definable `f : ℝ → ℝ`
  inside `Space 1` is finite.
* `exists_mem_notMem_of_isOpen_finite`: a nonempty open subset of `Space 1` is never contained
  in a finite set (the shriking step that keeps the open piece nonempty).
* `openSubsetContinuity_one`: **Coste 2.13 in dimension one**, the single-function engine.
* `openSubsetContinuity_one_family`: the same for a finite family of definable functions at
  once --- the form the density proof uses when it wants beta, lo, hi and an indicator to be
  continuous on one and the same open set.
* `dense_setOf_forall_continuousAt`: for a finite family of definable functions the set of
  points at which all of them are continuous is dense (in fact cofinite).
* `exists_breakpoints_family`: van den Dries 3.1.2 for a finite family of definable
  functions, with a single breakpoint set working for all of them.
* `exists_open_Ioo_continuousOn_family`: the interval form of the family engine.
* `eqOn_of_two_values`: a continuous function on a preconnected set with at most two values is
  constant --- the reason the indicator `chi` of "the chosen height lies in the fibre" is
  constant on the open piece where it is continuous.

No `sorry`, no `axiom`, no `native_decide`.
-/
open Set Function

namespace CountingOMinimal

noncomputable section

variable (S : OMinStructure)

/-! ## 1. The discontinuity set inside `Space 1` -/

/-- The discontinuity set of `f : ℝ → ℝ`, read in `Space 1`. -/
theorem mem_discPoints_iff {f : ℝ → ℝ} {x : Space 1} :
    x ∈ discPoints f ↔ x 0 ∈ Disc f := by
  have hx : (fun _ : Fin 1 => x 0) = x := (space1_eq x).symm
  rw [← hx]
  exact mem_discPoints

/-- A definable `f : ℝ → ℝ` has finitely many discontinuities, also as a subset of `Space 1`. -/
theorem discPoints_finite {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f)) :
    (discPoints f).Finite := by
  have hD : (Disc f).Finite := disc_finite S hf
  have himg : discPoints f = (fun t : ℝ => (fun _ : Fin 1 => t)) '' (Disc f) := by
    ext x
    rw [mem_discPoints_iff]
    constructor
    · intro hx
      exact ⟨x 0, hx, by funext i; fin_cases i; rfl⟩
    · rintro ⟨t, ht, rfl⟩
      simpa using ht
  rw [himg]
  exact hD.image _

/-- Finite unions of definable sets are definable.  (The tree has `definable_biInter` but no
union counterpart; this is the missing half, and it is what makes the union of finitely many
discontinuity sets definable.) -/
theorem definable_iUnion_fintype {ι : Type*} [Fintype ι] {n : ℕ} {A : ι → Set (Space n)}
    (hA : ∀ i, S.Definable n (A i)) : S.Definable n (⋃ i, A i) := by
  classical
  have hmem : ∀ s : Finset ι, S.Definable n (⋃ i ∈ s, A i) := by
    intro s
    induction s using Finset.induction with
    | empty =>
        have h0 : (⋃ i ∈ (∅ : Finset ι), A i) = (∅ : Set (Space n)) := by
          ext x
          simp
        rw [h0]
        exact S.definable_empty n
    | insert a s ha ih =>
        rw [Finset.set_biUnion_insert]
        exact S.definable_union n (hA a) ih
  have h : (⋃ i, A i) = ⋃ i ∈ (Finset.univ : Finset ι), A i := by
    ext x
    simp
  rw [h]
  exact hmem Finset.univ

/-! ## 2. Keeping a nonempty open set away from a finite set -/

/-- A nonempty open subset of `Space 1` is not contained in a finite set.

`Space 1` is `ℝ`, so a nonempty open set contains a nondegenerate interval, and
`exists_Ioo_avoid` (van den Dries' shrinking step, in `Monotonicity.lean`) removes finitely many
points from it. -/
theorem exists_mem_notMem_of_isOpen_finite {U : Set (Space 1)} {F : Set (Space 1)}
    (hUopen : IsOpen U) (hUne : U.Nonempty) (hF : F.Finite) :
    ∃ y ∈ U, y ∉ F := by
  classical
  obtain ⟨x, hx⟩ := hUne
  have hxr : x 0 ∈ realView U := mem_realView.mpr hx
  have hUo : IsOpen (realView U) := isOpen_realView hUopen
  obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.mp hUo (x 0) hxr
  -- the finite set of real values taken by the points of `F`
  set D : Set ℝ := {t : ℝ | (fun _ : Fin 1 => t) ∈ F} with hD
  have hDfin : D.Finite := by
    have himg : D = (fun y : Space 1 => y 0) '' F := by
      ext t
      constructor
      · intro ht
        exact ⟨fun _ : Fin 1 => t, ht, rfl⟩
      · rintro ⟨y, hy, hty⟩
        rw [← hty]
        rwa [space1_eq y] at hy
    rw [himg]
    exact hF.image _
  have hab : x 0 - e < x 0 + e := by linarith
  obtain ⟨u', v', hau', hu'v', hv'b, havoid⟩ := exists_Ioo_avoid (D := D) hDfin hab
  set t : ℝ := (u' + v') / 2 with ht_def
  have ht : t ∈ Set.Ioo u' v' := by
    constructor <;> simp only [ht_def] <;> linarith
  have htU : t ∈ realView U := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have htD : t ∉ D := by
    intro hcon
    have hmem : t ∈ Set.Ioo u' v' ∩ D := ⟨ht, hcon⟩
    rw [havoid] at hmem
    exact hmem
  exact ⟨fun _ : Fin 1 => t, mem_realView.mp htU, htD⟩

/-! ## 3. Coste 2.13 in dimension one -/

/-- **Coste's Exercise 2.13, in dimension one.**  For a definable, open, nonempty `U ⊆ ℝ` and a
definable `f : ℝ → ℝ` there is a definable, open, nonempty `V ⊆ U` on which `f` is continuous.

This is `OMinStructure.OpenSubsetContinuity 1` of lean-OMIN's `GoodFiberDensity.lean`.  The
proof is the whole content of "piecewise continuity" in dimension one: the discontinuity set of
a definable `f` is finite (`finite_discontinuities`), so what is left of the open set `U` after
removing it is open, definable and nonempty, and `f` is continuous at every one of its points. -/
theorem openSubsetContinuity_one {U : Set (Space 1)} {f : Space 1 → ℝ}
    (hU : S.Definable 1 U) (hUopen : IsOpen U) (hUne : U.Nonempty)
    (hf : S.Definable 2 (graphOn f)) :
    ∃ V : Set (Space 1), V ⊆ U ∧ S.Definable 1 V ∧ IsOpen V ∧ V.Nonempty ∧
      ContinuousOn f V := by
  classical
  have hf' : S.Definable 2 (graphF (realFun f)) := by
    rw [graphF_realFun_eq_graphOn]; exact hf
  have hDfin : (discPoints (realFun f)).Finite := discPoints_finite S hf'
  have hDdef : S.Definable 1 (discPoints (realFun f)) := definable_discPoints S hf'
  refine ⟨U \ discPoints (realFun f), Set.sdiff_subset,
    lemma_3_1_i_proof S hU (S.definable_compl 1 hDdef), hUopen.sdiff hDfin.isClosed,
    ?_, ?_⟩
  · obtain ⟨y, hyU, hyD⟩ := exists_mem_notMem_of_isOpen_finite hUopen hUne hDfin
    exact ⟨y, hyU, hyD⟩
  · intro x hx
    have hx0 : ¬ ¬ ContinuousAt (realFun f) (x 0) := by
      intro hcon
      exact hx.2 (mem_discPoints_iff.mpr (not_continuousAt_iff.mp hcon))
    exact (continuousAt_of_continuousAt_realFun (Classical.not_not.mp hx0)).continuousWithinAt

/-- **Coste 2.13 in dimension one, for a finite family.**  One and the same definable open
`V ⊆ U` makes every member of a finite family of definable functions continuous: the union of
the finitely many discontinuity sets is finite.

This is the form the density proof of Coste 2.9 iterates (lean-OMIN applies its
`OpenSubsetContinuity` four times, to `beta`, `lo`, `hi` and the indicator `chi`), except that
here one application handles the whole family at once. -/
theorem openSubsetContinuity_one_family {ι : Type*} [Fintype ι] {U : Set (Space 1)}
    {f : ι → Space 1 → ℝ} (hU : S.Definable 1 U) (hUopen : IsOpen U) (hUne : U.Nonempty)
    (hf : ∀ i, S.Definable 2 (graphOn (f i))) :
    ∃ V : Set (Space 1), V ⊆ U ∧ S.Definable 1 V ∧ IsOpen V ∧ V.Nonempty ∧
      ∀ i, ContinuousOn (f i) V := by
  classical
  have hfi : ∀ i, S.Definable 2 (graphF (realFun (f i))) := by
    intro i; rw [graphF_realFun_eq_graphOn]; exact hf i
  set D : Set (Space 1) := ⋃ i, discPoints (realFun (f i)) with hD
  have hDfin : D.Finite := Set.finite_iUnion (fun i => discPoints_finite S (hfi i))
  have hDdef : S.Definable 1 D :=
    definable_iUnion_fintype S (fun i => definable_discPoints S (hfi i))
  refine ⟨U \ D, Set.sdiff_subset, lemma_3_1_i_proof S hU (S.definable_compl 1 hDdef),
    hUopen.sdiff hDfin.isClosed, ?_, ?_⟩
  · obtain ⟨y, hyU, hyD⟩ := exists_mem_notMem_of_isOpen_finite hUopen hUne hDfin
    exact ⟨y, hyU, hyD⟩
  · intro i x hx
    have hxD : x ∉ discPoints (realFun (f i)) := fun hcon => hx.2 (Set.mem_iUnion.mpr ⟨i, hcon⟩)
    have hx0 : ¬ ¬ ContinuousAt (realFun (f i)) (x 0) := by
      intro hcon
      exact hxD (mem_discPoints_iff.mpr (not_continuousAt_iff.mp hcon))
    exact (continuousAt_of_continuousAt_realFun (Classical.not_not.mp hx0)).continuousWithinAt

/-- For a finite family of definable functions on `Space 1 = ℝ` the set of common continuity
points is dense: its complement is the finite union of the discontinuity sets. -/
theorem dense_setOf_forall_continuousAt {ι : Type*} [Fintype ι] {f : ι → Space 1 → ℝ}
    (hf : ∀ i, S.Definable 2 (graphOn (f i))) :
    Dense {x : Space 1 | ∀ i, ContinuousAt (f i) x} := by
  classical
  have hfi : ∀ i, S.Definable 2 (graphF (realFun (f i))) := by
    intro i; rw [graphF_realFun_eq_graphOn]; exact hf i
  set D : Set (Space 1) := ⋃ i, discPoints (realFun (f i)) with hD
  have hDfin : D.Finite := Set.finite_iUnion (fun i => discPoints_finite S (hfi i))
  have hdense : Dense Dᶜ := by
    rw [dense_iff_inter_open]
    intro U hUo hUne
    obtain ⟨y, hyU, hyD⟩ := exists_mem_notMem_of_isOpen_finite hUo hUne hDfin
    exact ⟨y, hyU, hyD⟩
  refine Dense.mono ?_ hdense
  intro x hx
  rw [Set.mem_compl_iff] at hx
  intro i
  have hxD : x ∉ discPoints (realFun (f i)) := fun hcon => hx (Set.mem_iUnion.mpr ⟨i, hcon⟩)
  have hx0 : ¬ ¬ ContinuousAt (realFun (f i)) (x 0) := by
    intro hcon
    exact hxD (mem_discPoints_iff.mpr (not_continuousAt_iff.mp hcon))
  exact continuousAt_of_continuousAt_realFun (Classical.not_not.mp hx0)

/-! ## 4. van den Dries 3.1.2 for a finite family -/

/-- **The monotonicity theorem of van den Dries (3.1.2) for a finite family.**  For finitely
many definable `f i : ℝ → ℝ` and `a < b` there is one finite set `F ⊆ (a,b)` such that on every
open subinterval of `(a,b)` avoiding `F`, *every* `f i` is continuous and either constant or
strictly monotone.  (`exists_breakpoints` gives one set per function; their union works.) -/
theorem exists_breakpoints_family {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ}
    (hf : ∀ i, S.Definable 2 (graphF (f i))) {a b : ℝ} (hab : a < b) :
    ∃ F : Finset ℝ, (∀ z ∈ F, a < z ∧ z < b) ∧
      ∀ i : ι, ∀ x y : ℝ, a ≤ x → x < y → y ≤ b → (∀ z ∈ F, ¬ (x < z ∧ z < y)) →
        ContinuousOn (f i) (Set.Ioo x y) ∧
          ((∀ u ∈ Set.Ioo x y, ∀ v ∈ Set.Ioo x y, f i u = f i v) ∨
            StrictMonoOn (f i) (Set.Ioo x y) ∨ StrictAntiOn (f i) (Set.Ioo x y)) := by
  classical
  have hex : ∀ i : ι, ∃ G : Finset ℝ, (∀ z ∈ G, a < z ∧ z < b) ∧
      ∀ x y : ℝ, a ≤ x → x < y → y ≤ b → (∀ z ∈ G, ¬ (x < z ∧ z < y)) →
        ContinuousOn (f i) (Set.Ioo x y) ∧
          ((∀ u ∈ Set.Ioo x y, ∀ v ∈ Set.Ioo x y, f i u = f i v) ∨
            StrictMonoOn (f i) (Set.Ioo x y) ∨ StrictAntiOn (f i) (Set.Ioo x y)) :=
    fun i => exists_breakpoints S (hf i) hab
  choose G hG using hex
  refine ⟨Finset.univ.biUnion G, ?_, ?_⟩
  · intro z hz
    rw [Finset.mem_biUnion] at hz
    obtain ⟨i, -, hzi⟩ := hz
    exact (hG i).1 z hzi
  · intro i x y hax hxy hyb havoid
    exact (hG i).2 x y hax hxy hyb
      (fun z hz hxz => havoid z (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hz⟩) hxz)

/-- **The open-interval form of the family engine**: inside `(a,b)` there is a nondegenerate
open subinterval on which every member of a finite family of definable functions is
continuous. -/
theorem exists_open_Ioo_continuousOn_family {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ}
    (hf : ∀ i, S.Definable 2 (graphF (f i))) {a b : ℝ} (hab : a < b) :
    ∃ a' b' : ℝ, a < a' ∧ a' < b' ∧ b' < b ∧ ∀ i, ContinuousOn (f i) (Set.Ioo a' b') := by
  classical
  obtain ⟨F, -, hcont⟩ := exists_breakpoints_family S hf hab
  obtain ⟨a', b', haa', ha'b', hb'b, havoid⟩ :=
    exists_Ioo_avoid (D := (F : Set ℝ)) F.finite_toSet hab
  refine ⟨a', b', haa', ha'b', hb'b, fun i => ?_⟩
  exact (hcont i a' b' haa'.le ha'b' hb'b.le (fun z hz hz' => by
    have hmem : z ∈ Set.Ioo a' b' ∩ (F : Set ℝ) := ⟨hz', hz⟩
    rw [havoid] at hmem
    exact hmem)).1

/-! ## 5. A continuous function with two values is constant -/

/-- A function with at most two values that is continuous on a preconnected set is constant
there.  This is the form in which the density proof of Coste 2.9 uses the continuity of the
indicator `χ` of "the chosen height lies in the fibre": on the preconnected open piece where
`χ` is continuous, `χ` cannot change value. -/
theorem eqOn_of_two_values {f : Space 1 → ℝ} {C : Set (Space 1)} (hC : IsPreconnected C)
    (hf : ContinuousOn f C) {a b : ℝ} (hab : a ≠ b) (hval : ∀ x ∈ C, f x = a ∨ f x = b)
    {x₀ : Space 1} (hx₀ : x₀ ∈ C) : ∀ y ∈ C, f y = f x₀ := by
  have hgc : ContinuousOn (fun x : Space 1 => f x - (a + b) / 2) C := hf.sub continuousOn_const
  have hne : ∀ x ∈ C, f x - (a + b) / 2 ≠ 0 := by
    intro x hx hzero
    have hx' : f x = (a + b) / 2 := by linarith
    rcases hval x hx with h | h <;> exact hab (by linarith)
  have hy_mid : ∀ x ∈ C, (a + b) / 2 < f x ∨ f x < (a + b) / 2 := by
    intro x hx
    rcases lt_trichotomy ((a + b) / 2) (f x) with h | h | h
    · exact Or.inl h
    · exact absurd (by linarith : f x - (a + b) / 2 = 0) (hne x hx)
    · exact Or.inr h
  rcases preconnected_sign_const hC hgc hne with hpos | hneg
  · have hmid : ∀ x ∈ C, (a + b) / 2 < f x := by
      intro x hx
      rcases hy_mid x hx with h | h
      · exact h
      · have := hpos x hx; linarith
    intro y hy
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · rcases hval y hy with h1 | h1 <;> rcases hval x₀ hx₀ with h2 | h2 <;>
        linarith [hmid y hy, hmid x₀ hx₀]
    · rcases hval y hy with h1 | h1 <;> rcases hval x₀ hx₀ with h2 | h2 <;>
        linarith [hmid y hy, hmid x₀ hx₀]
  · have hmid : ∀ x ∈ C, f x < (a + b) / 2 := by
      intro x hx
      rcases hy_mid x hx with h | h
      · have := hneg x hx; linarith
      · exact h
    intro y hy
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · rcases hval y hy with h1 | h1 <;> rcases hval x₀ hx₀ with h2 | h2 <;>
        linarith [hmid y hy, hmid x₀ hx₀]
    · rcases hval y hy with h1 | h1 <;> rcases hval x₀ hx₀ with h2 | h2 <;>
        linarith [hmid y hy, hmid x₀ hx₀]

/-! ## 6. Axiom audit -/

#print axioms CountingOMinimal.definable_iUnion_fintype
#print axioms CountingOMinimal.mem_discPoints_iff
#print axioms CountingOMinimal.discPoints_finite
#print axioms CountingOMinimal.exists_mem_notMem_of_isOpen_finite
#print axioms CountingOMinimal.openSubsetContinuity_one
#print axioms CountingOMinimal.openSubsetContinuity_one_family
#print axioms CountingOMinimal.dense_setOf_forall_continuousAt
#print axioms CountingOMinimal.exists_breakpoints_family
#print axioms CountingOMinimal.exists_open_Ioo_continuousOn_family
#print axioms CountingOMinimal.eqOn_of_two_values

end

end CountingOMinimal
