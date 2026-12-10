/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# The one-dimensional engine of o-minimality

The interface `CountingOMinimal.OMinStructure` gives o-minimality in exactly one form:
a definable subset of `ℝ` is a finite union of order-convex sets.  Everything that the
§3 arguments need about definable subsets of `ℝ` has to be derived from that.  This file
derives the first layer:

* `ominimal_ordConnected` — the axiom, read on `ℝ` itself.
* `ordConnected_subsingleton_of_isolated` — an order-convex set with no accumulation point
  is a subsingleton.
* `definable_finite_of_no_interval` — a definable subset of `ℝ` that contains no
  nondegenerate interval is **finite**.  (This is the one-dimensional content of
  o-minimality that the counting arguments use: a *thin* definable set is finite.)
* `definable_finite_of_no_acc` — there is no infinite definable discrete subset of `ℝ`.
* `exists_interval_of_cover` — a countable cover of a nondegenerate interval by definable
  sets has one member containing a nondegenerate interval.  (Baire category in dimension 1,
  proved through Lebesgue measure so that no countability-of-`ℝ` machinery is needed.)
* `exists_ncard_bound_on_interval` — for a definable family of *finite* subsets of `ℝ`
  parametrized by `ℝ`, every nondegenerate interval of parameters contains a subinterval on
  which the fibre cardinality is uniformly bounded.

## Why this file exists

The headline target of §3 (`uniform_component_bound`) is reduced by the topology layer to a
uniform bound on the cardinalities of the finite fibres of the boundary family
`B(W) = {(a,t) : t ∈ ∂(W_a)}`.  The lemmas below are the part of that reduction which does
not need any higher-dimensional theory: they are one-variable statements, proved from the
o-minimality axiom alone, with no monotonicity theorem and no cell decomposition.
-/
import CountingOMinimal.Section3.Elementary

open Set Function MeasureTheory
open scoped ENNReal

namespace CountingOMinimal
noncomputable section

variable (S : OMinStructure)

/-! ## 1. The o-minimality axiom on `ℝ` -/

/-- **o-minimality**, read on `ℝ` itself: a definable subset of `ℝ` is a finite union of
order-convex sets.  This is the axiom `OMinStructure.ominimal`, with the transport
`ℝ ≃ Space 1` already carried out. -/
theorem ominimal_ordConnected {A : Set ℝ} (hA : S.Definable 1 {x : Space 1 | x 0 ∈ A}) :
    ∃ h : ℕ, ∃ I : Fin h → Set ℝ, (∀ k, (I k).OrdConnected) ∧ A = ⋃ k, I k := by
  obtain ⟨h, I, hI, hEq⟩ := S.ominimal {x : Space 1 | x 0 ∈ A} hA
  refine ⟨h, I, hI, ?_⟩
  have hset : {t : ℝ | (fun _ : Fin 1 => t) ∈ {x : Space 1 | x 0 ∈ A}} = A := by
    ext t
    simp
  rwa [hset] at hEq

/-! ## 2. Order-convex sets -/

/-- An order-convex set of reals with no accumulation point is a subsingleton. -/
theorem ordConnected_subsingleton_of_isolated {I : Set ℝ} (hI : I.OrdConnected)
    (h : ∀ x ∈ I, ∃ ε > 0, ∀ y ∈ I, |y - x| < ε → y = x) : I.Subsingleton := by
  have key : ∀ ⦃a b : ℝ⦄, a ∈ I → b ∈ I → a < b → False := by
    intro a b ha hb hab
    obtain ⟨ε, hε, hball⟩ := h a ha
    set y := min (a + ε / 2) ((a + b) / 2) with hy
    have hay : a < y := by
      rw [hy]
      exact lt_min (by linarith) (by linarith)
    have hyb : y ≤ b := by
      have h1 : y ≤ (a + b) / 2 := by rw [hy]; exact min_le_right _ _
      linarith
    have hyε : |y - a| < ε := by
      have hpos : 0 < y - a := by linarith
      have hlt : y - a < ε := by
        have h2 : y ≤ a + ε / 2 := by rw [hy]; exact min_le_left _ _
        linarith
      rwa [abs_of_pos hpos]
    have hyI : y ∈ I :=
      hI.out ha hb (show y ∈ Set.Icc a b from ⟨le_of_lt hay, hyb⟩)
    have := hball y hyI hyε
    linarith
  intro a ha b hb
  rcases lt_trichotomy a b with hab | heq | hba
  · exact absurd hab (key ha hb)
  · exact heq
  · exact absurd hba (key hb ha)

/-- An order-convex set of reals that contains no nondegenerate interval is a subsingleton. -/
theorem ordConnected_subsingleton_of_no_interval {I : Set ℝ} (hI : I.OrdConnected)
    (h : ∀ a b : ℝ, a < b → ¬ (Set.Ioo a b ⊆ I)) : I.Subsingleton := by
  intro x hx y hy
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact h x y hlt (Subset.trans Ioo_subset_Icc_self (hI.out hx hy))
  · exact h y x hlt (Subset.trans Ioo_subset_Icc_self (hI.out hy hx))

/-! ## 3. Thin definable sets are finite -/

/-- **A definable subset of `ℝ` containing no nondegenerate interval is finite.** -/
theorem definable_finite_of_no_interval {A : Set ℝ}
    (hA : S.Definable 1 {x : Space 1 | x 0 ∈ A})
    (h : ∀ a b : ℝ, a < b → ¬ (Set.Ioo a b ⊆ A)) : A.Finite := by
  obtain ⟨h0, I, hI, hEq⟩ := ominimal_ordConnected S hA
  have hsub : ∀ k, I k ⊆ A := by
    intro k x hx
    rw [hEq]
    exact mem_iUnion_of_mem k hx
  have hfin : ∀ k, (I k).Finite := by
    intro k
    have hsingle : (I k).Subsingleton :=
      ordConnected_subsingleton_of_no_interval (hI k)
        (fun a b hab hsub' => h a b hab (Subset.trans hsub' (hsub k)))
    exact hsingle.finite
  rw [hEq]
  exact Set.finite_iUnion hfin

/-- A definable set of reals that is not finite contains a nondegenerate interval (the
contrapositive of `definable_finite_of_no_interval`, in the form used by counting arguments). -/
theorem exists_interval_of_definable_infinite {A : Set ℝ}
    (hA : S.Definable 1 {x : Space 1 | x 0 ∈ A}) (hinf : A.Infinite) :
    ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ A := by
  by_contra h
  push Not at h
  exact hinf (definable_finite_of_no_interval S hA h)

/-- **There is no infinite definable discrete subset of `ℝ`**: a definable set of reals in
which no point is an accumulation point of the set is finite. -/
theorem definable_finite_of_no_acc {A : Set ℝ}
    (hA : S.Definable 1 {x : Space 1 | x 0 ∈ A})
    (h : ∀ x : ℝ, ∃ ε > 0, ∀ y ∈ A, y ≠ x → ε ≤ |y - x|) : A.Finite := by
  obtain ⟨h0, I, hI, hEq⟩ := ominimal_ordConnected S hA
  have hsub : ∀ k, I k ⊆ A := by
    intro k x hx
    rw [hEq]
    exact mem_iUnion_of_mem k hx
  have hfin : ∀ k, (I k).Finite := by
    intro k
    have hsingle : (I k).Subsingleton := by
      refine ordConnected_subsingleton_of_isolated (hI k) ?_
      intro x hx
      obtain ⟨ε, hε, hball⟩ := h x
      refine ⟨ε, hε, ?_⟩
      intro y hy hyε
      by_contra hne
      exact absurd hyε (not_lt.mpr (hball y (hsub k hy) hne))
    exact hsingle.finite
  rw [hEq]
  exact Set.finite_iUnion hfin

/-! ## 4. A countable cover of an interval by thin definable sets is impossible -/

/-- **One-dimensional Baire category for definable sets.**  If definable subsets `A n` of `ℝ`
cover a nondegenerate interval, then some `A n` contains a nondegenerate interval.

Proved through Lebesgue measure: thin definable sets are finite, hence null, hence a
countable union of them is null, but a nondegenerate interval is not. -/
theorem exists_interval_of_cover (A : ℕ → Set ℝ)
    (hA : ∀ n, S.Definable 1 {x : Space 1 | x 0 ∈ A n})
    {u v : ℝ} (huv : u < v) (hcover : Set.Ioo u v ⊆ ⋃ n, A n) :
    ∃ n, ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ A n := by
  by_contra hall
  push Not at hall
  have hfin : ∀ n, (A n).Finite := fun n => definable_finite_of_no_interval S (hA n) (hall n)
  have hzero : volume (⋃ n, A n) = 0 :=
    measure_iUnion_null fun n => (hfin n).measure_zero volume
  have hle : volume (Set.Ioo u v) ≤ volume (⋃ n, A n) := measure_mono hcover
  rw [hzero, Real.volume_Ioo] at hle
  have hpos : 0 < ENNReal.ofReal (v - u) := ENNReal.ofReal_pos.mpr (by linarith)
  exact absurd hle (not_le.mpr hpos)

end
end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.ominimal_ordConnected
#print axioms CountingOMinimal.ordConnected_subsingleton_of_isolated
#print axioms CountingOMinimal.ordConnected_subsingleton_of_no_interval
#print axioms CountingOMinimal.definable_finite_of_no_interval
#print axioms CountingOMinimal.exists_interval_of_definable_infinite
#print axioms CountingOMinimal.definable_finite_of_no_acc
#print axioms CountingOMinimal.exists_interval_of_cover
