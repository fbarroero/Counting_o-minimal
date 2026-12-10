/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# One-sided uniform largeness of the fibres at a peak point

The structural lemma about *peak points* (base points near which the fibre cardinalities of a
definable family of finite subsets of `ℝ` are unbounded) that a collapse analysis of `(III)₁`
starts from:

  at a peak point `x`, one of the two sides of `x` carries, for **every** `k`, a whole one-sided
  neighbourhood on which every fibre has at least `k` points.

(`exists_side_of_peak`.)  Consequently, for every `k`, the first `k` ordered sections of the
fibres are defined on a common one-sided neighbourhood of the peak — the configuration in which
van den Dries's normal-point argument (`Tame Topology and O-Minimal Structures`, 3.2.12-3.2.13)
takes the side limits of the ordered sections.

Inputs used, and nothing else:
* o-minimality in dimension one (`ominimal_ordConnected`, `Section3/Ominimal1D`): the set of
  parameters with at least `k` fibre points is a finite union of order-convex sets;
* pigeonhole on the finitely many order-convex pieces: if points of such a set accumulate at `x`
  from one side, one piece contains a whole one-sided neighbourhood;
* monotonicity of these sets in `k` (`{# >= k+1} <= {# >= k}`), which makes each side's index set
  downward closed, so one side works for all `k`.

No `sorry`, no `axiom`, no `native_decide`; nothing here assumes uniform finiteness or cell
decomposition.
-/
import CountingOMinimal.Section3.FibreCard
import CountingOMinimal.Section3.Ominimal1D

open Set Function
open scoped ENNReal

namespace CountingOMinimal
noncomputable section

variable (S : OMinStructure)

/-! ## 1. Injectively enumerated tuples versus cardinality -/

/-- **A finite set of reals has `ncard ≥ k` exactly when it carries a `k`-tuple of pairwise
distinct elements.** -/
theorem exists_inj_tuple_iff {s : Set ℝ} (hfin : s.Finite) {k : ℕ} :
    (∃ z : Fin k → ℝ, (∀ i, z i ∈ s) ∧ ∀ i j : Fin k, i ≠ j → z i ≠ z j) ↔
      k ≤ s.ncard := by
  classical
  constructor
  · rintro ⟨z, hz, hinj⟩
    have himage : Set.range z ⊆ s := by
      rintro _ ⟨i, rfl⟩
      exact hz i
    have hrange : Set.range z = ((Finset.univ.image z : Finset ℝ) : Set ℝ) := by
      ext y
      simp
    have hzinj : Function.Injective z := by
      intro i j hij
      by_contra hne
      exact hinj i j hne hij
    have hcard : (Set.range z).ncard = k := by
      rw [hrange, Set.ncard_coe_finset, Finset.card_image_of_injective _ hzinj]
      simp
    have := Set.ncard_le_ncard himage hfin
    omega
  · intro hk
    obtain ⟨t, ht⟩ := hfin.exists_finset_coe
    have hcard : k ≤ t.card := by
      rw [← ht] at hk
      simpa using hk
    obtain ⟨t', ht'sub, ht'card⟩ := Finset.exists_subset_card_eq hcard
    refine ⟨fun i => ((t'.equivFin.symm (Fin.cast ht'card.symm i) : t') : ℝ), ?_, ?_⟩
    · intro i
      rw [← ht]
      exact Finset.mem_coe.mpr (ht'sub (t'.equivFin.symm (Fin.cast ht'card.symm i)).2)
    · intro i j hij hcon
      have h1 : t'.equivFin.symm (Fin.cast ht'card.symm i) =
          t'.equivFin.symm (Fin.cast ht'card.symm j) := Subtype.ext hcon
      have h2 := t'.equivFin.symm.injective h1
      exact hij (Fin.cast_injective ht'card.symm h2)

/-- A definable subset of `Space 1`, read as a set of reals. -/
theorem definable_realView {E : Set (Space 1)} (hE : S.Definable 1 E) :
    S.Definable 1 {x : Space 1 | x 0 ∈ {t : ℝ | (fun _ : Fin 1 => t) ∈ E}} := by
  have hset : {x : Space 1 | x 0 ∈ {t : ℝ | (fun _ : Fin 1 => t) ∈ E}} = E := by
    ext x
    have hx : x = (fun _ : Fin 1 => x 0) := by
      funext i
      rw [Subsingleton.elim i 0]
    rw [hx]
    simp only [Set.mem_ofPred_eq]
  rw [hset]
  exact hE

/-! ## 2. An order-convex piece accumulating on one side contains a one-sided neighbourhood -/

/-- An order-convex set containing a point `t > x` and a point in `(x, y)` for `x < y < t`
contains `y`. -/
theorem mem_of_ordConnected_accum {I : Set ℝ} (hI : I.OrdConnected) {x y t : ℝ}
    (ht : t ∈ I) (hxy : x < y) (hyt : y < t) (hacc : ∃ s ∈ I, x < s ∧ s < y) : y ∈ I := by
  obtain ⟨s, hs, hxs, hsy⟩ := hacc
  exact hI.out hs ht ⟨le_of_lt (by linarith), le_of_lt hyt⟩

/-- **A definable set of reals whose points accumulate at `x` from the right contains a whole
right-neighbourhood of `x`.** -/
theorem exists_right_interval_of_accum {E : Set ℝ}
    (hE : S.Definable 1 {x : Space 1 | x 0 ∈ E}) {x : ℝ}
    (hacc : ∀ ε > 0, ∃ t ∈ E, x < t ∧ t < x + ε) :
    ∃ b : ℝ, x < b ∧ Set.Ioo x b ⊆ E := by
  classical
  obtain ⟨h, I, hI, hEq⟩ := ominimal_ordConnected S hE
  have hne : ∀ n : ℕ, ∃ t ∈ E, x < t ∧ t < x + 1 / ((n : ℝ) + 1) := by
    intro n
    exact hacc (1 / ((n : ℝ) + 1)) (by positivity)
  choose t htE htx htx' using hne
  -- one of the finitely many order-convex pieces contains infinitely many of the points
  have hex : ∃ j : Fin h, {n : ℕ | t n ∈ I j}.Infinite := by
    by_contra hcon
    push Not at hcon
    have hcover : (univ : Set ℕ) ⊆ ⋃ j, {n : ℕ | t n ∈ I j} := by
      intro n _
      have hmem : t n ∈ ⋃ k, I k := by rw [← hEq]; exact htE n
      obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
      exact mem_iUnion.mpr ⟨j, hj⟩
    have hfinuniv : (univ : Set ℕ).Finite := Set.Finite.subset (Set.finite_iUnion hcon) hcover
    exact Set.infinite_univ hfinuniv
  obtain ⟨j, hj⟩ := hex
  obtain ⟨n₀, hn₀⟩ := hj.nonempty
  refine ⟨t n₀, htx n₀, ?_⟩
  intro y hy
  obtain ⟨hyx, hyn⟩ := hy
  have hinf' : {n : ℕ | t n ∈ I j ∧ t n < y}.Infinite := by
    -- all but finitely many of the `t n` lie below `y`
    have hfin_bad : {n : ℕ | y ≤ t n}.Finite := by
      obtain ⟨N, hN⟩ : ∃ N : ℕ, x + 1 / ((N : ℝ) + 1) ≤ y := by
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / (y - x))
        refine ⟨N, ?_⟩
        have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        rw [div_lt_iff₀ (by linarith : (0 : ℝ) < y - x)] at hN
        have hlt : 1 / ((N : ℝ) + 1) < y - x := by
          rw [div_lt_iff₀ hN1]
          nlinarith
        linarith
      refine Set.Finite.subset (Set.finite_Iio N) ?_
      intro n hn
      simp only [Set.mem_setOf_eq] at hn
      simp only [Set.mem_Iio]
      by_contra hcon
      push Not at hcon
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        exact_mod_cast Nat.succ_le_succ hcon
      have := htx' n
      linarith
    refine (hj.diff hfin_bad).mono ?_
    rintro n ⟨hn1, hn2⟩
    exact ⟨hn1, not_le.mp hn2⟩
  obtain ⟨m, hm, hm'⟩ := hinf'.nonempty
  have hsub : I j ⊆ E := by rw [hEq]; exact subset_iUnion I j
  exact hsub ((hI j).out hm hn₀
    (show y ∈ Set.Icc (t m) (t n₀) from ⟨le_of_lt hm', le_of_lt hyn⟩))

/-- **A definable set of reals whose points accumulate at `x` from the left contains a whole
left-neighbourhood of `x`.** -/
theorem exists_left_interval_of_accum {E : Set ℝ}
    (hE : S.Definable 1 {x : Space 1 | x 0 ∈ E}) {x : ℝ}
    (hacc : ∀ ε > 0, ∃ t ∈ E, x - ε < t ∧ t < x) :
    ∃ a : ℝ, a < x ∧ Set.Ioo a x ⊆ E := by
  classical
  obtain ⟨h, I, hI, hEq⟩ := ominimal_ordConnected S hE
  have hne : ∀ n : ℕ, ∃ t ∈ E, x - 1 / ((n : ℝ) + 1) < t ∧ t < x := by
    intro n
    exact hacc (1 / ((n : ℝ) + 1)) (by positivity)
  choose t htE htx htx' using hne
  have hex : ∃ j : Fin h, {n : ℕ | t n ∈ I j}.Infinite := by
    by_contra hcon
    push Not at hcon
    have hcover : (univ : Set ℕ) ⊆ ⋃ j, {n : ℕ | t n ∈ I j} := by
      intro n _
      have hmem : t n ∈ ⋃ k, I k := by rw [← hEq]; exact htE n
      obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
      exact mem_iUnion.mpr ⟨j, hj⟩
    have hfinuniv : (univ : Set ℕ).Finite := Set.Finite.subset (Set.finite_iUnion hcon) hcover
    exact Set.infinite_univ hfinuniv
  obtain ⟨j, hj⟩ := hex
  obtain ⟨n₀, hn₀⟩ := hj.nonempty
  refine ⟨t n₀, htx' n₀, ?_⟩
  intro y hy
  obtain ⟨hyn, hyx⟩ := hy
  have hinf' : {n : ℕ | t n ∈ I j ∧ y < t n}.Infinite := by
    have hfin_bad : {n : ℕ | t n ≤ y}.Finite := by
      obtain ⟨N, hN⟩ : ∃ N : ℕ, y ≤ x - 1 / ((N : ℝ) + 1) := by
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / (x - y))
        refine ⟨N, ?_⟩
        have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        rw [div_lt_iff₀ (by linarith : (0 : ℝ) < x - y)] at hN
        have hlt : 1 / ((N : ℝ) + 1) < x - y := by
          rw [div_lt_iff₀ hN1]
          nlinarith
        linarith
      refine Set.Finite.subset (Set.finite_Iio N) ?_
      intro n hn
      simp only [Set.mem_setOf_eq] at hn
      simp only [Set.mem_Iio]
      by_contra hcon
      push Not at hcon
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        exact_mod_cast Nat.succ_le_succ hcon
      have := htx n
      linarith
    refine (hj.diff hfin_bad).mono ?_
    rintro n ⟨hn1, hn2⟩
    exact ⟨hn1, not_le.mp hn2⟩
  obtain ⟨m, hm, hm'⟩ := hinf'.nonempty
  have hsub : I j ⊆ E := by rw [hEq]; exact subset_iUnion I j
  exact hsub ((hI j).out hn₀ hm
    (show y ∈ Set.Icc (t n₀) (t m) from ⟨le_of_lt hyn, le_of_lt hm'⟩))

/-! ## 3. The set of parameters with at least `k` fibre points is definable -/

/-- The set of parameters whose fibre carries `k` pairwise distinct points. -/
def fibGe {Z : Set (Space 2)} (k : ℕ) : Set ℝ :=
  {t : ℝ | ∃ z : Fin k → ℝ,
    (∀ i, z i ∈ fibSet (Z := Z) t) ∧ (∀ i j : Fin k, i ≠ j → z i ≠ z j)}

theorem definable_fibGe {Z : Set (Space 2)} (hZ : S.Definable 2 Z) (k : ℕ) :
    S.Definable 1 {x : Space 1 | x 0 ∈ fibGe (Z := Z) k} := by
  have h := fibSet_atMost_definable S hZ k
  have hset : {x : Space 1 | x 0 ∈ fibGe (Z := Z) k} =
      ({x : Space 1 | ¬ ∃ z : Fin k → ℝ,
        (∀ i, z i ∈ fibSet (Z := Z) (x 0)) ∧ (∀ i j, i ≠ j → z i ≠ z j)})ᶜ := by
    ext x
    simp only [fibGe, Set.mem_setOf_eq, Set.mem_compl_iff, not_not]
  rw [hset]
  exact S.definable_compl 1 h

/-! ## 4. The one-sided uniform largeness at a peak point -/

/-- **At a peak point of a definable family of finite fibres, one side carries, for every `k`,
a one-sided neighbourhood on which every fibre has at least `k` points.** -/
theorem exists_side_of_peak {Z : Set (Space 2)} (hZ : S.Definable 2 Z)
    (hfin : ∀ t : ℝ, (fibSet (Z := Z) t).Finite)
    {x : ℝ} (hpeak : ∀ ε > 0, ∀ N : ℕ, ∃ t : ℝ, |t - x| < ε ∧ N < fibCard (Z := Z) t) :
    (∀ k : ℕ, ∃ b : ℝ, x < b ∧ ∀ t : ℝ, x < t → t < b → k ≤ fibCard (Z := Z) t) ∨
    (∀ k : ℕ, ∃ a : ℝ, a < x ∧ ∀ t : ℝ, a < t → t < x → k ≤ fibCard (Z := Z) t) := by
  classical
  -- membership in `fibGe`
  have hmem : ∀ (k : ℕ) (t : ℝ), t ∈ fibGe (Z := Z) k → k ≤ fibCard (Z := Z) t := by
    intro k t ht
    obtain ⟨z, hz, hinj⟩ := ht
    rw [fibCard]
    exact (exists_inj_tuple_iff (hfin t)).mp ⟨z, hz, hinj⟩
  -- a witness in `fibGe k` in every neighbourhood of the peak
  have hnear : ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ t : ℝ, t ∈ fibGe (Z := Z) k ∧ |t - x| < ε := by
    intro k ε hε
    obtain ⟨t, ht, hbig⟩ := hpeak ε hε (k - 1)
    have hkgt : k ≤ fibCard (Z := Z) t := by omega
    exact ⟨t, (exists_inj_tuple_iff (hfin t)).mpr hkgt, ht⟩
  -- the two side predicates
  set SR : ℕ → Prop := fun k => ∃ b : ℝ, x < b ∧
    ∀ t : ℝ, x < t → t < b → k ≤ fibCard (Z := Z) t with hSR
  set SL : ℕ → Prop := fun k => ∃ a : ℝ, a < x ∧
    ∀ t : ℝ, a < t → t < x → k ≤ fibCard (Z := Z) t with hSL
  have hdownR : ∀ k j : ℕ, j ≤ k → SR k → SR j := by
    rintro k j hjk ⟨b, hb, hbb⟩
    exact ⟨b, hb, fun t ht1 ht2 => le_trans hjk (hbb t ht1 ht2)⟩
  have hdownL : ∀ k j : ℕ, j ≤ k → SL k → SL j := by
    rintro k j hjk ⟨a, ha, haa⟩
    exact ⟨a, ha, fun t ht1 ht2 => le_trans hjk (haa t ht1 ht2)⟩
  -- for large enough `k`, one of the two sides works
  have hev : ∀ k : ℕ, fibCard (Z := Z) x < k → SR k ∨ SL k := by
    intro k hk
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨hR, hL⟩ := hcon
    -- no accumulation from the right
    have hRacc : ¬ ∀ ε > 0, ∃ t : ℝ, t ∈ fibGe (Z := Z) k ∧ x < t ∧ t < x + ε := by
      intro hracc
      obtain ⟨b, hb, hsub⟩ := exists_right_interval_of_accum S
        (definable_fibGe (S := S) hZ k) hracc
      exact hR ⟨b, hb, fun t ht1 ht2 => hmem k t (hsub ⟨ht1, ht2⟩)⟩
    have hLacc : ¬ ∀ ε > 0, ∃ t : ℝ, t ∈ fibGe (Z := Z) k ∧ x - ε < t ∧ t < x := by
      intro hlacc
      obtain ⟨a, ha, hsub⟩ := exists_left_interval_of_accum S
        (definable_fibGe (S := S) hZ k) hlacc
      exact hL ⟨a, ha, fun t ht1 ht2 => hmem k t (hsub ⟨ht1, ht2⟩)⟩
    -- extract the two radii
    rw [not_forall] at hRacc
    obtain ⟨εR, hRacc'⟩ := hRacc
    rw [not_forall] at hRacc'
    obtain ⟨hεR, hRno⟩ := hRacc'
    rw [not_forall] at hLacc
    obtain ⟨εL, hLacc'⟩ := hLacc
    rw [not_forall] at hLacc'
    obtain ⟨hεL, hLno⟩ := hLacc'
    -- a witness in a neighbourhood on which neither side is available
    obtain ⟨t, htD, htclose⟩ := hnear k (min εR εL) (lt_min hεR hεL)
    have hRc : ¬ (x < t ∧ t < x + εR) := fun h => hRno ⟨t, htD, h.1, h.2⟩
    have hLc : ¬ (x - εL < t ∧ t < x) := fun h => hLno ⟨t, htD, h.1, h.2⟩
    have hmin1 : min εR εL ≤ εR := min_le_left _ _
    have hmin2 : min εR εL ≤ εL := min_le_right _ _
    have hne : t = x := by
      rw [abs_lt] at htclose
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hLc ⟨by linarith, hlt⟩
      · exact hRc ⟨hlt, by linarith⟩
    have : k ≤ fibCard (Z := Z) x := hne ▸ hmem k t htD
    omega
  -- the side bookkeeping: `SR` and `SL` are downward closed in `k`, so once one side works
  -- for some `j` with `j > fibCard x`, it works for every `k`
  by_cases hRall : ∀ k, SR k
  · exact Or.inl hRall
  · push Not at hRall
    obtain ⟨k₀, hk₀⟩ := hRall
    refine Or.inr ?_
    obtain ⟨j, hjk₀, hjx⟩ : ∃ j : ℕ, k₀ ≤ j ∧ fibCard (Z := Z) x < j :=
      ⟨max k₀ (fibCard (Z := Z) x + 1), le_max_left _ _,
        lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)⟩
    have hSj : SL j := by
      rcases hev j hjx with h | h
      · exact absurd (hdownR j k₀ hjk₀ h) hk₀
      · exact h
    intro k
    by_cases hle : k ≤ j
    · exact hdownL j k hle hSj
    · push Not at hle
      rcases hev k (by omega) with h | h
      · exact absurd (hdownR k k₀ (by omega) h) hk₀
      · exact h

end
end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.exists_inj_tuple_iff
#print axioms CountingOMinimal.mem_of_ordConnected_accum
#print axioms CountingOMinimal.exists_right_interval_of_accum
#print axioms CountingOMinimal.exists_left_interval_of_accum
#print axioms CountingOMinimal.definable_fibGe
#print axioms CountingOMinimal.exists_side_of_peak
