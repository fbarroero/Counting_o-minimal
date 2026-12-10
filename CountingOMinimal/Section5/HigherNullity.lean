/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: higher nullity of definable sets, and the exact-dimension reduction of Lemma 5.8

* `H_eq_zero_of_dim_lt` — a definable set of dimension strictly below `j` is `H^j`-null, with
  **no** exact-dimensional finiteness hypothesis: every cell of an adapted decomposition has index
  `< j`, and cell rectification modulo null sets is unconditional.  (No boundedness either — the
  cells may be unbounded and the union is still null.)
* `volume_eq_zero_of_dim_lt` — the top-dimensional case, `H^n = volume`.
* `boundedDefinableHigherNull_unconditional` — §5's higher-nullity input, unconditionally.
* `lemma_5_8_of_exact_dimensional_bound` — **Lemma 5.8 reduces to its exact-dimension case**: it
  suffices to bound the fibres of dimension exactly `j` with a nonnegative, family-uniform
  constant, because strictly lower-dimensional fibres are null (`H_eq_zero_of_dim_lt`) and for
  `n < j` the sum is empty.

Together with `Lemma58Degenerate.lean` this leaves Lemma 5.8 only in the proper-codimension,
exact-dimension case `1 ≤ j < n`, `dim Z_T = j`.
-/import CountingOMinimal.Section5.GeneralDimAssembly

namespace CountingOMinimal

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- A definable set of dimension strictly below `j` is `H^j`-null.
No exact-dimensional Hausdorff-finiteness hypothesis is needed: every cell in an
adapted decomposition has index `< j`, and cell rectification modulo null sets
is unconditional. -/
theorem H_eq_zero_of_dim_lt (S : OMinStructure) {n j : ℕ} {A : Set (Space n)}
    (hdef : S.IsDefinable n A) (hj : 0 < j) (hjn : j ≤ n)
    (hdim : dim S n A < (j : WithBot ℕ)) : H n j A = 0 := by
  classical
  have hn : 0 < n := by omega
  obtain ⟨D, hDcell, _hDdisj, hDcover, hDadapted⟩ :=
    theorem36Hypothesis_unconditional (S := S) n hn A hdef
  let E : Finset (Set (Space n)) := D.filter (fun C => C ⊆ A)
  have hAE : A = ⋃₀ (E : Set (Set (Space n))) := by
    apply Subset.antisymm
    · intro x hxA
      obtain ⟨C, hCD, hxC⟩ := hDcover x
      have hCA : C ⊆ A := by
        rcases hDadapted C hCD with hCA | hdisj
        · exact hCA
        · exact False.elim (Set.disjoint_left.1 hdisj hxC hxA)
      exact ⟨C, by simp [E, hCD, hCA], hxC⟩
    · intro x hx
      obtain ⟨C, hCE, hxC⟩ := hx
      exact ((Finset.mem_filter.1 hCE).2) hxC
  rw [hAE]
  apply (measure_sUnion_null_iff E.countable_toSet).2
  intro C hCE
  have hdata : C ∈ D ∧ C ⊆ A := Finset.mem_filter.1 hCE
  obtain ⟨e, hC⟩ := hDcell C hdata.1
  have hej : e < j := by
    have h : (e : WithBot ℕ) < (j : WithBot ℕ) :=
      (le_dim_of_cell hC hdata.2).trans_lt hdim
    exact_mod_cast h
  exact (isJRectifiableModuloNull_cell_all S hC).higher_measure_eq_zero hej

/-- In top dimension, strict o-minimal dimension below `n` forces Lebesgue
nullity. This is the null-frontier bridge needed by Lemma 5.3/Target 1. -/
theorem volume_eq_zero_of_dim_lt (S : OMinStructure) {n : ℕ} {A : Set (Space n)}
    (hdef : S.IsDefinable n A) (hn : 0 < n)
    (hdim : dim S n A < (n : WithBot ℕ)) : volume A = 0 := by
  rw [← H_card_eq_volume_proved]
  exact H_eq_zero_of_dim_lt S hdef hn le_rfl hdim

/-- The repository's higher-nullity input is unconditional. -/
theorem boundedDefinableHigherNull_unconditional (S : OMinStructure) :
    BoundedDefinableHigherNull S := by
  intro n A hdef _hbdd d hdim j hdj hjn
  apply H_eq_zero_of_dim_lt S hdef (by omega) hjn
  rw [hdim]
  exact_mod_cast hdj

/-- **Reduction for Lemma 5.8.** It suffices to give a nonnegative, family-uniform
coordinate bound on the fibres of dimension exactly `j`. Fibres of strictly
smaller dimension are null by `H_eq_zero_of_dim_lt`, and for `n < j` the sum is
empty and boundedness gives nullity in the ambient dimension. -/
theorem lemma_5_8_of_exact_dimensional_bound {m n : ℕ} (S : OMinStructure)
    (Z : Set (Space (m + n))) (hZ : S.IsDefinableFamily Z) (j : ℕ) (hj : 1 ≤ j)
    (hbdd : ∀ T : Space m, Bornology.IsBounded (fiber Z T))
    (hdim : ∀ T : Space m, dim S n (fiber Z T) ≤ (j : WithBot ℕ))
    (hexact : ∃ E : Finset (Fin n) → ℝ, (∀ I, 0 ≤ E I) ∧
      ∀ T : Space m, dim S n (fiber Z T) = (j : WithBot ℕ) →
        (H n j).real (fiber Z T) ≤
          ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
            E I * volume.real (I.restrict '' fiber Z T)) :
    ∃ E : Finset (Fin n) → ℝ, ∀ T : Space m,
      (H n j).real (fiber Z T) ≤
        ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
          E I * volume.real (I.restrict '' fiber Z T) := by
  classical
  by_cases hnj : n < j
  · refine ⟨fun _ => 0, fun T => ?_⟩
    have hnull : H n j (fiber Z T) = 0 :=
      (isHJRctifiable_top_of_isBounded (hbdd T)).higher_measure_eq_zero hnj
    have hempty : Finset.powersetCard j (Finset.univ : Finset (Fin n)) = ∅ :=
      Finset.powersetCard_eq_empty.2 (by simpa using hnj)
    simp [Measure.real_def, hnull, hempty]
  · have hjn : j ≤ n := Nat.le_of_not_gt hnj
    obtain ⟨E, hEnonneg, hE⟩ := hexact
    refine ⟨E, fun T => ?_⟩
    rcases (hdim T).eq_or_lt with heq | hlt
    · exact hE T heq
    · have hnull : H n j (fiber Z T) = 0 :=
        H_eq_zero_of_dim_lt S (lemma_3_1_vi_proof S hZ T) (by omega) hjn hlt
      have hreal : (H n j).real (fiber Z T) = 0 := by
        simp [Measure.real_def, hnull]
      rw [hreal]
      exact Finset.sum_nonneg fun I _hI =>
        mul_nonneg (hEnonneg I) ENNReal.toReal_nonneg

end

end CountingOMinimal

#print axioms CountingOMinimal.H_eq_zero_of_dim_lt
#print axioms CountingOMinimal.volume_eq_zero_of_dim_lt
#print axioms CountingOMinimal.boundedDefinableHigherNull_unconditional
#print axioms CountingOMinimal.lemma_5_8_of_exact_dimensional_bound
