/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: Proposition 5.6 in ambient dimensions two and three, unconditionally

Paper: F. Barroero and M. Widmer, IMRN 2014, §5, Proposition 5.6.

`Section5/TwoDimAssembly.lean` reduces the general `d = 2` case to `H²`-finiteness of the bounded
2-cells, in every ambient dimension.  For `A ⊆ ℝⁿ` with `n ≤ 3` that finiteness is available from
landed results: a 2-cell in `Space 3` is either a `graph` over a 2-cell in `Space 2` — a graph over a
*planar* base, `PlanarGraphAssembly.H_graph_cell_two_ne_top` — or an `ivl` band over a 1-cell,
`Ruled.isHJRctifiable_ereBand_of_base_index_one`; and in `Space 2` a 2-cell can only be a band.

* `bounded_cell_two_measure_finite_space_two`, `..._space_three` — every bounded 2-cell has finite
  `H²`, in `Space 2` and in `Space 3`;
* `isHJRctifiable_of_dim_eq_two_of_cellFinite` — the assembly at a *fixed* ambient dimension, from
  cell finiteness there (the general version is `proposition_5_6_dimension_two_of_cellMeasureFinite`);
* **`proposition_5_6_space_two`** and **`proposition_5_6_space_three`** — Proposition 5.6 for
  `A ⊆ ℝ²` and `A ⊆ ℝ³` of dimension `d = 2`, with **no hypothesis**: `(H^j,j)`-rectifiable for every
  `2 ≤ j ≤ n`.

With the landed `Section5/DimensionOne.lean` (`d = 1`, every ambient dimension) this settles
Proposition 5.6 for `d ≤ 2` whenever the ambient dimension is at most 3.
-/
import CountingOMinimal.Section5.PlanarGraphFiniteness
import CountingOMinimal.Section5.TwoDimAssembly

namespace CountingOMinimal

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory

noncomputable section

/-- Every bounded 2-cell in `Space 2` has finite `H²` (it is a band over a 1-cell). -/
theorem bounded_cell_two_measure_finite_space_two (S : OMinStructure)
    {C : Set (Space 2)} (hC : IsCell S 2 C 2) (hbdd : Bornology.IsBounded C) :
    H 2 2 C ≠ ⊤ := by
  cases hC with
  | graph hX _ _ => exact absurd hX.index_le (by omega)
  | ivl hX hf hg hfd hgd hfg =>
      obtain ⟨_, _, _, _, _, hfin⟩ :=
        Ruled.isHJRctifiable_ereBand_of_base_index_one S hX hf hg hfd hgd hfg hbdd
      exact hfin

/-- Every bounded 2-cell in `Space 3` has finite `H²`. -/
theorem bounded_cell_two_measure_finite_space_three (S : OMinStructure)
    {C : Set (Space 3)} (hC : IsCell S 3 C 2) (hbdd : Bornology.IsBounded C) :
    H 3 2 C ≠ ⊤ := by
  cases hC with
  | graph hX hFc hFd =>
      exact PlanarGraphAssembly.H_graph_cell_two_ne_top S hX hFc hFd hbdd
  | ivl hX hf hg hfd hgd hfg =>
      obtain ⟨_, _, _, _, _, hfin⟩ :=
        Ruled.isHJRctifiable_ereBand_of_base_index_one S hX hf hg hfd hgd hfg hbdd
      exact hfin

/-- **Assembly at a fixed ambient dimension.** If every bounded 2-cell in `Space n` has finite `H²`,
then every bounded definable `A ⊆ Space n` of dimension two is `(H²,2)`-rectifiable.  (The general
version, uniform in `n`, is `isHJRctifiable_of_dim_eq_two_of_cellMeasureFinite`.) -/
theorem isHJRctifiable_of_dim_eq_two_of_cellFinite (S : OMinStructure) {n : ℕ}
    (hfinite : ∀ {C : Set (Space n)}, IsCell S n C 2 → Bornology.IsBounded C → H n 2 C ≠ ⊤)
    {A : Set (Space n)} (hdef : S.IsDefinable n A) (hbdd : Bornology.IsBounded A)
    (hdim : dim S n A = (2 : WithBot ℕ)) :
    IsHJRctifiable A 2 := by
  classical
  have hn : 0 < n := by
    have hle := dim_le_rank (S := S) n A
    rw [hdim] at hle
    exact_mod_cast (lt_of_lt_of_le (by decide : (0 : WithBot ℕ) < 2) hle)
  obtain ⟨D, hDcell, hDdisj, hDcover, hDadapted⟩ :=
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
  apply isHJRctifiable_sUnion_finset
  intro C hCE
  have hdata : C ∈ D ∧ C ⊆ A := Finset.mem_filter.1 hCE
  obtain ⟨e, hC⟩ := hDcell C hdata.1
  have he : e ≤ 2 := by
    have h := (le_dim_of_cell hC hdata.2).trans_eq hdim
    exact_mod_cast h
  have hCbdd : Bornology.IsBounded C := hbdd.subset hdata.2
  by_cases he2 : e = 2
  · subst e
    exact isHJRctifiable_cell_two_of_measure_finite S hC (hfinite hC hCbdd)
  by_cases he1 : e = 1
  · subst e
    apply isHJRctifiable_of_measure_eq_zero
    exact (OneDim.isHJRctifiable_cell_of_index_one S hC hCbdd).higher_measure_eq_zero
      (by omega)
  · have he0 : e = 0 := by omega
    subst e
    exact isHJRctifiable_of_measure_eq_zero
      (hC.isHJRctifiable_zero.higher_measure_eq_zero (by omega))

/-- Dimension-two Proposition 5.6 in `ℝ²`, unconditionally. -/
theorem proposition_5_6_space_two (S : OMinStructure)
    {A : Set (Space 2)} (hdef : S.IsDefinable 2 A) (hbdd : Bornology.IsBounded A)
    (hdim : dim S 2 A = (2 : WithBot ℕ)) :
    ∀ j : ℕ, 2 ≤ j → j ≤ 2 → IsHJRctifiable A j := by
  intro j h2j hjn
  have hA2 := isHJRctifiable_of_dim_eq_two_of_cellFinite (S := S) (n := 2)
    (fun {C} hC hb => bounded_cell_two_measure_finite_space_two S hC hb) hdef hbdd hdim
  have hj : j = 2 := by omega
  subst hj
  exact hA2

/-- **Proposition 5.6 in `ℝ³`, unconditionally**: a bounded definable `A ⊆ ℝ³` of dimension `d = 2`
is `(H^j,j)`-rectifiable for every `2 ≤ j ≤ 3`. -/
theorem proposition_5_6_space_three (S : OMinStructure)
    {A : Set (Space 3)} (hdef : S.IsDefinable 3 A) (hbdd : Bornology.IsBounded A)
    (hdim : dim S 3 A = (2 : WithBot ℕ)) :
    ∀ j : ℕ, 2 ≤ j → j ≤ 3 → IsHJRctifiable A j := by
  intro j h2j hjn
  have hA2 := isHJRctifiable_of_dim_eq_two_of_cellFinite (S := S) (n := 3)
    (fun {C} hC hb => bounded_cell_two_measure_finite_space_three S hC hb) hdef hbdd hdim
  rcases h2j.eq_or_lt with hj | hj
  · subst j
    exact hA2
  · exact isHJRctifiable_of_measure_eq_zero (hA2.higher_measure_eq_zero hj)

end

end CountingOMinimal

#print axioms CountingOMinimal.bounded_cell_two_measure_finite_space_two
#print axioms CountingOMinimal.bounded_cell_two_measure_finite_space_three
#print axioms CountingOMinimal.isHJRctifiable_of_dim_eq_two_of_cellFinite
#print axioms CountingOMinimal.proposition_5_6_space_two
#print axioms CountingOMinimal.proposition_5_6_space_three
