/-
Copyright: TBD (the repository has no licence or copyright holder yet).

# §2 unconditionally: the error term with no unproved input

`ChainNoCassels.lean` proves the paper's §2 error term from one unproved input,
Minkowski's second theorem (`hMin`). `MinkowskiFinal.lean` proves that theorem, so the two
compose: the statement below has no hypothesis beyond the paper's own
(Proposition 6.1's constant `B` and a Davenport constant `h`), and is axiom-free.
-/
import CountingOMinimal.Section2.ChainNoCassels
import CountingOMinimal.Section2.MinkowskiFinal

open MeasureTheory Set Module

namespace CountingOMinimal

noncomputable section

/-- **§2's error term, unconditional.** For a compact `D ⊆ ℝⁿ`, a natural number `h` with a
Davenport constant condition, and Proposition 6.1's `B` with `V'_j(D) ≤ B · V_j(D)`, there is
`C ≥ 0`, depending only on `n`, `h` and `B`, such that for every lattice `Λ`

  `| |Λ ∩ D| − Vol(D)/det Λ | ≤ C · Σ_{j<n} V_j(D)/(λ_1 ⋯ λ_j)`.

The only input that used to be missing, Minkowski's second theorem, is applied here via
`MinkowskiFinal.exists_minkowski_second_unconditional`. -/
theorem section2_mainSum_bound_unconditional {n : ℕ} (hn : 0 < n)
    (h : ℕ) (D : Set (Space n))
    (B : ℝ) (hB0 : 0 ≤ B)
    (L61 : ∀ j : ℕ, j < n → V' n D j ≤ B * V n D j)
    (hDv : ∀ (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n)),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) →
      IsDavenportConstant h (b.equivFun '' D)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : Lattice n), IsCompact D →
      |(Λ.count D : ℝ) - volume.real D / Λ.covol| ≤ C * mainSum Λ D := by
  classical
  have hex : ∀ j : ℕ, 0 < j → ∃ N : ℝ, 0 < N ∧
      ∀ L : Lattice j, (∏ i : Fin j, L.successiveMin i) ≤ N * L.covol :=
    fun j hj => MinkowskiFinal.exists_minkowski_second_unconditional j hj
  set N : ℕ → ℝ := fun j => if hj : 0 < j then Classical.choose (hex j hj) else 1 with hNdef
  have hN : ∀ j, 0 < N j := by
    intro j
    by_cases hj : 0 < j
    · rw [hNdef]; simp only [dif_pos hj]
      exact (Classical.choose_spec (hex j hj)).1
    · rw [hNdef]; simp only [dif_neg hj]
      norm_num
  have hMin : ∀ (j : ℕ), 0 < j → ∀ L : Lattice j,
      (∏ i : Fin j, L.successiveMin i) ≤ N j * L.covol := by
    intro j hj L
    rw [hNdef]; simp only [dif_pos hj]
    exact (Classical.choose_spec (hex j hj)).2 L
  exact Statement.section2_mainSum_bound_of_minkowski_no_L22 hn h D N hN hMin B hB0 L61 hDv

end

end CountingOMinimal
