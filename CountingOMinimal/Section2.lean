/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import Mathlib
import CountingOMinimal.Davenport.Defs
import CountingOMinimal.Davenport.Main
import CountingOMinimal.Basic
import CountingOMinimal.Section2Defs
import CountingOMinimal.Section2.Lemma24
import CountingOMinimal.Section2.MinkowskiCorollaries
import CountingOMinimal.Section2.Cassels
import CountingOMinimal.Section2.MinkowskiSharp

/-!
# Section 2 of Barroero–Widmer: the statements

Lemmas 2.1, 2.2 and 2.4 of Barroero–Widmer, and Cassels' basis lemma, for the bundled `Lattice n`
of `Basic.lean`, so that §7 can apply them to the lattice of Theorem 1.3 directly.

The objects they speak about — `Σ_I`, the Gram matrix `gram`, the coordinate projection
`coordProjection` and its volume `volDI` — are defined in `Section2Defs.lean`, and the
*proofs* live in `CountingOMinimal/Section2/`: the definitions had to be separated from the
statements so that this file can import the proofs instead of their having to import this file.

`lemma_2_1` is proved here directly from Davenport's theorem (paper Theorem 1.1).

## Where to follow the proof

* `Foundation` provides compactness of the image in basis coordinates. Lemma 2.1
  uses Mathlib’s volume formula via `Section2Defs` to transfer Davenport's theorem to a general lattice.
* `Glue` and `Lemma22Reduction` apply the sharp Minkowski bound from `MinkowskiSharp`
  to the sublattices associated with coordinate projections.
* `Lemma24` compares these projections with orthogonal projections using the basis
  bounds proved in `Cassels`.
* `Section2.Chain` imports this module and combines the three estimates. Its
  `exists_section2_bound` chooses a single constant before the set and lattice.
-/

open MeasureTheory Set Module

namespace CountingOMinimal.Statement

noncomputable section

/-! ## Lemma 2.1 -/

/-- **Lemma 2.1** (Barroero–Widmer).  Let `D ⊆ ℝⁿ` be a compact set such that `Ψ(D)` satisfies
the hypotheses (1) and (2) of Theorem 1.1.  Then

  `| |D ∩ Λ| - Vol(D)/det Λ | ≤ ∑_{j=0}^{n-1} h^{n-j} V_j(Ψ(D))`.

`v₁, …, vₙ = b` is a basis of the lattice `Λ` (the hypothesis `hΛ`), `Ψ = b.equivFun` is the
automorphism of `ℝⁿ` with `Ψ(vᵢ) = eᵢ`, `det Λ = Λ.covol` and `|D ∩ Λ| = Λ.count D`.
`Davenport.Conditions h (Ψ(D))` is the pair of hypotheses (1) and (2) of Theorem 1.1 (see
`Davenport.Conditions.iff_pair`), and the convention `V_0 = 1` is built into `V`. -/
theorem lemma_2_1 {n : ℕ} (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n))
    (hΛ : Λ.toSubmodule = Submodule.span ℤ (Set.range b))
    (h : ℕ) (D : Set (Space n)) (hD : IsCompact D)
    (hc : IsDavenportConstant h (b.equivFun '' D)) :
    |(Λ.count D : ℝ) - volume.real D / Λ.covol| ≤
      ∑ j ∈ Finset.range n, (h : ℝ) ^ (n - j) * V n (b.equivFun '' D) j := by
  rw [count_eq_latticeCount Λ b hΛ D, ← volume_real_image_equivFun Λ b hΛ D]
  simpa [V, Fintype.card_fin] using
    Davenport.abs_latticeCount_sub_volume_le' (isCompact_equivFun_image b hD) hc

/-! ## Lemma 2.2 -/

/-- **Lemma 2.2** (Barroero–Widmer).  Suppose that `D ⊆ ℝⁿ` is compact.  Then, for every
`j = 1, …, n-1`,

  `V_j(Ψ(D)) ≤ ∑_{|I|=j} 2^j Vol_j(D_I) / (B_j λ₁ ⋯ λ_j)`,

where `B_j` is the volume of the `j`-dimensional unit ball, `λᵢ = λᵢ(Λ)` are the successive
minima of `Λ`, `Σ_I` is the subspace of `ℝⁿ` spanned by `vᵢ`, `i ∈ I`, and `D_I` is the
projection of `D` to `Σ_I` along `Σ_{Iᶜ}`.

The set-up is that of the beginning of §2: `v₁, …, vₙ = b` is a basis of `Λ` with
`|vᵢ| ≤ i λᵢ` (Cassels' Lemma 8; the hypothesis `hCassels`, `|·| = eucNorm`), and
`Ψ = b.equivFun` sends `vᵢ` to `eᵢ`.  The sum runs over the `j`-element subsets `I` of
`{1, …, n}`.

The constant `2^j/B_j` is Minkowski's second theorem in *sharp* form,
`λ₁⋯λ_j ≤ (2^j/B_j) det Λ_I`, applied to the sublattice `Λ_I`, and that is how the proof goes:
`CountingOMinimal.minkowskiSharp` is the sharp bound, proved in `Section2/MinkowskiSharp.lean` by
Davenport's folding argument.  `Section2/Lemma22Reduction.lean` shows that this inequality, for a
fixed `(Λ, b, j)`, is *equivalent* to the per-`I` product bound — so the sharp constant was never
avoidable, and the earlier crude projection induction (`minkConst j = (4/3)^(j(j-1)/2)`, kept in
`Section2/Glue.lean` as `lemma_2_2_crude`) could not have reached it. -/
theorem lemma_2_2 {n : ℕ} (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n))
    (hΛ : Λ.toSubmodule = Submodule.span ℤ (Set.range b))
    (hCassels : ∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i)
    (D : Set (Space n)) (hD : IsCompact D) (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n - 1) :
    V n (b.equivFun '' D) j ≤
      ∑ I ∈ Finset.powersetCard j Finset.univ,
        (2 : ℝ) ^ j * volDI b D I /
          (unitBallVolume j * ∏ i : Fin j, Λ.successiveMin (Fin.castLE (by omega) i)) :=
  lemma_2_2_of_minkowskiSharp CountingOMinimal.minkowskiSharp Λ b hΛ hCassels D hD j hj hjn

/-! ## Lemma 2.4 -/

/-- **Lemma 2.4** (Barroero–Widmer).  Suppose that `D ⊆ ℝⁿ` is compact.  Then for any
`j = 1, …, n-1` and any `I ⊆ {1, …, n}` with `|I| = j` there exists a constant `c = c(n, j)`
such that `Vol_j(D_I) ≤ c V'_j(D)`.

The constant depends only on `n` and `j`, not on the lattice, on the compact set `D` or on `I`,
so it is stated uniformly; the proof gives `c = (j^{3/2} n! 2ⁿ / Bₙ)^j > 0`.  The set-up is
again that of the beginning of §2 (Cassels' basis `|vᵢ| ≤ i λᵢ`, and `Σ_I`, `D_I` built from
it). -/
theorem lemma_2_4 {n : ℕ} (j : ℕ) (hj : 1 ≤ j) (hjn : j < n) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n)),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) →
      (∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i) →
      ∀ (D : Set (Space n)), IsCompact D → ∀ I : Finset (Fin n), I.card = j →
        volDI b D I ≤ c * V' n D j := by
  obtain ⟨N₀, hN₀, hMin⟩ := exists_minkowski_second_unconditional n (by omega)
  exact lemma_2_4_proof j hj hjn N₀ hN₀ hMin

/-! ## The input of §2 from the geometry of numbers -/

/-- Cassels, *An introduction to the geometry of numbers*, Lemma 8 of p. 135, quoted at the start
of §2: *every lattice has a basis `v₁, …, vₙ` with `|vᵢ| ≤ i λᵢ`.*

This is not a numbered statement of the paper: it is the cited input that produces the standing
set-up of §2 (`b` and `hCassels`), recorded so that the hypotheses of Lemmas 2.2 and 2.4 are
visibly satisfiable.  It is deliberately *not* cited by those lemmas, which take the Cassels
bound as an explicit hypothesis. -/
theorem exists_cassels_basis {n : ℕ} (Λ : Lattice n) :
    ∃ b : Basis (Fin n) ℝ (Space n), Λ.toSubmodule = Submodule.span ℤ (Set.range b) ∧
      ∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i :=
  CountingOMinimal.Cassels.exists_cassels_basis Λ

end

end CountingOMinimal.Statement
