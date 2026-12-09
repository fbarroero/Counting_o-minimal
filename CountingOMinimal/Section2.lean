/-
Copyright: TBD (the repository has no licence or copyright holder yet).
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

## The proofs

The modules of `CountingOMinimal/Section2/`, roughly in dependency order; `lake build` compiles
all of them.

* `Foundation` — the `V_j` bookkeeping: covolume, the successive minima, `V_eq_sum_coordProjection`;
* `Lemma24` — Hadamard, Gram–Hadamard, Cramer, the `G1/G2/G3` determinant identities, and
  `lemma_2_4_proof`;
* `Cassels`, `CasselsOrbit`, `CasselsInduction` — three independent proofs of Cassels' Lemma 8
  (`|v_i| ≤ i·λ_i`), with `CasselsStatement` as the referee record that the statement layer's form
  agrees verbatim;
* `MinkowskiTransport`, `ProjLat`, `Primitive`, `ProjDisc`, `Shortest`, `Boundary` — the geometry of
  numbers the two Minkowski proofs rest on, including the rounding lemma `succMin_projLat_le` and
  the primitive-vector extension;
* `MinkowskiFinal` — Minkowski's second theorem in the `∃ N₀` form, by the rounding induction, and
  unconditionally (`hcovol_unconditional`);
* `MinkowskiAlternate`, `PrimitiveOrbit`, `CovolumePartial` — independent second copies kept as
  cross-checks;
* `Glue` — the §2 glue that reduces Lemma 2.2 to a Minkowski bound on the sublattice `Λ_I`;
* `Lemma22Reduction`, `BallVolume`, `FoldingCore`, `AdaptedBasis`, `MinkowskiSharp`,
  `MinkowskiSecondUpper`, `MinkowskiSecondLower`, `MinkowskiFirst` — Minkowski's second theorem
  with **both** sharp constants, by Davenport's folding argument and by the weighted
  cross-polytope, and what follows from it: `minkowskiSharp`, the general convex-body form in each
  direction, Minkowski's first theorem, and the equivalence between Lemma 2.2 and the sharp product
  bound;
* `Lemma22LowDimension` — the unconditional cases of Lemma 2.2 for `j ≤ 4` and in full for `n ≤ 5`,
  from a sharpened rounding constant;
* `Chain` — the numerical chain to the paper's error term, including the uniform-over-a-family
  form `exists_uniform_mainSum_bound` (Theorem 1.3's quantifier order).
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
  have hΨ : Continuous b.equivFun :=
    LinearMap.continuous_of_finiteDimensional (b.equivFun : Space n →ₗ[ℝ] Space n)
  have hD' : IsCompact (b.equivFun '' D) := hD.image hΨ
  have hvol := volume_real_image_equivFun Λ b hΛ D
  have hcount := count_eq_latticeCount Λ b hΛ D
  rw [hcount, ← hvol]
  simpa [V, Fintype.card_fin] using
    Davenport.abs_latticeCount_sub_volume_le' (ι := Fin n) hD' hc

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

This is the one statement of §2 still unproved.  Its constant `2^j/B_j` is Minkowski's second
theorem in *sharp* form, `λ₁⋯λ_j ≤ (2^j/B_j) det Λ_I`, applied to the sublattice `Λ_I`; the repo
proves that theorem only with `minkConst j = (4/3)^(j(j-1)/2)`, which is strictly weaker from
`j = 2` on, and no improvement of the projection induction that produces it can reach `2^j/B_j`.
`CountingOMinimal/Section2/Lemma22Reduction` makes this exact: it shows this inequality, for a
fixed `(Λ, b, j)`, is *equivalent* to the per-`I` product bound, proves it unconditionally for
`j = 1` and in rank 2, and derives it from a named hypothesis `MinkowskiSharp`. -/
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
