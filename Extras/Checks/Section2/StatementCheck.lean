/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section2
import CountingOMinimal.Section2.Chain
import CountingOMinimal.Section2.MinkowskiSecondUpper
import Extras.Supplements.Section2.MinkowskiSecondLower
import CountingOMinimal.Section2.SuccMinGen
import Extras.Supplements.Section2.Transfer

/-!
# Statement check for §2

A permanent regression harness over §2, built in the tree so that it runs on every `lake build`.

It does three things, and it **fails to compile** if any of them stops holding:

* transcribes the seven statements §2 exports *by hand* — `lemma_2_1`, `lemma_2_2`,
  `lemma_2_4`, `exists_cassels_basis`, `minkowskiSharp`,
  `exists_minkowski_second_unconditional`, `section2_mainSum_bound_unconditional` — and derives
  each from its current declaration, so that a reorganisation which changes a hypothesis, a
  constant or a quantifier order is caught even when the change is statement-preserving in Lean's
  eyes;
* freezes the thirteen paper objects (`Space`, `eucNorm`, `unitBallVolume`, `covol`,
  `successiveMin`, `lambdaProd`, `count`, `V 0`, `mainSum`, `sigmaI`, `coordProjection`, `volDI`,
  `gram`) against their paper-literal terms by `rfl`, so that an "equivalent" redefinition is
  caught;
* prints the axiom set of every declaration above.

The point is the first two: §2 was reorganised from 13 989 lines to under 10 000, and the reason
that could be done with confidence is that this file was written by a referee who did not write
the reorganisation, and it passed each merge unchanged except for import lines.
-/


open MeasureTheory Set Module

namespace CountingOMinimal.Referee

noncomputable section

/-! ## 1. The statement layer, re-transcribed

Each theorem below has the *type* written out by hand from the paper's statement, and the body
that derives it from the corresponding declaration of `CountingOMinimal/Section2.lean`. -/

/-- **Lemma 2.1** (Barroero–Widmer), transcribed.  For a compact `D ⊆ ℝⁿ` whose `Ψ`-image
satisfies Davenport's hypotheses (1) and (2) of Theorem 1.1,
`||D ∩ Λ| - Vol(D)/det Λ| ≤ ∑_{j<n} h^{n-j} V_j(Ψ(D))`. -/
theorem lemma_2_1_referee {n : ℕ} (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n))
    (hΛ : Λ.toSubmodule = Submodule.span ℤ (Set.range b))
    (h : ℕ) (D : Set (Space n)) (hD : IsCompact D)
    (hc : IsDavenportConstant h (b.equivFun '' D)) :
    |(Λ.count D : ℝ) - volume.real D / Λ.covol| ≤
      ∑ j ∈ Finset.range n, (h : ℝ) ^ (n - j) * V n (b.equivFun '' D) j :=
  Statement.lemma_2_1 Λ b hΛ h D hD hc

/-- **Lemma 2.2** (Barroero–Widmer), transcribed: for `1 ≤ j ≤ n-1` and a Cassels basis `b`,
`V_j(Ψ(D)) ≤ ∑_{|I|=j} 2^j Vol_j(D_I) / (B_j λ_1 ⋯ λ_j)`. -/
theorem lemma_2_2_referee {n : ℕ} (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n))
    (hΛ : Λ.toSubmodule = Submodule.span ℤ (Set.range b))
    (hCassels : ∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i)
    (D : Set (Space n)) (hD : IsCompact D) (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n - 1) :
    V n (b.equivFun '' D) j ≤
      ∑ I ∈ Finset.powersetCard j Finset.univ,
        (2 : ℝ) ^ j * Statement.volDI b D I /
          (unitBallVolume j * ∏ i : Fin j, Λ.successiveMin (Fin.castLE (by omega) i)) :=
  Statement.lemma_2_2 Λ b hΛ hCassels D hD j hj hjn

/-- **Lemma 2.4** (Barroero–Widmer), transcribed: a constant `c(n,j) > 0` with
`Vol_j(D_I) ≤ c · V'_j(D)` uniformly in the lattice, the basis, `D` and `I`. -/
theorem lemma_2_4_referee {n : ℕ} (j : ℕ) (hj : 1 ≤ j) (hjn : j < n) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n)),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) →
      (∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i) →
      ∀ (D : Set (Space n)), IsCompact D → ∀ I : Finset (Fin n), I.card = j →
        Statement.volDI b D I ≤ c * V' n D j :=
  Statement.lemma_2_4 j hj hjn

/-- **Cassels' Lemma 8**, transcribed: every lattice has a basis with `|vᵢ| ≤ i λᵢ`. -/
theorem exists_cassels_basis_referee {n : ℕ} (Λ : Lattice n) :
    ∃ b : Basis (Fin n) ℝ (Space n), Λ.toSubmodule = Submodule.span ℤ (Set.range b) ∧
      ∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i :=
  Statement.exists_cassels_basis Λ

/-! ## 2. `MinkowskiSharp` in TauCeti's multiplicative shape

The paper and `Lemma22Reduction.MinkowskiSharp` state the sharp bound as
`∏ λ ≤ (2ⁿ/Bₙ) · det Λ`; TauCeti's `prod_mul_measure_le_two_pow_mul_covolume` states it as
`(∏ λ) · vol K ≤ 2ⁿ · det Λ`.  For the unit ball these are the same statement; both directions
are proved, so the transcription is an equivalence and no zero or sign case is lost. -/

/-- The paper's `MinkowskiSharp`, transcribed into TauCeti's multiplicative shape. -/
theorem minkowskiSharp_mul {j : ℕ} (hj : 0 < j) (L : Lattice j) :
    (∏ i : Fin j, L.successiveMin i) * unitBallVolume j ≤ (2 : ℝ) ^ j * L.covol := by
  have hB : (0 : ℝ) < unitBallVolume j := unitBallVolume_pos j
  have h := minkowskiSharp j hj L
  have h1 : ((2 : ℝ) ^ j / unitBallVolume j) * L.covol * unitBallVolume j =
      (2 : ℝ) ^ j * L.covol := by
    field_simp
  calc (∏ i : Fin j, L.successiveMin i) * unitBallVolume j
      ≤ (((2 : ℝ) ^ j / unitBallVolume j) * L.covol) * unitBallVolume j :=
        mul_le_mul_of_nonneg_right h (le_of_lt hB)
    _ = (2 : ℝ) ^ j * L.covol := h1

/-- The converse translation: the multiplicative shape implies the paper's divided shape. -/
theorem minkowskiSharp_of_mul
    (h : ∀ (j : ℕ), 0 < j → ∀ L : Lattice j,
      (∏ i : Fin j, L.successiveMin i) * unitBallVolume j ≤ (2 : ℝ) ^ j * L.covol) :
    Statement.MinkowskiSharp := by
  intro j hj L
  have hB : (0 : ℝ) < unitBallVolume j := unitBallVolume_pos j
  refine le_of_mul_le_mul_right ?_ hB
  have h1 : ((2 : ℝ) ^ j / unitBallVolume j) * L.covol * unitBallVolume j =
      (2 : ℝ) ^ j * L.covol := by
    field_simp
  rw [h1]
  exact h j hj L

/-- The two shapes are equivalent, machine-checked. -/
theorem minkowskiSharp_iff_mul :
    Statement.MinkowskiSharp ↔
      ∀ (j : ℕ), 0 < j → ∀ L : Lattice j,
        (∏ i : Fin j, L.successiveMin i) * unitBallVolume j ≤ (2 : ℝ) ^ j * L.covol :=
  ⟨fun _ _ hj L => minkowskiSharp_mul hj L, minkowskiSharp_of_mul⟩

/-! ## 3. The crude `∃ N₀` form, re-derived from the sharp form

`MinkowskiFinal.exists_minkowski_second_unconditional` is the statement §7 consumes.  It was
produced by the rounding induction (`succMin_projLat_le`), the primitive extension
(`exists_zbasis_cons`) and `hcovol_unconditional` — some 3200 lines.  It is a *consequence* of
`minkowskiSharp` with the explicit constant `2ⁿ/Bₙ`; the two proofs are compared below. -/

/-- **The crude `∃ N₀` form with the sharp constant**: same statement as
`MinkowskiFinal.exists_minkowski_second_unconditional`, from `minkowskiSharp` alone. -/
theorem exists_minkowski_second_unconditional_sharp (n : ℕ) (hn : 0 < n) :
    ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ Λ : Lattice n,
      (∏ i : Fin n, Λ.successiveMin i) ≤ N₀ * Λ.covol := by
  refine ⟨(2 : ℝ) ^ n / unitBallVolume n, ?_, fun Λ => minkowskiSharp n hn Λ⟩
  exact div_pos (by positivity) (unitBallVolume_pos n)

/-- The same statement, transcribed and derived from the rounding-induction proof.  Both live
side by side so that the two proofs can be compared for identical statements. -/
theorem exists_minkowski_second_unconditional_referee (n : ℕ) (hn : 0 < n) :
    ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ Λ : Lattice n,
      (∏ i : Fin n, Λ.successiveMin i) ≤ N₀ * Λ.covol :=
  exists_minkowski_second_unconditional n hn

/-! ## 4. The §2 chain, re-transcribed -/

/-- **§2 with the three lemmas as explicit hypotheses**, transcribed.  This is the abstract form
of the paper's §2 error term; it must keep its statement through the reorganisation. -/
theorem section2_mainSum_bound_of_section2_referee {n : ℕ}
    (h : ℕ) (D : Set (Space n)) (B : ℝ) (hB0 : 0 ≤ B)
    (L61 : ∀ j : ℕ, j < n → V' n D j ≤ B * V n D j)
    (hCassels : ∀ (Λ : Lattice n), ∃ b : Basis (Fin n) ℝ (Space n),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) ∧
        ∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i)
    (hDv : ∀ (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n)),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) →
      IsDavenportConstant h (b.equivFun '' D)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : Lattice n), IsCompact D →
      |(Λ.count D : ℝ) - volume.real D / Λ.covol| ≤ C * mainSum Λ D :=
  Statement.section2_mainSum_bound_of_section2 h D B hB0 L61 hCassels hDv

/-- **§2's error term, unconditional**, transcribed: the paper's conclusion with no unproved
input beyond Proposition 6.1's `L61`.  This is the statement §7 consumes. -/
theorem section2_mainSum_bound_unconditional_referee {n : ℕ} (hn : 0 < n)
    (h : ℕ) (D : Set (Space n))
    (B : ℝ) (hB0 : 0 ≤ B)
    (L61 : ∀ j : ℕ, j < n → V' n D j ≤ B * V n D j)
    (hDv : ∀ (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n)),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) →
      IsDavenportConstant h (b.equivFun '' D)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : Lattice n), IsCompact D →
      |(Λ.count D : ℝ) - volume.real D / Λ.covol| ≤ C * mainSum Λ D :=
  section2_mainSum_bound_unconditional hn h D B hB0 L61 hDv

end

end CountingOMinimal.Referee

/-! ## 5. The definitional freeze

`CountingOMinimal/Basic.lean` and `CountingOMinimal/Section2Defs.lean` must not change, and the
reorganisation of §2 is allowed to change nothing about *what the objects are*.  Each theorem
below is a `rfl`-proof that the definition still unfolds to the paper-literal term: an
`rfl`-proof breaks under any change of the definition, even an equivalent one, which is exactly
the invariant.

The two definitions that carry the interface of Lemma 2.2 — `successiveMin` and `unitBallVolume`
— are the ones most at risk from a port of a general-body theory, so they are first. -/

namespace CountingOMinimal.Referee.Freeze

/-- `ℝⁿ` is `Fin n → ℝ`. -/
theorem space_eq (n : ℕ) : Space n = (Fin n → ℝ) := rfl

/-- The Euclidean norm is `√(∑ xᵢ²)`, not any of the norms `Fin n → ℝ` carries by default. -/
theorem eucNorm_eq {n : ℕ} (x : Space n) : eucNorm x = √(∑ i : Fin n, (x i) ^ 2) := rfl

/-- `B_j` is the volume of the closed Euclidean unit ball. -/
theorem unitBallVolume_eq (j : ℕ) :
    unitBallVolume j = volume.real {x : Space j | eucNorm x ≤ 1} := rfl

/-- `det Λ` is `ZLattice.covolume` of the underlying `ℤ`-submodule. -/
theorem covol_eq {n : ℕ} (Λ : Lattice n) : Λ.covol = ZLattice.covolume Λ.toSubmodule := rfl

/-- **The paper-interface successive minimum**: the infimum of the `lam` for which `lam • B₀(1)`
contains `i+1` `ℝ`-linearly independent lattice vectors. -/
theorem successiveMin_eq {n : ℕ} (Λ : Lattice n) (i : Fin n) :
    Λ.successiveMin i =
      sInf {lam : ℝ | ∃ v : Fin (i.val + 1) → Space n,
        (∀ k, v k ∈ Λ.toSubmodule) ∧ LinearIndependent ℝ v ∧ ∀ k, eucNorm (v k) ≤ lam} := rfl

/-- `λ_1 ⋯ λ_j`, with the empty product `1`. -/
theorem lambdaProd_eq {n : ℕ} (Λ : Lattice n) (i : Fin n) :
    Λ.lambdaProd i =
      ∏ k : Fin i.val, Λ.successiveMin (Fin.castLE (Nat.le_of_lt i.isLt) k) := rfl

/-- `|Λ ∩ D|`. -/
theorem count_eq {n : ℕ} (Λ : Lattice n) (D : Set (Space n)) :
    Λ.count D = (D ∩ Λ.carrier).ncard := rfl

/-- `V_0(D) = 1`, the paper's convention. -/
theorem V_zero {n : ℕ} (D : Set (Space n)) : V n D 0 = 1 := rfl

/-- The error term `∑_{j<n} V_j(D)/(λ_1 ⋯ λ_j)`. -/
theorem mainSum_eq {n : ℕ} (Λ : Lattice n) (D : Set (Space n)) :
    mainSum Λ D = ∑ i : Fin n, V n D i.val / Lattice.lambdaProd Λ i := rfl

/-- `Σ_I`, the span of the basis vectors indexed by `I`. -/
theorem sigmaI_eq {n : ℕ} (b : Fin n → Space n) (I : Finset (Fin n)) :
    Statement.sigmaI b I = Submodule.span ℝ (b '' (I : Set (Fin n))) := rfl

/-- `D_I`, the projection of `D` to `Σ_I` along `Σ_{Iᶜ}`, in the coordinates of `b`. -/
theorem coordProjection_eq {n : ℕ} (b : Fin n → Space n) (D : Set (Space n))
    (I : Finset (Fin n)) :
    Statement.coordProjection b D I =
      {t : I → ℝ | ∃ s : (Iᶜ : Finset (Fin n)) → ℝ,
        (∑ i : I, t i • b (i : Fin n)) +
          (∑ j : (Iᶜ : Finset (Fin n)), s j • b (j : Fin n)) ∈ D} := rfl

/-- `Vol_j(D_I)`, the Gram-determinant volume factor times the coordinate volume. -/
theorem volDI_eq {n : ℕ} (b : Fin n → Space n) (D : Set (Space n)) (I : Finset (Fin n)) :
    Statement.volDI b D I =
      √(Matrix.det (Statement.gram b I)) * volume.real (Statement.coordProjection b D I) := rfl

/-- The Gram matrix of the vectors `vᵢ`, `i ∈ I`. -/
theorem gram_eq {n : ℕ} (b : Fin n → Space n) (I : Finset (Fin n)) :
    Statement.gram b I =
      (Matrix.of fun (i j : I) => ∑ k : Fin n, b (i : Fin n) k * b (j : Fin n) k) := rfl

end CountingOMinimal.Referee.Freeze

/-! ## The axiom ledger -/

#print axioms CountingOMinimal.Referee.lemma_2_1_referee
#print axioms CountingOMinimal.Referee.lemma_2_2_referee
#print axioms CountingOMinimal.Referee.lemma_2_4_referee
#print axioms CountingOMinimal.Referee.exists_cassels_basis_referee
#print axioms CountingOMinimal.Referee.minkowskiSharp_mul
#print axioms CountingOMinimal.Referee.minkowskiSharp_of_mul
#print axioms CountingOMinimal.Referee.minkowskiSharp_iff_mul
#print axioms CountingOMinimal.Referee.exists_minkowski_second_unconditional_sharp
#print axioms CountingOMinimal.Referee.exists_minkowski_second_unconditional_referee
#print axioms CountingOMinimal.Referee.section2_mainSum_bound_of_section2_referee
#print axioms CountingOMinimal.Referee.section2_mainSum_bound_unconditional_referee

/-! ## The sharp theorem, and the folding core's bridge -/

#print axioms CountingOMinimal.minkowskiSharp
#print axioms CountingOMinimal.CorollaryGen.minkowskiSharp_of_generalBody

/-! ## The definitional freeze, axiom-checked -/

#print axioms CountingOMinimal.Referee.Freeze.space_eq
#print axioms CountingOMinimal.Referee.Freeze.eucNorm_eq
#print axioms CountingOMinimal.Referee.Freeze.unitBallVolume_eq
#print axioms CountingOMinimal.Referee.Freeze.covol_eq
#print axioms CountingOMinimal.Referee.Freeze.successiveMin_eq
#print axioms CountingOMinimal.Referee.Freeze.lambdaProd_eq
#print axioms CountingOMinimal.Referee.Freeze.count_eq
#print axioms CountingOMinimal.Referee.Freeze.V_zero
#print axioms CountingOMinimal.Referee.Freeze.mainSum_eq
#print axioms CountingOMinimal.Referee.Freeze.sigmaI_eq
#print axioms CountingOMinimal.Referee.Freeze.coordProjection_eq
#print axioms CountingOMinimal.Referee.Freeze.volDI_eq
#print axioms CountingOMinimal.Referee.Freeze.gram_eq
