/-
Copyright: TBD (the repository has no licence or copyright holder yet).

# §2 of Barroero--Widmer without the Cassels hypothesis

`CountingOMinimal/Section2/Chain.lean` proves the numerical end of §2 from Lemmas 2.1, 2.2, 2.4,
Proposition 6.1's `V'_j ≤ B V_j`, the Davenport constant, **and** the conclusion of Cassels'
Lemma 8 -- the existence, for every lattice `Λ ⊆ ℝⁿ`, of a `ℤ`-basis `b₁, …, bₙ` of `ℝⁿ` with
`|bᵢ| ≤ i λᵢ`, which enters the chain as the hypothesis `hCassels`.

Cassels' Lemma 8 is now proved in this repository (`CountingOMinimal/Section2/Cassels.lean`), and
Lemma 2.1 is proved in the statement layer, so both can be deleted from the hypothesis list.  This
file states the chain three times with successively fewer hypotheses:

* `section2_mainSum_bound_no_cassels` -- `hCassels` deleted, the basis produced internally from
  `CountingOMinimal.Cassels.exists_cassels_basis`.  The hypotheses are exactly the paper's
  Lemmas 2.1, 2.2, 2.4, the Davenport constant and Proposition 6.1.
* `section2_mainSum_bound_of_L22_L24` -- Lemma 2.1 deleted as well, discharged by the proved
  `Statement.lemma_2_1`.
* `section2_mainSum_bound_of_minkowski` -- Lemma 2.4 deleted as well, discharged by
  `Statement.lemma_2_4_proof`, whose only extra input is Minkowski's second theorem `hMin` for `Λ`
  (`∏ λ_i ≤ N₀ covol`, the form the repository's Minkowski transport will supply).  What remains is
  Lemma 2.2, Proposition 6.1 and the Davenport constant.

Nothing in `CountingOMinimal/Statement/` is touched.  The axiom prints at the end are
`[propext, Classical.choice, Quot.sound]`.
-/
import Mathlib
import CountingOMinimal.Section2.Chain
import CountingOMinimal.Section2.Cassels
import CountingOMinimal.Section2.Lemma24
import CountingOMinimal.Section2.Glue

open MeasureTheory Set Module
open scoped BigOperators

namespace CountingOMinimal.Statement

noncomputable section

/-- **Cassels' Lemma 8**, in the shape the §2 chain needs it: every lattice `Λ ⊆ ℝⁿ` has a
`ℤ`-basis `b` of `ℝⁿ` with `eucNorm (b i) ≤ (i+1) λ_{i+1}`.  Proved in
`CountingOMinimal/Section2/Cassels.lean`. -/
theorem cassels_basis_exists {n : ℕ} (Λ : Lattice n) :
    ∃ b : Basis (Fin n) ℝ (Space n),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) ∧
        ∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i :=
  CountingOMinimal.Cassels.exists_cassels_basis Λ

/-- **The §2 chain without Cassels' hypothesis.**  Same conclusion as
`section2_mainSum_bound_of_cassels`, but the Cassels basis is no longer an assumption: it is
produced from `cassels_basis_exists`.  The remaining hypotheses are the paper's Lemmas 2.1, 2.2,
2.4 (`L21`, `L22`, `L24`), the Davenport constant (`hDv`) and Proposition 6.1 (`L61`). -/
theorem section2_mainSum_bound_no_cassels {n : ℕ} (hn : 0 < n)
    (h : ℕ) (D : Set (Space n))
    (c : ℕ → ℝ) (hcpos : ∀ j, 0 < c j)
    (B : ℝ) (hB0 : 0 ≤ B)
    (L21 : ∀ (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n)),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) →
      IsCompact D → IsDavenportConstant h (b.equivFun '' D) →
      |(Λ.count D : ℝ) - volume.real D / Λ.covol| ≤
        ∑ j ∈ Finset.range n, (h : ℝ) ^ (n - j) * V n (b.equivFun '' D) j)
    (L22 : ∀ (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n)),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) →
      (∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i) →
      IsCompact D → ∀ (j : ℕ) (_hj : 1 ≤ j) (hjn : j ≤ n - 1),
        V n (b.equivFun '' D) j ≤
          ∑ I ∈ Finset.powersetCard j Finset.univ,
            (2 : ℝ) ^ j * volDI b D I /
              (unitBallVolume j *
                ∏ i : Fin j, Λ.successiveMin (Fin.castLE (Nat.le_trans hjn (Nat.sub_le n 1)) i)))
    (L24 : ∀ j : ℕ, 1 ≤ j → j < n → ∀ (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n)),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) →
      (∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i) →
      IsCompact D → ∀ I : Finset (Fin n), I.card = j → volDI b D I ≤ c j * V' n D j)
    (L61 : ∀ j : ℕ, j < n → V' n D j ≤ B * V n D j)
    (hDv : ∀ (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n)),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) →
      IsDavenportConstant h (b.equivFun '' D)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : Lattice n), IsCompact D →
      |(Λ.count D : ℝ) - volume.real D / Λ.covol| ≤ C * mainSum Λ D :=
  section2_mainSum_bound_of_cassels hn h D c hcpos B hB0 L21 L22 L24 L61
    (fun Λ => cassels_basis_exists Λ) hDv

/-- **The §2 chain without Cassels' hypothesis**, uniformly over a parameterized family of compact
sets: same conclusion as `exists_uniform_mainSum_bound`, with `hCassels` deleted. -/
theorem exists_uniform_mainSum_bound_no_cassels {m n : ℕ} (hn : 0 < n)
    (h : ℕ) (D : Space m → Set (Space n)) (hDcpt : ∀ T, IsCompact (D T))
    (c : ℕ → ℝ) (hcpos : ∀ j, 0 < c j)
    (B : ℝ) (hB0 : 0 ≤ B)
    (L21 : ∀ (T : Space m) (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n)),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) →
      IsCompact (D T) → IsDavenportConstant h (b.equivFun '' D T) →
      |(Λ.count (D T) : ℝ) - volume.real (D T) / Λ.covol| ≤
        ∑ j ∈ Finset.range n, (h : ℝ) ^ (n - j) * V n (b.equivFun '' D T) j)
    (L22 : ∀ (T : Space m) (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n)),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) →
      (∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i) →
      IsCompact (D T) → ∀ (j : ℕ) (_hj : 1 ≤ j) (hjn : j ≤ n - 1),
        V n (b.equivFun '' D T) j ≤
          ∑ I ∈ Finset.powersetCard j Finset.univ,
            (2 : ℝ) ^ j * volDI b (D T) I /
              (unitBallVolume j *
                ∏ i : Fin j, Λ.successiveMin (Fin.castLE (Nat.le_trans hjn (Nat.sub_le n 1)) i)))
    (L24 : ∀ j : ℕ, 1 ≤ j → j < n → ∀ (T : Space m) (Λ : Lattice n)
      (b : Basis (Fin n) ℝ (Space n)),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) →
      (∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i) →
      IsCompact (D T) → ∀ I : Finset (Fin n), I.card = j → volDI b (D T) I ≤ c j * V' n (D T) j)
    (L61 : ∀ (T : Space m) (j : ℕ), j < n → V' n (D T) j ≤ B * V n (D T) j)
    (hDv : ∀ (T : Space m) (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n)),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) →
      IsDavenportConstant h (b.equivFun '' D T)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : Lattice n) (T : Space m),
      |(Λ.count (D T) : ℝ) - volume.real (D T) / Λ.covol| ≤ C * mainSum Λ (D T) :=
  exists_uniform_mainSum_bound hn h D hDcpt c hcpos B hB0 L21 L22 L24 L61
    (fun Λ => cassels_basis_exists Λ) hDv

/-- **The §2 chain with Lemma 2.1 discharged too**: Cassels' hypothesis is gone (proved), and
Lemma 2.1 is gone (it is proved in the statement layer as `lemma_2_1`).  What remains is exactly
Lemma 2.2 (`L22`), Lemma 2.4 (`L24`), Proposition 6.1 (`L61`) and the Davenport constant
(`hDv`). -/
theorem section2_mainSum_bound_of_L22_L24 {n : ℕ} (hn : 0 < n)
    (h : ℕ) (D : Set (Space n))
    (c : ℕ → ℝ) (hcpos : ∀ j, 0 < c j)
    (B : ℝ) (hB0 : 0 ≤ B)
    (L22 : ∀ (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n)),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) →
      (∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i) →
      IsCompact D → ∀ (j : ℕ) (_hj : 1 ≤ j) (hjn : j ≤ n - 1),
        V n (b.equivFun '' D) j ≤
          ∑ I ∈ Finset.powersetCard j Finset.univ,
            (2 : ℝ) ^ j * volDI b D I /
              (unitBallVolume j *
                ∏ i : Fin j, Λ.successiveMin (Fin.castLE (Nat.le_trans hjn (Nat.sub_le n 1)) i)))
    (L24 : ∀ j : ℕ, 1 ≤ j → j < n → ∀ (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n)),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) →
      (∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i) →
      IsCompact D → ∀ I : Finset (Fin n), I.card = j → volDI b D I ≤ c j * V' n D j)
    (L61 : ∀ j : ℕ, j < n → V' n D j ≤ B * V n D j)
    (hDv : ∀ (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n)),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) →
      IsDavenportConstant h (b.equivFun '' D)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : Lattice n), IsCompact D →
      |(Λ.count D : ℝ) - volume.real D / Λ.covol| ≤ C * mainSum Λ D :=
  section2_mainSum_bound_no_cassels hn h D c hcpos B hB0
    (fun Λ b hΛ hD hc => lemma_2_1 Λ b hΛ h D hD hc) L22 L24 L61 hDv

/-- The constant of Lemma 2.4 produced by `lemma_2_4_proof` for each `j` (and `1` outside the
range `1 ≤ j < n`, where it is never used). -/
noncomputable def c24 {n : ℕ} (N₀ : ℝ) (hN₀ : 0 < N₀)
    (hMin : ∀ (Λ : Lattice n), (∏ i : Fin n, Λ.successiveMin i) ≤ N₀ * Λ.covol) (j : ℕ) : ℝ :=
  if h : 1 ≤ j ∧ j < n then Classical.choose (lemma_2_4_proof j h.1 h.2 N₀ hN₀ hMin) else 1

theorem c24_pos {n : ℕ} (N₀ : ℝ) (hN₀ : 0 < N₀)
    (hMin : ∀ (Λ : Lattice n), (∏ i : Fin n, Λ.successiveMin i) ≤ N₀ * Λ.covol) :
    ∀ j, 0 < c24 N₀ hN₀ hMin j := by
  intro j
  rw [c24]
  split_ifs with h
  · exact (Classical.choose_spec (lemma_2_4_proof j h.1 h.2 N₀ hN₀ hMin)).1
  · exact one_pos

/-- **The §2 chain with Lemmas 2.1 and 2.4 discharged too.**  Besides the deletion of Cassels'
hypothesis, Lemma 2.4 is no longer assumed: `lemma_2_4_proof` supplies it, its only extra input
being Minkowski's second theorem in the form `∏ λ_i ≤ N₀ · det Λ`.  The remaining hypotheses are
Lemma 2.2 (`L22`), Proposition 6.1 (`L61`) and the Davenport constant (`hDv`). -/
theorem section2_mainSum_bound_of_minkowski {n : ℕ} (hn : 0 < n)
    (h : ℕ) (D : Set (Space n))
    (N₀ : ℝ) (hN₀ : 0 < N₀)
    (hMin : ∀ (Λ : Lattice n), (∏ i : Fin n, Λ.successiveMin i) ≤ N₀ * Λ.covol)
    (B : ℝ) (hB0 : 0 ≤ B)
    (L22 : ∀ (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n)),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) →
      (∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i) →
      IsCompact D → ∀ (j : ℕ) (_hj : 1 ≤ j) (hjn : j ≤ n - 1),
        V n (b.equivFun '' D) j ≤
          ∑ I ∈ Finset.powersetCard j Finset.univ,
            (2 : ℝ) ^ j * volDI b D I /
              (unitBallVolume j *
                ∏ i : Fin j, Λ.successiveMin (Fin.castLE (Nat.le_trans hjn (Nat.sub_le n 1)) i)))
    (L61 : ∀ j : ℕ, j < n → V' n D j ≤ B * V n D j)
    (hDv : ∀ (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n)),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) →
      IsDavenportConstant h (b.equivFun '' D)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : Lattice n), IsCompact D →
      |(Λ.count D : ℝ) - volume.real D / Λ.covol| ≤ C * mainSum Λ D := by
  refine section2_mainSum_bound_of_L22_L24 hn h D (c24 N₀ hN₀ hMin) (c24_pos N₀ hN₀ hMin) B hB0
    L22 ?_ L61 hDv
  intro j hj hjn Λ b hΛ hCass hD' I hI
  have hspec := (Classical.choose_spec (lemma_2_4_proof j hj hjn N₀ hN₀ hMin)).2
  rw [c24, dif_pos (show 1 ≤ j ∧ j < n from ⟨hj, hjn⟩)]
  exact hspec Λ b hΛ hCass D hD' I hI

/-- **Lemma 2.4 without the Cassels hypothesis**: the basis is existentially quantified and
produced from `cassels_basis_exists`, so the only input beyond §5–6 is Minkowski's second theorem
for `Λ` (`hMin`).  This is the form in which the §2 chain uses Lemma 2.4. -/
theorem lemma_2_4_no_cassels {n : ℕ} (j : ℕ) (hj : 1 ≤ j) (hjn : j < n)
    (N₀ : ℝ) (hN₀ : 0 < N₀)
    (hMin : ∀ (Λ : Lattice n), (∏ i : Fin n, Λ.successiveMin i) ≤ N₀ * Λ.covol) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Λ : Lattice n), ∃ b : Basis (Fin n) ℝ (Space n),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) ∧
      (∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i) ∧
      ∀ (D : Set (Space n)), IsCompact D → ∀ I : Finset (Fin n), I.card = j →
        volDI b D I ≤ c * V' n D j := by
  obtain ⟨c, hc0, hc⟩ := lemma_2_4_proof j hj hjn N₀ hN₀ hMin
  refine ⟨c, hc0, fun Λ => ?_⟩
  obtain ⟨b, hb, hbc⟩ := cassels_basis_exists Λ
  exact ⟨b, hb, hbc, fun D hD I hI => hc Λ b hb hbc D hD I hI⟩

/-- **The §2 chain without Cassels' hypothesis, uniformly over a parameterized family, with
Lemma 2.1 and Lemma 2.4 discharged.**  The remaining hypotheses are Lemma 2.2 (`L22`),
Proposition 6.1 (`L61`) and the Davenport constant (`hDv`); Minkowski's second theorem enters
only through `hMin`. -/
theorem exists_uniform_mainSum_bound_of_minkowski {m n : ℕ} (hn : 0 < n)
    (h : ℕ) (D : Space m → Set (Space n)) (hDcpt : ∀ T, IsCompact (D T))
    (N₀ : ℝ) (hN₀ : 0 < N₀)
    (hMin : ∀ (Λ : Lattice n), (∏ i : Fin n, Λ.successiveMin i) ≤ N₀ * Λ.covol)
    (B : ℝ) (hB0 : 0 ≤ B)
    (L22 : ∀ (T : Space m) (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n)),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) →
      (∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i) →
      IsCompact (D T) → ∀ (j : ℕ) (_hj : 1 ≤ j) (hjn : j ≤ n - 1),
        V n (b.equivFun '' D T) j ≤
          ∑ I ∈ Finset.powersetCard j Finset.univ,
            (2 : ℝ) ^ j * volDI b (D T) I /
              (unitBallVolume j *
                ∏ i : Fin j, Λ.successiveMin (Fin.castLE (Nat.le_trans hjn (Nat.sub_le n 1)) i)))
    (L61 : ∀ (T : Space m) (j : ℕ), j < n → V' n (D T) j ≤ B * V n (D T) j)
    (hDv : ∀ (T : Space m) (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n)),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) →
      IsDavenportConstant h (b.equivFun '' D T)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : Lattice n) (T : Space m),
      |(Λ.count (D T) : ℝ) - volume.real (D T) / Λ.covol| ≤ C * mainSum Λ (D T) := by
  refine exists_uniform_mainSum_bound_no_cassels hn h D hDcpt (c24 N₀ hN₀ hMin)
    (c24_pos N₀ hN₀ hMin) B hB0 ?_ L22 ?_ L61 hDv
  · intro T Λ b hΛ hD hc
    exact lemma_2_1 Λ b hΛ h (D T) hD hc
  · intro j hj hjn T Λ b hΛ hCass hD I hI
    have hspec := (Classical.choose_spec (lemma_2_4_proof j hj hjn N₀ hN₀ hMin)).2
    rw [c24, dif_pos (show 1 ≤ j ∧ j < n from ⟨hj, hjn⟩)]
    exact hspec Λ b hΛ hCass (D T) hD I hI


/-! ## The chain with the crude constant of Lemma 2.2

`CountingOMinimal.lemma_2_2_crude` (`Section2/Glue.lean`) proves Lemma 2.2 with `N j` in place of
the paper's `2^j / B_j`, from Minkowski's second theorem alone.  So the chain can be restated with
the crude constant, and then Lemma 2.2 is discharged as well. -/

/-- The constant of the §2 chain when Lemma 2.2 is used in the crude form `N j` (instead of the
paper's `2^j / B_j`). -/
def section2ConstantCrude (n h : ℕ) (N c : ℕ → ℝ) (B : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, if j = 0 then (h : ℝ) ^ n
    else (h : ℝ) ^ (n - j) * N j * c j * (n.choose j : ℝ) * B

theorem section2ConstantCrude_nonneg {n h : ℕ} {N c : ℕ → ℝ} {B : ℝ} (hN : ∀ j, 0 < N j)
    (hcpos : ∀ j, 0 < c j) (hB0 : 0 ≤ B) : 0 ≤ section2ConstantCrude n h N c B := by
  simp only [section2ConstantCrude]
  refine Finset.sum_nonneg fun j _ => ?_
  split_ifs with hj
  · positivity
  · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (le_of_lt (hN j)))
      (le_of_lt (hcpos j))) (by positivity)) hB0

/-- **The numerical chain of §2 with the crude constant of Lemma 2.2**: `L22` is stated with
`N j` instead of the paper's `2^j / B_j`, the shape in which `lemma_2_2_crude` proves it. -/
theorem section2_mainSum_bound_le_crude {n : ℕ} (hn : 0 < n)
    (h : ℕ) (D : Set (Space n))
    (N : ℕ → ℝ) (hN : ∀ j, 0 < N j)
    (c : ℕ → ℝ) (hcpos : ∀ j, 0 < c j)
    (B : ℝ) (hB0 : 0 ≤ B)
    (L21 : ∀ (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n)),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) →
      IsCompact D → IsDavenportConstant h (b.equivFun '' D) →
      |(Λ.count D : ℝ) - volume.real D / Λ.covol| ≤
        ∑ j ∈ Finset.range n, (h : ℝ) ^ (n - j) * V n (b.equivFun '' D) j)
    (L22 : ∀ (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n)),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) →
      (∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i) →
      IsCompact D → ∀ (j : ℕ) (_hj : 1 ≤ j) (hjn : j ≤ n - 1),
        V n (b.equivFun '' D) j ≤
          ∑ I ∈ Finset.powersetCard j Finset.univ,
            N j * volDI b D I / (∏ i : Fin j, Λ.successiveMin ⟨i.val, by omega⟩))
    (L24 : ∀ j : ℕ, 1 ≤ j → j < n → ∀ (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n)),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) →
      (∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i) →
      IsCompact D → ∀ I : Finset (Fin n), I.card = j → volDI b D I ≤ c j * V' n D j)
    (L61 : ∀ j : ℕ, j < n → V' n D j ≤ B * V n D j) :
    ∀ (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n)),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) →
      (∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i) →
      IsCompact D → IsDavenportConstant h (b.equivFun '' D) →
      |(Λ.count D : ℝ) - volume.real D / Λ.covol| ≤
        section2ConstantCrude n h N c B * mainSum Λ D := by
  classical
  set a : ℕ → ℝ := fun j =>
    if j = 0 then (h : ℝ) ^ n
    else (h : ℝ) ^ (n - j) * N j * c j * (n.choose j : ℝ) * B with ha
  have hCeq : section2ConstantCrude n h N c B = ∑ j ∈ Finset.range n, a j := by
    simp only [section2ConstantCrude, ha]
  intro Λ b hΛ hCass hD hDv
  set y : ℕ → ℝ := fun j => if hj : j < n then V n D j / Λ.lambdaProd ⟨j, hj⟩ else 0 with hy
  have hyval : ∀ j (hj : j < n), y j = V n D j / Λ.lambdaProd ⟨j, hj⟩ := by
    intro j hj
    rw [hy]
    simp [hj]
  have hymain : (∑ i : Fin n, V n D i.val / Lattice.lambdaProd Λ i)
      = ∑ j ∈ Finset.range n, y j := by
    rw [← Fin.sum_univ_eq_sum_range y n]
    exact Finset.sum_congr rfl fun i _ => (hyval i.val i.isLt).symm
  have hynonneg : ∀ j ∈ Finset.range n, 0 ≤ y j := by
    intro j hj
    rw [hyval j (Finset.mem_range.mp hj)]
    exact div_nonneg (V_nonneg D j) (lambdaProd_nonneg Λ _)
  have hanonneg : ∀ j ∈ Finset.range n, 0 ≤ a j := by
    intro j _
    rw [ha]
    simp only
    split_ifs with hj
    · positivity
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (le_of_lt (hN j)))
        (le_of_lt (hcpos j))) (by positivity)) hB0
  refine (L21 Λ b hΛ hD hDv).trans ?_
  have hterm : ∀ j ∈ Finset.range n,
      (h : ℝ) ^ (n - j) * V n (b.equivFun '' D) j ≤ a j * y j := by
    intro j hjmem
    have hjn : j < n := Finset.mem_range.mp hjmem
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · subst hj0
      rw [ha]
      simp only
      rw [hyval 0 hn]
      simp [V_zero, lambdaProd_zero Λ hn]
    · set P : ℝ := ∏ i : Fin j, Λ.successiveMin (Fin.castLE (Nat.le_of_lt hjn) i) with hP
      have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ => successiveMin_nonneg Λ _
      have hK : (0 : ℝ) ≤ N j / P := div_nonneg (le_of_lt (hN j)) hP0
      have h22 := L22 Λ b hΛ hCass hD j hj1 (by omega)
      have hprodeq : (∏ i : Fin j, Λ.successiveMin (⟨i.val, by omega⟩ : Fin n)) = P := by
        refine Finset.prod_congr rfl fun i _ => ?_
        congr 1
      rw [hprodeq] at h22
      have hsum : ∑ I ∈ Finset.powersetCard j Finset.univ,
            N j * volDI b D I / P
          ≤ (n.choose j : ℝ) * (N j * (c j * V' n D j) / P) := by
        have hcongr : ∀ I ∈ Finset.powersetCard j Finset.univ,
            N j * volDI b D I / P = (N j / P) * volDI b D I := by
          intro I _
          ring
        calc ∑ I ∈ Finset.powersetCard j Finset.univ, N j * volDI b D I / P
            = ∑ I ∈ Finset.powersetCard j Finset.univ, (N j / P) * volDI b D I :=
              Finset.sum_congr rfl hcongr
          _ = (N j / P) * ∑ I ∈ Finset.powersetCard j Finset.univ, volDI b D I :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (N j / P) * ∑ I ∈ Finset.powersetCard j Finset.univ, (c j * V' n D j) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun I hI => ?_) hK
              exact L24 j hj1 hjn Λ b hΛ hCass hD I (Finset.mem_powersetCard.mp hI).2
          _ = (n.choose j : ℝ) * (N j * (c j * V' n D j) / P) := by
              rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
              ring
      have hnum : N j * (c j * V' n D j) ≤ N j * (c j * (B * V n D j)) := by
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (hN j))
        exact mul_le_mul_of_nonneg_left (L61 j hjn) (le_of_lt (hcpos j))
      have hdiv : N j * (c j * V' n D j) / P ≤ N j * (c j * (B * V n D j)) / P :=
        div_le_div_of_nonneg_right hnum hP0
      have hstep : (h : ℝ) ^ (n - j) * V n (b.equivFun '' D) j
          ≤ (h : ℝ) ^ (n - j) * ((n.choose j : ℝ) *
              (N j * (c j * (B * V n D j)) / P)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (h22.trans hsum).trans (mul_le_mul_of_nonneg_left hdiv (by positivity))
      have hLP : Λ.lambdaProd ⟨j, hjn⟩ = P := lambdaProd_eq_prod Λ j hjn
      rw [hyval j hjn, hLP]
      have hjne : ¬ (j = 0) := by omega
      simp only [ha, hjne, ite_false]
      refine hstep.trans (le_of_eq ?_)
      ring
  calc ∑ j ∈ Finset.range n, (h : ℝ) ^ (n - j) * V n (b.equivFun '' D) j
      ≤ ∑ j ∈ Finset.range n, a j * y j := Finset.sum_le_sum hterm
    _ ≤ (∑ j ∈ Finset.range n, a j) * ∑ j ∈ Finset.range n, y j :=
        sum_mul_sum_le _ a y hanonneg hynonneg
    _ = (∑ j ∈ Finset.range n, a j) * mainSum Λ D := by rw [mainSum, hymain]
    _ = section2ConstantCrude n h N c B * mainSum Λ D := by rw [hCeq]

/-- **§2 with only Minkowski's second theorem, Proposition 6.1 and the Davenport constant.**
Lemma 2.2 is no longer a hypothesis: `lemma_2_2_crude` supplies it in the crude form `N j`, and
`lemma_2_4_proof` supplies Lemma 2.4 from the same Minkowski input.  The Cassels basis is produced
by `cassels_basis_exists` and Lemma 2.1 by `lemma_2_1`. -/
theorem section2_mainSum_bound_of_minkowski_no_L22 {n : ℕ} (hn : 0 < n)
    (h : ℕ) (D : Set (Space n))
    (N : ℕ → ℝ) (hN : ∀ j, 0 < N j)
    (hMin : ∀ (j : ℕ), 0 < j → ∀ L : Lattice j,
      (∏ i : Fin j, L.successiveMin i) ≤ N j * L.covol)
    (B : ℝ) (hB0 : 0 ≤ B)
    (L61 : ∀ j : ℕ, j < n → V' n D j ≤ B * V n D j)
    (hDv : ∀ (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n)),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) →
      IsDavenportConstant h (b.equivFun '' D)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : Lattice n), IsCompact D →
      |(Λ.count D : ℝ) - volume.real D / Λ.covol| ≤ C * mainSum Λ D := by
  have hMinN : ∀ (L : Lattice n), (∏ i : Fin n, L.successiveMin i) ≤ N n * L.covol :=
    fun L => hMin n hn L
  have hNn : 0 < N n := hN n
  have hc24 : ∀ j, 0 < c24 (N n) hNn hMinN j := c24_pos (N n) hNn hMinN
  refine ⟨section2ConstantCrude n h N (c24 (N n) hNn hMinN) B,
    section2ConstantCrude_nonneg hN hc24 hB0, ?_⟩
  intro Λ hD
  obtain ⟨b, hb, hbc⟩ := cassels_basis_exists Λ
  refine section2_mainSum_bound_le_crude hn h D N hN (c24 (N n) hNn hMinN) hc24 B hB0
    (fun Λ b hΛ hD hc => lemma_2_1 Λ b hΛ h D hD hc)
    (fun Λ b hΛ hCass hD j hj hjn => lemma_2_2_crude N hN hMin Λ b hΛ D j hj hjn)
    ?_ L61 Λ b hb hbc hD (hDv Λ b hb)
  intro j hj hjn Λ' b' hΛ' hCass' hD' I hI
  have hspec := (Classical.choose_spec (lemma_2_4_proof j hj hjn (N n) hNn hMinN)).2
  rw [c24, dif_pos (show 1 ≤ j ∧ j < n from ⟨hj, hjn⟩)]
  exact hspec Λ' b' hΛ' hCass' D hD' I hI

/-- **§2 with only Minkowski's second theorem, Proposition 6.1 and the Davenport constant**,
uniformly over a parameterized family of compact sets — the quantifier order `∃ C, ∀ Λ, ∀ T` of
Theorem 1.3. -/
theorem exists_uniform_mainSum_bound_of_minkowski_no_L22 {m n : ℕ} (hn : 0 < n)
    (h : ℕ) (D : Space m → Set (Space n)) (hDcpt : ∀ T, IsCompact (D T))
    (N : ℕ → ℝ) (hN : ∀ j, 0 < N j)
    (hMin : ∀ (j : ℕ), 0 < j → ∀ L : Lattice j,
      (∏ i : Fin j, L.successiveMin i) ≤ N j * L.covol)
    (B : ℝ) (hB0 : 0 ≤ B)
    (L61 : ∀ (T : Space m) (j : ℕ), j < n → V' n (D T) j ≤ B * V n (D T) j)
    (hDv : ∀ (T : Space m) (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n)),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) →
      IsDavenportConstant h (b.equivFun '' D T)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : Lattice n) (T : Space m),
      |(Λ.count (D T) : ℝ) - volume.real (D T) / Λ.covol| ≤ C * mainSum Λ (D T) := by
  have hMinN : ∀ (L : Lattice n), (∏ i : Fin n, L.successiveMin i) ≤ N n * L.covol :=
    fun L => hMin n hn L
  have hNn : 0 < N n := hN n
  have hc24 : ∀ j, 0 < c24 (N n) hNn hMinN j := c24_pos (N n) hNn hMinN
  refine ⟨section2ConstantCrude n h N (c24 (N n) hNn hMinN) B,
    section2ConstantCrude_nonneg hN hc24 hB0, ?_⟩
  intro Λ T
  obtain ⟨b, hb, hbc⟩ := cassels_basis_exists Λ
  refine section2_mainSum_bound_le_crude hn h (D T) N hN (c24 (N n) hNn hMinN) hc24 B hB0
    (fun Λ b hΛ hD hc => lemma_2_1 Λ b hΛ h (D T) hD hc)
    (fun Λ b hΛ hCass hD j hj hjn => lemma_2_2_crude N hN hMin Λ b hΛ (D T) j hj hjn)
    ?_ (L61 T) Λ b hb hbc (hDcpt T) (hDv T Λ b hb)
  intro j hj hjn Λ' b' hΛ' hCass' hD' I hI
  have hspec := (Classical.choose_spec (lemma_2_4_proof j hj hjn (N n) hNn hMinN)).2
  rw [c24, dif_pos (show 1 ≤ j ∧ j < n from ⟨hj, hjn⟩)]
  exact hspec Λ' b' hΛ' hCass' (D T) hD' I hI

/-- **The §2 bound with the Davenport constant in the form §4's Lemma 4.1 supplies it**: one `h`
that works for the image of `D` under *every* linear endomorphism (the paper's `M_Z` is uniform in
`T` and in `Ψ`).  The chain's hypothesis `hDv` asks this only for the maps `b.equivFun`, which are
linear endomorphisms, so this is a weaker hypothesis. -/
theorem section2_mainSum_bound_of_minkowski_no_L22_uniform_davenport {n : ℕ} (hn : 0 < n)
    (h : ℕ) (D : Set (Space n))
    (N : ℕ → ℝ) (hN : ∀ j, 0 < N j)
    (hMin : ∀ (j : ℕ), 0 < j → ∀ L : Lattice j,
      (∏ i : Fin j, L.successiveMin i) ≤ N j * L.covol)
    (B : ℝ) (hB0 : 0 ≤ B)
    (L61 : ∀ j : ℕ, j < n → V' n D j ≤ B * V n D j)
    (hUnif : ∀ (φ : Space n →ₗ[ℝ] Space n), IsDavenportConstant h (φ '' D)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : Lattice n), IsCompact D →
      |(Λ.count D : ℝ) - volume.real D / Λ.covol| ≤ C * mainSum Λ D := by
  refine section2_mainSum_bound_of_minkowski_no_L22 hn h D N hN hMin B hB0 L61 ?_
  intro Λ b hΛ
  simpa using hUnif (b.equivFun : Space n →ₗ[ℝ] Space n)

end

end CountingOMinimal.Statement

#print axioms CountingOMinimal.Statement.cassels_basis_exists
#print axioms CountingOMinimal.Statement.section2_mainSum_bound_no_cassels
#print axioms CountingOMinimal.Statement.exists_uniform_mainSum_bound_no_cassels
#print axioms CountingOMinimal.Statement.section2_mainSum_bound_of_L22_L24
#print axioms CountingOMinimal.Statement.section2_mainSum_bound_of_minkowski
#print axioms CountingOMinimal.Statement.lemma_2_4_no_cassels
#print axioms CountingOMinimal.Statement.exists_uniform_mainSum_bound_of_minkowski
#print axioms CountingOMinimal.Statement.section2_mainSum_bound_le_crude
#print axioms CountingOMinimal.Statement.section2_mainSum_bound_of_minkowski_no_L22
#print axioms CountingOMinimal.Statement.exists_uniform_mainSum_bound_of_minkowski_no_L22
#print axioms CountingOMinimal.Statement.section2_mainSum_bound_of_minkowski_no_L22_uniform_davenport
