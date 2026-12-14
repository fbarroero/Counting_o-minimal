/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section2

/-!
# §2 of Barroero–Widmer: the numerical chain, in minimal form

Replaces `Section2/Chain.lean` (543 lines) + `Section2/ChainNoCassels.lean` (446) +
`Section2/Unconditional.lean` (57) — 1046 lines — by their minimal common core (commit `9ce25ca`,
which deleted the other two files).

The paper's Lemmas 2.1, 2.2, 2.4 (pp. 4938–4940), Proposition 6.1's `V'_j(D) ≤ B V_j(D)` and a
Davenport constant `h` give

  `| |D ∩ Λ| − Vol(D)/det Λ | ≤ C ∑_{j<n} V_j(D)/(λ₁⋯λ_j)`,  `C = section2Constant n h c B`,

with `C` independent of `Λ` and of the basis.  `section2_mainSum_bound_le` is that statement with
the explicit `C` and the three lemmas as hypotheses `L21`/`L22`/`L24`;
`section2_mainSum_bound_of_section2` discharges them by `lemma_2_1`, `lemma_2_2`, `lemma_2_4`;
`section2_mainSum_bound_unconditional` is then one line.

## What was deleted, and why it is not a weakening

All three old files were leaves — nothing outside them uses any of their declarations — so only
the two statements the tree names survive.

* The **crude path**, which existed only because Lemma 2.2 was then unproved:
  `section2ConstantCrude`, `section2CoeffCrude_nonneg`, `section2ConstantCrude_nonneg`,
  `section2_mainSum_bound_le_crude`, `section2_mainSum_bound_of_minkowski_no_L22`,
  `exists_uniform_mainSum_bound_of_minkowski_no_L22`,
  `section2_mainSum_bound_of_minkowski_no_L22_uniform_davenport`.  It is *not* more general: at
  `N j = 2^j / unitBallVolume j` the crude `L22` is the paper's up to `a·v/(B·P) = (a/B)·v/P`, and
  `section2Constant_eq_crude` below is the machine-checked identity of the two constants.  The old
  proof of `section2_mainSum_bound_unconditional` ran through that path; the new one is
  `section2_mainSum_bound_of_section2` plus `exists_cassels_basis`, so it never mentions
  Minkowski — both Minkowski inputs are inside `lemma_2_2` and `lemma_2_4`.
* `section2_mainSum_bound` and `section2_mainSum_bound_of_cassels` (re-packagings of `_le` with no
  consumer), the `exists_uniform_mainSum_bound` family (no consumer; the constant is visibly
  `T`-independent), `cassels_basis_exists` (a rename), `c24`/`c24_pos`/`lemma_2_4_no_cassels`, and
  `V'_nonneg` (unused).
-/

open MeasureTheory Set Module
open scoped BigOperators

namespace CountingOMinimal.Statement

noncomputable section

/-! ## Sign facts and the paper's conventions -/

/-- `λ_{i+1} ≥ 0`. -/
theorem successiveMin_nonneg {n : ℕ} (Λ : Lattice n) (i : Fin n) : 0 ≤ Λ.successiveMin i := by
  rw [Lattice.successiveMin]
  refine Real.sInf_nonneg ?_
  rintro lam ⟨v, -, -, hv⟩
  have h := hv ⟨0, Nat.succ_pos i.val⟩
  have h' : 0 ≤ eucNorm (v ⟨0, Nat.succ_pos i.val⟩) := Real.sqrt_nonneg _
  linarith

/-- `λ₁ ⋯ λ_j ≥ 0`. -/
theorem lambdaProd_nonneg {n : ℕ} (Λ : Lattice n) (i : Fin n) : 0 ≤ Λ.lambdaProd i := by
  rw [Lattice.lambdaProd]
  exact Finset.prod_nonneg fun k _ => successiveMin_nonneg Λ (Fin.castLE (Nat.le_of_lt i.isLt) k)

/-- `V_j(D) ≥ 0`. -/
theorem V_nonneg {n : ℕ} (D : Set (Space n)) (j : ℕ) : 0 ≤ V n D j := by
  rw [V]
  split_ifs with h
  · exact zero_le_one
  · exact Finset.sum_nonneg fun s _ => measureReal_nonneg

/-- The paper's convention `V₀(D) = 1`. -/
@[simp]
theorem V_zero {n : ℕ} (D : Set (Space n)) : V n D 0 = 1 := by
  simp [V]

/-- The paper's convention `λ₁ ⋯ λ₀ = 1`. -/
theorem lambdaProd_zero {n : ℕ} (Λ : Lattice n) (hn : 0 < n) :
    Λ.lambdaProd ⟨0, hn⟩ = 1 := by
  simp [Lattice.lambdaProd]

/-- The index shift between `Basic.lean`'s `lambdaProd Λ ⟨j, _⟩ = ∏_{k<j} λ_{k+1}` and the
product `∏ i : Fin j, λ_{i+1}` that Lemma 2.2 displays.  Both are the paper's `λ₁ ⋯ λ_j`; only
the proof arguments of `Fin.castLE` differ. -/
theorem lambdaProd_eq_prod {n : ℕ} (Λ : Lattice n) (j : ℕ) (hj : j < n) :
    Λ.lambdaProd ⟨j, hj⟩ = ∏ i : Fin j, Λ.successiveMin (Fin.castLE (Nat.le_of_lt hj) i) := by
  rw [Lattice.lambdaProd]

/-! ## The summation lemmas -/

/-- `mainSum Λ D` as a `Finset.range`-sum of the paper's `V_j(D)/(λ₁ ⋯ λ_j)`, extended by `0` off
`range n`, together with the value of each term and its nonnegativity. -/
theorem exists_mainSum_eq_sum_range {n : ℕ} (Λ : Lattice n) (D : Set (Space n)) :
    ∃ y : ℕ → ℝ, mainSum Λ D = ∑ j ∈ Finset.range n, y j ∧
      (∀ j (hj : j < n), y j = V n D j / Λ.lambdaProd ⟨j, hj⟩) ∧
      ∀ j ∈ Finset.range n, 0 ≤ y j := by
  refine ⟨fun j => if hj : j < n then V n D j / Λ.lambdaProd ⟨j, hj⟩ else 0, ?_, ?_, ?_⟩
  · rw [mainSum, ← Fin.sum_univ_eq_sum_range _ n]
    exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  · intro j hj
    simp [hj]
  · intro j hj
    simp only [Finset.mem_range.mp hj, ↓reduceDIte]
    exact div_nonneg (V_nonneg D j) (lambdaProd_nonneg Λ _)

/-- For nonnegative summands, `∑ a_j y_j ≤ (∑ a_j)(∑ y_j)`: how the per-`j` coefficients of the
paper's chain are absorbed into one constant. -/
theorem sum_mul_sum_le {ι : Type*} (s : Finset ι) (a y : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hy : ∀ i ∈ s, 0 ≤ y i) :
    ∑ i ∈ s, a i * y i ≤ (∑ i ∈ s, a i) * ∑ i ∈ s, y i := by
  have h1 : ∑ i ∈ s, a i * y i ≤ ∑ i ∈ s, a i * ∑ k ∈ s, y k := by
    refine Finset.sum_le_sum fun i hi => ?_
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hy hi) (ha i hi)
  rwa [← Finset.sum_mul] at h1

/-- For nonnegative summands `g i ≤ c V` and a nonnegative coefficient `K` and denominator `D`,
`∑ K g i / D ≤ card · (K (c V) / D)`: how the per-`j` sum of Lemma 2.2 is bounded by its
`#powersetCard j univ = n.choose j` summands. -/
theorem sum_div_le_card_mul {ι : Type*} (s : Finset ι) {K D c V f : ℝ} {g : ι → ℝ}
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hfg : f ≤ ∑ i ∈ s, K * g i / D)
    (hg : ∀ i ∈ s, g i ≤ c * V) :
    f ≤ (s.card : ℝ) * (K * (c * V) / D) := by
  refine hfg.trans ?_
  calc ∑ i ∈ s, K * g i / D ≤ ∑ i ∈ s, K * (c * V) / D :=
        Finset.sum_le_sum fun i hi =>
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hg i hi) hK) hD
    _ = (s.card : ℝ) * (K * (c * V) / D) := by rw [Finset.sum_const, nsmul_eq_mul]

/-! ## The constant of the chain -/

/-- The constant produced by the chain of §2: the `h^{n−j}` of Lemma 2.1, the `2^j/(B_j λ₁⋯λ_j)`
of Lemma 2.2 (whose `#powersetCard j univ = n.choose j` summands are counted once), the `c(n,j)`
of Lemma 2.4 and the `B` of Proposition 6.1, summed over `j < n`; the term `j = 0` is `hⁿ`,
because there `V₀ = λ₀ = 1`.

It depends only on `n`, on the Davenport constant `h`, on the constants `c` of Lemma 2.4 and on
`B` — in particular not on the lattice `Λ`, on its basis, or on the set `D`. -/
def section2Constant (n h : ℕ) (c : ℕ → ℝ) (B : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, if j = 0 then (h : ℝ) ^ n
    else (h : ℝ) ^ (n - j) * (2 : ℝ) ^ j * c j * (n.choose j : ℝ) * B / unitBallVolume j

/-- Every summand of `section2Constant` is nonnegative. -/
theorem section2Coeff_nonneg {n h : ℕ} {c : ℕ → ℝ} {B : ℝ} (hcpos : ∀ j, 0 < c j)
    (hB0 : 0 ≤ B) (j : ℕ) :
    0 ≤ (if j = 0 then (h : ℝ) ^ n
      else (h : ℝ) ^ (n - j) * (2 : ℝ) ^ j * c j * (n.choose j : ℝ) * B / unitBallVolume j) := by
  split_ifs with hj
  · positivity
  · exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
      (le_of_lt (hcpos j))) (by positivity)) hB0) measureReal_nonneg

theorem section2Constant_nonneg {n h : ℕ} {c : ℕ → ℝ} {B : ℝ} (hcpos : ∀ j, 0 < c j)
    (hB0 : 0 ≤ B) : 0 ≤ section2Constant n h c B := by
  simp only [section2Constant]
  exact Finset.sum_nonneg fun j _ => section2Coeff_nonneg hcpos hB0 j

/-- The constant of the old crude path: `N j` in place of the paper's `2^j/B_j`. -/
def section2ConstantCrude (n h : ℕ) (N c : ℕ → ℝ) (B : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, if j = 0 then (h : ℝ) ^ n
    else (h : ℝ) ^ (n - j) * N j * c j * (n.choose j : ℝ) * B

/-- **The crude constant is the sharp one at `N j = 2^j/B_j`** — i.e. the crude path of the
deleted `ChainNoCassels.lean` (`9ce25ca`) was not a more general statement, only a weaker Lemma 2.2. -/
theorem section2Constant_eq_crude (n h : ℕ) (c : ℕ → ℝ) (B : ℝ) :
    section2Constant n h c B
      = section2ConstantCrude n h (fun j => (2 : ℝ) ^ j / unitBallVolume j) c B := by
  simp only [section2Constant, section2ConstantCrude]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

/-! ## The §2 chain -/

/-- **The numerical chain of §2** (Barroero–Widmer, pp. 4938–4941), with the explicit constant.

`h` is the Davenport constant, `D ⊆ ℝⁿ` is compact, `c j` are the constants of Lemma 2.4 and `B`
satisfies `V'_j(D) ≤ B·V_j(D)` (Proposition 6.1); `L21`, `L22`, `L24` are Lemmas 2.1, 2.2, 2.4 in
exactly the shapes of `Section2.lean`.  Then for every lattice `Λ` and every `ℤ`-basis
`b = (v₁, …, vₙ)` of `Λ` with `|vᵢ| ≤ i λᵢ`, `| |D ∩ Λ| − Vol(D)/det Λ | ≤ C·mainSum Λ D` with
`C = section2Constant n h c B`, i.e. `h^{n−j}·2^j·c_j·(n choose j)·B/B_j` summed over `j < n`
(and `hⁿ` for `j = 0`, where `V₀ = λ₀ = 1`). -/
theorem section2_mainSum_bound_le {n : ℕ}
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
    (L61 : ∀ j : ℕ, j < n → V' n D j ≤ B * V n D j) :
    ∀ (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n)),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) →
      (∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i) →
      IsCompact D → IsDavenportConstant h (b.equivFun '' D) →
      |(Λ.count D : ℝ) - volume.real D / Λ.covol| ≤
        section2Constant n h c B * mainSum Λ D := by
  classical
  -- the per-`j` coefficient produced by Lemmas 2.2 and 2.4 and by Proposition 6.1
  set a : ℕ → ℝ := fun j =>
    if j = 0 then (h : ℝ) ^ n
    else (h : ℝ) ^ (n - j) * (2 : ℝ) ^ j * c j * (n.choose j : ℝ) * B / unitBallVolume j
    with ha
  have hCeq : section2Constant n h c B = ∑ j ∈ Finset.range n, a j := by
    simp only [section2Constant, ha]
  intro Λ b hΛ hCass hD hDv
  obtain ⟨y, hymain, hyval, hynonneg⟩ := exists_mainSum_eq_sum_range Λ D
  have hanonneg : ∀ j ∈ Finset.range n, 0 ≤ a j := by
    intro j _
    rw [ha]
    exact section2Coeff_nonneg hcpos hB0 j
  refine (L21 Λ b hΛ hD hDv).trans ?_
  have hterm : ∀ j ∈ Finset.range n,
      (h : ℝ) ^ (n - j) * V n (b.equivFun '' D) j ≤ a j * y j := by
    intro j hjmem
    have hjn : j < n := Finset.mem_range.mp hjmem
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · -- `j = 0`: both sides are `hⁿ`
      subst hj0
      rw [ha, hyval 0 hjn]
      simp
    · -- `j ≥ 1`: Lemmas 2.2 and 2.4 and Proposition 6.1
      set P : ℝ := ∏ i : Fin j, Λ.successiveMin (Fin.castLE (Nat.le_of_lt hjn) i)
      have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ => successiveMin_nonneg Λ _
      have hBj0 : (0 : ℝ) ≤ unitBallVolume j := measureReal_nonneg
      have hsum := sum_div_le_card_mul (Finset.powersetCard j Finset.univ) (K := (2 : ℝ) ^ j)
        (D := unitBallVolume j * P) (c := c j) (V := V' n D j) (f := V n (b.equivFun '' D) j)
        (g := volDI b D) (by positivity) (mul_nonneg hBj0 hP0)
        (L22 Λ b hΛ hCass hD j hj1 (by omega))
        (fun I hI => L24 j hj1 hjn Λ b hΛ hCass hD I (Finset.mem_powersetCard.mp hI).2)
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hsum
      have hstep : (h : ℝ) ^ (n - j) * V n (b.equivFun '' D) j
          ≤ (h : ℝ) ^ (n - j) * ((n.choose j : ℝ) *
              ((2 : ℝ) ^ j * (c j * (B * V n D j)) / (unitBallVolume j * P))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine hsum.trans ?_
        refine mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right ?_ (mul_nonneg hBj0 hP0)) (by positivity)
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (L61 j hjn) (le_of_lt (hcpos j))) (by positivity)
      rw [hyval j hjn, lambdaProd_eq_prod Λ j hjn]
      simp only [ha, hj1.ne', ite_false]
      refine hstep.trans (le_of_eq ?_)
      ring
  calc ∑ j ∈ Finset.range n, (h : ℝ) ^ (n - j) * V n (b.equivFun '' D) j
      ≤ ∑ j ∈ Finset.range n, a j * y j := Finset.sum_le_sum hterm
    _ ≤ (∑ j ∈ Finset.range n, a j) * ∑ j ∈ Finset.range n, y j :=
        sum_mul_sum_le _ a y hanonneg hynonneg
    _ = (∑ j ∈ Finset.range n, a j) * mainSum Λ D := by rw [hymain]
    _ = section2Constant n h c B * mainSum Λ D := by rw [hCeq]

/-! ## §2 assembles into the error term of Theorem 1.3 -/

/-- **§2 assembles into the error term of Theorem 1.3.**

`section2_mainSum_bound_le` with `L21`, `L22`, `L24` discharged by the actual statements of
`Section2.lean` (`lemma_2_1`, `lemma_2_2`, `lemma_2_4`); the Cassels basis stays a hypothesis
(`hCassels`), as in the paper, where it is the standing set-up of §2 rather than a numbered lemma.
The conclusion has the quantifier order of Theorem 1.3,

  `∃ C, 0 ≤ C ∧ ∀ Λ, | |D ∩ Λ| − Vol(D)/det Λ | ≤ C · ∑_{j=0}^{n−1} V_j(D)/(λ₁ ⋯ λ_j)`,

with `C` independent of the lattice.  Nothing is assumed beyond the paper. -/
theorem section2_mainSum_bound_of_section2 {n : ℕ}
    (h : ℕ) (D : Set (Space n))
    (B : ℝ) (hB0 : 0 ≤ B)
    (L61 : ∀ j : ℕ, j < n → V' n D j ≤ B * V n D j)
    (hCassels : ∀ (Λ : Lattice n), ∃ b : Basis (Fin n) ℝ (Space n),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) ∧
        ∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i)
    (hDv : ∀ (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n)),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) →
      IsDavenportConstant h (b.equivFun '' D)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : Lattice n), IsCompact D →
      |(Λ.count D : ℝ) - volume.real D / Λ.covol| ≤ C * mainSum Λ D := by
  classical
  -- Lemma 2.4, with the per-`j` constants collected into one function
  let c : ℕ → ℝ := fun j =>
    if h : 1 ≤ j ∧ j < n then Classical.choose (lemma_2_4 (n := n) j h.1 h.2) else 1
  have hcpos : ∀ j, 0 < c j := by
    intro j
    by_cases h : 1 ≤ j ∧ j < n
    · simp only [c, h]
      exact (Classical.choose_spec (lemma_2_4 (n := n) j h.1 h.2)).1
    · simp only [c, h]
      norm_num
  have hL24 : ∀ j : ℕ, 1 ≤ j → j < n → ∀ (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n)),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) →
      (∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i) →
      IsCompact D → ∀ I : Finset (Fin n), I.card = j → volDI b D I ≤ c j * V' n D j := by
    intro j hj hjn Λ b hΛ hCass hD I hI
    have hc : c j = Classical.choose (lemma_2_4 (n := n) j hj hjn) := by
      simp only [c, hj, hjn, and_self, ↓reduceDIte]
    simp only [hc]
    exact (Classical.choose_spec (lemma_2_4 (n := n) j hj hjn)).2 Λ b hΛ hCass D hD I hI
  refine ⟨section2Constant n h c B, section2Constant_nonneg hcpos hB0, fun Λ hD => ?_⟩
  obtain ⟨b, hb, hbc⟩ := hCassels Λ
  exact section2_mainSum_bound_le h D c hcpos B hB0
    (fun Λ b hΛ hD hc => lemma_2_1 Λ b hΛ h D hD hc)
    (fun Λ b hΛ hCass hD j hj hjn => lemma_2_2 Λ b hΛ hCass D hD j hj hjn)
    hL24 L61 Λ b hb hbc hD (hDv Λ b hb)

end

end CountingOMinimal.Statement

#print axioms CountingOMinimal.Statement.section2_mainSum_bound_le
#print axioms CountingOMinimal.Statement.section2_mainSum_bound_of_section2

/-! ## Unconditionally -/

namespace CountingOMinimal

noncomputable section

set_option linter.unusedVariables false in
/-- **§2's error term, unconditional.**  Same statement as before; the proof is now
`section2_mainSum_bound_of_section2` with `hCassels` discharged by `exists_cassels_basis`. -/
theorem section2_mainSum_bound_unconditional {n : ℕ} (hn : 0 < n)
    (h : ℕ) (D : Set (Space n))
    (B : ℝ) (hB0 : 0 ≤ B)
    (L61 : ∀ j : ℕ, j < n → V' n D j ≤ B * V n D j)
    (hDv : ∀ (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n)),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) →
      IsDavenportConstant h (b.equivFun '' D)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : Lattice n), IsCompact D →
      |(Λ.count D : ℝ) - volume.real D / Λ.covol| ≤ C * mainSum Λ D :=
  Statement.section2_mainSum_bound_of_section2 h D B hB0 L61
    (fun Λ => Statement.exists_cassels_basis Λ) hDv

end

end CountingOMinimal

#print axioms CountingOMinimal.section2_mainSum_bound_unconditional

namespace CountingOMinimal.Statement

noncomputable section

/-- `V'_j(D) ≥ 0`. -/
theorem V'_nonneg {n : ℕ} (D : Set (Space n)) (j : ℕ) : 0 ≤ V' n D j := by
  rw [V']
  split_ifs with h
  · exact zero_le_one
  · exact Real.sSup_nonneg fun t ⟨e, he, ht⟩ => ht ▸ measureReal_nonneg

theorem exists_uniform_mainSum_bound {m n : ℕ}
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
    (hCassels : ∀ (Λ : Lattice n), ∃ b : Basis (Fin n) ℝ (Space n),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) ∧
        ∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i)
    (hDv : ∀ (T : Space m) (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n)),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) →
      IsDavenportConstant h (b.equivFun '' D T)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : Lattice n) (T : Space m),
      |(Λ.count (D T) : ℝ) - volume.real (D T) / Λ.covol| ≤ C * mainSum Λ (D T) := by
  refine ⟨section2Constant n h c B, section2Constant_nonneg hcpos hB0, ?_⟩
  intro Λ T
  obtain ⟨b, hb, hbc⟩ := hCassels Λ
  exact section2_mainSum_bound_le h (D T) c hcpos B hB0
    (L21 T) (L22 T) (fun j hj hjn => L24 j hj hjn T) (L61 T)
    Λ b hb hbc (hDcpt T) (hDv T Λ b hb)

/-- **The numerical chain of §2** (Barroero–Widmer, pp. 4938–4941), with the constant
hidden in an existential.

Fix a Davenport constant `h`, a compact `D ⊆ ℝⁿ`, constants `c j` of Lemma 2.4 and a `B` with
`V'_j(D) ≤ B·V_j(D)` (Proposition 6.1).  Assume Lemmas 2.1, 2.2, 2.4 in the shapes of
`Section2.lean` (hypotheses `L21`, `L22`, `L24`).  Then one constant `C ≥ 0`, depending
only on `n`, `h`, the `c j` and `B` — in particular not on the lattice — bounds
`| |D ∩ Λ| − Vol(D)/det Λ |` by `C ∑_{j=0}^{n−1} V_j(D)/(λ₁ ⋯ λ_j)` for every lattice `Λ` and
every `ℤ`-basis `b = (v₁, …, vₙ)` of `Λ` with `|vᵢ| ≤ i λᵢ`. -/
theorem section2_mainSum_bound {n : ℕ}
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
    (L61 : ∀ j : ℕ, j < n → V' n D j ≤ B * V n D j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n)),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) →
      (∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i) →
      IsCompact D → IsDavenportConstant h (b.equivFun '' D) →
      |(Λ.count D : ℝ) - volume.real D / Λ.covol| ≤ C * mainSum Λ D :=  ⟨section2Constant n h c B, section2Constant_nonneg hcpos hB0,
    section2_mainSum_bound_le h D c hcpos B hB0 L21 L22 L24 L61⟩

theorem section2_mainSum_bound_of_cassels {n : ℕ}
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
    (hCassels : ∀ (Λ : Lattice n), ∃ b : Basis (Fin n) ℝ (Space n),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) ∧
        ∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i)
    (hDv : ∀ (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n)),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) →
      IsDavenportConstant h (b.equivFun '' D)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ : Lattice n), IsCompact D →
      |(Λ.count D : ℝ) - volume.real D / Λ.covol| ≤ C * mainSum Λ D := by
  obtain ⟨C, hC0, hC⟩ := section2_mainSum_bound h D c hcpos B hB0 L21 L22 L24 L61
  refine ⟨C, hC0, fun Λ hD => ?_⟩
  obtain ⟨b, hb, hbc⟩ := hCassels Λ
  exact hC Λ b hb hbc hD (hDv Λ b hb)

end

end CountingOMinimal.Statement

#print axioms CountingOMinimal.Statement.V'_nonneg
#print axioms CountingOMinimal.Statement.exists_uniform_mainSum_bound
#print axioms CountingOMinimal.Statement.section2_mainSum_bound
#print axioms CountingOMinimal.Statement.section2_mainSum_bound_of_cassels
