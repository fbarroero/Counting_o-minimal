/-
Copyright: TBD (the repository has no licence or copyright holder yet).
-/
import Mathlib
import CountingOMinimal.Statement.Section2

/-!
# §2 of Barroero–Widmer: from the counting lemmas to `mainSum`

This file closes the numerical end of §2.  Barroero–Widmer prove, in §2, three inequalities:

* Lemma 2.1 (p. 4938): for a compact `D` and a `ℤ`-basis `v₁, …, vₙ = b` of `Λ`,
  `| |D ∩ Λ| − Vol(D)/det Λ | ≤ ∑_{j=0}^{n−1} h^{n−j} V_j(Ψ(D))`, where `Ψ = b.equivFun`;
* Lemma 2.2 (p. 4939): `V_j(Ψ(D)) ≤ ∑_{|I|=j} 2^j Vol_j(D_I)/(B_j λ₁⋯λ_j)`;
* Lemma 2.4 (p. 4940): `Vol_j(D_I) ≤ c(n,j) V'_j(D)`.

They are stated as `lemma_2_1`, `lemma_2_2`, `lemma_2_4` in `Statement/Section2.lean`.  This
file does not reprove them: it takes them as explicit hypotheses, in exactly the shapes in which
`Section2.lean` states them, and performs the arithmetic that turns the three displays into the
single bound with the paper's error term

  `mainSum Λ D = ∑_{j=0}^{n−1} V_j(D)/(λ₁⋯λ_j)`

(see `CountingOMinimal.mainSum`), which is the form Theorem 1.3 needs.  Concretely, from
Lemma 2.1 the error is bounded by a sum of `h^{n−j} V_j(Ψ(D))`; Lemma 2.2 expands every `V_j` for
`j ≥ 1` into the `2^j/(B_j λ₁⋯λ_j)` multiples of the `Vol_j(D_I)`; Lemma 2.4 bounds each of them
by `c(n,j) V'_j(D)`; and `V'_j(D) ≤ B V_j(D)` (the conclusion of Proposition 6.1 of §6, which the
last hypothesis `L61` records) converts the `V'_j` back to the paper's `V_j`.  Summing the
`#powersetCard j univ = n.choose j` terms and taking the resulting constant gives

  `| |D ∩ Λ| − Vol(D)/det Λ | ≤ C ∑_{j=0}^{n−1} V_j(D)/(λ₁⋯λ_j)`

with `C` depending only on `n`, on the Davenport constant `h`, on `B` and on the constants
`c(n,j)` — in particular not on the lattice `Λ`, on its basis `b`, or on `D`.  This is the
`∃ c, ∀ Λ` quantifier order of Theorem 1.3.

## What is proved here and what is assumed

Proved (no `sorry`, no `sorryAx`):

* `successiveMin_nonneg`, `lambdaProd_nonneg`, `V_nonneg`, `V'_nonneg`: the sign facts the
  summation needs (`0 ≤ λ_i`, hence `0 ≤ λ₁⋯λ_j`, `0 ≤ V_j`, `0 ≤ V'_j`);
* `V_zero`, `lambdaProd_zero`: the paper's conventions `V₀ = 1` and `λ₁⋯λ₀ = 1`;
* `lambdaProd_eq_prod`: `Λ.lambdaProd Λ ⟨j, _⟩ = ∏ i : Fin j, λ_{i+1}`, the index shift between
  `Basic.lean`'s `lambdaProd` and the `∏ i : Fin j, Λ.successiveMin …` of Lemma 2.2 (the two are
  in fact definitionally equal; the lemma records the shape used below);
* `exists_mainSum_eq_sum_range`: `mainSum Λ D` as a `Finset.range`-sum of the nonnegative terms
  `V_j(D)/(λ₁ ⋯ λ_j)` (extended by `0` off `range n`), the shape in which the sum is estimated;
* `sum_mul_sum_le`: `∑ a_j y_j ≤ (∑ a_j)(∑ y_j)` for nonnegative `a_j`, `y_j` — the step that
  collects the per-`j` coefficients into one constant;
* `sum_div_le_card_mul`: `∑_{|I|=j} K·Vol_j(D_I)/D ≤ (n choose j)·K·(c V)/D` for nonnegative `K`,
  `D` and `Vol_j(D_I) ≤ c V` — the step that bounds the sum of Lemma 2.2 by its `n.choose j`
  summands;
* `section2Constant` (with `section2Coeff_nonneg` and `section2Constant_nonneg`): the explicit
  constant of the chain, `∑_{j<n} h^{n−j}·2^j·c_j·(n choose j)·B/B_j`, and `hⁿ` for `j = 0`;
* `section2_mainSum_bound_le`: the chain with that explicit constant;
* `section2_mainSum_bound`: the same with `∃ C, 0 ≤ C`;
* `section2_mainSum_bound_of_cassels`: the same with the basis `b` eliminated, Cassels' Lemma 8
  supplying it (`hCassels`);
* `exists_uniform_mainSum_bound`: the same uniformly over a parameterized family `D T`, i.e. with
  the quantifier order `∃ C, ∀ Λ, ∀ T` of Theorem 1.3;
* `section2_mainSum_bound_of_section2`: `section2_mainSum_bound_of_cassels` with `L21`, `L22`,
  `L24`, `hCassels` discharged by `lemma_2_1`, `lemma_2_2`, `lemma_2_4`, `exists_cassels_basis`
  themselves.  Three of those four are now theorems of the statement layer; only `lemma_2_2`
  is still a `sorry` there, so this theorem still reports `sorryAx`, and it is the only theorem
  here that does.  It is the machine-checked statement that the hypothesis shapes of this file
  are *literally* the statements of §2.

Assumed, as the hypotheses `L21`, `L22`, `L24` of the results above, with the exact statements of
`Statement/Section2.lean` (this is checked by `section2_mainSum_bound_of_section2`):

* Lemma 2.1 (which itself needs only Davenport's Theorem 1.1);
* Lemma 2.2 (which needs, besides elementary measure theory, Minkowski's second theorem for the
  sublattice `Λ_I`);
* Lemma 2.4 (elementary, given the theory of §5–6);
* `L61`, the conclusion `V'_j(D) ≤ B V_j(D)` of Proposition 6.1 (§6), for the set `D` at hand.
  For the paper's family this is Proposition 6.1 applied to `D = closure (fiber Z T)` together
  with Lemma 5.4 (`V_j(Z_T) = V_j(cl Z_T)`).
* `hCassels`, the conclusion of Cassels' Lemma 8 (`exists_cassels_basis`), and `hDv`, the
  uniformity of the Davenport constant over all bases — which is how Lemma 4.1 is used, its `Ψ`
  ranging over all linear endomorphisms and `b.equivFun` being one.

Nothing else is assumed: no o-minimality, no definability, no further geometry of numbers.

`Davenport.Conditions` is `IsDavenportConstant`; the hypothesis `IsDavenportConstant h
(b.equivFun '' D)` is Davenport's conditions (1) and (2) for `Ψ(D)`, exactly as in Lemma 2.1.
-/

open MeasureTheory Set Module
open scoped BigOperators

namespace CountingOMinimal.Statement

noncomputable section

/-! ## Sign facts -/

/-- `λ_{i+1} ≥ 0`: every element of the defining set of the successive minimum is `≥ 0`, because
it dominates the Euclidean norm of a vector. -/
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

/-- `V'_j(D) ≥ 0`. -/
theorem V'_nonneg {n : ℕ} (D : Set (Space n)) (j : ℕ) : 0 ≤ V' n D j := by
  rw [V']
  split_ifs with h
  · exact zero_le_one
  · exact Real.sSup_nonneg fun t ⟨e, he, ht⟩ => ht ▸ measureReal_nonneg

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

end

end CountingOMinimal.Statement

namespace CountingOMinimal.Statement

noncomputable section

/-! ## The summation lemmas -/

/-- `mainSum Λ D` as a `Finset.range`-sum of the paper's `V_j(D)/(λ₁ ⋯ λ_j)`, extended by `0` off
`range n`, together with the two facts the summation below needs: the value of each term and its
nonnegativity. -/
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

/-- For nonnegative summands, `∑ a_j y_j ≤ (∑ a_j)(∑ y_j)`: this is how the per-`j`
coefficients of the paper's chain are absorbed into one constant. -/
theorem sum_mul_sum_le {ι : Type*} (s : Finset ι) (a y : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hy : ∀ i ∈ s, 0 ≤ y i) :
    ∑ i ∈ s, a i * y i ≤ (∑ i ∈ s, a i) * ∑ i ∈ s, y i := by
  have h1 : ∑ i ∈ s, a i * y i ≤ ∑ i ∈ s, a i * ∑ k ∈ s, y k := by
    refine Finset.sum_le_sum fun i hi => ?_
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hy hi) (ha i hi)
  rwa [← Finset.sum_mul] at h1

/-- For nonnegative summands `g i ≤ c V` and a nonnegative coefficient `K` and denominator `D`,
`∑ K g i / D ≤ card · (K (c V) / D)`: this is how the per-`j` sum of Lemma 2.2 is bounded by its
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

/-! ## The §2 chain -/

/-- **The numerical chain of §2** (Barroero–Widmer, pp. 4938–4941).

Fix a natural number `h` (the Davenport constant) and a compact `D ⊆ ℝⁿ`, let `c j` be the
constants of Lemma 2.4 and `B` a constant with `V'_j(D) ≤ B·V_j(D)` (Proposition 6.1).  Assume
Lemmas 2.1, 2.2 and 2.4 in exactly the shapes of `Statement/Section2.lean` (hypotheses `L21`,
`L22`, `L24`).  Then there is a constant `C ≥ 0`, depending only on `n`, `h`, `B` and the `c j`
— in particular not on the lattice — such that for every lattice `Λ`, every `ℤ`-basis
`b = (v₁, …, vₙ)` of `Λ` with `|vᵢ| ≤ i λᵢ` and every `D` whose image under `b.equivFun` is a
Davenport set with constant `h`,

  `| |D ∩ Λ| − Vol(D)/det Λ | ≤ C ∑_{j=0}^{n−1} V_j(D)/(λ₁ ⋯ λ_j)`.

The value of `C` is the sum over `j < n` of the coefficients produced by the three lemmas:
`h^{n−j}·2^j·c_j·(n choose j)·B/B_j` for `j ≥ 1`, and `hⁿ` for `j = 0`. -/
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
  -- the paper's `y_j`, extended by `0` off `range n`, so that `mainSum` is a `range`-sum
  obtain ⟨y, hymain, hyval, hynonneg⟩ := exists_mainSum_eq_sum_range Λ D
  have hanonneg : ∀ j ∈ Finset.range n, 0 ≤ a j := by
    intro j _
    rw [ha]
    exact section2Coeff_nonneg hcpos hB0 j
  refine (L21 Λ b hΛ hD hDv).trans ?_
  -- the termwise bound
  have hterm : ∀ j ∈ Finset.range n,
      (h : ℝ) ^ (n - j) * V n (b.equivFun '' D) j ≤ a j * y j := by
    intro j hjmem
    have hjn : j < n := Finset.mem_range.mp hjmem
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · -- `j = 0`: both sides are `hⁿ`
      subst hj0
      rw [ha, hyval 0 hjn]
      simp [V_zero, lambdaProd_zero Λ hjn]
    · -- `j ≥ 1`: Lemmas 2.2 and 2.4 and Proposition 6.1
      set P : ℝ := ∏ i : Fin j, Λ.successiveMin (Fin.castLE (Nat.le_of_lt hjn) i)
      have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ => successiveMin_nonneg Λ _
      have hBj0 : (0 : ℝ) ≤ unitBallVolume j := measureReal_nonneg
      -- the sum of Lemma 2.2, bounded termwise by Lemma 2.4
      have hsum := sum_div_le_card_mul (Finset.powersetCard j Finset.univ) (K := (2 : ℝ) ^ j)
        (D := unitBallVolume j * P) (c := c j) (V := V' n D j) (f := V n (b.equivFun '' D) j)
        (g := volDI b D) (by positivity) (mul_nonneg hBj0 hP0)
        (L22 Λ b hΛ hCass hD j hj1 (by omega))
        (fun I hI => L24 j hj1 hjn Λ b hΛ hCass hD I (Finset.mem_powersetCard.mp hI).2)
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hsum
      -- multiply by `h^{n−j} ≥ 0` and replace `V'_j` by `B V_j`
      have hstep : (h : ℝ) ^ (n - j) * V n (b.equivFun '' D) j
          ≤ (h : ℝ) ^ (n - j) * ((n.choose j : ℝ) *
              ((2 : ℝ) ^ j * (c j * (B * V n D j)) / (unitBallVolume j * P))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine hsum.trans ?_
        refine mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right ?_ (mul_nonneg hBj0 hP0)) (by positivity)
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (L61 j hjn) (le_of_lt (hcpos j))) (by positivity)
      -- rewrite the right-hand side as `a j * y j`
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

/-- **The numerical chain of §2** (Barroero–Widmer, pp. 4938–4941), with the constant
hidden in an existential.

Fix a Davenport constant `h`, a compact `D ⊆ ℝⁿ`, constants `c j` of Lemma 2.4 and a `B` with
`V'_j(D) ≤ B·V_j(D)` (Proposition 6.1).  Assume Lemmas 2.1, 2.2, 2.4 in the shapes of
`Statement/Section2.lean` (hypotheses `L21`, `L22`, `L24`).  Then one constant `C ≥ 0`, depending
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

/-- **The §2 chain, uniformly over a family of compact sets.**

This is `section2_mainSum_bound_le` with the set allowed to vary in a parameter `T : ℝᵐ`.  The
constant `section2Constant n h c B` does not depend on the member of the family, so a single `C`
serves all of them — the quantifier order `∃ C, ∀ Λ, ∀ T` that Theorem 1.3 has.

For the paper's family `Z_T` one takes `D T = closure (fiber Z T)`: `L21`–`L24` are Lemmas 2.1,
2.2, 2.4, the Davenport constant is the uniform `M_Z` of Lemma 4.1 (which is uniform in `T` *and*
in the endomorphism), and `L61` is the conclusion of Proposition 6.1 together with Lemma 5.4
(`V_j(Z_T) = V_j(cl Z_T)`). -/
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

end

end CountingOMinimal.Statement

#print axioms CountingOMinimal.Statement.section2Constant_nonneg
#print axioms CountingOMinimal.Statement.section2_mainSum_bound_le
#print axioms CountingOMinimal.Statement.section2_mainSum_bound
#print axioms CountingOMinimal.Statement.exists_uniform_mainSum_bound

namespace CountingOMinimal.Statement

noncomputable section

/-- **The §2 chain, with Cassels' lemma isolated.**

Same statement as `section2_mainSum_bound`, but the basis `b` is no longer part of the
quantifiers: Cassels' Lemma 8 supplies, for each lattice `Λ`, a `ℤ`-basis `b` with
`|vᵢ| ≤ i λᵢ` (hypothesis `hCassels`, exactly the paper's `exists_cassels_basis`), and the
Davenport constant `h` is uniform over all such bases (`hDv`, which is how Lemma 4.1 is used in
the paper: `M_Z` is a Davenport constant for `Ψ(Z_T)` for *every* endomorphism `Ψ`).

The conclusion therefore has the quantifier order of Theorem 1.3 for `D`:

  `∃ C, 0 ≤ C ∧ ∀ Λ, | |D ∩ Λ| − Vol(D)/det Λ | ≤ C · ∑_{j=0}^{n−1} V_j(D)/(λ₁ ⋯ λ_j)`,

with `C` depending only on `n`, `h`, `B` and the constants of Lemma 2.4 — in particular not on
the lattice. -/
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

#print axioms CountingOMinimal.Statement.section2_mainSum_bound_of_cassels

namespace CountingOMinimal.Statement

noncomputable section

/-- **§2 assembles into the error term of Theorem 1.3.**

This is `section2_mainSum_bound_of_cassels` with the three hypotheses `L21`, `L22`, `L24`
discharged by the actual statements of §2 as they stand in `Statement/Section2.lean`
(`lemma_2_1`, `lemma_2_2`, `lemma_2_4`), and `hCassels` by the conclusion of Cassels' Lemma 8
(`exists_cassels_basis`).  Nothing else is assumed on the side of the counting lemmas.

Because `lemma_2_2` is still `:= by sorry` in the statement layer (`lemma_2_1`, `lemma_2_4` and
exists_cassels_basis are proved there), `#print axioms` on this theorem reports `sorryAx` through
that one lemma; it is *not* a proof of §2, it is the statement that §2 implies the paper's
conclusion with the paper's error term.  The unconditional content of this file is
`section2_mainSum_bound` (and `section2_mainSum_bound_of_cassels`), which take the three lemmas
as explicit hypotheses and are free of `sorryAx`.

What remains assumed here, and nothing else: the three numbered lemmas of §2, Cassels' Lemma 8,
and the conclusion `V'_j(D) ≤ B V_j(D)` of Proposition 6.1 (`L61`). -/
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
  refine section2_mainSum_bound_of_cassels h D c hcpos B hB0 ?_ ?_ ?_ L61 hCassels hDv
  · -- Lemma 2.1
    intro Λ b hΛ hD hc
    exact lemma_2_1 Λ b hΛ h D hD hc
  · -- Lemma 2.2
    intro Λ b hΛ hCass hD j hj hjn
    exact lemma_2_2 Λ b hΛ hCass D hD j hj hjn
  · -- Lemma 2.4
    intro j hj hjn Λ b hΛ hCass hD I hI
    have hc : c j = Classical.choose (lemma_2_4 (n := n) j hj hjn) := by
      simp only [c, hj, hjn, and_self, ↓reduceDIte]
    simp only [hc]
    exact (Classical.choose_spec (lemma_2_4 (n := n) j hj hjn)).2 Λ b hΛ hCass D hD I hI

end

end CountingOMinimal.Statement

#print axioms CountingOMinimal.Statement.section2_mainSum_bound_of_section2
