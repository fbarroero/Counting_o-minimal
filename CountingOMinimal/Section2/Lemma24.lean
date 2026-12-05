import Mathlib
import CountingOMinimal.Statement.Section2

/-!
# Lemma 2.4 of Barroero–Widmer: the linear-algebraic and measure-theoretic estimates

This file proves the arithmetic and measure-theoretic part of Lemma 2.4 of
Barroero–Widmer, *Counting lattice points and O-minimal structures*, IMRN 2014, namely

`Vol_j(D_I) ≤ c V'_j(D)`, `c = (n!) n^n N₀`,

for a compact `D ⊆ ℝⁿ`, a `j`-element index set `I`, and `N₀` a Minkowski constant for `Λ`
(Minkowski's second theorem: `λ_1 ⋯ λ_n ≤ N₀ det Λ`, `N₀ = 2^n/B_n`).

Proved here, sorry-free:

* `eucNorm_sq`, `eucNorm_nonneg`, `eucNorm_eq_zero_iff`, `eucNorm_smul`, `abs_dotProduct_le`
  (the Euclidean norm written with sums, and Cauchy–Schwarz);
* `abs_det_le_sqrt_factorial_mul_prod_eucNorm_col/row` — **Hadamard's inequality** with the
  harmless extra factor `√(n!)`, deduced from Mathlib's `Matrix.det_le` applied to the
  column-normalised matrix (this replaces `Matrix.det_le`-versus-Hadamard of `docs/plan.md`);
* `det_gramFun_le` — **Hadamard's inequality for Gram matrices**,
  `det (⟨v_i, v_j⟩) ≤ k! ∏ ‖v_i‖²`, by the same trick applied to the correlation matrix;
* `covol_eq_abs_det` — `det Λ = |det M|` for the matrix `M` of a `ℤ`-basis, via
  `ZLattice.covolume_eq_measure_fundamentalDomain` and `ZSpan.volume_real_fundamentalDomain`;
* `abs_equivFun_mul_covol_le` — **Cramer's rule plus Hadamard**: the coordinates of a point in a
  lattice basis satisfy `|c_i| det Λ ≤ √(n!) ‖z‖ ∏_{p≠i} ‖b_p‖` (Mathlib's
  `Matrix.det_updateRow_sum` is Cramer's rule);
* `successiveMin_nonneg`, `prod_eucNorm_le` — Cassels' bound `‖b_i‖ ≤ i λ_i` and Minkowski's
  second theorem give `∏_p ‖b_p‖ ≤ n^n N₀ det Λ`;
* `eucNorm_projCoeff_le`, `volume_pi_Icc_eq`, `volume_real_pi_Icc`,
  `bddAbove_volume_projCoeff`, `volume_real_projCoeff_le_V'` — the projection volumes of a
  compact set are bounded, so that the supremum defining `V'_j` (`Definition 2.3`) dominates each
  of them;
* the transport layer `toEL`, `inner_toEL`, `inner_ES`, `sigmaCompl`, `onbCompl`, `onbW`,
  `fVec`, `eVec` — an orthonormal basis `f` of `Σ_{Iᶜ} = span{b_q : q ∉ I}` and an orthonormal
  basis `e` of its orthogonal complement, both in `EuclideanSpace ℝ (Fin n)`;
* **G3** `abs_det_mul_volume_real_coordProjection_le` — `|det A| · vol(D_I) ≤ vol(projCoeffF e D)`
  for `A_{ki} = ⟨e_k, b_i⟩`, by the change-of-variables formula for `A.mulVecLin`;
* **G2** `det_mul_det_gram_compl` — the projection-volume identity
  `det (A Aᵀ) · det (gram b Iᶜ) = (det Λ)²`, by reindexing along `I ⊕ Iᶜ ≃ Fin n` and
  `det_mul`/`det_transpose`/Parseval in `Σ_{Iᶜ}`;
* `sqrt_det_gram_le`, `sqrt_det_le_of_G2`, `volume_projCoeffF_ne_top`,
  `volDI_le_projCoeffF` — Hadamard plus G2 plus G3 give
  `volDI b D I ≤ (n! · n^n · N₀) · vol(projCoeffF e D)`;
* `volume_real_reindex`, `volume_real_projCoeffF_eVec_le_V'` — reindexing `Fin j ≃ I` preserves
  Lebesgue measure, so the `I`-indexed projection volume is at most `V'_j(D)`.

The final theorem `lemma_2_4_proof` is Lemma 2.4 of the paper with Minkowski's second theorem
(`hMin`, `N₀ = 2^n/B_n`) as the only additional hypothesis; the constant is `n! · n^n · N₀`.
-/

namespace CountingOMinimal.Statement

open MeasureTheory Set Module
open scoped ENNReal

noncomputable section

/-! ## The Euclidean norm and the inner product, written with sums -/

theorem eucNorm_sq {n : ℕ} (x : Space n) : eucNorm x ^ 2 = ∑ i, x i ^ 2 := by
  rw [eucNorm, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (x i))]

theorem eucNorm_nonneg {n : ℕ} (x : Space n) : 0 ≤ eucNorm x := Real.sqrt_nonneg _

theorem eucNorm_eq_zero_iff {n : ℕ} {x : Space n} : eucNorm x = 0 ↔ x = 0 := by
  rw [eucNorm, Real.sqrt_eq_zero (Finset.sum_nonneg fun i _ => sq_nonneg (x i)),
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i))]
  constructor
  · intro h; funext i; have := h i (Finset.mem_univ i); simpa using this
  · rintro rfl i _; simp

theorem eucNorm_smul {n : ℕ} (c : ℝ) (x : Space n) : eucNorm (c • x) = |c| * eucNorm x := by
  rw [eucNorm, eucNorm, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg c)]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [smul_eq_mul, mul_pow]

/-- Cauchy–Schwarz for the Euclidean norm written with sums. -/
theorem abs_dotProduct_le {n : ℕ} (x y : Space n) :
    |∑ i, x i * y i| ≤ eucNorm x * eucNorm y := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  rw [← eucNorm_sq, ← eucNorm_sq] at h
  have h2 : |∑ i, x i * y i| ^ 2 ≤ (eucNorm x * eucNorm y) ^ 2 := by
    rw [mul_pow, sq_abs]; exact h
  exact (abs_le_of_sq_le_sq' h2 (mul_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _))).2

/-! ## Hadamard's inequality -/

/-- **Hadamard's inequality**, with the factor `√(n!)` that is harmless for the applications
(the constant is always allowed to depend on `n`): the determinant of a real `n × n` matrix is
bounded by `√(n!)` times the product of the Euclidean norms of its columns. -/
theorem abs_det_le_sqrt_factorial_mul_prod_eucNorm_col {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) :
    |A.det| ≤ Real.sqrt (n.factorial) * ∏ j, eucNorm (fun i => A i j) := by
  classical
  by_cases hdet : A.det = 0
  · rw [hdet, abs_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (Finset.prod_nonneg fun j _ => eucNorm_nonneg _)
  have hcol : ∀ j, (fun i => A i j) ≠ 0 := by
    intro j hj
    exact hdet (Matrix.det_eq_zero_of_column_eq_zero j (fun i => by simpa using congrFun hj i))
  set d : Fin n → ℝ := fun j => eucNorm (fun i => A i j) with hd
  have hdpos : ∀ j, 0 < d j := by
    intro j
    rcases lt_or_eq_of_le (eucNorm_nonneg (fun i => A i j)) with h | h
    · exact h
    · exact absurd (eucNorm_eq_zero_iff.mp h.symm) (hcol j)
  -- the column-normalised matrix `B = A * diag (1/‖col‖)`
  set v : Fin n → ℝ := fun j => (d j)⁻¹ with hv
  set B : Matrix (Fin n) (Fin n) ℝ := A * Matrix.diagonal v with hB
  have hD : (Matrix.diagonal v).transpose = Matrix.diagonal v := by simp
  have hBdet : B.det = A.det / ∏ j, d j := by
    rw [hB, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_inv_distrib, div_eq_mul_inv]
  -- entries of `Bᵀ * B` are bounded by `1`
  have hentry : ∀ i j, |(B.transpose * B) i j| ≤ 1 := by
    intro i j
    have h : (B.transpose * B) i j = (∑ k, A k i * A k j) * (v i * v j) := by
      rw [hB, Matrix.transpose_mul, hD]
      calc ((Matrix.diagonal v * A.transpose) * (A * Matrix.diagonal v)) i j
          = ∑ k, (Matrix.diagonal v * A.transpose) i k * (A * Matrix.diagonal v) k j :=
            Matrix.mul_apply
        _ = ∑ k, (v i * A k i) * (A k j * v j) := by
            simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply]
        _ = (∑ k, A k i * A k j) * (v i * v j) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ => by ring
    have hvd : ∀ j, v j = (d j)⁻¹ := fun j => rfl
    rw [h, hvd, hvd, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (hdpos i)),
      abs_of_pos (inv_pos.mpr (hdpos j))]
    have hcs : |∑ k, A k i * A k j| ≤ d i * d j := by
      calc |∑ k, A k i * A k j| ≤ eucNorm (fun k => A k i) * eucNorm (fun k => A k j) :=
            abs_dotProduct_le _ _
        _ = d i * d j := by rw [hd]
    calc |∑ k, A k i * A k j| * ((d i)⁻¹ * (d j)⁻¹)
        ≤ (d i * d j) * ((d i)⁻¹ * (d j)⁻¹) := by
          apply mul_le_mul_of_nonneg_right hcs
          exact mul_nonneg (inv_pos.mpr (hdpos i)).le (inv_pos.mpr (hdpos j)).le
      _ = 1 := by
          have hi := (hdpos i).ne'
          have hj := (hdpos j).ne'
          field_simp
  have hdetB : |(B.transpose * B).det| ≤ (n.factorial : ℝ) * 1 ^ n := by
    have h := Matrix.det_le (abv := AbsoluteValue.abs) (A := B.transpose * B) (x := (1 : ℝ))
      (by intro i j; simpa using hentry i j)
    simpa using h
  -- conclude
  have hB2 : (B.transpose * B).det = B.det ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, sq]
  have hdprod : (0 : ℝ) < ∏ j, d j := Finset.prod_pos fun j _ => hdpos j
  have hmain : A.det ^ 2 ≤ (n.factorial : ℝ) * (∏ j, d j) ^ 2 := by
    have h1 : B.det ^ 2 ≤ (n.factorial : ℝ) := by
      rw [← hB2]; simpa using hdetB
    rw [hBdet, div_pow] at h1
    rw [div_le_iff₀ (pow_pos hdprod 2)] at h1
    exact h1
  have hsq : A.det ^ 2 ≤ (Real.sqrt (n.factorial) * ∏ j, d j) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n.factorial)]
    exact hmain
  calc |A.det| = Real.sqrt (A.det ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((Real.sqrt (n.factorial) * ∏ j, d j) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (n.factorial) * ∏ j, d j :=
        Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hdprod.le)

/-- Hadamard's inequality, row version. -/
theorem abs_det_le_sqrt_factorial_mul_prod_eucNorm_row {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) :
    |A.det| ≤ Real.sqrt (n.factorial) * ∏ i, eucNorm (fun j => A i j) := by
  have h := abs_det_le_sqrt_factorial_mul_prod_eucNorm_col A.transpose
  simpa [Matrix.det_transpose] using h

/-! ## The covolume as a determinant -/

/-- The covolume of `Λ` is `|det|` of the matrix whose rows are a `ℤ`-basis of `Λ`. -/
theorem covol_eq_abs_det {n : ℕ} (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n))
    (hΛ : Λ.toSubmodule = Submodule.span ℤ (Set.range b)) :
    Λ.covol = |(Matrix.of b).det| := by
  have h1 : ZLattice.covolume Λ.toSubmodule volume
      = volume.real (ZSpan.fundamentalDomain b) := by
    rw [hΛ]
    exact ZLattice.covolume_eq_measure_fundamentalDomain (L := Submodule.span ℤ (Set.range b))
      (μ := volume) (F := ZSpan.fundamentalDomain b) (ZSpan.isAddFundamentalDomain b volume)
  rw [Lattice.covol, h1, ZSpan.volume_real_fundamentalDomain]

/-! ## The coefficient bound (Cramer's rule and Hadamard) -/

/-- The coefficients of a point in the lattice basis `b`: Cramer's rule writes the `i`-th
coefficient as a determinant ratio, and Hadamard's inequality bounds the numerator, giving
`|c_i| · det Λ ≤ √(n!) · ‖z‖ · ∏_{p ≠ i} ‖b p‖`. -/
theorem abs_equivFun_mul_covol_le {n : ℕ} (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n))
    (hΛ : Λ.toSubmodule = Submodule.span ℤ (Set.range b)) (z : Space n) (i : Fin n) :
    |b.equivFun z i| * Λ.covol ≤
      Real.sqrt (n.factorial) * eucNorm z * (∏ p ∈ Finset.univ.erase i, eucNorm (b p)) := by
  classical
  set M : Matrix (Fin n) (Fin n) ℝ := Matrix.of b with hM
  have hsum : (∑ p, (b.equivFun z p) • (M p)) = z := by
    funext k
    have h := congrFun (b.sum_repr z) k
    simpa [hM, Finset.sum_apply, smul_eq_mul, Basis.equivFun_apply] using h
  have hcramer : (M.updateRow i z).det = b.equivFun z i * M.det := by
    have h := Matrix.det_updateRow_sum M i (fun p => b.equivFun z p)
    rw [hsum] at h
    simpa [smul_eq_mul] using h
  have hhad := abs_det_le_sqrt_factorial_mul_prod_eucNorm_row (M.updateRow i z)
  have hprod : (∏ p, eucNorm (fun k => M.updateRow i z p k))
      = eucNorm z * ∏ p ∈ Finset.univ.erase i, eucNorm (b p) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp [hM]
    · refine Finset.prod_congr rfl fun p hp => ?_
      rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase hp)]
      simp [hM]
  have hbound : |(M.updateRow i z).det| ≤
      Real.sqrt (n.factorial) * (eucNorm z * ∏ p ∈ Finset.univ.erase i, eucNorm (b p)) := by
    rw [hprod] at hhad
    exact hhad
  have hcov : Λ.covol = |M.det| := by rw [hM]; exact covol_eq_abs_det Λ b hΛ
  have habs : |b.equivFun z i| * Λ.covol = |(M.updateRow i z).det| := by
    rw [hcov, ← abs_mul, ← hcramer]
  rw [habs]
  simpa only [mul_assoc] using hbound

/-! ## Successive minima and the volume of the Euclidean unit ball -/

/-- The successive minima are nonnegative: they are infima of sets of nonnegative numbers. -/
theorem successiveMin_nonneg {n : ℕ} (Λ : Lattice n) (i : Fin n) : 0 ≤ Λ.successiveMin i := by
  rw [Lattice.successiveMin]
  refine Real.sInf_nonneg ?_
  rintro lam ⟨v, -, -, h⟩
  exact (eucNorm_nonneg (v 0)).trans (h 0)

/-- **Cassels + Minkowski's second theorem, multiplied out.**  If `N₀` is a Minkowski constant
for `Λ`, i.e. `∏_{i} λ_{i+1} ≤ N₀ det Λ` (Minkowski's second theorem gives `N₀ = 2^n/B_n`), and
`b` is a Cassels basis (`‖b i‖ ≤ (i+1) λ_{i+1}`), then `∏ ‖b p‖ ≤ n^n N₀ det Λ`. -/
theorem prod_eucNorm_le {n : ℕ} (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n)) (N₀ : ℝ)
    (hCassels : ∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i)
    (hMin : (∏ i : Fin n, Λ.successiveMin i) ≤ N₀ * Λ.covol) :
    (∏ p : Fin n, eucNorm (b p)) ≤ (n : ℝ) ^ n * N₀ * Λ.covol := by
  have h1 : (∏ p : Fin n, eucNorm (b p))
      ≤ ∏ p : Fin n, (((p : ℕ) + 1) * Λ.successiveMin p) := by
    exact Finset.prod_le_prod₀ (fun i _ => eucNorm_nonneg _) fun i _ => hCassels i
  have hfac : (∏ p : Fin n, ((p : ℕ) + 1 : ℝ)) ≤ (n : ℝ) ^ n := by
    have h2 : ∀ p : Fin n, ((p : ℕ) + 1 : ℝ) ≤ (n : ℝ) := by
      intro p
      have := p.isLt
      exact_mod_cast Nat.succ_le_of_lt this
    have h3 : (∏ p : Fin n, ((p : ℕ) + 1 : ℝ)) ≤ ∏ _p : Fin n, (n : ℝ) :=
      Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => h2 i
    simpa using h3
  have hprod : (∏ p : Fin n, Λ.successiveMin p) ≤ N₀ * Λ.covol := hMin
  have hnn : (0 : ℝ) ≤ ∏ p : Fin n, ((p : ℕ) + 1 : ℝ) := Finset.prod_nonneg fun i _ => by positivity
  calc (∏ p : Fin n, eucNorm (b p))
      ≤ ∏ p : Fin n, (((p : ℕ) + 1) * Λ.successiveMin p) := h1
    _ = (∏ p : Fin n, ((p : ℕ) + 1 : ℝ)) * ∏ p : Fin n, Λ.successiveMin p := by
        rw [Finset.prod_mul_distrib]
    _ ≤ (n : ℝ) ^ n * (N₀ * Λ.covol) := by
        refine mul_le_mul hfac hprod (Finset.prod_nonneg fun i _ => successiveMin_nonneg Λ i)
          (by positivity)
    _ = (n : ℝ) ^ n * N₀ * Λ.covol := by ring

/-- The Gram matrix of a family in `Space n`, with rows indexed by an arbitrary finite type. -/
def gramFun {ι : Type*} (b : ι → Space n) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ∑ k, b i k * b j k

theorem gramFun_apply {ι : Type*} (b : ι → Space n) (i j : ι) :
    gramFun b i j = ∑ k, b i k * b j k := rfl

/-- The Gram matrix of the lattice basis restricted to a finite set of indices is exactly the
`gram` of the statement layer. -/
theorem gram_eq_gramFun {n : ℕ} (b : Fin n → Space n) (I : Finset (Fin n)) :
    gram b I = gramFun (fun i : I => b (i : Fin n)) := rfl

/-- **Hadamard's inequality for Gram matrices**: the determinant of the Gram matrix of a finite
family of vectors is at most `(card)ǃ` times the product of the squared norms.  (The extra
factor `cardǃ`, compared to the sharp Hadamard inequality, is what the application can afford: the
constant is always allowed to depend on `n`.) -/
theorem det_gramFun_le {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → Space n) :
    (gramFun b).det ≤ (Fintype.card ι).factorial * ∏ i, (eucNorm (b i)) ^ 2 := by
  classical
  by_cases hzero : ∃ i, b i = 0
  · -- a zero vector makes the family dependent: both sides are then nonnegative with the left
    -- side zero
    obtain ⟨i, hi⟩ := hzero
    have hdet0 : (gramFun b).det = 0 := by
      apply Matrix.det_eq_zero_of_row_eq_zero i
      intro j
      simp [gramFun_apply, hi]
    rw [hdet0]
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => by positivity)
  push_neg at hzero
  set d : ι → ℝ := fun i => eucNorm (b i) with hd
  have hdpos : ∀ i, 0 < d i := fun i => lt_of_le_of_ne (eucNorm_nonneg _) (Ne.symm (by
    intro h; exact hzero i (eucNorm_eq_zero_iff.mp h)))
  -- the correlation matrix
  set C : Matrix ι ι ℝ := Matrix.of fun i j => (∑ k, b i k * b j k) / (d i * d j) with hC
  have hCentry : ∀ i j, |C i j| ≤ 1 := by
    intro i j
    have h : C i j = (∑ k, b i k * b j k) / (d i * d j) := rfl
    rw [h, abs_div, abs_of_pos (mul_pos (hdpos i) (hdpos j)),
      div_le_one (mul_pos (hdpos i) (hdpos j))]
    calc |∑ k, b i k * b j k| ≤ eucNorm (b i) * eucNorm (b j) := abs_dotProduct_le _ _
      _ = d i * d j := by rw [hd]
  have hfac : gramFun b = Matrix.diagonal d * C * Matrix.diagonal d := by
    ext i j
    have hi := (hdpos i).ne'
    have hj := (hdpos j).ne'
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    set S := ∑ k, b i k * b j k with hS
    show S = d i * (S / (d i * d j)) * d j
    field_simp
  have hdet' : (gramFun b).det = (∏ i, d i) * (∏ i, d i) * C.det := by
    rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    ring
  have hCd : |C.det| ≤ (Fintype.card ι).factorial := by
    have := Matrix.det_le (abv := AbsoluteValue.abs) (A := C) (x := (1 : ℝ))
      (by intro i j; simpa using hCentry i j)
    simpa using this
  rw [hdet']
  have h1 : C.det ≤ (Fintype.card ι).factorial := le_trans (le_abs_self _) hCd
  have h2 : (0 : ℝ) ≤ ∏ i, d i := Finset.prod_nonneg fun i _ => (hdpos i).le
  have h3 : (∏ i, (eucNorm (b i)) ^ 2) = (∏ i, d i) * (∏ i, d i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [hd]; ring
  rw [h3]
  calc (∏ i, d i) * (∏ i, d i) * C.det
      ≤ (∏ i, d i) * (∏ i, d i) * (Fintype.card ι).factorial :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg h2 h2)
    _ = (Fintype.card ι).factorial * ((∏ i, d i) * ∏ i, d i) := by ring


/-! ## Boundedness of the projection volumes (the definition of `V'`) -/

theorem eucNorm_projCoeff_le {n j : ℕ} (e : Fin j → Space n) (he : OrthonormalSystem j n e)
    (x : Space n) : eucNorm (projCoeff e x) ≤ Real.sqrt j * eucNorm x := by
  have h1 : ∀ k, |projCoeff e x k| ≤ eucNorm x := by
    intro k
    have h := abs_dotProduct_le (e k) x
    have hk : eucNorm (e k) = 1 := by
      have hkk : ∑ i, (e k i) ^ 2 = 1 := by simpa [sq] using he k k
      rw [eucNorm, hkk, Real.sqrt_one]
    rwa [hk, one_mul] at h
  calc eucNorm (projCoeff e x) = Real.sqrt (∑ k, (projCoeff e x k) ^ 2) := rfl
    _ ≤ Real.sqrt (∑ _k : Fin j, (eucNorm x) ^ 2) := by
        apply Real.sqrt_le_sqrt
        exact Finset.sum_le_sum fun k _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h1 k) 2
    _ = Real.sqrt j * eucNorm x := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (eucNorm_nonneg x)]

/-- The volume of the cube `[-B,B]^j` is `(2B)^j`. -/
theorem volume_pi_Icc_eq {j : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    volume (Set.pi Set.univ (fun _ : Fin j => Set.Icc (-B) B)) = ENNReal.ofReal ((2 * B) ^ j) := by
  rw [MeasureTheory.volume_pi_pi]
  have h1 : ∀ _ : Fin j, volume (Set.Icc (-B) B) = ENNReal.ofReal (2 * B) := by
    intro _
    rw [Real.volume_Icc]
    congr 1
    ring
  rw [Finset.prod_congr rfl (fun i _ => h1 i), Finset.prod_const, Finset.card_fin,
    ← ENNReal.ofReal_pow (show (0:ℝ) ≤ 2 * B by linarith)]

theorem volume_real_pi_Icc {j : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    volume.real (Set.pi Set.univ (fun _ : Fin j => Set.Icc (-B) B)) = (2 * B) ^ j := by
  rw [MeasureTheory.Measure.real, volume_pi_Icc_eq hB, ENNReal.toReal_ofReal (by positivity)]

/-- The projection volumes of a compact set are bounded above, so that the supremum defining
`V'` is the supremum of a bounded set. -/
theorem bddAbove_volume_projCoeff {n j : ℕ} (D : Set (Space n)) (hD : IsCompact D) :
    BddAbove {t : ℝ | ∃ e : Fin j → Space n, OrthonormalSystem j n e ∧
      t = volume.real (projCoeff e '' D)} := by
  obtain ⟨R, hRpos, hR⟩ := hD.isBounded.exists_pos_norm_le
  have hbound : ∀ x ∈ D, eucNorm x ≤ Real.sqrt n * R := by
    intro x hx
    calc eucNorm x = Real.sqrt (∑ i, (x i) ^ 2) := rfl
      _ ≤ Real.sqrt (∑ _i : Fin n, R ^ 2) := by
          apply Real.sqrt_le_sqrt
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (le_trans (by simpa using norm_le_pi_norm x i) (hR x hx)) 2
      _ = Real.sqrt n * R := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hRpos.le]
  refine ⟨(2 * (Real.sqrt j * (Real.sqrt n * R)) + 1) ^ j, ?_⟩
  rintro t ⟨e, he, rfl⟩
  set B := Real.sqrt j * (Real.sqrt n * R) with hBdef
  have hB : 0 ≤ B := by positivity
  have hsub : projCoeff e '' D ⊆ Set.pi Set.univ (fun _ : Fin j => Set.Icc (-B) B) := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
    intro k
    have h1 := eucNorm_projCoeff_le e he x
    have h2 : |projCoeff e x k| ≤ eucNorm (projCoeff e x) := by
      rw [← Real.sqrt_sq_eq_abs, eucNorm]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => (projCoeff e x i) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ k))
    have h3 : eucNorm x ≤ Real.sqrt n * R := hbound x hx
    have h4 : eucNorm (projCoeff e x) ≤ B := by
      rw [hBdef]
      calc eucNorm (projCoeff e x) ≤ Real.sqrt j * eucNorm x := h1
        _ ≤ Real.sqrt j * (Real.sqrt n * R) := by gcongr
    rw [abs_le] at h2
    exact ⟨le_trans (by linarith [h4]) h2.1, le_trans h2.2 h4⟩
  calc volume.real (projCoeff e '' D)
      ≤ volume.real (Set.pi Set.univ (fun _ : Fin j => Set.Icc (-B) B)) :=
        MeasureTheory.measureReal_mono hsub (by
          rw [volume_pi_Icc_eq hB]; exact ENNReal.ofReal_ne_top)
    _ = (2 * B) ^ j := volume_real_pi_Icc hB
    _ ≤ (2 * B + 1) ^ j := by
        apply pow_le_pow_left₀ (by positivity)
        linarith

/-- Every projection volume of `D` is at most `V'_j(D)`: this is where the supremum in the
definition of `V'` (`Definition 2.3`) is used, and it is why the boundedness of the projection
volumes of a compact set (`bddAbove_volume_projCoeff`) is needed. -/
theorem volume_real_projCoeff_le_V' {n j : ℕ} (hj : 0 < j) (D : Set (Space n))
    (hD : IsCompact D) (e : Fin j → Space n) (he : OrthonormalSystem j n e) :
    volume.real (projCoeff e '' D) ≤ V' n D j := by
  rw [V', if_neg (by omega : j ≠ 0)]
  exact le_csSup (bddAbove_volume_projCoeff D hD) ⟨e, he, rfl⟩


/-! ## Lemma 2.4

The proof of Lemma 2.4 is the following chain:

* `volDI b D I = √(det (gram b I)) · vol(D_I)` is the `j`-volume of the projection `D_I`;
* Hadamard's inequality (`abs_det_le_sqrt_factorial_mul_prod_eucNorm_row`) gives
  `√(det (gram b I)) ≤ √(n!) · ∏_{i ∈ I} ‖b i‖`;
* the **projection-volume identity** `det(A Aᵀ) · det (gram b Iᶜ) = (det Λ)²`, where
  `A_{k i} = ⟨e_k, b_i⟩` is the matrix of an orthonormal basis `e` of `(Σ_{Iᶜ})^⊥` (the columns
  of `b` with index outside `I`), together with `det (gram b Iᶜ) ≤ (n!) · ∏_{q ∉ I} ‖b q‖²`
  (`det_gramFun_le`) gives `|det A| ≥ det Λ / (√(n!) ∏_{q ∉ I} ‖b q‖)`;
* the change-of-variables formula for the linear map `Φ(t) = A t` gives
  `vol(D_I) ≤ V'_j(D) / |det A|`, i.e. `volDI b D I ≤ n! (∏_p ‖b p‖ / det Λ) V'_j(D)`;
* Cassels' bound and Minkowski's second theorem (`prod_eucNorm_le`) give
  `∏_p ‖b p‖ ≤ n^n N₀ det Λ`, so that `c = n! · n^n · N₀` works.

The two geometric steps (the existence of the orthonormal basis of `(Σ_{Iᶜ})^⊥` together with
the projection-volume identity, and the resulting change-of-variables inequality) are the
contents of the hypothesis `hdist` of the auxiliary `lemma_2_4_proof_hdist` below.  Both are
proved in this file — G2 is `det_mul_det_gram_compl`, the change of variables is G3
`abs_det_mul_volume_real_coordProjection_le`, and `volDI_le_projCoeffF` combines them with
Cassels' bound and Minkowski's second theorem — so the main theorem `lemma_2_4_proof` no longer
has that hypothesis.  The remaining piece for the main theorem is
`volume_real_projCoeffF_eVec_le_V'`: the `I`-indexed projection volume is at most `V'_j(D)`. -/

/-- **Lemma 2.4** (Barroero–Widmer), with the geometric input `hdist` isolated.

`hMin` is Minkowski's second theorem for `Λ` (`N₀ = 2^n/B_n`); `hdist` is the change-of-variables
step `Vol_j(D_I) ≤ (∏_p ‖b_p‖ / det Λ) · Vol_j(P_W D)` for an orthonormal basis `e` of
`(Σ_{Iᶜ})^⊥`.  This is the historical reduction; `hdist` is now *derived*
(`volDI_le_projCoeffF`), so `lemma_2_4_proof` below has no such hypothesis. -/
theorem lemma_2_4_proof_hdist {n : ℕ} (j : ℕ) (hj : 1 ≤ j) (hjn : j < n)
    (N₀ : ℝ) (hN₀ : 0 < N₀)
    (hMin : ∀ (Λ : Lattice n), (∏ i : Fin n, Λ.successiveMin i) ≤ N₀ * Λ.covol)
    (hdist : ∀ (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n))
      (hΛ : Λ.toSubmodule = Submodule.span ℤ (Set.range b))
      (hCassels : ∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i)
      (D : Set (Space n)), ∀ (I : Finset (Fin n)), I.card = j →
      ∃ e : Fin j → Space n, OrthonormalSystem j n e ∧
        volDI b D I ≤ ((n.factorial : ℝ) * (n : ℝ) ^ n * N₀) * volume.real (projCoeff e '' D))
    :
    ∃ c : ℝ, 0 < c ∧ ∀ (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n)),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) →
      (∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i) →
      ∀ (D : Set (Space n)), IsCompact D → ∀ I : Finset (Fin n), I.card = j →
        volDI b D I ≤ c * V' n D j := by
  classical
  refine ⟨(n.factorial : ℝ) * (n : ℝ) ^ n * N₀, ?_, ?_⟩
  · have hn : (0 : ℝ) < (n : ℝ) := by
      have : 0 < n := by omega
      exact_mod_cast this
    have h1 : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have h2 : (0 : ℝ) < (n : ℝ) ^ n := pow_pos hn n
    have h3 : (0 : ℝ) < N₀ := hN₀
    positivity
  intro Λ b hΛ hCassels D hD I hI
  obtain ⟨e, he, hle⟩ := hdist Λ b hΛ hCassels D I hI
  have hVle : volume.real (projCoeff e '' D) ≤ V' n D j :=
    volume_real_projCoeff_le_V' (by omega) D hD e he
  have hc0 : (0 : ℝ) ≤ (n.factorial : ℝ) * (n : ℝ) ^ n * N₀ := by
    refine mul_nonneg (mul_nonneg (by positivity) ?_) hN₀.le
    have hn : (0 : ℝ) < (n : ℝ) := by
      have : 0 < n := by omega
      exact_mod_cast this
    exact (pow_pos hn n).le
  calc volDI b D I ≤ ((n.factorial : ℝ) * (n : ℝ) ^ n * N₀) * volume.real (projCoeff e '' D) :=
        hle
    _ ≤ ((n.factorial : ℝ) * (n : ℝ) ^ n * N₀) * V' n D j := by
        exact mul_le_mul_of_nonneg_left hVle hc0


/-! ## The orthonormal systems of §2 and the change-of-variables step (G3) -/

abbrev ES (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The identity `ℝⁿ → ℝⁿ` as a linear equivalence to the Euclidean space. -/
def toEL (n : ℕ) : Space n →ₗ[ℝ] ES n :=
  (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap

theorem toEL_apply {n : ℕ} (x : Space n) : toEL n x = WithLp.toLp 2 x := rfl

theorem toEL_injective (n : ℕ) : Function.Injective (toEL n) := fun x y h => by
  simpa [toEL_apply] using h

theorem inner_toEL {n : ℕ} (x y : Space n) :
    inner ℝ (toEL n x) (toEL n y) = ∑ i, x i * y i := by
  simp [toEL_apply, PiLp.inner_apply, mul_comm]

theorem inner_ES {n : ℕ} (x y : ES n) : inner ℝ x y = ∑ l, x l * y l := by
  simp [PiLp.inner_apply, mul_comm]

theorem norm_toEL {n : ℕ} (x : Space n) : ‖toEL n x‖ = eucNorm x := by
  rw [eucNorm, EuclideanSpace.norm_eq]
  simp [toEL_apply]

/-- Linear independence is preserved by `toEL`. -/
theorem linearIndependent_toEL {n : ℕ} {ι : Type*} {v : ι → Space n}
    (hv : LinearIndependent ℝ v) : LinearIndependent ℝ (fun i => toEL n (v i)) := by
  exact hv.map' (toEL n) (LinearMap.ker_eq_bot.mpr (toEL_injective n))

/-- `Σ_{Iᶜ}`: the span of the basis vectors `b q` with `q ∉ I`, in the Euclidean space. -/
def sigmaCompl {n : ℕ} (b : Fin n → Space n) (I : Finset (Fin n)) : Submodule ℝ (ES n) :=
  Submodule.span ℝ (Set.range (fun q : (Iᶜ : Finset (Fin n)) => toEL n (b (q : Fin n))))

variable {n : ℕ} {b : Fin n → Space n} {I : Finset (Fin n)}

theorem linearIndependent_sigmaCompl (hb : LinearIndependent ℝ b) :
    LinearIndependent ℝ (fun q : (Iᶜ : Finset (Fin n)) => toEL n (b (q : Fin n))) :=
  linearIndependent_toEL (v := fun q : (Iᶜ : Finset (Fin n)) => b (q : Fin n))
    (hb.comp _ Subtype.coe_injective)

theorem finrank_sigmaCompl (hb : LinearIndependent ℝ b) :
    finrank ℝ (sigmaCompl b I) = (Iᶜ : Finset (Fin n)).card := by
  rw [sigmaCompl, finrank_span_eq_card (linearIndependent_sigmaCompl (I := I) hb),
    Fintype.card_coe]

/-- An orthonormal basis of `Σ_{Iᶜ}`, indexed by `Iᶜ`. -/
def onbCompl (hb : LinearIndependent ℝ b) :
    OrthonormalBasis (Iᶜ : Finset (Fin n)) ℝ (sigmaCompl b I) :=
  (stdOrthonormalBasis ℝ (sigmaCompl b I)).reindex
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe]
      exact (finrank_sigmaCompl (I := I) hb).symm)).symm

theorem finrank_orthogonal_sigmaCompl (hb : LinearIndependent ℝ b) {j : ℕ} (hI : I.card = j) :
    finrank ℝ (sigmaCompl b I)ᗮ = j := by
  have h1 : finrank ℝ (sigmaCompl b I) + finrank ℝ (sigmaCompl b I)ᗮ = finrank ℝ (ES n) :=
    Submodule.finrank_add_finrank_orthogonal _
  have h3 : finrank ℝ (ES n) = n := by simp [ES]
  rw [finrank_sigmaCompl (I := I) hb, h3] at h1
  have h2 : (Iᶜ : Finset (Fin n)).card = n - I.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have hle : I.card ≤ n := by
    have := Finset.card_le_univ I
    rwa [Fintype.card_fin] at this
  omega

section G3
variable {b : Fin n → Space n} {I : Finset (Fin n)}

/-- The projection of `D` onto `span(e)` in the coordinates of the orthonormal system `e`. -/
def projCoeffF (e : I → ES n) (D : Set (Space n)) : Set (I → ℝ) :=
  {y | ∃ z ∈ D, ∀ k : I, y k = ∑ l, (e k : Fin n → ℝ) l * z l}

theorem mulVecLin_apply' (A : Matrix I I ℝ) (t : I → ℝ) (k : I) :
    A.mulVecLin t k = ∑ i, A k i * t i := rfl

/-- **G3**: the coordinate map `t ↦ A t` sends `D_I` into the projection of `D`, and scales
`j`-volumes by `|det A|`. -/
theorem abs_det_mul_volume_real_coordProjection_le (e : I → ES n)
    (heorth : ∀ (k : I) (q : Fin n), q ∉ I → inner ℝ (e k) (toEL n (b q)) = 0)
    (D : Set (Space n)) (hfin : volume (projCoeffF e D) ≠ ⊤) :
    |(Matrix.of fun k i : I => inner ℝ (e k) (toEL n (b (i : Fin n)))).det| *
        volume.real (coordProjection b D I) ≤ volume.real (projCoeffF e D) := by
  classical
  set A : Matrix I I ℝ := Matrix.of fun k i : I => inner ℝ (e k) (toEL n (b (i : Fin n))) with hA
  set U : Set (I → ℝ) := coordProjection b D I with hU
  set Φ : (I → ℝ) →ₗ[ℝ] (I → ℝ) := A.mulVecLin with hΦ
  have hsub : Φ '' U ⊆ projCoeffF e D := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨s, hs⟩ := ht
    refine ⟨(∑ i : I, t i • b (i : Fin n)) + (∑ q : (Iᶜ : Finset (Fin n)), s q • b (q : Fin n)),
      hs, ?_⟩
    intro k
    set z : Space n := (∑ i : I, t i • b (i : Fin n)) +
      (∑ q : (Iᶜ : Finset (Fin n)), s q • b (q : Fin n)) with hz
    have hzE : toEL n z = (∑ i : I, t i • toEL n (b (i : Fin n))) +
        (∑ q : (Iᶜ : Finset (Fin n)), s q • toEL n (b (q : Fin n))) := by
      rw [hz, map_add, map_sum, map_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun i _ => by rw [map_smul]
    have hkey : inner ℝ (e k) (toEL n z)
        = ∑ i : I, inner ℝ (e k) (toEL n (b (i : Fin n))) * t i := by
      rw [hzE, inner_add_right, inner_sum, inner_sum]
      rw [Finset.sum_eq_zero (f := fun q : (Iᶜ : Finset (Fin n)) =>
        inner ℝ (e k) (s q • toEL n (b (q : Fin n)))) ?_, add_zero]
      · exact Finset.sum_congr rfl fun i _ => by
          rw [real_inner_smul_right]; ring
      · intro q _
        rw [real_inner_smul_right, heorth k (q : Fin n) (Finset.mem_compl.mp q.2), mul_zero]
    have step1 : (A.mulVecLin t) k
        = ∑ i : I, inner ℝ (e k) (toEL n (b (i : Fin n))) * t i := by
      simp only [mulVecLin_apply', hA, Matrix.of_apply]
    have step3 : inner ℝ (e k) (toEL n z) = ∑ l, (e k : Fin n → ℝ) l * z l := by
      rw [inner_ES]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [toEL_apply]
    rw [step1, ← hkey, step3]
  have hvol : volume.real (Φ '' U) = |A.det| * volume.real U := by
    have h := MeasureTheory.Measure.addHaar_image_linearMap (μ := volume) Φ U
    rw [MeasureTheory.Measure.real, h, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), hΦ, Matrix.det_mulVecLin]
    simp [MeasureTheory.Measure.real]
  calc |A.det| * volume.real U = volume.real (Φ '' U) := hvol.symm
    _ ≤ volume.real (projCoeffF e D) := MeasureTheory.measureReal_mono hsub hfin

end G3

/-- **G1**: an orthonormal basis of `(Σ_{Iᶜ})^⊥`, indexed by `I`. -/
def onbW (hb : LinearIndependent ℝ b) {j : ℕ} (hI : I.card = j) :
    OrthonormalBasis I ℝ (sigmaCompl b I)ᗮ :=
  (stdOrthonormalBasis ℝ (sigmaCompl b I)ᗮ).reindex
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe, hI]
      exact (finrank_orthogonal_sigmaCompl hb hI).symm)).symm



section G2

variable {b : Fin n → Space n} {I : Finset (Fin n)}

/-- The bijection `I ⊕ Iᶜ ≃ Fin n` given by the two coercions. -/
def sumEquiv (I : Finset (Fin n)) : I ⊕ (Iᶜ : Finset (Fin n)) ≃ Fin n :=
  Equiv.ofBijective (fun r => match r with
    | Sum.inl i => (i : Fin n)
    | Sum.inr q => (q : Fin n))
    (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, ?_⟩
      · rintro (i | q) (i' | q') h
        · simp only at h
          exact congrArg Sum.inl (Subtype.ext h)
        · simp only at h
          exact absurd (h ▸ i.2) (Finset.mem_compl.mp q'.2)
        · simp only at h
          exact absurd (h.symm ▸ i'.2) (Finset.mem_compl.mp q.2)
        · simp only at h
          exact congrArg Sum.inr (Subtype.ext h)
      · rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Finset.card_compl,
          Fintype.card_fin]
        have hle : I.card ≤ n := by
          have := Finset.card_le_univ I
          rwa [Fintype.card_fin] at this
        omega)

theorem sumEquiv_inl (I : Finset (Fin n)) (i : I) :
    sumEquiv I (Sum.inl i) = (i : Fin n) := rfl

theorem sumEquiv_inr (I : Finset (Fin n)) (q : (Iᶜ : Finset (Fin n))) :
    sumEquiv I (Sum.inr q) = (q : Fin n) := rfl

variable (e : I → ES n) (f : (Iᶜ : Finset (Fin n)) → ES n)

/-- The matrix whose rows are the orthonormal family `(e, f)`. -/
def matQ : Matrix (I ⊕ (Iᶜ : Finset (Fin n))) (Fin n) ℝ :=
  fun r l => match r with
    | Sum.inl k => (e k : Fin n → ℝ) l
    | Sum.inr q => (f q : Fin n → ℝ) l

theorem matQ_inl (k : I) (l : Fin n) : matQ e f (Sum.inl k) l = (e k : Fin n → ℝ) l := rfl

theorem matQ_inr (q : (Iᶜ : Finset (Fin n))) (l : Fin n) :
    matQ e f (Sum.inr q) l = (f q : Fin n → ℝ) l := rfl

/-- The matrix whose rows are the basis `b`, indexed as `I ⊕ Iᶜ`. -/
def matM (b : Fin n → Space n) (I : Finset (Fin n)) :
    Matrix (I ⊕ (Iᶜ : Finset (Fin n))) (Fin n) ℝ :=
  fun r l => b (sumEquiv I r) l

theorem matM_inl (i : I) (l : Fin n) : matM b I (Sum.inl i) l = b (i : Fin n) l := rfl

theorem matM_inr (q : (Iᶜ : Finset (Fin n))) (l : Fin n) :
    matM b I (Sum.inr q) l = b (q : Fin n) l := rfl

theorem matQ_mul_transpose (he : ∀ k k' : I, inner ℝ (e k) (e k') = if k = k' then 1 else 0)
    (hf : ∀ q q' : (Iᶜ : Finset (Fin n)), inner ℝ (f q) (f q') = if q = q' then 1 else 0)
    (hef : ∀ (k : I) (q : (Iᶜ : Finset (Fin n))), inner ℝ (e k) (f q) = 0) :
    matQ e f * (matQ e f).transpose = 1 := by
  ext r r'
  rw [Matrix.mul_apply, Matrix.one_apply]
  rcases r with k | q
  · rcases r' with k' | q'
    · simp only [Matrix.transpose_apply, matQ_inl]
      rw [← inner_ES, he k k']
      by_cases hkk : k = k' <;> simp [hkk]
    · simp only [Matrix.transpose_apply, matQ_inl, matQ_inr]
      rw [← inner_ES, hef k q']
      simp
  · rcases r' with k' | q'
    · simp only [Matrix.transpose_apply, matQ_inl, matQ_inr]
      rw [← inner_ES, real_inner_comm, hef k' q]
      simp
    · simp only [Matrix.transpose_apply, matQ_inr]
      rw [← inner_ES, hf q q']
      by_cases hqq : q = q' <;> simp [hqq]

end G2


section G2b

variable {b : Fin n → Space n} {I : Finset (Fin n)}
variable (e : I → ES n) (f : (Iᶜ : Finset (Fin n)) → ES n)

theorem inner_toEL_right {n : ℕ} (x : ES n) (y : Space n) :
    inner ℝ x (toEL n y) = ∑ l, x l * y l := by
  rw [inner_ES]
  exact Finset.sum_congr rfl fun l _ => by simp [toEL_apply]

/-- The `(I, I)` block of the coordinate matrix. -/
def matA (b : Fin n → Space n) (I : Finset (Fin n)) (e : I → ES n) : Matrix I I ℝ :=
  Matrix.of fun (k : I) (i : I) => inner ℝ (e k) (toEL n (b (i : Fin n)))

/-- The `(Iᶜ, Iᶜ)` block of the coordinate matrix. -/
def matD (b : Fin n → Space n) (I : Finset (Fin n)) (f : (Iᶜ : Finset (Fin n)) → ES n) :
    Matrix (Iᶜ : Finset (Fin n)) (Iᶜ : Finset (Fin n)) ℝ :=
  Matrix.of fun (p : (Iᶜ : Finset (Fin n))) (q : (Iᶜ : Finset (Fin n))) =>
    inner ℝ (f p) (toEL n (b (q : Fin n)))

/-- The `(Iᶜ, I)` block of the coordinate matrix. -/
def matC (b : Fin n → Space n) (I : Finset (Fin n)) (f : (Iᶜ : Finset (Fin n)) → ES n) :
    Matrix (Iᶜ : Finset (Fin n)) I ℝ :=
  Matrix.of fun (p : (Iᶜ : Finset (Fin n))) (i : I) => inner ℝ (f p) (toEL n (b (i : Fin n)))

theorem matQ_matM_eq (heorth : ∀ (k : I) (q : Fin n), q ∉ I → inner ℝ (e k) (toEL n (b q)) = 0) :
    matQ e f * (matM b I).transpose
      = Matrix.fromBlocks (matA b I e) 0 (matC b I f) (matD b I f) := by
  ext r s
  rcases r with k | p
  · rcases s with i | q
    · rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply, matQ_inl, matM_inl, matA, Matrix.of_apply]
      exact (inner_toEL_right (e k) (b (i : Fin n))).symm
    · rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply, matQ_inl, matM_inr]
      rw [← inner_toEL_right, heorth k (q : Fin n) (Finset.mem_compl.mp q.2)]
      rfl
  · rcases s with i | q
    · rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply, matQ_inr, matM_inl, matC, Matrix.of_apply]
      exact (inner_toEL_right (f p) (b (i : Fin n))).symm
    · rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply, matQ_inr, matM_inr, matD, Matrix.of_apply]
      exact (inner_toEL_right (f p) (b (q : Fin n))).symm

theorem matD_transpose_mul
    (hpars : ∀ x y : ES n, x ∈ sigmaCompl b I → y ∈ sigmaCompl b I →
      ∑ q : (Iᶜ : Finset (Fin n)), inner ℝ (f q) x * inner ℝ (f q) y = inner ℝ x y) :
    (matD b I f).transpose * (matD b I f) = gram b (Iᶜ) := by
  ext p q
  have hp : toEL n (b (p : Fin n)) ∈ sigmaCompl b I := Submodule.subset_span ⟨p, rfl⟩
  have hq : toEL n (b (q : Fin n)) ∈ sigmaCompl b I := Submodule.subset_span ⟨q, rfl⟩
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, matD, Matrix.of_apply]
  rw [hpars _ _ hp hq]
  rw [gram, inner_toEL]
  rfl

end G2b


section G2c

variable {b : Fin n → Space n} {I : Finset (Fin n)}
variable (e : I → ES n) (f : (Iᶜ : Finset (Fin n)) → ES n)

theorem matM_reindex :
    Matrix.reindex (sumEquiv I) (Equiv.refl (Fin n)) (matM b I) = Matrix.of b := by
  ext r l
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  simp only [Equiv.refl_symm, Equiv.coe_refl, id_eq, matM]
  rw [Equiv.apply_symm_apply]
  rfl

theorem matQ_reindex_mul_transpose_eq
    (he : ∀ k k' : I, inner ℝ (e k) (e k') = if k = k' then 1 else 0)
    (hf : ∀ q q' : (Iᶜ : Finset (Fin n)), inner ℝ (f q) (f q') = if q = q' then 1 else 0)
    (hef : ∀ (k : I) (q : (Iᶜ : Finset (Fin n))), inner ℝ (e k) (f q) = 0) :
    (Matrix.reindex (sumEquiv I) (Equiv.refl (Fin n)) (matQ e f)) *
        (Matrix.reindex (sumEquiv I) (Equiv.refl (Fin n)) (matQ e f)).transpose = 1 := by
  ext r s
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.refl_symm, Equiv.coe_refl, id_eq]
  have h2 : (matQ e f * (matQ e f).transpose) ((sumEquiv I).symm r) ((sumEquiv I).symm s)
      = ∑ l, matQ e f ((sumEquiv I).symm r) l * matQ e f ((sumEquiv I).symm s) l := by
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
  rw [← h2, matQ_mul_transpose e f he hf hef, Matrix.one_apply]
  by_cases hrs : r = s
  · subst hrs; simp
  · rw [if_neg hrs, if_neg (fun h => hrs ((sumEquiv I).symm.injective h))]

/-- **The projection-volume identity (G2)**: for an orthonormal system `e` orthogonal to
`Σ_{Iᶜ}` and an orthonormal basis `f` of `Σ_{Iᶜ}`,
`det (A Aᵀ) · det (gram b Iᶜ) = (det Λ)²`, where `A_{k i} = ⟨e_k, b_i⟩`. -/
theorem det_mul_det_gram_compl
    (he : ∀ k k' : I, inner ℝ (e k) (e k') = if k = k' then 1 else 0)
    (hf : ∀ q q' : (Iᶜ : Finset (Fin n)), inner ℝ (f q) (f q') = if q = q' then 1 else 0)
    (hef : ∀ (k : I) (q : (Iᶜ : Finset (Fin n))), inner ℝ (e k) (f q) = 0)
    (heorth : ∀ (k : I) (q : Fin n), q ∉ I → inner ℝ (e k) (toEL n (b q)) = 0)
    (hpars : ∀ x y : ES n, x ∈ sigmaCompl b I → y ∈ sigmaCompl b I →
      ∑ q : (Iᶜ : Finset (Fin n)), inner ℝ (f q) x * inner ℝ (f q) y = inner ℝ x y) :
    (Matrix.of (fun k i : I => inner ℝ (e k) (toEL n (b (i : Fin n)))) *
        (Matrix.of (fun k i : I => inner ℝ (e k) (toEL n (b (i : Fin n))))).transpose).det *
      (gram b Iᶜ).det = ((Matrix.of b).det) ^ 2 := by
  classical
  have hblock := matQ_matM_eq (e := e) (f := f) (b := b) (I := I) heorth
  -- determinant of the coordinate matrix is `det A * det D`
  have hdetN : (matQ e f * (matM b I).transpose).det
      = (matA b I e).det * (matD b I f).det := by
    rw [hblock, Matrix.det_fromBlocks_zero₁₂]
  -- its square is `(det Λ)²`
  have hNsq : ((matQ e f * (matM b I).transpose).det) ^ 2 = ((Matrix.of b).det) ^ 2 := by
    have h1 : (matQ e f * (matM b I).transpose).det
        = (Matrix.reindex (sumEquiv I) (Equiv.refl (Fin n)) (matQ e f)).det *
          (Matrix.reindex (sumEquiv I) (Equiv.refl (Fin n)) (matM b I)).det := by
      have hmat : Matrix.reindex (sumEquiv I) (sumEquiv I) (matQ e f * (matM b I).transpose)
          = (Matrix.reindex (sumEquiv I) (Equiv.refl (Fin n)) (matQ e f)) *
            (Matrix.reindex (sumEquiv I) (Equiv.refl (Fin n)) (matM b I)).transpose := by
        ext r s
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Equiv.refl_symm, Equiv.coe_refl, id_eq]
      rw [← Matrix.det_reindex_self (sumEquiv I) (matQ e f * (matM b I).transpose), hmat,
        Matrix.det_mul, Matrix.det_transpose]
    have hW : (Matrix.reindex (sumEquiv I) (Equiv.refl (Fin n)) (matQ e f)).det *
        (Matrix.reindex (sumEquiv I) (Equiv.refl (Fin n)) (matQ e f)).det = 1 := by
      calc (Matrix.reindex (sumEquiv I) (Equiv.refl (Fin n)) (matQ e f)).det *
            (Matrix.reindex (sumEquiv I) (Equiv.refl (Fin n)) (matQ e f)).det
          = ((Matrix.reindex (sumEquiv I) (Equiv.refl (Fin n)) (matQ e f)) *
              (Matrix.reindex (sumEquiv I) (Equiv.refl (Fin n)) (matQ e f)).transpose).det := by
            rw [Matrix.det_mul, Matrix.det_transpose]
        _ = 1 := by rw [matQ_reindex_mul_transpose_eq e f he hf hef, Matrix.det_one]
    rw [h1, matM_reindex]
    calc ((Matrix.reindex (sumEquiv I) (Equiv.refl (Fin n)) (matQ e f)).det * (Matrix.of b).det) ^ 2
        = ((Matrix.reindex (sumEquiv I) (Equiv.refl (Fin n)) (matQ e f)).det *
            (Matrix.reindex (sumEquiv I) (Equiv.refl (Fin n)) (matQ e f)).det) *
          ((Matrix.of b).det * (Matrix.of b).det) := by ring
      _ = ((Matrix.of b).det) ^ 2 := by rw [hW, one_mul]; ring
  -- `det (gram b Iᶜ) = (det D)²`
  have hDdet : (gram b Iᶜ).det = (matD b I f).det * (matD b I f).det := by
    rw [← matD_transpose_mul (b := b) (I := I) (f := f) hpars, Matrix.det_mul,
      Matrix.det_transpose]
  have hAdet :
      (Matrix.of (fun k i : I => inner ℝ (e k) (toEL n (b (i : Fin n)))) *
          (Matrix.of (fun k i : I => inner ℝ (e k) (toEL n (b (i : Fin n))))).transpose).det
        = (matA b I e).det * (matA b I e).det := by
    rw [Matrix.det_mul, Matrix.det_transpose]
    rfl
  rw [hAdet, hDdet]
  calc (matA b I e).det * (matA b I e).det * ((matD b I f).det * (matD b I f).det)
      = ((matA b I e).det * (matD b I f).det) ^ 2 := by ring
    _ = ((matQ e f * (matM b I).transpose).det) ^ 2 := by rw [hdetN]
    _ = ((Matrix.of b).det) ^ 2 := hNsq

end G2c


section G1b

variable {b : Fin n → Space n} {I : Finset (Fin n)}

/-- The underlying function space element of a Euclidean vector. -/
def ofE {n : ℕ} (x : ES n) : Space n := WithLp.ofLp x

theorem ofE_apply {n : ℕ} (x : ES n) (l : Fin n) : ofE x l = x l := rfl

theorem ofE_toEL {n : ℕ} (x : Space n) : ofE (toEL n x) = x := rfl

/-- The orthonormal basis of `Σ_{Iᶜ}`, as vectors of `ℝⁿ`. -/
def fVec (hb : LinearIndependent ℝ b) (q : (Iᶜ : Finset (Fin n))) : ES n :=
  ((onbCompl (b := b) (I := I) hb q : sigmaCompl b I) : ES n)

theorem fVec_inner (hb : LinearIndependent ℝ b) (q q' : (Iᶜ : Finset (Fin n))) :
    inner ℝ (fVec (b := b) (I := I) hb q) (fVec (b := b) (I := I) hb q')
      = if q = q' then 1 else 0 := by
  have h := (onbCompl (b := b) (I := I) hb).orthonormal
  rw [orthonormal_iff_ite] at h
  show inner ℝ ((onbCompl (b := b) (I := I) hb q : sigmaCompl b I) : ES n)
    ((onbCompl (b := b) (I := I) hb q' : sigmaCompl b I) : ES n) = _
  rw [← Submodule.coe_inner]
  exact h q q'

theorem fVec_pars (hb : LinearIndependent ℝ b) (x y : ES n)
    (hx : x ∈ sigmaCompl b I) (hy : y ∈ sigmaCompl b I) :
    ∑ q : (Iᶜ : Finset (Fin n)), inner ℝ (fVec (b := b) (I := I) hb q) x *
      inner ℝ (fVec (b := b) (I := I) hb q) y = inner ℝ x y := by
  have hkey : ∀ q : (Iᶜ : Finset (Fin n)),
      inner ℝ (fVec (b := b) (I := I) hb q) x * inner ℝ (fVec (b := b) (I := I) hb q) y
      = inner ℝ (⟨x, hx⟩ : sigmaCompl b I) (onbCompl (b := b) (I := I) hb q) *
        inner ℝ (onbCompl (b := b) (I := I) hb q) (⟨y, hy⟩ : sigmaCompl b I) := by
    intro q
    have h1 : inner ℝ (⟨x, hx⟩ : sigmaCompl b I) (onbCompl (b := b) (I := I) hb q)
        = inner ℝ (fVec (b := b) (I := I) hb q) x := by
      rw [Submodule.coe_inner, real_inner_comm]
      rfl
    have h2 : inner ℝ (onbCompl (b := b) (I := I) hb q) (⟨y, hy⟩ : sigmaCompl b I)
        = inner ℝ (fVec (b := b) (I := I) hb q) y := by
      rw [Submodule.coe_inner]
      rfl
    rw [h1, h2]
  rw [Finset.sum_congr rfl fun q _ => hkey q]
  exact OrthonormalBasis.sum_inner_mul_inner (onbCompl (b := b) (I := I) hb)
    (⟨x, hx⟩ : sigmaCompl b I) (⟨y, hy⟩ : sigmaCompl b I)

theorem fVec_mem (hb : LinearIndependent ℝ b) (q : (Iᶜ : Finset (Fin n))) :
    fVec (b := b) (I := I) hb q ∈ sigmaCompl b I := (onbCompl (b := b) (I := I) hb q).2

/-- The orthonormal basis of `(Σ_{Iᶜ})^⊥`, as vectors of `ℝⁿ`. -/
def eVec (hb : LinearIndependent ℝ b) {j : ℕ} (hI : I.card = j) (k : I) : ES n :=
  ((onbW (b := b) (I := I) hb hI k : (sigmaCompl b I)ᗮ) : ES n)

theorem eVec_inner (hb : LinearIndependent ℝ b) {j : ℕ} (hI : I.card = j) (k k' : I) :
    inner ℝ (eVec (b := b) (I := I) hb hI k) (eVec (b := b) (I := I) hb hI k')
      = if k = k' then 1 else 0 := by
  have h := (onbW (b := b) (I := I) hb hI).orthonormal
  rw [orthonormal_iff_ite] at h
  show inner ℝ ((onbW (b := b) (I := I) hb hI k : (sigmaCompl b I)ᗮ) : ES n)
    ((onbW (b := b) (I := I) hb hI k' : (sigmaCompl b I)ᗮ) : ES n) = _
  rw [← Submodule.coe_inner]
  exact h k k'

theorem eVec_mem (hb : LinearIndependent ℝ b) {j : ℕ} (hI : I.card = j) (k : I) :
    eVec (b := b) (I := I) hb hI k ∈ (sigmaCompl b I)ᗮ := (onbW (b := b) (I := I) hb hI k).2

theorem eVec_orth_fVec (hb : LinearIndependent ℝ b) {j : ℕ} (hI : I.card = j) (k : I)
    (q : (Iᶜ : Finset (Fin n))) :
    inner ℝ (eVec (b := b) (I := I) hb hI k) (fVec (b := b) (I := I) hb q) = 0 := by
  have horth := (Submodule.mem_orthogonal (sigmaCompl b I) (eVec (b := b) (I := I) hb hI k)).mp
    (eVec_mem (b := b) (I := I) hb hI k)
  rw [real_inner_comm]
  exact horth _ (fVec_mem (b := b) (I := I) hb q)

theorem eVec_orth_b (hb : LinearIndependent ℝ b) {j : ℕ} (hI : I.card = j) (k : I)
    (q : Fin n) (hq : q ∉ I) :
    inner ℝ (eVec (b := b) (I := I) hb hI k) (toEL n (b q)) = 0 := by
  have hmem : toEL n (b q) ∈ sigmaCompl b I :=
    Submodule.subset_span ⟨⟨q, Finset.mem_compl.mpr hq⟩, rfl⟩
  have horth := (Submodule.mem_orthogonal (sigmaCompl b I) (eVec (b := b) (I := I) hb hI k)).mp
    (eVec_mem (b := b) (I := I) hb hI k)
  rw [real_inner_comm]
  exact horth _ hmem

end G1b





section Arith

variable {n : ℕ} {Λ : Lattice n} {b : Basis (Fin n) ℝ (Space n)}
variable {N₀ : ℝ}

theorem prod_coe_fin {I : Finset (Fin n)} (f : Fin n → ℝ) :
    (∏ i : I, f (i : Fin n)) = ∏ i ∈ I, f i := by
  rw [show (Finset.univ : Finset ↥I) = I.attach from Finset.univ_eq_attach I]
  exact Finset.prod_attach I (fun i => f i)

/-- Hadamard for a subfamily: `√(det (gram b I)) ≤ √(n!) ∏_{i ∈ I} ‖b i‖`. -/
theorem sqrt_det_gram_le {I : Finset (Fin n)} (b : Fin n → Space n) (hn : I.card ≤ n) :
    Real.sqrt (gram b I).det ≤ Real.sqrt (n.factorial : ℝ) * ∏ i ∈ I, eucNorm (b i) := by
  classical
  have hbase : (gram b I).det ≤ (I.card.factorial : ℝ) * ∏ i : I, (eucNorm (b (i : Fin n))) ^ 2 := by
    have h := det_gramFun_le (fun i : ↥I => b (i : Fin n))
    rw [gram_eq_gramFun]
    simpa using h
  have h1 : (gram b I).det ≤ (I.card.factorial : ℝ) * ∏ i ∈ I, (eucNorm (b i)) ^ 2 := by
    refine hbase.trans_eq ?_
    congr 1
    exact prod_coe_fin (fun p => (eucNorm (b p)) ^ 2)
  have hnn1 : (0:ℝ) ≤ ∏ i ∈ I, eucNorm (b i) :=
    Finset.prod_nonneg (fun i _ => eucNorm_nonneg _)
  have h3 : (0:ℝ) ≤ (I.card.factorial : ℝ) := by positivity
  have hpow : (∏ i ∈ I, (eucNorm (b i)) ^ 2) = (∏ i ∈ I, eucNorm (b i)) ^ 2 :=
    Finset.prod_pow I 2 _
  calc Real.sqrt (gram b I).det
      ≤ Real.sqrt ((I.card.factorial : ℝ) * ∏ i ∈ I, (eucNorm (b i)) ^ 2) :=
        Real.sqrt_le_sqrt h1
    _ = Real.sqrt (I.card.factorial : ℝ) * ∏ i ∈ I, eucNorm (b i) := by
        rw [Real.sqrt_mul h3, hpow, Real.sqrt_sq hnn1]
    _ ≤ Real.sqrt (n.factorial : ℝ) * ∏ i ∈ I, eucNorm (b i) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast Nat.factorial_le hn)) hnn1

/-- **The determinant bound** from the projection-volume identity and Hadamard. -/
theorem sqrt_det_le_of_G2 {I : Finset (Fin n)} (hn : I.card ≤ n) (A : Matrix I I ℝ)
    (hG2 : (A * A.transpose).det * (gram b Iᶜ).det = (Matrix.of b).det ^ 2)
    (hDpos : 0 < (gram b Iᶜ).det)
    (hM : |(Matrix.of b).det| = Λ.covol)
    (hprod : ∏ p : Fin n, eucNorm (b p) ≤ (n : ℝ) ^ n * N₀ * Λ.covol) :
    Real.sqrt (gram b I).det ≤ |A.det| * ((n.factorial : ℝ) * (n : ℝ) ^ n * N₀) := by
  classical
  have h1 := sqrt_det_gram_le (I := I) b hn
  have h2 := sqrt_det_gram_le (I := Iᶜ) b (by
    rw [Finset.card_compl, Fintype.card_fin]
    have := Finset.card_le_univ I
    rw [Fintype.card_fin] at this
    omega)
  have hsplit : (∏ i ∈ I, eucNorm (b i)) * (∏ i ∈ Iᶜ, eucNorm (b i)) = ∏ p : Fin n, eucNorm (b p) :=
    Finset.prod_mul_prod_compl I (fun p : Fin n => eucNorm (b p))
  have hnn1 : (0:ℝ) ≤ ∏ i ∈ I, eucNorm (b i) :=
    Finset.prod_nonneg (fun i _ => eucNorm_nonneg _)
  have hG2' : A.det ^ 2 * (gram b Iᶜ).det = (Matrix.of b).det ^ 2 := by
    rw [← hG2, Matrix.det_mul, Matrix.det_transpose, sq]
  have hsqrt : |A.det| * Real.sqrt (gram b Iᶜ).det = |(Matrix.of b).det| := by
    have h := congrArg Real.sqrt hG2'
    rw [Real.sqrt_mul (sq_nonneg A.det), Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs] at h
    exact h
  have hDsqrt : 0 < Real.sqrt (gram b Iᶜ).det := Real.sqrt_pos.mpr hDpos
  have hkey : Real.sqrt (gram b I).det * Real.sqrt (gram b Iᶜ).det
      ≤ (|A.det| * ((n.factorial : ℝ) * (n : ℝ) ^ n * N₀)) * Real.sqrt (gram b Iᶜ).det := by
    have hA : (0:ℝ) ≤ Real.sqrt (n.factorial : ℝ) * ∏ i ∈ I, eucNorm (b i) :=
      mul_nonneg (Real.sqrt_nonneg _) hnn1
    calc Real.sqrt (gram b I).det * Real.sqrt (gram b Iᶜ).det
        ≤ (Real.sqrt (n.factorial : ℝ) * ∏ i ∈ I, eucNorm (b i)) *
          (Real.sqrt (n.factorial : ℝ) * ∏ i ∈ Iᶜ, eucNorm (b i)) :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) hA
      _ = (n.factorial : ℝ) * ∏ p : Fin n, eucNorm (b p) := by
          rw [← hsplit]
          calc (Real.sqrt (n.factorial : ℝ) * ∏ i ∈ I, eucNorm (b i)) *
                (Real.sqrt (n.factorial : ℝ) * ∏ i ∈ Iᶜ, eucNorm (b i))
              = (Real.sqrt (n.factorial : ℝ) * Real.sqrt (n.factorial : ℝ)) *
                ((∏ i ∈ I, eucNorm (b i)) * ∏ i ∈ Iᶜ, eucNorm (b i)) := by ring
            _ = (n.factorial : ℝ) * ((∏ i ∈ I, eucNorm (b i)) *
                  ∏ i ∈ Iᶜ, eucNorm (b i)) := by
                rw [Real.mul_self_sqrt (Nat.cast_nonneg n.factorial)]
      _ ≤ (n.factorial : ℝ) * ((n : ℝ) ^ n * N₀ * Λ.covol) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = (|A.det| * ((n.factorial : ℝ) * (n : ℝ) ^ n * N₀)) * Real.sqrt (gram b Iᶜ).det := by
          rw [← hM, ← hsqrt]; ring
  exact le_of_mul_le_mul_right hkey hDsqrt

end Arith



section Fin

variable {b : Fin n → Space n} {I : Finset (Fin n)}

theorem volume_pi_Icc_fintype {ι : Type*} [Fintype ι] {B : ℝ} (hB : 0 ≤ B) :
    volume (Set.pi Set.univ (fun _ : ι => Set.Icc (-B) B))
      = ENNReal.ofReal ((2 * B) ^ Fintype.card ι) := by
  rw [MeasureTheory.volume_pi_pi]
  have h1 : ∀ _ : ι, volume (Set.Icc (-B) B) = ENNReal.ofReal (2 * B) := by
    intro _
    rw [Real.volume_Icc]
    congr 1
    ring
  rw [Finset.prod_congr rfl (fun i _ => h1 i), Finset.prod_const, Finset.card_univ,
    ← ENNReal.ofReal_pow (show (0:ℝ) ≤ 2 * B by linarith)]

/-- The coordinate projection of a compact set has finite volume. -/
theorem volume_projCoeffF_ne_top (e : I → ES n)
    (he : ∀ k k' : I, inner ℝ (e k) (e k') = if k = k' then 1 else 0)
    (D : Set (Space n)) (hD : IsCompact D) : volume (projCoeffF e D) ≠ ⊤ := by
  classical
  obtain ⟨R, hRpos, hR⟩ := hD.isBounded.exists_pos_norm_le
  set B : ℝ := Real.sqrt n * R with hBdef
  have hB : 0 ≤ B := by positivity
  have hk : ∀ k : I, ‖e k‖ = 1 := by
    intro k
    have h := he k k
    rw [if_pos rfl, real_inner_self_eq_norm_mul_norm] at h
    nlinarith [norm_nonneg (e k)]
  have hsub : projCoeffF e D ⊆ Set.pi Set.univ (fun _ : I => Set.Icc (-B) B) := by
    intro y hy
    obtain ⟨z, hz, hyz⟩ := hy
    have hzk : eucNorm z ≤ Real.sqrt n * R := by
      calc eucNorm z = Real.sqrt (∑ i, (z i) ^ 2) := rfl
        _ ≤ Real.sqrt (∑ _i : Fin n, R ^ 2) := by
            apply Real.sqrt_le_sqrt
            refine Finset.sum_le_sum fun i _ => ?_
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (le_trans (by simpa using norm_le_pi_norm z i) (hR z hz)) 2
        _ = Real.sqrt n * R := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hRpos.le]
    have hbound : ∀ k : I, |∑ l, (e k : Fin n → ℝ) l * z l| ≤ B := by
      intro k
      rw [show (∑ l, (e k : Fin n → ℝ) l * z l) = inner ℝ (e k) (toEL n z) from by
        rw [inner_ES]; rfl]
      calc |inner ℝ (e k) (toEL n z)| ≤ ‖e k‖ * ‖toEL n z‖ := abs_real_inner_le_norm _ _
        _ = 1 * eucNorm z := by rw [hk k, norm_toEL]
        _ = eucNorm z := one_mul _
        _ ≤ Real.sqrt n * R := hzk
        _ = B := hBdef.symm
    rw [Set.mem_pi]
    intro k _
    rw [Set.mem_Icc, hyz k]
    exact abs_le.mp (hbound k)
  have hle : volume (projCoeffF e D) ≤ ENNReal.ofReal ((2 * B) ^ Fintype.card I) := by
    calc volume (projCoeffF e D) ≤ volume (Set.pi Set.univ (fun _ : I => Set.Icc (-B) B)) :=
          measure_mono hsub
      _ = ENNReal.ofReal ((2 * B) ^ Fintype.card I) := volume_pi_Icc_fintype hB
  exact ne_of_lt (lt_of_le_of_lt hle ENNReal.ofReal_lt_top)

end Fin


section Assembly

variable {n : ℕ} {Λ : Lattice n} {b : Basis (Fin n) ℝ (Space n)}

/-- **Lemma 2.4, reduced to `projCoeffF`**: the coordinate projection volume of a compact set is
bounded by `n! n^n N₀` times the volume of the orthogonal projection of `D` onto `(Σ_{Iᶜ})^⊥`. -/
theorem volDI_le_projCoeffF (hΛ : Λ.toSubmodule = Submodule.span ℤ (Set.range b))
    (hCassels : ∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i)
    {N₀ : ℝ} (hN₀ : 0 < N₀)
    (hMin : (∏ i : Fin n, Λ.successiveMin i) ≤ N₀ * Λ.covol)
    {j : ℕ} (hj : 1 ≤ j) (hjn : j < n) {I : Finset (Fin n)} (hI : I.card = j)
    {D : Set (Space n)} (hD : IsCompact D) :
    volDI b D I ≤ ((n.factorial : ℝ) * (n : ℝ) ^ n * N₀) *
      volume.real (projCoeffF (eVec (b := ⇑b) (I := I) b.linearIndependent hI) D) := by
  classical
  have hn : I.card ≤ n := by
    have := Finset.card_le_univ I
    rw [Fintype.card_fin] at this
    exact this
  -- the orthonormal basis of the orthogonal complement
  have he := eVec_inner (b := ⇑b) (I := I) b.linearIndependent hI
  have hef := eVec_orth_fVec (b := ⇑b) (I := I) b.linearIndependent hI
  have heorth := eVec_orth_b (b := ⇑b) (I := I) b.linearIndependent hI
  have hf := fVec_inner (b := ⇑b) (I := I) b.linearIndependent
  have hpars := fVec_pars (b := ⇑b) (I := I) b.linearIndependent
  -- finiteness of the projection volume
  have hfin := volume_projCoeffF_ne_top (e := eVec (b := ⇑b) (I := I) b.linearIndependent hI)
    (he := he) D hD
  -- G3
  have hG3 := abs_det_mul_volume_real_coordProjection_le (b := ⇑b) (I := I)
    (e := eVec (b := ⇑b) (I := I) b.linearIndependent hI) heorth D hfin
  -- G2
  have hG2 := det_mul_det_gram_compl (b := ⇑b) (I := I)
    (e := eVec (b := ⇑b) (I := I) b.linearIndependent hI)
    (f := fVec (b := ⇑b) (I := I) b.linearIndependent)
    he hf hef heorth hpars
  set A : Matrix I I ℝ := matA (⇑b) I (eVec (b := ⇑b) (I := I) b.linearIndependent hI) with hA
  -- the determinant of `gram b Iᶜ` is positive
  have hDD := matD_transpose_mul (b := ⇑b) (I := I)
    (f := fVec (b := ⇑b) (I := I) b.linearIndependent) hpars
  have hcovne : (Matrix.of (⇑b)).det ≠ 0 := by
    intro h0
    have hce := covol_eq_abs_det Λ b hΛ
    rw [h0, abs_zero] at hce
    exact absurd hce (ne_of_gt Λ.covol_pos)
  have hDpos : 0 < (gram (⇑b) Iᶜ).det := by
    have hsq : (gram (⇑b) Iᶜ).det = (matD (⇑b) I (fVec (b := ⇑b) (I := I) b.linearIndependent)).det ^ 2 := by
      rw [← hDD, Matrix.det_mul, Matrix.det_transpose]
      ring
    have hne : (gram (⇑b) Iᶜ).det ≠ 0 := by
      rintro h0
      apply hcovne
      have h := hG2
      rw [show (Matrix.of (fun k i : I => inner ℝ (eVec (b := ⇑b) (I := I) b.linearIndependent hI k)
        (toEL n (b (i : Fin n))))) = A from rfl] at h
      rw [h0, mul_zero] at h
      nlinarith [h]
    have hne' : (matD (⇑b) I (fVec (b := ⇑b) (I := I) b.linearIndependent)).det ≠ 0 := by
      intro h0
      exact hne (by rw [hsq, h0]; norm_num)
    rw [hsq, sq]
    exact mul_self_pos.mpr hne'
  -- the Hadamard/Cassels/Minkowski arithmetic
  have hprod := prod_eucNorm_le Λ b N₀ hCassels hMin
  have hsqrt := sqrt_det_le_of_G2 (I := I) (Λ := Λ) (b := b) hn A hG2 hDpos
    (covol_eq_abs_det Λ b hΛ).symm hprod
  -- conclude
  have hvolDI : volDI b D I = Real.sqrt (gram (⇑b) I).det * volume.real (coordProjection (⇑b) D I) := rfl
  have hvolU : 0 ≤ volume.real (coordProjection (⇑b) D I) :=
    ENNReal.toReal_nonneg
  have hG3' : |A.det| * volume.real (coordProjection (⇑b) D I)
      ≤ volume.real (projCoeffF (eVec (b := ⇑b) (I := I) b.linearIndependent hI) D) := by
    rw [hA]; exact hG3
  rw [hvolDI]
  calc Real.sqrt (gram (⇑b) I).det * volume.real (coordProjection (⇑b) D I)
      ≤ (|A.det| * ((n.factorial : ℝ) * (n : ℝ) ^ n * N₀)) * volume.real (coordProjection (⇑b) D I) :=
        mul_le_mul_of_nonneg_right hsqrt hvolU
    _ = ((n.factorial : ℝ) * (n : ℝ) ^ n * N₀) * (|A.det| * volume.real (coordProjection (⇑b) D I)) := by
        ring
    _ ≤ ((n.factorial : ℝ) * (n : ℝ) ^ n * N₀) *
          volume.real (projCoeffF (eVec (b := ⇑b) (I := I) b.linearIndependent hI) D) :=
        mul_le_mul_of_nonneg_left hG3' (by positivity)

end Assembly



section Reindex

theorem volume_real_reindex {ι ι' : Type*} [Fintype ι] [Fintype ι'] (σ : ι ≃ ι')
    (S : Set (ι' → ℝ)) (hS : MeasurableSet S) :
    volume.real ((fun y : ι' → ℝ => fun i : ι => y (σ i)) '' S) = volume.real S := by
  classical
  set π : (ι' → ℝ) → (ι → ℝ) := fun y i => y (σ i) with hπ
  set πinv : (ι → ℝ) → (ι' → ℝ) := fun x i' => x (σ.symm i') with hπinv
  have hfun : π = ⇑(Equiv.piCongrLeft (fun _ : ι => ℝ) (σ.symm : ι' ≃ ι)) := by
    funext y i
    show y (σ i) = (Equiv.piCongrLeft (fun _ : ι => ℝ) (σ.symm : ι' ≃ ι) y) i
    conv_rhs => rw [← Equiv.symm_apply_apply σ i]
    rw [Equiv.piCongrLeft_apply_apply]
  have hMP : MeasurePreserving π volume volume := by
    have h := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ)
      (σ.symm : ι' ≃ ι)
    exact hfun ▸ h
  have hfun' : πinv = ⇑(Equiv.piCongrLeft (fun _ : ι' => ℝ) (σ : ι ≃ ι')) := by
    funext x i'
    show x (σ.symm i') = (Equiv.piCongrLeft (fun _ : ι' => ℝ) (σ : ι ≃ ι') x) i'
    conv_rhs => rw [← Equiv.apply_symm_apply σ i']
    rw [Equiv.piCongrLeft_apply_apply]
  have hMPinv : MeasurePreserving πinv volume volume := by
    have h := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : ι' => ℝ)
      (σ : ι ≃ ι')
    exact hfun' ▸ h
  have hset : π '' S = πinv ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [hπinv, hπ]
    · intro hx
      exact ⟨πinv x, hx, by funext i; simp [hπ, hπinv]⟩
  rw [hset, MeasureTheory.Measure.real, MeasureTheory.Measure.real,
    ← Measure.map_apply hMPinv.measurable hS, hMPinv.map_eq]

end Reindex


section HVprime

/-- **The `I`-indexed projection volume is dominated by `V'_j`.**

The orthonormal system `e` of `I` vectors is reindexed along `σ : Fin j ≃ I` into
`e' : Fin j → ℝⁿ`, `e' k = eVec (σ k)`; the coefficient projection `projCoeffF e` is then the
image of `projCoeff e' '' D` under the coordinate permutation `y ↦ y ∘ σ`, which preserves
Lebesgue measure (`volume_real_reindex`).  The latter image is compact, being the image of the
compact `D` under the continuous map `z ↦ (⟨e' k, z⟩)_k`. -/
theorem volume_real_projCoeffF_eVec_le_V' {n : ℕ} (j : ℕ) (hj : 1 ≤ j)
    (b : Basis (Fin n) ℝ (Space n)) (hb : LinearIndependent ℝ (⇑b))
    (I : Finset (Fin n)) (hI : I.card = j) (D : Set (Space n)) (hD : IsCompact D) :
    volume.real (projCoeffF (eVec (b := ⇑b) (I := I) hb hI) D) ≤ V' n D j := by
  classical
  have hcard : Fintype.card I = j := by rw [Fintype.card_coe, hI]
  -- the reindexing `Fin j ≃ I`
  set σ : Fin j ≃ I := (Fintype.equivFinOfCardEq hcard).symm with hσ
  -- the orthonormal system, transported to `Space n`
  set e' : Fin j → Space n := fun k => ofE (eVec (b := ⇑b) (I := I) hb hI (σ k)) with he'
  have hON : OrthonormalSystem j n e' := by
    intro k l
    have hsum : (∑ i : Fin n, e' k i * e' l i)
        = ∑ i : Fin n, (eVec (b := ⇑b) (I := I) hb hI (σ k) : Fin n → ℝ) i
            * (eVec (b := ⇑b) (I := I) hb hI (σ l) : Fin n → ℝ) i := rfl
    rw [hsum, ← inner_ES, eVec_inner hb hI (σ k) (σ l)]
    by_cases h : k = l
    · subst h
      rw [if_pos rfl, if_pos rfl]
    · rw [if_neg h, if_neg (fun hh => h (σ.injective hh))]
  -- the coordinate projection is continuous, so its image of the compact `D` is measurable
  set P : Set (I → ℝ) := projCoeffF (eVec (b := ⇑b) (I := I) hb hI) D with hP
  have hPmeas : MeasurableSet P := by
    have himg : P = (fun z : Space n => fun k : I => ∑ l : Fin n,
        (eVec (b := ⇑b) (I := I) hb hI k : Fin n → ℝ) l * z l) '' D := by
      rw [hP]
      ext y
      constructor
      · rintro ⟨z, hz, hy⟩
        exact ⟨z, hz, funext fun k => (hy k).symm⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, hz, fun _ => rfl⟩
    rw [himg]
    have hcont : Continuous (fun z : Space n => fun k : I => ∑ l : Fin n,
        (eVec (b := ⇑b) (I := I) hb hI k : Fin n → ℝ) l * z l) := by
      fun_prop
    exact (hD.image hcont).isClosed.measurableSet
  -- reindexing `P` along `σ` gives the coefficient projection of `e'`
  have hset : (fun y : I → ℝ => fun k : Fin j => y (σ k)) '' P = projCoeff e' '' D := by
    rw [hP]
    ext y
    constructor
    · rintro ⟨y0, ⟨z, hz, hy0⟩, rfl⟩
      refine ⟨z, hz, ?_⟩
      funext k
      rw [he']
      show (∑ i : Fin n, ofE (eVec (b := ⇑b) (I := I) hb hI (σ k)) i * z i) = y0 (σ k)
      rw [hy0 (σ k)]
      rfl
    · rintro ⟨z, hz, rfl⟩
      refine ⟨fun k : I => ∑ l : Fin n,
        (eVec (b := ⇑b) (I := I) hb hI k : Fin n → ℝ) l * z l, ⟨z, hz, fun _ => rfl⟩, ?_⟩
      funext k
      rw [he']
      show (∑ l : Fin n, (eVec (b := ⇑b) (I := I) hb hI (σ k) : Fin n → ℝ) l * z l)
        = ∑ i : Fin n, ofE (eVec (b := ⇑b) (I := I) hb hI (σ k)) i * z i
      rfl
  have hvol : volume.real (projCoeff e' '' D) = volume.real P := by
    rw [← hset]
    exact volume_real_reindex σ P hPmeas
  rw [← hvol]
  exact volume_real_projCoeff_le_V' (by omega) D hD e' hON

end HVprime


section Final

/-- **Lemma 2.4** (Barroero–Widmer), with Minkowski's second theorem (`N₀`) as the only
additional hypothesis.  The projection-volume comparison with `V'_j` is
`volume_real_projCoeffF_eVec_le_V'`; everything else is proved in this file. -/
theorem lemma_2_4_proof {n : ℕ} (j : ℕ) (hj : 1 ≤ j) (hjn : j < n)
    (N₀ : ℝ) (hN₀ : 0 < N₀)
    (hMin : ∀ (Λ : Lattice n), (∏ i : Fin n, Λ.successiveMin i) ≤ N₀ * Λ.covol) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n)),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) →
      (∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i) →
      ∀ (D : Set (Space n)), IsCompact D → ∀ I : Finset (Fin n), I.card = j →
        volDI b D I ≤ c * V' n D j := by
  classical
  refine ⟨(n.factorial : ℝ) * (n : ℝ) ^ n * N₀, ?_, ?_⟩
  · have hn : (0:ℝ) < (n : ℝ) := by
      have : 0 < n := by omega
      exact_mod_cast this
    positivity
  intro Λ b hΛ hCassels D hD I hI
  have hmain := volDI_le_projCoeffF (b := b) hΛ hCassels hN₀ (hMin Λ) hj hjn hI hD
  have hV := volume_real_projCoeffF_eVec_le_V' j hj b b.linearIndependent I hI D hD
  have hc0 : (0:ℝ) ≤ (n.factorial : ℝ) * (n : ℝ) ^ n * N₀ := by positivity
  calc volDI b D I ≤ ((n.factorial : ℝ) * (n : ℝ) ^ n * N₀) *
        volume.real (projCoeffF (eVec (b := ⇑b) (I := I) b.linearIndependent hI) D) := hmain
    _ ≤ ((n.factorial : ℝ) * (n : ℝ) ^ n * N₀) * V' n D j :=
        mul_le_mul_of_nonneg_left hV hc0

end Final

/-! ## Axiom audit -/

#print axioms CountingOMinimal.Statement.abs_det_le_sqrt_factorial_mul_prod_eucNorm_row
#print axioms CountingOMinimal.Statement.covol_eq_abs_det
#print axioms CountingOMinimal.Statement.abs_equivFun_mul_covol_le
#print axioms CountingOMinimal.Statement.det_gramFun_le
#print axioms CountingOMinimal.Statement.prod_eucNorm_le
#print axioms CountingOMinimal.Statement.bddAbove_volume_projCoeff
#print axioms CountingOMinimal.Statement.volume_real_projCoeff_le_V'
#print axioms CountingOMinimal.Statement.det_mul_det_gram_compl
#print axioms CountingOMinimal.Statement.volDI_le_projCoeffF
#print axioms CountingOMinimal.Statement.volume_real_reindex
#print axioms CountingOMinimal.Statement.volume_real_projCoeffF_eVec_le_V'
#print axioms CountingOMinimal.Statement.lemma_2_4_proof
#print axioms CountingOMinimal.Statement.finrank_orthogonal_sigmaCompl
#print axioms CountingOMinimal.Statement.abs_det_mul_volume_real_coordProjection_le
#print axioms CountingOMinimal.Statement.inner_toEL
