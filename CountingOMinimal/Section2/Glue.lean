import Mathlib
import CountingOMinimal.Statement.Basic
import CountingOMinimal.Statement.Section2
import CountingOMinimal.Section2.Foundation

set_option maxHeartbeats 1000000

/-!
# The §2 glue: the sublattice `Λ_I` of Barroero–Widmer, Lemma 2.2

For a lattice `Λ ⊆ ℝⁿ` with `ℤ`-basis `b` and `I ⊆ Fin n` with `|I| = j = I.card`, this file
builds the paper's sublattice `Λ_I` — the `ℤ`-span of `(b i)_{i ∈ I}` inside
`Σ_I = span_ℝ (b i)_{i∈I}` — as a `Lattice j`, in the coordinates of an orthonormal basis of
`Σ_I`, and proves

* `det Λ_I = √det (gram b I)` (`covol_subLat`), and
* `λ_i(Λ) ≤ λ_i(Λ_I)` (`successiveMin_le_subLat`),

so that Minkowski's second theorem in dimension `j`, applied to `Λ_I`, gives the paper's
`det Λ_I ≥ λ_1⋯λ_j / N` (Lemma 2.2 with the constant `2^j/B_j` replaced by `N`).
-/

open MeasureTheory Module

namespace CountingOMinimal

noncomputable section

variable {n : ℕ}

/-- `Space n` regarded as Mathlib's `EuclideanSpace ℝ (Fin n)` (the identity on terms). -/
def toE : Space n ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm

@[simp] theorem toE_apply (x : Space n) : toE x = WithLp.toLp 2 x := rfl
@[simp] theorem toE_symm_apply (x : EuclideanSpace ℝ (Fin n)) : toE.symm x = WithLp.ofLp x := rfl

/-- `eucNorm` is Mathlib's norm on `EuclideanSpace ℝ (Fin n)`. -/
theorem eucNorm_eq (x : Space n) : eucNorm x = ‖toE x‖ := by
  rw [eucNorm, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs, toE_apply, WithLp.ofLp_toLp]

theorem eucNorm_symm (x : EuclideanSpace ℝ (Fin n)) : eucNorm (toE.symm x) = ‖x‖ := by
  rw [eucNorm_eq, LinearEquiv.apply_symm_apply]

/-- The index equivalence `Fin |I| ≃o I`. -/
def iIdx (I : Finset (Fin n)) : Fin I.card ≃o ↥I := I.orderIsoOfFin rfl

/-- The basis vectors `v_k = b (i_k)`, `i_k` running through `I`. -/
def bv (b : Basis (Fin n) ℝ (Space n)) (I : Finset (Fin n)) (k : Fin I.card) : Space n :=
  b ((iIdx I k : ↥I) : Fin n)

theorem bv_indep (b : Basis (Fin n) ℝ (Space n)) (I : Finset (Fin n)) :
    LinearIndependent ℝ (bv b I) := by
  have hf : Function.Injective (fun k : Fin I.card => ((iIdx I k : ↥I) : Fin n)) := by
    intro a c hac
    exact (iIdx I).injective (Subtype.ext hac)
  exact b.linearIndependent.comp _ hf

/-- `Fin |I| → Fin n`: the index of the `k`-th element of `I`. -/
def emb (I : Finset (Fin n)) (i : Fin I.card) : Fin n :=
  ⟨i.val, lt_of_lt_of_le i.isLt (by simpa using Finset.card_le_univ I)⟩

theorem emb_val (I : Finset (Fin n)) (i : Fin I.card) : (emb I i).val = i.val := rfl

/-- The subspace `Σ_I` of `EuclideanSpace ℝ (Fin n)`. -/
abbrev SigmaE (b : Basis (Fin n) ℝ (Space n)) (I : Finset (Fin n)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ (Set.range fun k => toE (bv b I k))

theorem indep_toE (b : Basis (Fin n) ℝ (Space n)) (I : Finset (Fin n)) :
    LinearIndependent ℝ (fun k => toE (bv b I k)) := by
  have h := (bv_indep b I).map' (toE (n := n) : Space n →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (LinearMap.ker_eq_bot.mpr (toE (n := n)).injective)
  simpa [toE_apply, Function.comp_def] using h

theorem finrank_SigmaE (b : Basis (Fin n) ℝ (Space n)) (I : Finset (Fin n)) :
    finrank ℝ (SigmaE b I) = I.card := by
  rw [SigmaE, finrank_span_eq_card (indep_toE b I), Fintype.card_fin]

/-- The basis `(v_k)` of `Σ_I`. -/
abbrev bE (b : Basis (Fin n) ℝ (Space n)) (I : Finset (Fin n)) :
    Basis (Fin I.card) ℝ (SigmaE b I) :=
  Basis.span (indep_toE b I)

theorem bE_apply (b : Basis (Fin n) ℝ (Space n)) (I : Finset (Fin n)) (k : Fin I.card) :
    ((bE b I k : SigmaE b I) : EuclideanSpace ℝ (Fin n)) = toE (bv b I k) := by
  simp only [bE]
  rw [Basis.span_apply]

/-- An orthonormal basis of `Σ_I`. -/
abbrev onbE (b : Basis (Fin n) ℝ (Space n)) (I : Finset (Fin n)) :
    OrthonormalBasis (Fin I.card) ℝ (SigmaE b I) :=
  (stdOrthonormalBasis ℝ (SigmaE b I)).reindex (finCongr (finrank_SigmaE b I))

/-- The coordinates of the basis vectors `v_k` in the orthonormal basis of `Σ_I`, as a basis of
`Space |I|`. -/
abbrev wbasis (b : Basis (Fin n) ℝ (Space n)) (I : Finset (Fin n)) :
    Basis (Fin I.card) ℝ (Space I.card) :=
  (bE b I).map ((onbE b I).repr.toLinearEquiv.trans toE.symm)

/-- The lattice `Λ_I` in the coordinates of the orthonormal basis of `Σ_I`. -/
abbrev subLat (b : Basis (Fin n) ℝ (Space n)) (I : Finset (Fin n)) : Submodule ℤ (Space I.card) :=
  Submodule.span ℤ (Set.range (wbasis b I))

instance subLatDiscrete (b : Basis (Fin n) ℝ (Space n)) (I : Finset (Fin n)) :
    DiscreteTopology ↥(subLat b I) := by
  rw [subLat]
  infer_instance

theorem subLat_span_top (b : Basis (Fin n) ℝ (Space n)) (I : Finset (Fin n)) :
    Submodule.span ℝ (subLat b I : Set (Space I.card)) = ⊤ := by
  rw [subLat, Submodule.span_span_of_tower]
  exact (wbasis b I).span_eq

instance subLatIsZLattice (b : Basis (Fin n) ℝ (Space n)) (I : Finset (Fin n)) :
    IsZLattice ℝ (subLat b I) := ⟨subLat_span_top b I⟩

/-- `Λ_I` as a `Lattice |I|`. -/
def subLattice (b : Basis (Fin n) ℝ (Space n)) (I : Finset (Fin n)) : Lattice I.card where
  toSubmodule := subLat b I
  discrete := subLatDiscrete b I
  span_top := subLat_span_top b I
  covol_pos := ZLattice.covolume_pos (subLat b I)

/-! ## The isometry from the coordinates to `Σ_I` -/

/-- `t ↦ ∑ k, t k • e_k`, where `e_k` is the orthonormal basis of `Σ_I`, as a linear map. -/
def TonbLin (b : Basis (Fin n) ℝ (Space n)) (I : Finset (Fin n)) :
    Space I.card →ₗ[ℝ] Space n :=
  (toE (n := n)).symm.toLinearMap ∘ₗ (Submodule.subtype (SigmaE b I)) ∘ₗ
    ((onbE b I).repr.symm.toLinearEquiv).toLinearMap ∘ₗ (toE (n := I.card)).toLinearMap

/-- The defining property of `TonbLin`: on coordinates it is the inverse of the orthonormal-basis
isometry. -/
theorem toE_TonbLin (b : Basis (Fin n) ℝ (Space n)) (I : Finset (Fin n)) (t : Space I.card) :
    toE (TonbLin b I t) = (((onbE b I).repr.symm (toE t) : SigmaE b I) :
      EuclideanSpace ℝ (Fin n)) := by
  simp [TonbLin]

/-- **The coordinate map is an isometry** for the Euclidean norm. -/
theorem eucNorm_TonbLin (b : Basis (Fin n) ℝ (Space n)) (I : Finset (Fin n))
    (t : Space I.card) : eucNorm (TonbLin b I t) = eucNorm t := by
  rw [eucNorm_eq, eucNorm_eq, toE_TonbLin]
  exact LinearIsometryEquiv.norm_map ((onbE b I).repr.symm) (toE t)

theorem TonbLin_wbasis (b : Basis (Fin n) ℝ (Space n)) (I : Finset (Fin n)) (k : Fin I.card) :
    TonbLin b I (wbasis b I k) = bv b I k := by
  apply toE.injective
  rw [toE_TonbLin]
  have h1 : toE (wbasis b I k) = (onbE b I).repr (bE b I k) := by
    simp only [wbasis, Basis.map_apply, LinearEquiv.trans_apply, toE_apply, toE_symm_apply]
    exact WithLp.toLp_ofLp 2 _
  rw [h1, LinearIsometryEquiv.symm_apply_apply, bE_apply]

theorem TonbLin_injective (b : Basis (Fin n) ℝ (Space n)) (I : Finset (Fin n)) :
    Function.Injective (TonbLin b I) := by
  intro x y hxy
  have hzero : TonbLin b I (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have hnorm : eucNorm (x - y) = 0 := by
    rw [← eucNorm_TonbLin b I (x - y), hzero]
    simp [eucNorm]
  have hsum : (∑ k : Fin I.card, ((x - y) k) ^ 2) = 0 := by
    have hle : (∑ k : Fin I.card, ((x - y) k) ^ 2) ≤ 0 := by
      rw [eucNorm] at hnorm
      exact Real.sqrt_eq_zero'.mp hnorm
    exact le_antisymm hle (Finset.sum_nonneg fun i _ => sq_nonneg _)
  funext k
  have hk : ((x - y) k) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ((x - y) i))).mp hsum k
      (Finset.mem_univ k)
  have h0 : (x - y) k = 0 := by
    simpa using pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hk
  simpa using sub_eq_zero.mp h0

/-! ## `TonbLin` maps `Λ_I` into `Λ` -/

theorem TonbLin_mem (b : Basis (Fin n) ℝ (Space n)) (I : Finset (Fin n)) (Λ : Lattice n)
    (hΛ : ∀ k, bv b I k ∈ Λ.toSubmodule) ⦃t : Space I.card⦄ (ht : t ∈ subLat b I) :
    TonbLin b I t ∈ Λ.toSubmodule := by
  induction ht using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      rw [TonbLin_wbasis]
      exact hΛ k
  | zero => simp
  | add x y hx hy ihx ihy => rw [map_add]; exact Λ.toSubmodule.add_mem ihx ihy
  | smul c x hx ih =>
      rw [map_zsmul]
      exact Λ.toSubmodule.smul_mem c ih


/-! ## The covolume of `Λ_I` is `√det (gram b I)` -/

theorem inner_toE (x y : Space n) : inner ℝ (toE x) (toE y) = ∑ i, x i * y i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [RCLike.inner_apply, mul_comm]

theorem toE_wbasis (b : Basis (Fin n) ℝ (Space n)) (I : Finset (Fin n)) (k : Fin I.card) :
    toE (wbasis b I k) = (onbE b I).repr (bE b I k) := by
  simp only [wbasis, Basis.map_apply, LinearEquiv.trans_apply, toE_apply, toE_symm_apply]
  exact WithLp.toLp_ofLp 2 _

theorem inner_toE_wbasis (b : Basis (Fin n) ℝ (Space n)) (I : Finset (Fin n))
    (a c : Fin I.card) :
    inner ℝ (toE (wbasis b I a)) (toE (wbasis b I c)) =
      inner ℝ (toE (bv b I a)) (toE (bv b I c)) := by
  rw [toE_wbasis, toE_wbasis, LinearIsometryEquiv.inner_map_map,
    Submodule.coe_inner (SigmaE b I) (bE b I a) (bE b I c), bE_apply, bE_apply]

/-- **The covolume of `Λ_I` is `√det (gram b I)`** — `det Λ_I` in the paper's Lemma 2.2. -/
theorem covol_subLat (b : Basis (Fin n) ℝ (Space n)) (I : Finset (Fin n)) :
    ZLattice.covolume (subLat b I) = √(Matrix.det (Statement.gram b I)) := by
  classical
  have hZ : LinearIndependent ℤ (wbasis b I) := (wbasis b I).linearIndependent.restrict_scalars' ℤ
  set bZ : Basis (Fin I.card) ℤ ↥(subLat b I) := Basis.span hZ with hbZ
  have hbZ_apply : ∀ k, ((bZ k : ↥(subLat b I)) : Space I.card) = wbasis b I k := fun k => by
    simp only [hbZ, Basis.span_apply]
  set A : Matrix (Fin I.card) (Fin I.card) ℝ := Matrix.of (wbasis b I) with hA
  have hmat : (Matrix.of (Subtype.val ∘ ⇑bZ) : Matrix (Fin I.card) (Fin I.card) ℝ) = A := by
    ext k k'
    simp [hA, hbZ_apply]
  have hcov : ZLattice.covolume (subLat b I) = |A.det| := by
    rw [ZLattice.covolume_eq_det (subLat b I) bZ, hmat]
  have hgram : A * Matrix.transpose A =
      (Statement.gram b I).submatrix (iIdx I).toEquiv (iIdx I).toEquiv := by
    ext a c
    rw [Matrix.mul_apply, Matrix.submatrix_apply]
    simp only [hA, Matrix.of_apply, Matrix.transpose_apply]
    rw [show (∑ k : Fin I.card, wbasis b I a k * wbasis b I c k)
        = inner ℝ (toE (wbasis b I a)) (toE (wbasis b I c)) from (inner_toE _ _).symm]
    rw [inner_toE_wbasis, inner_toE]
    simp [Statement.gram, bv]
  have hdet : A.det ^ 2 = Matrix.det (Statement.gram b I) := by
    have h1 : Matrix.det (A * Matrix.transpose A) = A.det * A.det := by
      rw [Matrix.det_mul, Matrix.det_transpose]
    have h2 : Matrix.det (A * Matrix.transpose A) = Matrix.det (Statement.gram b I) := by
      rw [hgram, Matrix.det_submatrix_equiv_self (iIdx I).toEquiv]
    rw [pow_two, ← h1, h2]
  have hsqrt : |A.det| = √(A.det ^ 2) := (Real.sqrt_sq_eq_abs A.det).symm
  rw [hcov, hsqrt, hdet]

/-! ## The successive minima of `Λ_I` dominate those of `Λ` -/

theorem successiveMin_le_subLat (b : Basis (Fin n) ℝ (Space n)) (I : Finset (Fin n))
    (Λ : Lattice n) (hΛ : ∀ k, bv b I k ∈ Λ.toSubmodule) (i : Fin I.card) :
    Λ.successiveMin (emb I i) ≤ (subLattice b I).successiveMin i := by
  have hsub : successiveMinSet (subLattice b I) i ⊆ successiveMinSet Λ (emb I i) := by
    rintro lam ⟨v, hv, hli, hb⟩
    refine ⟨fun k => TonbLin b I (v k), fun k => TonbLin_mem b I Λ hΛ (hv k), ?_,
      fun k => ?_⟩
    · exact hli.map' (TonbLin b I) (LinearMap.ker_eq_bot.mpr (TonbLin_injective b I))
    · rw [eucNorm_TonbLin]; exact hb k
  have hcs := csInf_le_csInf (s := successiveMinSet (subLattice b I) i)
    (t := successiveMinSet Λ (emb I i))
    (successiveMinSet_bddBelow Λ _) (successiveMinSet_nonempty (subLattice b I) i) hsub
  simpa only [successiveMin_eq_sInf] using hcs

/-! ## The glue -/

/-- **The Lemma 2.2 input.** If `N` is a Minkowski constant in every dimension, then
`∏_{i<j} λ_i(Λ) ≤ N_j √det (gram b I)` for the sublattice `Λ_I` of `Λ` spanned by the basis
vectors indexed by `I` (`j = |I|`).  Applied to Minkowski's second theorem this is the paper's
`det Λ_I ≥ (1/N_j) λ_1⋯λ_j`. -/
theorem prod_successiveMin_le_sqrt_det_gram (N : ℕ → ℝ) (hN : ∀ j, 0 < N j)
    (hMin : ∀ (j : ℕ), 0 < j → ∀ L : Lattice j,
      (∏ i : Fin j, L.successiveMin i) ≤ N j * L.covol)
    (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n))
    (hΛ : ∀ k : Fin n, b k ∈ Λ.toSubmodule) (I : Finset (Fin n)) (hI : 1 ≤ I.card) :
    (∏ i : Fin I.card, Λ.successiveMin (emb I i))
      ≤ N I.card * √(Matrix.det (Statement.gram b I)) := by
  have hj : 0 < I.card := by omega
  have h1 : (∏ i : Fin I.card, Λ.successiveMin (emb I i))
      ≤ ∏ i : Fin I.card, (subLattice b I).successiveMin i := by
    exact Finset.prod_le_prod₀ (fun i _ => successiveMin_nonneg Λ _)
      (fun i _ => successiveMin_le_subLat b I Λ (fun k => hΛ _) i)
  refine le_trans h1 (le_trans (hMin I.card hj (subLattice b I)) ?_)
  rw [Lattice.covol, subLattice, covol_subLat]

/-- The same statement in the form in which Lemma 2.2 uses it: a *lower* bound for the covolume
of `Λ_I`, i.e. a lower bound for `det Λ_I` in terms of `λ_1⋯λ_j(Λ)`. -/
theorem sqrt_det_gram_ge_inv (N : ℕ → ℝ) (hN : ∀ j, 0 < N j)
    (hMin : ∀ (j : ℕ), 0 < j → ∀ L : Lattice j,
      (∏ i : Fin j, L.successiveMin i) ≤ N j * L.covol)
    (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n))
    (hΛ : ∀ k : Fin n, b k ∈ Λ.toSubmodule) (I : Finset (Fin n)) (hI : 1 ≤ I.card) :
    (N I.card)⁻¹ * (∏ i : Fin I.card, Λ.successiveMin (emb I i))
      ≤ √(Matrix.det (Statement.gram b I)) := by
  have hNpos : 0 < N I.card := hN _
  have hmain := prod_successiveMin_le_sqrt_det_gram N hN hMin Λ b hΛ I hI
  rw [inv_mul_le_iff₀ hNpos]
  simpa [mul_comm] using hmain

/-! ## The paper's Lemma 2.2 with a crude Minkowski constant -/

/-- The glue with the dimension `j` passed as an explicit parameter (`j = |I|`). -/
theorem prod_successiveMin_le_sqrt_det_gram' (N : ℕ → ℝ) (hN : ∀ j, 0 < N j)
    (hMin : ∀ (j : ℕ), 0 < j → ∀ L : Lattice j,
      (∏ i : Fin j, L.successiveMin i) ≤ N j * L.covol)
    (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n))
    (hΛ : ∀ k : Fin n, b k ∈ Λ.toSubmodule) (I : Finset (Fin n)) (j : ℕ) (hj : I.card = j)
    (hj0 : 0 < j) (hjn : j ≤ n) :
    (∏ i : Fin j, Λ.successiveMin ⟨i.val, by omega⟩)
      ≤ N j * √(Matrix.det (Statement.gram b I)) := by
  subst hj
  exact prod_successiveMin_le_sqrt_det_gram N hN hMin Λ b hΛ I (by omega)

/-- **Lemma 2.2 with a crude constant.** If `N` is a Minkowski constant in every dimension, then

  `V_j(Ψ(D)) ≤ ∑_{|I|=j} N_j · Vol_j(D_I) / (λ_1⋯λ_j(Λ))`,

i.e. the paper's Lemma 2.2 with `2^j / B_j` replaced by `N_j`.  Since all constants of §2 are
allowed to depend on `n` (they are absorbed by Lemma 2.4's constant), this is exactly what §2
consumes once Minkowski's second theorem is available with any constant. -/
theorem lemma_2_2_crude (N : ℕ → ℝ) (hN : ∀ j, 0 < N j)
    (hMin : ∀ (j : ℕ), 0 < j → ∀ L : Lattice j,
      (∏ i : Fin j, L.successiveMin i) ≤ N j * L.covol)
    (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n))
    (hΛ : Λ.toSubmodule = Submodule.span ℤ (Set.range b))
    (D : Set (Space n)) (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n - 1) :
    V n (b.equivFun '' D) j ≤
      ∑ I ∈ Finset.powersetCard j Finset.univ,
        N j * Statement.volDI b D I /
          (∏ i : Fin j, Λ.successiveMin ⟨i.val, by omega⟩) := by
  have hj0 : 0 < j := by omega
  rw [Statement.V_eq_sum_coordProjection b D j (by omega)]
  refine Finset.sum_le_sum fun I hI => ?_
  have hIcard : I.card = j := (Finset.mem_powersetCard.mp hI).2
  have hmem : ∀ k : Fin n, b k ∈ Λ.toSubmodule := fun k =>
    hΛ ▸ Submodule.subset_span (Set.mem_range_self k)
  have hkey := prod_successiveMin_le_sqrt_det_gram' N hN hMin Λ b hmem I j hIcard hj0 (by omega)
  have hvol_nonneg : 0 ≤ volume.real (Statement.coordProjection b D I) := measureReal_nonneg
  have hlam_pos : 0 < ∏ i : Fin j, Λ.successiveMin ⟨i.val, by omega⟩ :=
    Finset.prod_pos fun i _ => successiveMin_pos Λ _
  rw [Statement.volDI, le_div_iff₀ hlam_pos]
  have hstep := mul_le_mul_of_nonneg_right hkey hvol_nonneg
  calc volume.real (Statement.coordProjection b D I) *
        ∏ i : Fin j, Λ.successiveMin ⟨i.val, by omega⟩
      = (∏ i : Fin j, Λ.successiveMin ⟨i.val, by omega⟩) *
        volume.real (Statement.coordProjection b D I) := by ring
    _ ≤ (N j * √(Matrix.det (Statement.gram b I))) *
        volume.real (Statement.coordProjection b D I) := hstep
    _ = N j * (√(Matrix.det (Statement.gram b I)) *
        volume.real (Statement.coordProjection b D I)) := by ring

end

end CountingOMinimal

#print axioms CountingOMinimal.covol_subLat
#print axioms CountingOMinimal.prod_successiveMin_le_sqrt_det_gram
#print axioms CountingOMinimal.sqrt_det_gram_ge_inv
#print axioms CountingOMinimal.lemma_2_2_crude
