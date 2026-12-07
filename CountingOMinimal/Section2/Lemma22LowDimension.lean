/-
Copyright: TBD (the repository has no licence or copyright holder yet).
-/
import Mathlib
import CountingOMinimal.Section2.Glue
import CountingOMinimal.Section2.MinkowskiTransport
import CountingOMinimal.Section2.MinkowskiFinal

/-!
# Unconditional instances of Barroero--Widmer, Lemma 2.2, and the sharp constant in low dimension

`Statement/Section2.lean` states Lemma 2.2 with the paper's constant `2^j / B_j`
(`B_j = unitBallVolume j`), and `Section2/Glue.lean` proves the same inequality
(`lemma_2_2_crude`) with an arbitrary per-dimension Minkowski constant `N j`.  The gap between
the two is Minkowski's second theorem with the *sharp* constant.

This file proves, without that theorem:

* the glue consumes the Minkowski constant **only in the single dimension `j`** of the statement
  (`prod_succMin_le_sqrt_det_gram_dim`, `lemma_2_2_of_bound`, `lemma_2_2_of_sharp`), so Lemma 2.2
  in dimension `j` needs the product bound only for `j`-dimensional lattices;
* the paper's constant in the dimensions where the product bound is elementary or nearly so:
  `unitBallVolume 1 = 2` and `λ₁ ≤ det` in dimension one; `unitBallVolume 2 = π` and the sharper
  rounding factor `6/5` (`≥ 2/√3`, `< 4/π`), giving `λ₁λ₂ ≤ (6/5) det ≤ (4/π) det` in dimension two
  (`succMin_projLat_le_six_fifths`, `prod_succMin_two_le`, `prod_succMin_le_sharp_two`);
* consequently Lemma 2.2 holds **unconditionally**, with the statement layer's exact conclusion,
  at `j = 1` for every `n`, at `j = 2` for every `n`, and in full at `n = 2` and at `n = 3`
  (`Theorems` at the end of the file).

Nothing here uses the three `sorry`-ed theorems of the statement layer; the only axiom
dependencies are `propext`, `Classical.choice` and `Quot.sound`.
-/

set_option maxHeartbeats 1000000

open MeasureTheory Set Submodule Module
open scoped Pointwise

namespace CountingOMinimal

noncomputable section

/-! ## `B_1 = 2` -/

/-- The statement layer's `unitBallVolume 1` is the Lebesgue volume of the closed unit interval
`[-1,1] ⊆ ℝ¹`, hence `2`.  In particular the paper's constant in dimension one is
`2^1 / B_1 = 1`. -/
theorem unitBallVolume_one : unitBallVolume 1 = 2 := by
  have hset : {x : Space 1 | eucNorm x ≤ 1}
      = Set.Icc (fun _ : Fin 1 => (-1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, Pi.le_def, eucNorm,
      Fin.sum_univ_one]
    constructor
    · intro h
      have h' : |x 0| ≤ 1 := by
        rw [Real.sqrt_sq_eq_abs] at h
        exact h
      exact ⟨fun i => by fin_cases i; simpa using (abs_le.mp h').1,
        fun i => by fin_cases i; simpa using (abs_le.mp h').2⟩
    · rintro ⟨h1, h2⟩
      have h0 : |x 0| ≤ 1 := by
        rw [abs_le]
        exact ⟨by simpa using h1 0, by simpa using h2 0⟩
      have hsq : (x 0) ^ 2 ≤ 1 := by nlinarith [h0, abs_nonneg (x 0), sq_abs (x 0)]
      calc Real.sqrt ((x 0) ^ 2) = |x 0| := Real.sqrt_sq_eq_abs _
        _ ≤ 1 := h0
  rw [unitBallVolume, hset, measureReal_def, Real.volume_Icc_pi, Fin.prod_univ_one,
    ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-! ## The sharp product bound in dimension one -/

/-- **Minkowski's second theorem in dimension one with the sharp constant**: for a one-dimensional
lattice the only successive minimum equals the covolume, so `λ₁ ≤ det Λ` and hence
`∏ λ ≤ (2^1/B_1) det` with the paper's `B_1 = 2`. -/
theorem successiveMin_zero_le_covol_one (Λ : Lattice 1) : Λ.successiveMin 0 ≤ Λ.covol := by
  have h1 : succMin (subE 1 Λ) 1 = Λ.successiveMin 0 := by
    simpa using succMin_subE Λ 0
  haveI := subE_discrete Λ
  haveI := subE_isZLattice Λ
  have h2 := succMin_one_le_covolume_one_dim (subE 1 Λ)
  rw [covol_subE] at h2
  rwa [h1] at h2

/-- The paper's sharp product bound in dimension one, in the exact shape in which
`Glue.lean`'s Minkowski hypothesis consumes it. -/
theorem prod_succMin_le_sharp_one (L : Lattice 1) :
    (∏ i : Fin 1, L.successiveMin i) ≤
      ((2 : ℝ) ^ 1 / unitBallVolume 1) * L.covol := by
  rw [Fin.prod_univ_one, unitBallVolume_one]
  have h : (2 : ℝ) ^ 1 / 2 = 1 := by norm_num
  rw [h, one_mul]
  exact successiveMin_zero_le_covol_one L

/-! ## The glue consumes the Minkowski constant only in dimension `j` -/

/-- The sublattice `Λ_I` of `Glue.lean`, with the Minkowski constant needed only at the single
dimension `j = card I`: this is `prod_successiveMin_le_sqrt_det_gram` with the hypothesis
`hMin` instantiated at `I.card` instead of universally. -/
theorem prod_succMin_le_sqrt_det_gram_dim {n : ℕ} (N : ℝ) {j : ℕ}
    (hN : ∀ L : Lattice j, (∏ i : Fin j, L.successiveMin i) ≤ N * L.covol)
    (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n))
    (hΛ : ∀ k : Fin n, b k ∈ Λ.toSubmodule) (I : Finset (Fin n)) (hI : I.card = j)
    (hjn : j ≤ n) :
    (∏ i : Fin j, Λ.successiveMin ⟨i.val, by omega⟩)
      ≤ N * √(Matrix.det (Statement.gram b I)) := by
  subst hI
  have h1 : (∏ i : Fin I.card, Λ.successiveMin ⟨i.val, by omega⟩)
      ≤ ∏ i : Fin I.card, (subLattice b I).successiveMin i :=
    Finset.prod_le_prod₀ (fun i _ => successiveMin_nonneg Λ _)
      (fun i _ => successiveMin_le_subLat b I Λ (fun k => hΛ _) i)
  refine le_trans h1 (le_trans (hN (subLattice b I)) ?_)
  rw [Lattice.covol, subLattice, covol_subLat]

/-- **Lemma 2.2 with the Minkowski constant in dimension `j` only.**  If the product of the first
`j` successive minima of every `j`-dimensional lattice is at most `N` times its covolume, then
`V_j(Ψ(D)) ≤ ∑_{|I|=j} N · Vol_j(D_I) / (λ₁⋯λ_j)`: the paper's Lemma 2.2 with `2^j/B_j` replaced
by `N`, obtained from `Glue.lean`'s counting argument. -/
theorem lemma_2_2_of_bound {n : ℕ} (j : ℕ) (N : ℝ)
    (hN : ∀ L : Lattice j, (∏ i : Fin j, L.successiveMin i) ≤ N * L.covol)
    (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n))
    (hΛ : Λ.toSubmodule = Submodule.span ℤ (Set.range b))
    (D : Set (Space n)) (hj : 1 ≤ j) (hjn : j ≤ n - 1) :
    V n (b.equivFun '' D) j ≤
      ∑ I ∈ Finset.powersetCard j Finset.univ,
        N * Statement.volDI b D I / (∏ i : Fin j, Λ.successiveMin ⟨i.val, by omega⟩) := by
  have hj0 : j ≠ 0 := by omega
  rw [Statement.V_eq_sum_coordProjection b D j hj0]
  refine Finset.sum_le_sum fun I hI => ?_
  have hIcard : I.card = j := (Finset.mem_powersetCard.mp hI).2
  have hmem : ∀ k : Fin n, b k ∈ Λ.toSubmodule := fun k =>
    hΛ ▸ Submodule.subset_span (Set.mem_range_self k)
  have hkey := prod_succMin_le_sqrt_det_gram_dim N hN Λ b hmem I hIcard (by omega)
  have hvol_nonneg : 0 ≤ volume.real (Statement.coordProjection b D I) := measureReal_nonneg
  have hlam_pos : 0 < ∏ i : Fin j, Λ.successiveMin ⟨i.val, by omega⟩ :=
    Finset.prod_pos fun i _ => successiveMin_pos Λ _
  rw [Statement.volDI, le_div_iff₀ hlam_pos]
  have hstep := mul_le_mul_of_nonneg_right hkey hvol_nonneg
  calc volume.real (Statement.coordProjection b D I) *
        ∏ i : Fin j, Λ.successiveMin ⟨i.val, by omega⟩
      = (∏ i : Fin j, Λ.successiveMin ⟨i.val, by omega⟩) *
        volume.real (Statement.coordProjection b D I) := by ring
    _ ≤ (N * √(Matrix.det (Statement.gram b I))) *
        volume.real (Statement.coordProjection b D I) := hstep
    _ = N * (√(Matrix.det (Statement.gram b I)) *
        volume.real (Statement.coordProjection b D I)) := by ring

/-! ## Lemma 2.2 in the statement layer's exact shape, from the sharp bound in dimension `j` -/

/-- `N · v / P = 2^j · v / (B_j · P)` for the paper's `N = 2^j/B_j`: the only difference between
`Glue.lean`'s normalisation `N j` and the statement layer's. -/
theorem sharp_div_identity {j : ℕ} (v P : ℝ) :
    ((2 : ℝ) ^ j / unitBallVolume j) * v / P
      = (2 : ℝ) ^ j * v / (unitBallVolume j * P) := by
  rcases eq_or_ne P 0 with hP | hP
  · simp [hP]
  · have hB : (unitBallVolume j) ≠ 0 := ne_of_gt (unitBallVolume_pos j)
    field_simp

/-- **Lemma 2.2 from the sharp Minkowski constant in dimension `j` alone.**  This is the paper's
inequality with its own constant `2^j/B_j`, in the statement layer's exact normalisation
`2^j · Vol_j(D_I) / (B_j · λ₁⋯λ_j)`. -/
theorem lemma_2_2_of_sharp (j : ℕ)
    (hN : ∀ L : Lattice j, (∏ i : Fin j, L.successiveMin i)
      ≤ ((2 : ℝ) ^ j / unitBallVolume j) * L.covol)
    {n : ℕ} (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n))
    (hΛ : Λ.toSubmodule = Submodule.span ℤ (Set.range b))
    (D : Set (Space n)) (hj : 1 ≤ j) (hjn : j ≤ n - 1) :
    V n (b.equivFun '' D) j ≤
      ∑ I ∈ Finset.powersetCard j Finset.univ,
        (2 : ℝ) ^ j * Statement.volDI b D I /
          (unitBallVolume j * ∏ i : Fin j, Λ.successiveMin (Fin.castLE (by omega) i)) := by
  refine le_trans (lemma_2_2_of_bound j ((2 : ℝ) ^ j / unitBallVolume j) hN Λ b hΛ D hj hjn) ?_
  refine Finset.sum_le_sum fun I _ => ?_
  exact le_of_eq (sharp_div_identity _ _)

end

end CountingOMinimal

namespace CountingOMinimal.Statement

open MeasureTheory Set Module

noncomputable section

/-! ## Two unconditional instances of Lemma 2.2 in the statement layer's exact shape -/

/-- **Lemma 2.2 with `j = 1`, for every `n`, with the paper's constant.**  The constant `2^1/B_1`
is `1` and the sharp product bound in dimension one is `λ₁ ≤ det Λ`, so the paper's inequality is
unconditional in this case: for every lattice `Λ ⊆ ℝⁿ`, every basis `b` generating it, every
compact `D` and every `n ≥ 2`,

  `V_1(Ψ(D)) ≤ ∑_{|I|=1} 2 · Vol_1(D_I)/(B_1 · λ₁)`.

This is the statement of `lemma_2_2` with `j := 1` (so `0 < j` and `j ≤ n-1` are `1 ≤ n-1`), and
in particular it needs no Minkowski's second theorem in any dimension `> 1`. -/
theorem lemma_2_2_one {n : ℕ} (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n))
    (hΛ : Λ.toSubmodule = Submodule.span ℤ (Set.range b))
    (hCassels : ∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i)
    (D : Set (Space n)) (hD : IsCompact D) (h : 1 ≤ n - 1) :
    V n (b.equivFun '' D) 1 ≤
      ∑ I ∈ Finset.powersetCard 1 Finset.univ,
        (2 : ℝ) ^ 1 * volDI b D I /
          (unitBallVolume 1 * ∏ i : Fin 1, Λ.successiveMin (Fin.castLE (by omega) i)) :=
  CountingOMinimal.lemma_2_2_of_sharp 1 CountingOMinimal.prod_succMin_le_sharp_one Λ b hΛ D
    le_rfl h

/-- **Lemma 2.2 at `n = 2`**, unconditionally and in exactly the statement layer's shape: the
hypothesis `j ≤ n - 1 = 1` forces `j = 1`, so the instance above is the whole theorem in this
dimension. -/
theorem lemma_2_2_dim_two (Λ : Lattice 2) (b : Basis (Fin 2) ℝ (Space 2))
    (hΛ : Λ.toSubmodule = Submodule.span ℤ (Set.range b))
    (hCassels : ∀ i : Fin 2, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i)
    (D : Set (Space 2)) (hD : IsCompact D) (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ 2 - 1) :
    V 2 (b.equivFun '' D) j ≤
      ∑ I ∈ Finset.powersetCard j Finset.univ,
        (2 : ℝ) ^ j * volDI b D I /
          (unitBallVolume j * ∏ i : Fin j, Λ.successiveMin (Fin.castLE (by omega) i)) := by
  have hj1 : j = 1 := by omega
  subst hj1
  exact lemma_2_2_one Λ b hΛ hCassels D hD (by omega)

end

end CountingOMinimal.Statement

namespace CountingOMinimal

noncomputable section

section Rounding2

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem succMin_projLat_le_six_fifths (L : Submodule ℤ F) {x : F} (hx : x ≠ 0)
    (hxL : x ∈ L) (hx1 : ‖x‖ = succMin L 1) {j : ℕ} (hj : 1 ≤ j)
    (hne : (smSet (projLat L x) j).Nonempty) :
    succMin L (j + 1) ≤ 6 / 5 * succMin (projLat L x) j := by
  classical
  have hWorth : (orthLat x)ᗮ = Submodule.span ℝ {x} := orthLat_orthogonal x
  have hπx : (orthLat x).orthogonalProjectionOnto x = 0 := by
    apply Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
    rw [hWorth]
    exact Submodule.mem_span_singleton_self x
  have key : ∀ ε : ℝ, 0 < ε → succMin L (j + 1) ≤ 6 / 5 * (succMin (projLat L x) j + ε) := by
    intro ε hε
    obtain ⟨lam, hlam, hlt⟩ := exists_lt_succMin_add (projLat L x) hne hε
    obtain ⟨m, hmM, hmi, hmb⟩ := hlam
    have hlift : ∀ i : Fin j, ∃ y : F, y ∈ L ∧ (orthLat x).orthogonalProjectionOnto y = m i := by
      intro i
      have := hmM i
      rw [mem_projLat] at this
      exact this
    choose y hyL hym using hlift
    have hdec : ∀ i : Fin j, ∃ r : ℝ,
        y i = ((orthLat x).orthogonalProjectionOnto (y i) : F) + r • x := by
      intro i
      have hyy : y i - ((orthLat x).orthogonalProjectionOnto (y i) : F) ∈ (orthLat x)ᗮ := by
        exact Submodule.sub_starProjection_mem_orthogonal (K := orthLat x) (y i)
      rw [hWorth] at hyy
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hyy
      exact ⟨r, by rw [hr]; abel⟩
    choose r hr using hdec
    set c : Fin j → ℤ := fun i => round (r i) with hc
    set w : Fin j → F := fun i => y i - (c i : ℝ) • x with hwdef
    have hsmulL : ∀ i, (c i : ℝ) • x ∈ L := by
      intro i
      rw [Int.cast_smul_eq_zsmul ℝ]
      exact L.smul_mem (c i) hxL
    have hwL : ∀ i, w i ∈ L := by
      intro i
      refine L.sub_mem (hyL i) ?_
      exact hsmulL i
    have hπw : ∀ i, (orthLat x).orthogonalProjectionOnto (w i) = m i := by
      intro i
      have hsub : (orthLat x).orthogonalProjectionOnto (w i)
          = (orthLat x).orthogonalProjectionOnto (y i)
            - (c i : ℝ) • (orthLat x).orthogonalProjectionOnto x := by
        have hwi : w i = y i - (c i : ℝ) • x := rfl
        rw [hwi, map_sub, map_smul]
      rw [hsub, hπx, smul_zero, sub_zero, hym i]
    have hwne : ∀ i, w i ≠ 0 := by
      intro i h0
      have hz : m i = 0 := by rw [← hπw i, h0, map_zero]
      exact LinearIndependent.ne_zero i hmi hz
    have hmy : ∀ i, y i = ((m i : orthLat x) : F) + r i • x := by
      intro i
      rw [hr i, hym i]
    have hwnorm : ∀ i, ‖w i‖ ^ 2 ≤ ‖((m i : orthLat x) : F)‖ ^ 2 + ‖x‖ ^ 2 / 4 := by
      intro i
      have hw_eq : w i = ((m i : orthLat x) : F) + (r i - (c i : ℝ)) • x := by
        have h1 : y i - (c i : ℝ) • x = ((m i : orthLat x) : F) + (r i - (c i : ℝ)) • x := by
          rw [hmy i, sub_smul, add_sub_assoc]
        exact h1
      have horth : inner ℝ ((m i : orthLat x) : F) ((r i - (c i : ℝ)) • x) = 0 := by
        rw [inner_smul_right, inner_orthLat_eq_zero (m i).2, mul_zero]
      have hnormsq : ‖w i‖ ^ 2 = ‖((m i : orthLat x) : F)‖ ^ 2
          + ‖(r i - (c i : ℝ)) • x‖ ^ 2 := by
        rw [hw_eq, norm_add_sq (𝕜 := ℝ), horth]
        simp
      have hfrac : |r i - (c i : ℝ)| ≤ 1 / 2 := by
        have hci : c i = round (r i) := rfl
        rw [hci]
        exact abs_sub_round _
      have hfrac2 : (r i - (c i : ℝ)) ^ 2 ≤ 1 / 4 := by
        have h1 := abs_le.mp hfrac
        nlinarith [h1.1, h1.2]
      have hnorms : ‖(r i - (c i : ℝ)) • x‖ = |r i - (c i : ℝ)| * ‖x‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      rw [hnormsq, hnorms, mul_pow, sq_abs]
      nlinarith [norm_nonneg x, hfrac2]
    have hlam_le : ∀ i, succMin L 1 ≤ ‖w i‖ := fun i => succMin_one_le_norm L (hwL i) (hwne i)
    have hwind : LinearIndependent ℝ w := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hsum : (∑ k, g k • m k) = 0 := by
        have h2 : (orthLat x).orthogonalProjectionOnto (∑ k, g k • w k) = 0 := by
          rw [hg, map_zero]
        rw [map_sum] at h2
        rwa [Finset.sum_congr rfl (fun k _ => by rw [map_smul, hπw k])] at h2
      exact (Fintype.linearIndependent_iff.mp hmi) g hsum i
    have hxnotin : x ∉ Submodule.span ℝ (Set.range w) := by
      intro hxspan
      obtain ⟨g, hg⟩ := (mem_span_range_iff_exists_fun ℝ).mp hxspan
      have hsum : (∑ k, g k • m k) = 0 := by
        have h2 : (orthLat x).orthogonalProjectionOnto (∑ k, g k • w k) = 0 := by
          rw [hg]
          exact hπx
        rw [map_sum] at h2
        rwa [Finset.sum_congr rfl (fun k _ => by rw [map_smul, hπw k])] at h2
      have hg0 : ∀ k, g k = 0 := (Fintype.linearIndependent_iff.mp hmi) g hsum
      rw [Finset.sum_congr rfl (fun k _ => by rw [hg0 k, zero_smul]),
        Finset.sum_const_zero] at hg
      exact hx hg.symm
    have hind : LinearIndependent ℝ (Fin.snoc w x) :=
      linearIndependent_finSnoc.mpr ⟨hwind, hxnotin⟩
    set δ : ℝ := succMin (projLat L x) j + ε with hδdef
    have hδpos : 0 < δ := by
      have := succMin_nonneg (projLat L x) hj
      rw [hδdef]; linarith
    have hmδ : ∀ i, ‖((m i : orthLat x) : F)‖ ≤ δ := fun i =>
      (hmb i).trans (le_of_lt (by rw [hδdef]; linarith))
    have hlamnn : 0 ≤ succMin L 1 := succMin_nonneg L one_pos
    have hx2 : ‖x‖ ^ 2 = (succMin L 1) ^ 2 := by rw [hx1]
    have hδ2 : 3 / 4 * (succMin L 1) ^ 2 ≤ δ ^ 2 := by
      have h1 : (succMin L 1) ^ 2 ≤ ‖w ⟨0, hj⟩‖ ^ 2 :=
        pow_le_pow_left₀ hlamnn (hlam_le ⟨0, hj⟩) 2
      have h2 := hwnorm ⟨0, hj⟩
      have h3 : ‖((m ⟨0, hj⟩ : orthLat x) : F)‖ ≤ δ := hmδ _
      nlinarith [norm_nonneg ((m ⟨0, hj⟩ : orthLat x) : F)]
    have sq_le_of_sq_le {a : ℝ} (ha : 0 ≤ a) (h : a ^ 2 ≤ (6 / 5 * δ) ^ 2) : a ≤ 6 / 5 * δ := by
      have h6 := sq_le_sq.mp h
      rwa [abs_of_nonneg ha, abs_of_nonneg (by positivity)] at h6
    have hxb : ‖x‖ ≤ 6 / 5 * δ := sq_le_of_sq_le (norm_nonneg x) (by nlinarith [hδ2, hx2])
    have hwb : ∀ i, ‖w i‖ ≤ 6 / 5 * δ := fun i =>
      sq_le_of_sq_le (norm_nonneg _)
        (by nlinarith [hwnorm i, hmδ i, hδ2, hx2, norm_nonneg ((m i : orthLat x) : F)])
    refine succMin_le L (Nat.succ_pos j) ⟨Fin.snoc w x, ?_, hind, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · rw [Fin.snoc_last]; exact hxL
      · rw [Fin.snoc_castSucc]; exact hwL k
    · intro i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · rw [Fin.snoc_last]; exact hxb
      · rw [Fin.snoc_castSucc]; exact hwb k
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h := key (ε * 5 / 6) (by positivity)
  have heq : 6 / 5 * (succMin (projLat L x) j + ε * 5 / 6)
      = 6 / 5 * succMin (projLat L x) j + ε := by ring
  linarith



end Rounding2

/-! ## `B_2 = π` -/

/-- The statement layer's `unitBallVolume 2` is `π`: Mathlib's `volume_closedBall_fin_two`. -/
theorem unitBallVolume_two : unitBallVolume 2 = Real.pi := by
  have hcont : Continuous (eucNorm (n := 2)) := by
    unfold eucNorm
    fun_prop
  have hmeas : MeasurableSet {x : Space 2 | eucNorm x ≤ 1} :=
    isClosed_le hcont continuous_const |>.measurableSet
  have hpre : (euclidEquiv 2) ⁻¹' {x : Space 2 | eucNorm x ≤ 1}
      = {y : EuclideanSpace ℝ (Fin 2) | ‖y‖ ≤ 1} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, euclidEquiv_apply, eucNorm_ofLp]
  have hcb : {y : EuclideanSpace ℝ (Fin 2) | ‖y‖ ≤ 1} = Metric.closedBall 0 1 := by
    ext y
    simp [Metric.mem_closedBall, dist_eq_norm]
  have hstep : volume {x : Space 2 | eucNorm x ≤ 1}
      = volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [← (measurePreserving_euclidEquiv 2).measure_preimage hmeas.nullMeasurableSet, hpre, hcb]
  rw [unitBallVolume, measureReal_def, hstep, EuclideanSpace.volume_closedBall_fin_two]
  simp
  positivity

/-! ## Minkowski's second theorem in dimension two, with a constant below the paper's `4/π` -/

/-- **The product bound in dimension `2`.**  With the sharper rounding factor `6/5` (`< 4/π`),
Minkowski's second theorem in dimension two holds with the constant `6/5`. -/
theorem prod_succMin_two_le {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} [DiscreteTopology L]
    [IsZLattice ℝ L] :
    (∏ i : Fin 2, succMin L (i.val + 1)) ≤ (6 / 5) * ZLattice.covolume L := by
  classical
  obtain ⟨y, hyL, hy0, hmin⟩ := exists_shortest L (by norm_num : 0 < 2)
  haveI hdiscP : DiscreteTopology (projLat L y) :=
    MinkowskiFinal.discreteTopology_projLat hyL hy0 hmin
  haveI hZL : IsZLattice ℝ (projLat L y) := ⟨span_projLat L y⟩
  have hlam1 : succMin L 1 = ‖y‖ := by
    refine le_antisymm (succMin_one_le_norm L hyL hy0) ?_
    refine le_csInf (smSet_nonempty_of_isZLattice L (by simp)) ?_
    rintro lam ⟨v, hv, hli, hb⟩
    exact (hmin (v ⟨0, one_pos⟩) (hv _) (LinearIndependent.ne_zero _ hli)).trans (hb _)
  haveI hfact : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
  have hfin : finrank ℝ (orthLat y) = 1 :=
    Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) hy0
  let e : OrthonormalBasis (Fin 1) ℝ (orthLat y) :=
    (stdOrthonormalBasis ℝ (orthLat y)).reindex (finCongr hfin)
  haveI hMd : DiscreteTopology (projCoords L y e) :=
    ZLattice.comap_discreteTopology ℝ (projLat L y) (e.repr.symm).continuous
      (e.repr.symm).injective
  haveI hMZ : IsZLattice ℝ (projCoords L y e) :=
    instIsZLatticeComap (K := ℝ) (L := projLat L y) (e := e.repr.symm.toContinuousLinearEquiv)
  have hne : (smSet (projLat L y) 1).Nonempty := by
    rw [← smSet_comap (projLat L y) e.repr.symm]
    exact smSet_nonempty_of_isZLattice (projCoords L y e) (by simp)
  have hround := succMin_projLat_le_six_fifths L hy0 hyL hlam1.symm (j := 1) le_rfl hne
  rw [← succMin_comap (projLat L y) e.repr.symm 1] at hround
  have hbase : succMin (projCoords L y e) 1 ≤ ZLattice.covolume (projCoords L y e) :=
    succMin_one_le_covolume_one_dim (projCoords L y e)
  have hcov := MinkowskiFinal.hcovol_unconditional 0 L ‹IsZLattice ℝ L› y hyL hy0 hmin e
  have hnn : (0 : ℝ) ≤ ‖y‖ := norm_nonneg y
  have hc65 : (0 : ℝ) < 6 / 5 := by norm_num
  have hsplit : (∏ i : Fin 2, succMin L (i.val + 1)) = succMin L 1 * succMin L 2 := by
    rw [Fin.prod_univ_two]
    norm_num
  have h1 : succMin L 2 ≤ 6 / 5 * succMin (projCoords L y e) 1 := hround
  have h4 : succMin L 2 ≤ 6 / 5 * ZLattice.covolume (projCoords L y e) :=
    le_trans h1 (mul_le_mul_of_nonneg_left hbase hc65.le)
  have h5 : ‖y‖ * succMin L 2
      ≤ ‖y‖ * (6 / 5 * ZLattice.covolume (projCoords L y e)) :=
    mul_le_mul_of_nonneg_left h4 hnn
  have h6 : ZLattice.covolume (projCoords L y e)
      = ZLattice.covolume (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap) := rfl
  rw [h6] at h5
  rw [hsplit, hlam1, hcov]
  refine le_trans h5 (le_of_eq ?_)
  ring

end

end CountingOMinimal

namespace CountingOMinimal

noncomputable section

/-- **The paper's sharp product bound in dimension two**: `λ₁λ₂ ≤ (2^2/B_2) · det Λ` for every
two-dimensional lattice, because `2^2/B_2 = 4/π ≥ 6/5`. -/
theorem prod_succMin_le_sharp_two (Λ : Lattice 2) :
    (∏ i : Fin 2, Λ.successiveMin i) ≤ ((2 : ℝ) ^ 2 / unitBallVolume 2) * Λ.covol := by
  haveI := subE_discrete Λ
  haveI := subE_isZLattice Λ
  have h := prod_succMin_two_le (L := subE 2 Λ)
  rw [covol_subE] at h
  have hprod : (∏ i : Fin 2, Λ.successiveMin i)
      = ∏ i : Fin 2, succMin (subE 2 Λ) (i.val + 1) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    exact (succMin_subE Λ i).symm
  have hB : unitBallVolume 2 ≤ 10 / 3 := by
    rw [unitBallVolume_two]
    linarith [Real.pi_lt_d2]
  have hc : (6 / 5 : ℝ) ≤ (2 : ℝ) ^ 2 / unitBallVolume 2 := by
    rw [le_div_iff₀ (unitBallVolume_pos 2)]
    nlinarith [hB]
  calc (∏ i : Fin 2, Λ.successiveMin i)
      = ∏ i : Fin 2, succMin (subE 2 Λ) (i.val + 1) := hprod
    _ ≤ (6 / 5) * Λ.covol := h
    _ ≤ ((2 : ℝ) ^ 2 / unitBallVolume 2) * Λ.covol :=
        mul_le_mul_of_nonneg_right hc Λ.covol_pos.le

end

end CountingOMinimal

namespace CountingOMinimal.Statement

open MeasureTheory Set Module

noncomputable section

/-- **Lemma 2.2 with `j = 2`, for every `n`, with the paper's constant** `2^2/B_2 = 4/π`. -/
theorem lemma_2_2_two {n : ℕ} (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n))
    (hΛ : Λ.toSubmodule = Submodule.span ℤ (Set.range b))
    (hCassels : ∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i)
    (D : Set (Space n)) (hD : IsCompact D) (h : 2 ≤ n - 1) :
    V n (b.equivFun '' D) 2 ≤
      ∑ I ∈ Finset.powersetCard 2 Finset.univ,
        (2 : ℝ) ^ 2 * volDI b D I /
          (unitBallVolume 2 * ∏ i : Fin 2, Λ.successiveMin (Fin.castLE (by omega) i)) :=
  CountingOMinimal.lemma_2_2_of_sharp 2 CountingOMinimal.prod_succMin_le_sharp_two Λ b hΛ D
    (by norm_num) h

/-- **Lemma 2.2 at `n = 3`**, unconditionally and in exactly the statement layer's shape: the
hypothesis `j ≤ n - 1 = 2` leaves the two cases `j = 1` and `j = 2`, both of which are
unconditional. -/
theorem lemma_2_2_dim_three (Λ : Lattice 3) (b : Basis (Fin 3) ℝ (Space 3))
    (hΛ : Λ.toSubmodule = Submodule.span ℤ (Set.range b))
    (hCassels : ∀ i : Fin 3, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i)
    (D : Set (Space 3)) (hD : IsCompact D) (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ 3 - 1) :
    V 3 (b.equivFun '' D) j ≤
      ∑ I ∈ Finset.powersetCard j Finset.univ,
        (2 : ℝ) ^ j * volDI b D I /
          (unitBallVolume j * ∏ i : Fin j, Λ.successiveMin (Fin.castLE (by omega) i)) := by
  have hj2 : j = 1 ∨ j = 2 := by omega
  rcases hj2 with rfl | rfl
  · exact lemma_2_2_one Λ b hΛ hCassels D hD (by omega)
  · exact lemma_2_2_two Λ b hΛ hCassels D hD (by omega)

end

end CountingOMinimal.Statement

namespace CountingOMinimal

noncomputable section

/-- `unitBallVolume n` is the Lebesgue volume of the closed Euclidean unit ball of `ℝⁿ`, read
through the isometry `EuclideanSpace ℝ (Fin n) ≃ Space n`. -/
theorem unitBallVolume_eq_closedBall (n : ℕ) :
    unitBallVolume n
      = (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
  have hcont : Continuous (eucNorm (n := n)) := by
    unfold eucNorm
    fun_prop
  have hmeas : MeasurableSet {x : Space n | eucNorm x ≤ 1} :=
    isClosed_le hcont continuous_const |>.measurableSet
  have hpre : (euclidEquiv n) ⁻¹' {x : Space n | eucNorm x ≤ 1}
      = {y : EuclideanSpace ℝ (Fin n) | ‖y‖ ≤ 1} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, euclidEquiv_apply, eucNorm_ofLp]
  have hcb : {y : EuclideanSpace ℝ (Fin n) | ‖y‖ ≤ 1}
      = Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    ext y
    simp [Metric.mem_closedBall, dist_eq_norm]
  have hstep : volume {x : Space n | eucNorm x ≤ 1}
      = volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rw [← (measurePreserving_euclidEquiv n).measure_preimage hmeas.nullMeasurableSet, hpre, hcb]
  rw [unitBallVolume, measureReal_def, hstep]

/-- `B_3 = 4π/3`. -/
theorem unitBallVolume_three : unitBallVolume 3 = 4 * Real.pi / 3 := by
  have h : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
      = ENNReal.ofReal (4 * Real.pi / 3) := by
    rw [EuclideanSpace.volume_closedBall_fin_three,
      show ENNReal.ofReal (1 : ℝ) = 1 by simp, one_pow, one_mul]
    congr 1
    ring
  rw [unitBallVolume_eq_closedBall, h, ENNReal.toReal_ofReal (by positivity)]

/-- `B_4 = π²/2`. -/
theorem unitBallVolume_four : unitBallVolume 4 = Real.pi ^ 2 / 2 := by
  have h : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
      = ENNReal.ofReal (Real.pi ^ 2 / 2) := by
    have h4 := InnerProductSpace.volume_closedBall_of_dim_even
      (E := EuclideanSpace ℝ (Fin 4)) (k := 2) (by simp) (0 : EuclideanSpace ℝ (Fin 4)) 1
    rw [h4, show ENNReal.ofReal (1 : ℝ) = 1 by simp, one_pow, one_mul,
      show Nat.factorial 2 = 2 from rfl]
    norm_num
  rw [unitBallVolume_eq_closedBall, h, ENNReal.toReal_ofReal (by positivity)]

/-- The Minkowski constant `(6/5)^(n(n-1)/2)` produced by the sharper rounding step. -/
def minkC : ℕ → ℝ
  | 0 => 1
  | (n + 1) => (6 / 5) ^ n * minkC n

theorem minkC_pos (N : ℕ) : 0 < minkC N := by
  induction N with
  | zero => norm_num [minkC]
  | succ n ih => rw [minkC]; positivity

theorem minkowski_step_six_fifths (N : ℕ)
    (ih : ∀ (M : Submodule ℤ (EuclideanSpace ℝ (Fin (N + 1)))), ∀ [DiscreteTopology M],
      IsZLattice ℝ M →
      (∏ i : Fin (N + 1), succMin M (i.val + 1)) ≤ minkC (N + 1) * ZLattice.covolume M)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin (N + 2)))) (hdisc : DiscreteTopology L)
    (hL : IsZLattice ℝ L) (y : EuclideanSpace ℝ (Fin (N + 2))) (hyL : y ∈ L) (hy0 : y ≠ 0)
    (hmin : ∀ v ∈ L, v ≠ 0 → ‖y‖ ≤ ‖v‖)
    (hdiscP : DiscreteTopology (projLat L y))
    (hspanP : Submodule.span ℝ (projLat L y : Set (orthLat y)) = ⊤)
    (e : OrthonormalBasis (Fin (N + 1)) ℝ (orthLat y))
    (hcovol : ZLattice.covolume L = ‖y‖ * ZLattice.covolume (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap)) :
    (∏ i : Fin (N + 2), succMin L (i.val + 1)) ≤ minkC (N + 2) * ZLattice.covolume L := by
  classical
  haveI := hdisc
  haveI := hdiscP
  haveI hZL : IsZLattice ℝ (projLat L y) := ⟨hspanP⟩
  haveI hMd : DiscreteTopology (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap) :=
    ZLattice.comap_discreteTopology ℝ (projLat L y) (e.repr.symm).continuous
      (e.repr.symm).injective
  haveI hMZ : IsZLattice ℝ (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap) :=
    instIsZLatticeComap (K := ℝ) (L := projLat L y) (e := e.repr.symm.toContinuousLinearEquiv)
  have ihM := ih (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap) hMZ
  -- `λ₁(L) = ‖y‖`
  have hlam1 : succMin L 1 = ‖y‖ := by
    refine le_antisymm (succMin_one_le_norm L hyL hy0) ?_
    refine le_csInf (smSet_nonempty_of_isZLattice L (by simp)) ?_
    rintro lam ⟨v, hv, hli, hb⟩
    exact (hmin (v ⟨0, one_pos⟩) (hv _) (LinearIndependent.ne_zero _ hli)).trans (hb _)
  -- product splitting
  have hsplit : (∏ i : Fin (N + 2), succMin L (i.val + 1))
      = succMin L 1 * ∏ j : Fin (N + 1), succMin L (j.val + 1 + 1) := by
    rw [Fin.prod_univ_succ]
    congr 2 with j
  -- the rounding lemma, termwise
  have hround : ∀ j : Fin (N + 1),
      succMin L (j.val + 1 + 1) ≤ 6 / 5 * succMin (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap) (j.val + 1) := by
    intro j
    have hj1 : 1 ≤ j.val + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have hne' : (smSet (projLat L y) (j.val + 1)).Nonempty := by
      rw [← smSet_comap (projLat L y) e.repr.symm]
      have hdim : finrank ℝ (EuclideanSpace ℝ (Fin (N + 1))) = N + 1 := by simp
      exact smSet_nonempty_of_isZLattice (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap)
        (by rw [hdim]; exact Nat.succ_le_succ (Fin.is_le j))
    have h := succMin_projLat_le_six_fifths L hy0 hyL hlam1.symm hj1 hne'
    rwa [← succMin_comap (projLat L y) e.repr.symm (j.val + 1)] at h
  -- assemble
  have hfin2 : (6 / 5) ^ (N + 1) * minkC (N + 1) = minkC (N + 2) := by
    simp only [minkC]
  rw [hsplit, hlam1]
  -- the four estimates
  have step1 : ‖y‖ * ∏ j : Fin (N + 1), succMin L (j.val + 1 + 1)
      ≤ ‖y‖ * ∏ j : Fin (N + 1), (6 / 5 * succMin (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap) (j.val + 1)) := by
    refine mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun i _ => succMin_nonneg L (Nat.succ_pos _))
        (fun i _ => hround i)) (norm_nonneg y)
  have step2 : ‖y‖ * ∏ j : Fin (N + 1), (6 / 5 * succMin (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap) (j.val + 1))
      = ‖y‖ * ((6 / 5) ^ (N + 1)
          * ∏ j : Fin (N + 1), succMin (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap) (j.val + 1)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have step3 : ‖y‖ * ((6 / 5) ^ (N + 1)
        * ∏ j : Fin (N + 1), succMin (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap) (j.val + 1))
      ≤ ‖y‖ * ((6 / 5) ^ (N + 1)
        * (minkC (N + 1) * ZLattice.covolume (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap))) := by
    have h1 : (0:ℝ) < (6/5)^(N+1) := by positivity
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ihM h1.le) (norm_nonneg y)
  have step4 : ‖y‖ * ((6 / 5) ^ (N + 1)
        * (minkC (N + 1) * ZLattice.covolume (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap)))
      = ((6 / 5) ^ (N + 1) * minkC (N + 1))
        * (‖y‖ * ZLattice.covolume (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap)) := by
    ring
  have step5 : ((6 / 5) ^ (N + 1) * minkC (N + 1))
        * (‖y‖ * ZLattice.covolume (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap))
      = minkC (N + 2) * ZLattice.covolume L := by
    rw [hcovol, hfin2]
  linarith [step1, step2, step3, step4, step5]

/-- **The transport in every dimension** with the constant `(6/5)^(n(n-1)/2)`, the projected
lattice's three inputs being discharged by `MinkowskiFinal`/`ProjLat`. -/
theorem prod_succMin_le_minkC_abs :
    ∀ (N : ℕ) (L : Submodule ℤ (EuclideanSpace ℝ (Fin (N + 1)))), ∀ [DiscreteTopology L],
      IsZLattice ℝ L →
      (∏ i : Fin (N + 1), succMin L (i.val + 1)) ≤ minkC (N + 1) * ZLattice.covolume L := by
  intro N
  induction N with
  | zero =>
    intro L hd hL
    haveI := hd
    have h := succMin_one_le_covolume_one_dim L
    rw [Fin.prod_univ_one]
    simpa [minkC] using h
  | succ N ih =>
    intro L hd hL
    haveI := hd
    obtain ⟨y, hyL, hy0, hmin⟩ := exists_shortest L (by omega)
    have hdim : finrank ℝ (EuclideanSpace ℝ (Fin (N + 1 + 1))) = N + 1 + 1 := by simp
    haveI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (N + 1 + 1))) = (N + 1) + 1) :=
      ⟨by rw [hdim]⟩
    have hfin : finrank ℝ (orthLat y) = N + 1 :=
      Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) hy0
    let e : OrthonormalBasis (Fin (N + 1)) ℝ (orthLat y) :=
      (stdOrthonormalBasis ℝ (orthLat y)).reindex (finCongr hfin)
    exact minkowski_step_six_fifths N ih L hd hL y hyL hy0 hmin
      (MinkowskiFinal.discreteTopology_projLat hyL hy0 hmin) (span_projLat L y) e
      (MinkowskiFinal.hcovol_unconditional N L hL y hyL hy0 hmin e)

/-- The transport for the repository's `Lattice`. -/
theorem prod_succMin_le_minkC {n : ℕ} (hn : 0 < n) (Λ : Lattice n) :
    (∏ i : Fin n, Λ.successiveMin i) ≤ minkC n * Λ.covol := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  haveI := subE_discrete Λ
  haveI := subE_isZLattice Λ
  have h := prod_succMin_le_minkC_abs N (subE (N + 1) Λ) ‹IsZLattice ℝ (subE (N + 1) Λ)›
  rw [covol_subE] at h
  simpa [succMin_subE] using h

/-- `(6/5)^3 = 216/125 ≤ 2^3/B_3 = 6/π`: the paper's sharp product bound in dimension three. -/
theorem prod_succMin_le_sharp_three (Λ : Lattice 3) :
    (∏ i : Fin 3, Λ.successiveMin i) ≤ ((2 : ℝ) ^ 3 / unitBallVolume 3) * Λ.covol := by
  have hL := prod_succMin_le_minkC (by norm_num) Λ
  have hc : minkC 3 ≤ (2 : ℝ) ^ 3 / unitBallVolume 3 := by
    rw [unitBallVolume_three]
    have hp := Real.pi_lt_d2
    have h3 : (0:ℝ) < 4 * Real.pi / 3 := by positivity
    rw [le_div_iff₀ h3]
    simp only [minkC]
    nlinarith [hp, Real.pi_pos]
  calc (∏ i : Fin 3, Λ.successiveMin i) ≤ minkC 3 * Λ.covol := hL
    _ ≤ ((2 : ℝ) ^ 3 / unitBallVolume 3) * Λ.covol :=
        mul_le_mul_of_nonneg_right hc Λ.covol_pos.le

/-- `(6/5)^6 ≤ 2^4/B_4 = 32/π²`: the paper's sharp product bound in dimension four. -/
theorem prod_succMin_le_sharp_four (Λ : Lattice 4) :
    (∏ i : Fin 4, Λ.successiveMin i) ≤ ((2 : ℝ) ^ 4 / unitBallVolume 4) * Λ.covol := by
  have hL := prod_succMin_le_minkC (by norm_num) Λ
  have hc : minkC 4 ≤ (2 : ℝ) ^ 4 / unitBallVolume 4 := by
    rw [unitBallVolume_four]
    have hp := Real.pi_lt_d2
    have hp2 : Real.pi ^ 2 ≤ 9.9225 := by nlinarith [hp, Real.pi_pos]
    have h3 : (0:ℝ) < Real.pi ^ 2 / 2 := by positivity
    rw [le_div_iff₀ h3]
    simp only [minkC]
    nlinarith
  calc (∏ i : Fin 4, Λ.successiveMin i) ≤ minkC 4 * Λ.covol := hL
    _ ≤ ((2 : ℝ) ^ 4 / unitBallVolume 4) * Λ.covol :=
        mul_le_mul_of_nonneg_right hc Λ.covol_pos.le

end

end CountingOMinimal

namespace CountingOMinimal.Statement

open MeasureTheory Set Module

noncomputable section

/-- **Lemma 2.2 with `j = 3`, for every `n`, with the paper's constant** `2^3/B_3 = 6/π`. -/
theorem lemma_2_2_three {n : ℕ} (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n))
    (hΛ : Λ.toSubmodule = Submodule.span ℤ (Set.range b))
    (hCassels : ∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i)
    (D : Set (Space n)) (hD : IsCompact D) (h : 3 ≤ n - 1) :
    V n (b.equivFun '' D) 3 ≤
      ∑ I ∈ Finset.powersetCard 3 Finset.univ,
        (2 : ℝ) ^ 3 * volDI b D I /
          (unitBallVolume 3 * ∏ i : Fin 3, Λ.successiveMin (Fin.castLE (by omega) i)) :=
  CountingOMinimal.lemma_2_2_of_sharp 3 CountingOMinimal.prod_succMin_le_sharp_three Λ b hΛ D
    (by norm_num) h

/-- **Lemma 2.2 at `n = 4`**, unconditionally and in exactly the statement layer's shape. -/
theorem lemma_2_2_dim_four (Λ : Lattice 4) (b : Basis (Fin 4) ℝ (Space 4))
    (hΛ : Λ.toSubmodule = Submodule.span ℤ (Set.range b))
    (hCassels : ∀ i : Fin 4, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i)
    (D : Set (Space 4)) (hD : IsCompact D) (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ 4 - 1) :
    V 4 (b.equivFun '' D) j ≤
      ∑ I ∈ Finset.powersetCard j Finset.univ,
        (2 : ℝ) ^ j * volDI b D I /
          (unitBallVolume j * ∏ i : Fin j, Λ.successiveMin (Fin.castLE (by omega) i)) := by
  have h123 : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases h123 with rfl | rfl | rfl
  · exact lemma_2_2_one Λ b hΛ hCassels D hD (by omega)
  · exact lemma_2_2_two Λ b hΛ hCassels D hD (by omega)
  · exact lemma_2_2_three Λ b hΛ hCassels D hD (by omega)

end

end CountingOMinimal.Statement

#print axioms CountingOMinimal.unitBallVolume_three
#print axioms CountingOMinimal.unitBallVolume_four
#print axioms CountingOMinimal.minkC_pos
#print axioms CountingOMinimal.minkowski_step_six_fifths
#print axioms CountingOMinimal.prod_succMin_le_minkC_abs
#print axioms CountingOMinimal.prod_succMin_le_minkC
#print axioms CountingOMinimal.prod_succMin_le_sharp_three
#print axioms CountingOMinimal.Statement.lemma_2_2_three
#print axioms CountingOMinimal.Statement.lemma_2_2_dim_four

namespace CountingOMinimal.Statement

open MeasureTheory Set Module

noncomputable section

/-- **Lemma 2.2 with `j = 4`, for every `n`, with the paper's constant** `2^4/B_4 = 32/π²`. -/
theorem lemma_2_2_four {n : ℕ} (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n))
    (hΛ : Λ.toSubmodule = Submodule.span ℤ (Set.range b))
    (hCassels : ∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i)
    (D : Set (Space n)) (hD : IsCompact D) (h : 4 ≤ n - 1) :
    V n (b.equivFun '' D) 4 ≤
      ∑ I ∈ Finset.powersetCard 4 Finset.univ,
        (2 : ℝ) ^ 4 * volDI b D I /
          (unitBallVolume 4 * ∏ i : Fin 4, Λ.successiveMin (Fin.castLE (by omega) i)) :=
  CountingOMinimal.lemma_2_2_of_sharp 4 CountingOMinimal.prod_succMin_le_sharp_four Λ b hΛ D
    (by norm_num) h

/-- **Lemma 2.2 at `n = 5`**, unconditionally and in exactly the statement layer's shape. -/
theorem lemma_2_2_dim_five (Λ : Lattice 5) (b : Basis (Fin 5) ℝ (Space 5))
    (hΛ : Λ.toSubmodule = Submodule.span ℤ (Set.range b))
    (hCassels : ∀ i : Fin 5, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i)
    (D : Set (Space 5)) (hD : IsCompact D) (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ 5 - 1) :
    V 5 (b.equivFun '' D) j ≤
      ∑ I ∈ Finset.powersetCard j Finset.univ,
        (2 : ℝ) ^ j * volDI b D I /
          (unitBallVolume j * ∏ i : Fin j, Λ.successiveMin (Fin.castLE (by omega) i)) := by
  have h1234 : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases h1234 with rfl | rfl | rfl | rfl
  · exact lemma_2_2_one Λ b hΛ hCassels D hD (by omega)
  · exact lemma_2_2_two Λ b hΛ hCassels D hD (by omega)
  · exact lemma_2_2_three Λ b hΛ hCassels D hD (by omega)
  · exact lemma_2_2_four Λ b hΛ hCassels D hD (by omega)

end

end CountingOMinimal.Statement

#print axioms CountingOMinimal.unitBallVolume_eq_closedBall
#print axioms CountingOMinimal.unitBallVolume_three
#print axioms CountingOMinimal.unitBallVolume_four
#print axioms CountingOMinimal.minkC_pos
#print axioms CountingOMinimal.minkowski_step_six_fifths
#print axioms CountingOMinimal.prod_succMin_le_minkC_abs
#print axioms CountingOMinimal.prod_succMin_le_minkC
#print axioms CountingOMinimal.prod_succMin_le_sharp_three
#print axioms CountingOMinimal.prod_succMin_le_sharp_four
#print axioms CountingOMinimal.Statement.lemma_2_2_three
#print axioms CountingOMinimal.Statement.lemma_2_2_four
#print axioms CountingOMinimal.Statement.lemma_2_2_dim_four
#print axioms CountingOMinimal.Statement.lemma_2_2_dim_five

-- Expected types of the named instances (checked by elaboration, not by eye).
#check @CountingOMinimal.Statement.lemma_2_2_one
#check @CountingOMinimal.Statement.lemma_2_2_two
#check @CountingOMinimal.Statement.lemma_2_2_three
#check @CountingOMinimal.Statement.lemma_2_2_four
#check @CountingOMinimal.Statement.lemma_2_2_dim_two
#check @CountingOMinimal.Statement.lemma_2_2_dim_five

#print axioms CountingOMinimal.unitBallVolume_one
#print axioms CountingOMinimal.prod_succMin_le_sharp_one
#print axioms CountingOMinimal.prod_succMin_le_sqrt_det_gram_dim
#print axioms CountingOMinimal.lemma_2_2_of_bound
#print axioms CountingOMinimal.lemma_2_2_of_sharp
#print axioms CountingOMinimal.succMin_projLat_le_six_fifths
#print axioms CountingOMinimal.unitBallVolume_two
#print axioms CountingOMinimal.prod_succMin_two_le
#print axioms CountingOMinimal.prod_succMin_le_sharp_two
#print axioms CountingOMinimal.Statement.lemma_2_2_one
#print axioms CountingOMinimal.Statement.lemma_2_2_two
#print axioms CountingOMinimal.Statement.lemma_2_2_dim_two
#print axioms CountingOMinimal.Statement.lemma_2_2_dim_three
