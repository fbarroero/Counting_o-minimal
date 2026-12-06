/-
Copyright: TBD (the repository has no licence or copyright holder yet).

# Towards Minkowski's second theorem: the successive-minima layer and the rounding lemma

This file proves, from scratch (Mathlib + `CountingOMinimal.*` only, no `sorry`, no `axiom`),
the two ingredients of an induction proof of Minkowski's second theorem

  `∏ i, λ_i(Λ) ≤ N₀ · det Λ`  with  `N₀ = (4/3)^(n(n-1)/2)`,

namely

* `smSet`, `succMin` and their basic API for a `ℤ`-submodule of an arbitrary finite-dimensional
  real inner product space `E` (`succMin_mono`, `succMin_pos`, `succMin_le`,
  `exists_lt_succMin_add`, `smSet_nonempty_of_isZLattice`, `succMin_one_le_norm`,
  `exists_norm_pos_submodule`);
* the **rounding lemma** `succMin_projLat_le`: if `x ∈ L` is a non-zero lattice vector with
  `‖x‖ ≤ 11/10 · λ_1(L)`, then for `1 ≤ j`

    `λ_{j+1}(L) ≤ 4/3 · λ_j(π L)`,

  where `π L ⊆ x^⊥` is the orthogonal projection of `L` (this is the only *mathematical*
  content of the induction step);
* invariance of the successive minima under linear isometries (`succMin_comap`).

The induction itself, and the reduction to the repository's `Lattice n`, are recorded in
`README.md` in this directory: they need one further lemma package, the *projection bridge*
(discreteness of `π L`, that it spans `x^⊥`, and `covol(π L)·‖x‖ ≤ covol L`), which is the
only remaining gap.  Note that `succMin_projLat_le` does **not** need `π L` to be discrete:
its hypothesis `(smSet (projLat L x) j).Nonempty` is the only requirement on `π L`.

## Main results

* `exists_norm_pos_submodule`: a discrete subgroup has no vectors of arbitrarily small norm.
* `succMin_pos`: `0 < λ_k` for a discrete `L` (any `k ≥ 1`) with `smSet L k` non-empty.
* `smSet_nonempty_of_isZLattice`: `k ≤ finrank ℝ E` gives `k` independent vectors in `L`.
* `exists_lt_succMin_add`: the infimum defining `λ_k` is approached.
* `succMin_projLat_le`: the rounding lemma, with the explicit constant `4/3`.
* `succMin_comap`: `λ_k` is invariant under linear isometries.
-/
import CountingOMinimal.Section2.Foundation
import CountingOMinimal.Section2.Foundation

open MeasureTheory Set Submodule Module
open scoped Pointwise

namespace CountingOMinimal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The set of `λ` such that `k` linearly independent vectors of `L` have norm `≤ λ`. -/
def smSet (L : Submodule ℤ E) (k : ℕ) : Set ℝ :=
  {lam | ∃ v : Fin k → E, (∀ i, v i ∈ L) ∧ LinearIndependent ℝ v ∧ ∀ i, ‖v i‖ ≤ lam}

/-- The `k`-th successive minimum of `L`. -/
def succMin (L : Submodule ℤ E) (k : ℕ) : ℝ := sInf (smSet L k)

theorem smSet_mono (L : Submodule ℤ E) {k k' : ℕ} (h : k ≤ k') : smSet L k' ⊆ smSet L k := by
  rintro lam ⟨v, hv, hli, hb⟩
  refine ⟨fun i => v ⟨i.val, lt_of_lt_of_le i.isLt h⟩, fun i => hv _, ?_, fun i => hb _⟩
  exact hli.comp _ fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)

theorem smSet_bddBelow (L : Submodule ℤ E) {k : ℕ} (hk : 0 < k) : BddBelow (smSet L k) :=
  ⟨0, by rintro lam ⟨v, -, -, hb⟩; exact (norm_nonneg _).trans (hb ⟨0, hk⟩)⟩

theorem succMin_mono (L : Submodule ℤ E) {k k' : ℕ} (hk : 0 < k) (h : k ≤ k')
    (hne : (smSet L k').Nonempty) : succMin L k ≤ succMin L k' :=
  csInf_le_csInf (smSet_bddBelow L hk) hne (smSet_mono L h)

theorem succMin_le (L : Submodule ℤ E) {k : ℕ} (hk : 0 < k) {c : ℝ} (h : c ∈ smSet L k) :
    succMin L k ≤ c := csInf_le (smSet_bddBelow L hk) h

theorem smSet_nonneg (L : Submodule ℤ E) {k : ℕ} (hk : 0 < k) {lam : ℝ}
    (h : lam ∈ smSet L k) : 0 ≤ lam := by
  obtain ⟨v, -, -, hb⟩ := h
  exact (norm_nonneg _).trans (hb ⟨0, hk⟩)

theorem succMin_nonneg (L : Submodule ℤ E) {k : ℕ} (hk : 0 < k) : 0 ≤ succMin L k :=
  Real.sInf_nonneg fun _ hx => smSet_nonneg L hk hx

/-- For every `ε > 0` some `λ ∈ smSet L k` is below `succMin L k + ε`. -/
theorem exists_lt_succMin_add (L : Submodule ℤ E) {k : ℕ} (hne : (smSet L k).Nonempty)
    {ε : ℝ} (hε : 0 < ε) : ∃ lam ∈ smSet L k, lam < succMin L k + ε :=
  exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)

/-- A non-zero lattice vector has norm at least the first successive minimum. -/
theorem succMin_one_le_norm (L : Submodule ℤ E) {y : E} (hy : y ∈ L) (hy0 : y ≠ 0) :
    succMin L 1 ≤ ‖y‖ := by
  refine succMin_le L one_pos ?_
  exact ⟨fun _ => y, fun _ => hy, linearIndependent_unique_iff.mpr hy0, fun _ => le_rfl⟩

/-- A lattice has no non-zero vector of arbitrarily small length. -/
theorem exists_norm_pos_submodule (L : Submodule ℤ E) [DiscreteTopology L] :
    ∃ r : ℝ, 0 < r ∧ ∀ x : E, x ∈ L → ‖x‖ < r → x = 0 := by
  have hopen : IsOpen ({0} : Set ↥L) := isOpen_discrete _
  rw [isOpen_induced_iff] at hopen
  obtain ⟨U, hU, hUeq⟩ := hopen
  have h0 : (⟨0, L.zero_mem⟩ : L) ∈ Subtype.val ⁻¹' U := by
    rw [hUeq]; exact rfl
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU 0 h0
  refine ⟨r, hr, fun x hx hlt => ?_⟩
  have hx' : x ∈ Metric.ball (0 : E) r := by
    simpa [Metric.mem_ball, dist_eq_norm] using hlt
  have hxU : x ∈ U := hrU hx'
  have hx0 : (⟨x, hx⟩ : ↥L) ∈ ({0} : Set ↥L) := by
    rw [← hUeq]; exact hxU
  simpa using hx0

/-- The successive minima are positive for a discrete `L`. -/
theorem succMin_pos (L : Submodule ℤ E) [DiscreteTopology L] {k : ℕ} (hk : 0 < k)
    (hne : (smSet L k).Nonempty) : 0 < succMin L k := by
  obtain ⟨r, hr, hzero⟩ := exists_norm_pos_submodule L
  have hle : r ≤ succMin L k := by
    refine le_csInf hne ?_
    rintro lam ⟨v, hv, hli, hb⟩
    have hne0 : v ⟨0, hk⟩ ≠ 0 := LinearIndependent.ne_zero _ hli
    have h1 : r ≤ ‖v ⟨0, hk⟩‖ := le_of_not_gt fun hcon => hne0 (hzero _ (hv _) hcon)
    exact h1.trans (hb _)
  linarith

/-- If `L` is a lattice then `k` independent vectors of `L` exist for `k ≤ finrank`. -/
theorem smSet_nonempty_of_isZLattice (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    [FiniteDimensional ℝ E] {k : ℕ} (hk : k ≤ finrank ℝ E) : (smSet L k).Nonempty := by
  classical
  letI : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  letI : Module.Free ℤ L := ZLattice.module_free ℝ L
  let b₀ := Module.Free.chooseBasis ℤ L
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ L) = finrank ℝ E := by
    rw [← finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L]
  let b : Basis (Fin (finrank ℝ E)) ℤ L := b₀.reindex (Fintype.equivOfCardEq (hcard.trans (Fintype.card_fin _).symm))
  let v : Fin k → E := fun i => (b.ofZLatticeBasis ℝ L) (Fin.castLE hk i)
  have hvL : ∀ i, v i ∈ L := by
    intro i
    simp only [v, Module.Basis.ofZLatticeBasis_apply]
    exact (b (Fin.castLE hk i)).2
  have hvi : LinearIndependent ℝ v :=
    (b.ofZLatticeBasis ℝ L).linearIndependent.comp _ (Fin.castLE_injective hk)
  refine ⟨∑ i : Fin k, ‖v i‖, v, hvL, hvi, fun i => ?_⟩
  exact Finset.single_le_sum (f := fun i => ‖v i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

/-! ## The rounding lemma -/

section Rounding

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The hyperplane orthogonal to `x`. -/
abbrev orthLat (x : F) : Submodule ℝ F := (Submodule.span ℝ {x})ᗮ

/-- The image of the lattice `L` under the orthogonal projection onto `x^⊥`. -/
def projLat (L : Submodule ℤ F) (x : F) : Submodule ℤ (orthLat x) :=
  L.map ((orthLat x).orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)

theorem mem_projLat {L : Submodule ℤ F} {x : F} {y : orthLat x} :
    y ∈ projLat L x ↔ ∃ z ∈ L, (orthLat x).orthogonalProjectionOnto z = y := by
  rw [projLat, Submodule.mem_map]
  exact ⟨fun ⟨z, hz, hzy⟩ => ⟨z, hz, hzy⟩, fun ⟨z, hz, hzy⟩ => ⟨z, hz, hzy⟩⟩

theorem orthLat_orthogonal (x : F) : (orthLat x)ᗮ = Submodule.span ℝ {x} :=
  Submodule.orthogonal_orthogonal _

theorem inner_orthLat_eq_zero {x p : F} (hp : p ∈ orthLat x) : inner ℝ p x = 0 := by
  have h := (Submodule.mem_orthogonal (Submodule.span ℝ {x}) p).mp hp x
    (Submodule.mem_span_singleton_self x)
  rwa [real_inner_comm] at h

/-- **The rounding lemma.**  If `x ∈ L` has norm at most `11/10` times the first successive
minimum, then the `(j+1)`-st successive minimum of `L` is at most `4/3` times the `j`-th
successive minimum of the orthogonal projection of `L` onto `x^⊥`. -/
theorem succMin_projLat_le (L : Submodule ℤ F) [DiscreteTopology L] {x : F} (hx : x ≠ 0)
    (hxL : x ∈ L) (hx1 : ‖x‖ ≤ 11 / 10 * succMin L 1) {j : ℕ} (hj : 1 ≤ j)
    (hne : (smSet (projLat L x) j).Nonempty) :
    succMin L (j + 1) ≤ 4 / 3 * succMin (projLat L x) j := by
  classical
  have hWorth : (orthLat x)ᗮ = Submodule.span ℝ {x} := orthLat_orthogonal x
  have hπx : (orthLat x).orthogonalProjectionOnto x = 0 := by
    apply Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
    rw [hWorth]
    exact Submodule.mem_span_singleton_self x
  have key : ∀ ε : ℝ, 0 < ε → succMin L (j + 1) ≤ 4 / 3 * (succMin (projLat L x) j + ε) := by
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
        have hwi : w i = y i - (c i : ℝ) • x := rfl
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
    have hx2 : ‖x‖ ^ 2 ≤ 121 / 100 * (succMin L 1) ^ 2 := by
      have h4 := pow_le_pow_left₀ (norm_nonneg x) hx1 2
      nlinarith
    have hδ2 : 279 / 400 * (succMin L 1) ^ 2 ≤ δ ^ 2 := by
      have h1 : (succMin L 1) ^ 2 ≤ ‖w ⟨0, hj⟩‖ ^ 2 :=
        pow_le_pow_left₀ hlamnn (hlam_le ⟨0, hj⟩) 2
      have h2 := hwnorm ⟨0, hj⟩
      have h3 : ‖((m ⟨0, hj⟩ : orthLat x) : F)‖ ≤ δ := hmδ _
      nlinarith [norm_nonneg ((m ⟨0, hj⟩ : orthLat x) : F)]
    have hxb : ‖x‖ ≤ 4 / 3 * δ := by
      have h5 : ‖x‖ ^ 2 ≤ (4 / 3 * δ) ^ 2 := by nlinarith
      have h6 := sq_le_sq.mp h5
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at h6
    have hwb : ∀ i, ‖w i‖ ≤ 4 / 3 * δ := by
      intro i
      have h1 := hwnorm i
      have h3 : ‖((m i : orthLat x) : F)‖ ≤ δ := hmδ i
      have h5 : ‖w i‖ ^ 2 ≤ (4 / 3 * δ) ^ 2 := by
        nlinarith [norm_nonneg ((m i : orthLat x) : F)]
      have h6 := sq_le_sq.mp h5
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at h6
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
  have h := key (ε * 3 / 4) (by positivity)
  have heq : 4 / 3 * (succMin (projLat L x) j + ε * 3 / 4)
      = 4 / 3 * succMin (projLat L x) j + ε := by ring
  linarith

end Rounding

/-! ## Successive minima are invariant under linear isometries -/

section Isometry

variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

theorem smSet_comap (L : Submodule ℤ G) (e : F ≃ₗᵢ[ℝ] G) (k : ℕ) :
    smSet (L.comap (e.toLinearMap.restrictScalars ℤ)) k = smSet L k := by
  ext lam
  constructor
  · rintro ⟨v, hv, hli, hb⟩
    refine ⟨fun i => e (v i), fun i => hv i,
      hli.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective), fun i => ?_⟩
    simpa using hb i
  · rintro ⟨v, hv, hli, hb⟩
    refine ⟨fun i => e.symm (v i), fun i => ?_,
      hli.map' e.symm.toLinearMap (LinearMap.ker_eq_bot.mpr e.symm.injective), fun i => ?_⟩
    · rw [Submodule.mem_comap]; simpa using hv i
    · simpa using hb i

theorem succMin_comap (L : Submodule ℤ G) (e : F ≃ₗᵢ[ℝ] G) (k : ℕ) :
    succMin (L.comap (e.toLinearMap.restrictScalars ℤ)) k = succMin L k := by
  rw [succMin, succMin, smSet_comap]

end Isometry

/-- The constant obtained by the induction below, `C N = (4/3)^(N*(N-1)/2)`. -/
def minkConst : ℕ → ℝ
  | 0 => 1
  | (n + 1) => (4 / 3) ^ n * minkConst n

theorem minkConst_pos (N : ℕ) : 0 < minkConst N := by
  induction N with
  | zero => norm_num [minkConst]
  | succ n ih => rw [minkConst]; positivity

/-! ## Transport to the repository's `Lattice n`

`Space n = Fin n → ℝ` carries the sup norm, so the paper's Euclidean successive minima of a
`Lattice n` are not `succMin` of its submodule.  The identity (as a function) between
`Space n` and `EuclideanSpace ℝ (Fin n)` carries `Λ.toSubmodule` to a `ℤ`-submodule `subE n Λ`
of the Euclidean space with the same covolume, and `eucNorm` is the Euclidean norm there; so the
successive minima agree. -/

section Transport

/-- The identity function between `EuclideanSpace ℝ (Fin n)` and `Space n = Fin n → ℝ`, as a
continuous linear equivalence. -/
def euclidEquiv (n : ℕ) : EuclideanSpace ℝ (Fin n) ≃L[ℝ] Space n where
  toLinearEquiv := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  continuous_toFun :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap.continuous_of_finiteDimensional
  continuous_invFun :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.continuous_of_finiteDimensional

theorem euclidEquiv_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    euclidEquiv n x = WithLp.ofLp x := rfl

theorem measurePreserving_euclidEquiv (n : ℕ) : MeasurePreserving (euclidEquiv n) volume volume :=
  PiLp.volume_preserving_ofLp (Fin n)

/-- `Λ.toSubmodule` transported to the Euclidean space (same underlying function). -/
abbrev subE (n : ℕ) (Λ : Lattice n) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  ZLattice.comap ℝ Λ.toSubmodule (euclidEquiv n).toLinearMap

theorem subE_discrete {n : ℕ} (Λ : Lattice n) : DiscreteTopology (subE n Λ) := by
  haveI := Λ.discrete
  exact ZLattice.comap_discreteTopology ℝ Λ.toSubmodule (euclidEquiv n).continuous
    (euclidEquiv n).injective

theorem subE_isZLattice {n : ℕ} (Λ : Lattice n) : IsZLattice ℝ (subE n Λ) := by
  haveI := Λ.discrete
  haveI : IsZLattice ℝ Λ.toSubmodule := inferInstance
  exact instIsZLatticeComap (K := ℝ) (L := Λ.toSubmodule) (e := euclidEquiv n)

theorem covol_subE {n : ℕ} (Λ : Lattice n) : ZLattice.covolume (subE n Λ) = Λ.covol := by
  haveI := subE_discrete Λ
  haveI := subE_isZLattice Λ
  rw [subE, ZLattice.covolume_comap (L := Λ.toSubmodule) (μ := volume) (ν := volume)
    (e := euclidEquiv n) (measurePreserving_euclidEquiv n)]
  rfl

theorem eucNorm_eq_norm {n : ℕ} (x : Space n) :
    eucNorm x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ := by
  rw [eucNorm, EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, sq_abs]

theorem mem_subE {n : ℕ} {Λ : Lattice n} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ subE n Λ ↔ WithLp.ofLp x ∈ Λ.toSubmodule := Iff.rfl

theorem norm_eq_eucNorm {n : ℕ} (x : Space n) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ = eucNorm x :=
  (eucNorm_eq_norm x).symm

theorem eucNorm_ofLp {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : eucNorm (WithLp.ofLp x) = ‖x‖ := by
  rw [eucNorm_eq_norm, WithLp.toLp_ofLp]

/-- **The successive minima of the transported lattice are the repository's.** -/
theorem smSet_subE {n : ℕ} (Λ : Lattice n) (i : Fin n) :
    smSet (subE n Λ) (i.val + 1) = successiveMinSet Λ i := by
  ext lam
  constructor
  · rintro ⟨v, hv, hli, hb⟩
    refine ⟨fun i => WithLp.ofLp (v i), fun i => mem_subE.mp (hv i), ?_, fun i => ?_⟩
    · exact hli.map' (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap
        (LinearMap.ker_eq_bot.mpr (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).injective)
    · rw [eucNorm_ofLp]
      exact hb i
  · rintro ⟨v, hv, hli, hb⟩
    refine ⟨fun i => WithLp.toLp 2 (v i), fun i => mem_subE.mpr ?_, ?_, fun i => ?_⟩
    · simpa using hv i
    · exact hli.map' (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap
        (LinearMap.ker_eq_bot.mpr (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.injective)
    · rw [norm_eq_eucNorm]
      exact hb i

theorem succMin_subE {n : ℕ} (Λ : Lattice n) (i : Fin n) :
    succMin (subE n Λ) (i.val + 1) = Λ.successiveMin i := by
  rw [succMin, smSet_subE, successiveMin_eq_sInf]

end Transport

/-! ## The one-dimensional base case -/

section Base

/-- The fundamental domain of an orthonormal basis of `EuclideanSpace ℝ ι` has volume `1`. -/
theorem volumeReal_fundamentalDomain_orthonormalBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) :
    volume.real (ZSpan.fundamentalDomain b.toBasis) = 1 := by
  have hpre : ZSpan.fundamentalDomain b.toBasis
      = b.repr ⁻¹' {y : EuclideanSpace ℝ ι | ∀ i, y i ∈ Set.Ico (0:ℝ) 1} := rfl
  have hcube : volume {y : EuclideanSpace ℝ ι | ∀ i, y i ∈ Set.Ico (0:ℝ) 1} = 1 := by
    have hmp := PiLp.volume_preserving_ofLp (ι := ι)
    have hs : MeasurableSet (Set.pi Set.univ (fun _ : ι => Set.Ico (0:ℝ) 1)) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Ico
    have h := hmp.measure_preimage hs.nullMeasurableSet
    rw [show (fun y : EuclideanSpace ℝ ι => WithLp.ofLp y) ⁻¹'
        Set.pi Set.univ (fun _ : ι => Set.Ico (0:ℝ) 1)
        = {y : EuclideanSpace ℝ ι | ∀ i, y i ∈ Set.Ico (0:ℝ) 1} from by
        ext y
        simp [Set.mem_pi]] at h
    rw [h, volume_pi_pi]
    simp [Real.volume_Ico]
  have hcube' : volume.real {y : EuclideanSpace ℝ ι | ∀ i, y i ∈ Set.Ico (0:ℝ) 1} = 1 := by
    rw [measureReal_def, hcube]
    simp
  have hmeas : MeasurableSet {y : EuclideanSpace ℝ ι | ∀ i, y i ∈ Set.Ico (0:ℝ) 1} := by
    rw [show {y : EuclideanSpace ℝ ι | ∀ i, y i ∈ Set.Ico (0:ℝ) 1}
        = ⋂ i, {y : EuclideanSpace ℝ ι | y i ∈ Set.Ico (0:ℝ) 1} from by ext y; simp]
    exact MeasurableSet.iInter fun i =>
      measurableSet_Ico.preimage ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).measurable)
  rw [hpre, (b.measurePreserving_repr).measureReal_preimage hmeas.nullMeasurableSet, hcube']

/-- In one dimension the Euclidean norm is the absolute value of the single coordinate. -/
theorem norm_fin_one (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  rw [Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]

/-- **In one dimension the covolume is the length of a generator.** -/
theorem covolume_of_basis_one_dim {L : Submodule ℤ (EuclideanSpace ℝ (Fin 1))}
    [DiscreteTopology L] [IsZLattice ℝ L] (b : Basis (Fin 1) ℤ L) :
    ZLattice.covolume L = ‖((b 0 : L) : EuclideanSpace ℝ (Fin 1))‖ := by
  have hbas : (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.det
      (Subtype.val ∘ ⇑b)
      = ((b 0 : L) : EuclideanSpace ℝ (Fin 1)) 0 := by
    rw [Module.Basis.det_apply, Matrix.det_fin_one, Module.Basis.toMatrix_apply]
    simp [EuclideanSpace.basisFun_repr]
  rw [ZLattice.covolume_eq_det_mul_measureReal (L := L) (μ := volume) b
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis,
    volumeReal_fundamentalDomain_orthonormalBasis, mul_one, hbas, norm_fin_one]

/-- **The one-dimensional base case of Minkowski's second theorem**: `λ₁ ≤ det Λ`. -/
theorem succMin_one_le_covolume_one_dim (L : Submodule ℤ (EuclideanSpace ℝ (Fin 1)))
    [DiscreteTopology L] [IsZLattice ℝ L] : succMin L 1 ≤ ZLattice.covolume L := by
  classical
  letI : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  letI : Module.Free ℤ L := ZLattice.module_free ℝ L
  let b₀ := Module.Free.chooseBasis ℤ L
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ L) = 1 := by
    rw [← finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L]
    simp
  let b : Basis (Fin 1) ℤ L := b₀.reindex (Fintype.equivFinOfCardEq hcard)
  rw [covolume_of_basis_one_dim b]
  exact succMin_one_le_norm L (b 0).2
    (fun h => LinearIndependent.ne_zero 0 b.linearIndependent (Subtype.ext h))

end Base

/-! ## The induction step, from the inputs m2/d1 supplies -/

section Step

/-- The projected lattice, transported to orthonormal coordinates of the hyperplane. -/
abbrev projCoords {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) (x : E) {N : ℕ} (e : OrthonormalBasis (Fin N) ℝ (orthLat x)) :
    Submodule ℤ (EuclideanSpace ℝ (Fin N)) :=
  ZLattice.comap ℝ (projLat L x) (e.repr.symm).toLinearMap

/-- The three inputs that d1/m2 supplies (its `discreteTopology_projLat`, `span_projLat` and the
covolume identity `covol L = ‖y‖ · covol(π L)`, the last in the orthonormal-coordinate form in
which the induction hypothesis can use it). -/
structure ProjInputs where
  /-- the projected lattice is discrete (m2: `discreteTopology_projLat`). -/
  disc : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L], IsZLattice ℝ L → ∀ y ∈ L, y ≠ 0 →
    (∀ v ∈ L, v ≠ 0 → ‖y‖ ≤ ‖v‖) → DiscreteTopology (projLat L y)
  /-- the projected lattice spans the hyperplane (m2: `span_projLat`). -/
  span : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) (y : E), Submodule.span ℝ (projLat L y : Set (orthLat y)) = ⊤
  /-- the covolume identity, in orthonormal coordinates of the hyperplane. -/
  covol : ∀ (N : ℕ) (L : Submodule ℤ (EuclideanSpace ℝ (Fin (N + 2)))), ∀ [DiscreteTopology L],
    IsZLattice ℝ L → ∀ y ∈ L, y ≠ 0 → (∀ v ∈ L, v ≠ 0 → ‖y‖ ≤ ‖v‖) →
    ∀ (e : OrthonormalBasis (Fin (N + 1)) ℝ (orthLat y)),
    ZLattice.covolume L = ‖y‖ * ZLattice.covolume (projCoords L y e)

set_option maxHeartbeats 1000000 in
/-- **Attainment of the shortest vector.**  A lattice has a non-zero vector of minimal norm. -/
theorem exists_shortest {N : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin N)))
    [DiscreteTopology L] [IsZLattice ℝ L] (hN : 0 < N) :
    ∃ y ∈ L, y ≠ 0 ∧ ∀ v ∈ L, v ≠ 0 → ‖y‖ ≤ ‖v‖ := by
  classical
  have hne : (smSet L 1).Nonempty := smSet_nonempty_of_isZLattice L (by
    rw [show finrank ℝ (EuclideanSpace ℝ (Fin N)) = N from by simp]
    exact hN)
  have hpos : 0 < succMin L 1 := succMin_pos L one_pos hne
  obtain ⟨lam, hlam, hlt⟩ := exists_lt_succMin_add L hne hpos
  obtain ⟨v, hvL, hli, hb⟩ := hlam
  have hv0 : v ⟨0, one_pos⟩ ≠ 0 := LinearIndependent.ne_zero _ hli
  set R : ℝ := 2 * succMin L 1 with hR
  have hvR : ‖v ⟨0, one_pos⟩‖ ≤ R := by
    have h1 := hb ⟨0, one_pos⟩
    rw [hR]; linarith
  -- the lattice points in the closed ball of radius `R` are finite
  have hfin : Set.Finite ({w : EuclideanSpace ℝ (Fin N) | ‖w‖ ≤ R} ∩ (L : Set _)) := by
    have hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R
        = {w : EuclideanSpace ℝ (Fin N) | ‖w‖ ≤ R} := by
      ext w
      simp [Metric.mem_closedBall, dist_eq_norm]
    rw [← hball]
    change ((_ : Set (EuclideanSpace ℝ (Fin N))) ∩ L.toAddSubgroup).Finite
    have : DiscreteTopology L.toAddSubgroup := (inferInstance : DiscreteTopology L)
    exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall inferInstance
  -- minimise the norm over the non-zero lattice points of that ball
  have hmem : v ⟨0, one_pos⟩ ∈ ({w : EuclideanSpace ℝ (Fin N) | ‖w‖ ≤ R} ∩ (L : Set _)) :=
    ⟨hvR, hvL _⟩
  have hfin' : Set.Finite (({w : EuclideanSpace ℝ (Fin N) | ‖w‖ ≤ R} ∩ (L : Set _)) \ ({0} : Set (EuclideanSpace ℝ (Fin N)))) :=
    hfin.subset (fun w hw => hw.1)
  obtain ⟨y, hy, hymin⟩ := Finset.exists_min_image hfin'.toFinset (fun w => ‖w‖)
    ⟨v ⟨0, one_pos⟩, by
      rw [hfin'.mem_toFinset]
      exact ⟨hmem, by simpa using hv0⟩⟩
  have hy1 : y ∈ (({w : EuclideanSpace ℝ (Fin N) | ‖w‖ ≤ R} ∩ (L : Set _)) \ ({0} : Set (EuclideanSpace ℝ (Fin N)))) := hfin'.mem_toFinset.mp hy
  have hyR : ‖y‖ ≤ R := hy1.1.1
  refine ⟨y, hy1.1.2, ?_, fun w hw hw0 => ?_⟩
  · simpa using hy1.2
  · by_cases hle : ‖w‖ ≤ R
    · refine hymin w (hfin'.mem_toFinset.mpr ⟨⟨hle, hw⟩, by simpa using hw0⟩)
    · have hRw : R < ‖w‖ := not_le.mp hle
      linarith

set_option maxHeartbeats 1000000 in
/-- **The induction step**, with the shortest vector and the facts about the projected lattice
given explicitly: from the theorem in dimension `N + 1` to dimension `N + 2`. -/
theorem minkowski_step (N : ℕ)
    (ih : ∀ (M : Submodule ℤ (EuclideanSpace ℝ (Fin (N + 1)))), ∀ [DiscreteTopology M],
      IsZLattice ℝ M →
      (∏ i : Fin (N + 1), succMin M (i.val + 1)) ≤ minkConst (N + 1) * ZLattice.covolume M)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin (N + 2)))) (hdisc : DiscreteTopology L)
    (hL : IsZLattice ℝ L) (y : EuclideanSpace ℝ (Fin (N + 2))) (hyL : y ∈ L) (hy0 : y ≠ 0)
    (hmin : ∀ v ∈ L, v ≠ 0 → ‖y‖ ≤ ‖v‖)
    (hdiscP : DiscreteTopology (projLat L y))
    (hspanP : Submodule.span ℝ (projLat L y : Set (orthLat y)) = ⊤)
    (e : OrthonormalBasis (Fin (N + 1)) ℝ (orthLat y))
    (hcovol : ZLattice.covolume L = ‖y‖ * ZLattice.covolume (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap)) :
    (∏ i : Fin (N + 2), succMin L (i.val + 1)) ≤ minkConst (N + 2) * ZLattice.covolume L := by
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
      succMin L (j.val + 1 + 1) ≤ 4 / 3 * succMin (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap) (j.val + 1) := by
    intro j
    have hj1 : 1 ≤ j.val + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have hne' : (smSet (projLat L y) (j.val + 1)).Nonempty := by
      rw [← smSet_comap (projLat L y) e.repr.symm]
      have hdim : finrank ℝ (EuclideanSpace ℝ (Fin (N + 1))) = N + 1 := by simp
      exact smSet_nonempty_of_isZLattice (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap)
        (by rw [hdim]; exact Nat.succ_le_succ (Fin.is_le j))
    have hy1 : ‖y‖ ≤ 11 / 10 * succMin L 1 := by rw [hlam1]; linarith [norm_nonneg y]
    have h := succMin_projLat_le L hy0 hyL hy1 hj1 hne'
    rwa [← succMin_comap (projLat L y) e.repr.symm (j.val + 1)] at h
  -- assemble
  have hfin2 : (4 / 3) ^ (N + 1) * minkConst (N + 1) = minkConst (N + 2) := by
    simp only [minkConst]
  rw [hsplit, hlam1]
  -- the four estimates
  have step1 : ‖y‖ * ∏ j : Fin (N + 1), succMin L (j.val + 1 + 1)
      ≤ ‖y‖ * ∏ j : Fin (N + 1), (4 / 3 * succMin (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap) (j.val + 1)) := by
    refine mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun i _ => succMin_nonneg L (Nat.succ_pos _))
        (fun i _ => hround i)) (norm_nonneg y)
  have step2 : ‖y‖ * ∏ j : Fin (N + 1), (4 / 3 * succMin (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap) (j.val + 1))
      = ‖y‖ * ((4 / 3) ^ (N + 1)
          * ∏ j : Fin (N + 1), succMin (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap) (j.val + 1)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have step3 : ‖y‖ * ((4 / 3) ^ (N + 1)
        * ∏ j : Fin (N + 1), succMin (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap) (j.val + 1))
      ≤ ‖y‖ * ((4 / 3) ^ (N + 1)
        * (minkConst (N + 1) * ZLattice.covolume (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap))) := by
    have h1 : (0:ℝ) < (4/3)^(N+1) := by positivity
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ihM h1.le) (norm_nonneg y)
  have step4 : ‖y‖ * ((4 / 3) ^ (N + 1)
        * (minkConst (N + 1) * ZLattice.covolume (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap)))
      = ((4 / 3) ^ (N + 1) * minkConst (N + 1))
        * (‖y‖ * ZLattice.covolume (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap)) := by
    ring
  have step5 : ((4 / 3) ^ (N + 1) * minkConst (N + 1))
        * (‖y‖ * ZLattice.covolume (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap))
      = minkConst (N + 2) * ZLattice.covolume L := by
    rw [hcovol, hfin2]
  linarith [step1, step2, step3, step4, step5]

end Step

/-! ## The abstract theorem by induction, and the final assembly -/

section Abs

set_option maxHeartbeats 1000000 in
/-- **The abstract theorem in every dimension**, by induction on the dimension: the base case is
proved (`succMin_one_le_covolume_one_dim`), the step is `minkowski_step`, whose only inputs beyond
this file are the three facts about the projected lattice supplied by d1/m2. -/
theorem minkowski_abs
    (hdiscP : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (L : Submodule ℤ E) [DiscreteTopology L], IsZLattice ℝ L → ∀ y ∈ L, y ≠ 0 →
      (∀ v ∈ L, v ≠ 0 → ‖y‖ ≤ ‖v‖) → DiscreteTopology (projLat L y))
    (hspanP : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (L : Submodule ℤ E) [DiscreteTopology L], IsZLattice ℝ L → ∀ y : E,
      Submodule.span ℝ (projLat L y : Set (orthLat y)) = ⊤)
    (hcovol : ∀ (N : ℕ) (L : Submodule ℤ (EuclideanSpace ℝ (Fin (N + 2)))), ∀ [DiscreteTopology L],
      IsZLattice ℝ L → ∀ y ∈ L, y ≠ 0 → (∀ v ∈ L, v ≠ 0 → ‖y‖ ≤ ‖v‖) →
      ∀ (e : OrthonormalBasis (Fin (N + 1)) ℝ (orthLat y)),
      ZLattice.covolume L
        = ‖y‖ * ZLattice.covolume (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap)) :
    ∀ (N : ℕ) (L : Submodule ℤ (EuclideanSpace ℝ (Fin (N + 1)))), ∀ [DiscreteTopology L],
      IsZLattice ℝ L →
      (∏ i : Fin (N + 1), succMin L (i.val + 1)) ≤ minkConst (N + 1) * ZLattice.covolume L := by
  intro N
  induction N with
  | zero =>
    intro L hd hL
    haveI := hd
    have h := succMin_one_le_covolume_one_dim L
    rw [Fin.prod_univ_one]
    simpa [minkConst] using h
  | succ N ih =>
    intro L hd hL
    haveI := hd
    obtain ⟨y, hyL, hy0, hmin⟩ := exists_shortest L (by omega)
    have hdim : finrank ℝ (EuclideanSpace ℝ (Fin (N + 1 + 1))) = N + 1 + 1 := by simp
    haveI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (N + 1 + 1))) = (N + 1) + 1) := ⟨by rw [hdim]⟩
    have hfin : finrank ℝ (orthLat y) = N + 1 :=
      Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) hy0
    let e : OrthonormalBasis (Fin (N + 1)) ℝ (orthLat y) :=
      (stdOrthonormalBasis ℝ (orthLat y)).reindex (finCongr hfin)
    exact minkowski_step N ih L hd hL y hyL hy0 hmin (hdiscP L hL y hyL hy0 hmin) (hspanP L hL y) e
      (hcovol N L hL y hyL hy0 hmin e)

end Abs

section Assembly

set_option maxHeartbeats 1000000 in
/-- **Minkowski's second theorem** for the repository's `Lattice`, in the form §2 of
Barroero--Widmer needs:

  `∏ i, λ_i(Λ) ≤ N₀ · det Λ`  with `N₀ = (4/3)^(n(n-1)/2)`.

It is proved here from the three facts about the projected lattice `π_{y^⊥}(Λ)` that d1/m2
supplies: discreteness, spanning, and the covolume identity `det L = ‖y‖ · det(π L)` for `y` a
shortest vector.  Everything else in this file is unconditional: the rounding lemma with the
explicit constant `4/3`, the transport between the repository's `Lattice n` and the Euclidean
space (`succMin_subE`, `covol_subE`), the one-dimensional base case, the attainment of the
shortest vector, and the induction. -/
theorem exists_minkowski_second
    (hdiscP : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (L : Submodule ℤ E) [DiscreteTopology L], IsZLattice ℝ L → ∀ y ∈ L, y ≠ 0 →
      (∀ v ∈ L, v ≠ 0 → ‖y‖ ≤ ‖v‖) → DiscreteTopology (projLat L y))
    (hspanP : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (L : Submodule ℤ E) [DiscreteTopology L], IsZLattice ℝ L → ∀ y : E,
      Submodule.span ℝ (projLat L y : Set (orthLat y)) = ⊤)
    (hcovol : ∀ (N : ℕ) (L : Submodule ℤ (EuclideanSpace ℝ (Fin (N + 2)))), ∀ [DiscreteTopology L],
      IsZLattice ℝ L → ∀ y ∈ L, y ≠ 0 → (∀ v ∈ L, v ≠ 0 → ‖y‖ ≤ ‖v‖) →
      ∀ (e : OrthonormalBasis (Fin (N + 1)) ℝ (orthLat y)),
      ZLattice.covolume L
        = ‖y‖ * ZLattice.covolume (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap))
    (n : ℕ) (hn : 0 < n) :
    ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ Λ : Lattice n,
      (∏ i : Fin n, Λ.successiveMin i) ≤ N₀ * Λ.covol := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  refine ⟨minkConst (N + 1), minkConst_pos _, fun Λ => ?_⟩
  haveI := subE_discrete Λ
  haveI := subE_isZLattice Λ
  have h := minkowski_abs hdiscP hspanP hcovol N (subE (N + 1) Λ) (subE_isZLattice Λ)
  calc (∏ i : Fin (N + 1), Λ.successiveMin i)
      = ∏ i : Fin (N + 1), succMin (subE (N + 1) Λ) (i.val + 1) :=
        Finset.prod_congr rfl fun i _ => (succMin_subE Λ i).symm
    _ ≤ minkConst (N + 1) * ZLattice.covolume (subE (N + 1) Λ) := h
    _ = minkConst (N + 1) * Λ.covol := by rw [covol_subE]

/-- **The same, with a free constant.**  If the abstract theorem holds in every dimension
`N ≥ 2` with the constant `C ^ (N (N-1) / 2)` — which is what the induction step
`λ_{k+1}(L) ≤ C · λ_k(π L)` together with `covol(π L) · ‖x‖ ≤ covol L` produces — then the
repository's theorem holds with `N₀ = C ^ (n (n-1) / 2)`.

The one-dimensional case is proved unconditionally, so `habs` is only needed for `2 ≤ N`. -/
theorem exists_minkowski_second_of_abs (C : ℝ) (hC : 0 < C)
    (habs : ∀ (N : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
      [Measure.IsAddHaarMeasure μ] (L : Submodule ℤ E), ∀ [DiscreteTopology L], IsZLattice ℝ L →
      2 ≤ N → finrank ℝ E = N →
      (∏ i : Fin N, succMin L (i.val + 1)) ≤ C ^ (N * (N - 1) / 2) * ZLattice.covolume L μ) :
    ∀ (n : ℕ), 0 < n → ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ Λ : Lattice n,
      (∏ i : Fin n, Λ.successiveMin i) ≤ N₀ * Λ.covol := by
  intro n hn
  rcases Nat.eq_or_lt_of_le hn with h1 | h2
  · subst h1
    refine ⟨1, one_pos, fun Λ => ?_⟩
    haveI := subE_discrete Λ
    haveI := subE_isZLattice Λ
    rw [Fin.prod_univ_one, one_mul]
    calc Λ.successiveMin 0
        = succMin (subE 1 Λ) (0 + 1) := (succMin_subE Λ 0).symm
      _ ≤ ZLattice.covolume (subE 1 Λ) := succMin_one_le_covolume_one_dim (subE 1 Λ)
      _ = Λ.covol := covol_subE Λ
  · obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
    refine ⟨C ^ ((N + 2) * (N + 2 - 1) / 2), by positivity, fun Λ => ?_⟩
    haveI := subE_discrete Λ
    haveI := subE_isZLattice Λ
    have hdim : finrank ℝ (EuclideanSpace ℝ (Fin (N + 2))) = N + 2 := by simp
    calc (∏ i : Fin (N + 2), Λ.successiveMin i)
        = ∏ i : Fin (N + 2), succMin (subE (N + 2) Λ) (i.val + 1) :=
          Finset.prod_congr rfl fun i _ => (succMin_subE Λ i).symm
      _ ≤ C ^ ((N + 2) * (N + 2 - 1) / 2) * ZLattice.covolume (subE (N + 2) Λ) :=
          habs (N + 2) (EuclideanSpace ℝ (Fin (N + 2))) volume (subE (N + 2) Λ)
            (subE_isZLattice Λ) (by omega) hdim
      _ = C ^ ((N + 2) * (N + 2 - 1) / 2) * Λ.covol := by rw [covol_subE]

end Assembly

section Audit

#print axioms CountingOMinimal.succMin_projLat_le
#print axioms CountingOMinimal.succMin_comap
#print axioms CountingOMinimal.succMin_pos
#print axioms CountingOMinimal.smSet_nonempty_of_isZLattice
#print axioms CountingOMinimal.succMin_le
#print axioms CountingOMinimal.exists_lt_succMin_add
#print axioms CountingOMinimal.succMin_one_le_norm
#print axioms CountingOMinimal.succMin_mono
#print axioms CountingOMinimal.minkConst_pos
#print axioms CountingOMinimal.exists_norm_pos_submodule
#print axioms CountingOMinimal.covol_subE
#print axioms CountingOMinimal.succMin_subE
#print axioms CountingOMinimal.smSet_subE
#print axioms CountingOMinimal.volumeReal_fundamentalDomain_orthonormalBasis
#print axioms CountingOMinimal.covolume_of_basis_one_dim
#print axioms CountingOMinimal.succMin_one_le_covolume_one_dim
#print axioms CountingOMinimal.subE_discrete
#print axioms CountingOMinimal.subE_isZLattice
#print axioms CountingOMinimal.eucNorm_eq_norm
#print axioms CountingOMinimal.exists_shortest
#print axioms CountingOMinimal.minkowski_step
#print axioms CountingOMinimal.minkowski_abs
#print axioms CountingOMinimal.exists_minkowski_second
#print axioms CountingOMinimal.exists_minkowski_second_of_abs

end Audit

end

end CountingOMinimal
