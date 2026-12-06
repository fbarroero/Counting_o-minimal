import Mathlib
import CountingOMinimal.Section2.CovolumePartial
import CountingOMinimal.Section2.ProjLat

/-! Composition test of three deliverables: m5's extension lemma, m6's `hdiscP`, and m2's
covolume identity, giving Minkowski's second theorem with no hypotheses. -/

set_option linter.style.haveILetI false

open Submodule Module

namespace CountingOMinimal.MinkowskiFinal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A primitive vector extends to a `ℤ`-basis.** If `y ∈ L` is primitive in the lattice `L`,
meaning `L ∩ ℝ ∙ y = ℤ • y`, then there is a `ℤ`-basis `b` of `L` (indexed by
`Fin (finrank ℝ E)`) whose first element is `y`.

The `NeZero (finrank ℝ E)` instance argument is forced by the elaboration of `b 0`: the `0` of
`Fin (finrank ℝ E)` exists only when that `Fin` type is nonempty.  It is implied by the other
hypotheses (`0 ≠ y ∈ E` makes `E` nontrivial), and `exists_zbasis_cons'` below states the same
result without it. -/
theorem exists_zbasis_cons [NeZero (finrank ℝ E)] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {y : E} (hy : y ∈ L) (hy0 : y ≠ 0)
    (hprim : ∀ z ∈ L, ∀ c : ℝ, z = c • y → ∃ m : ℤ, c = m) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℤ L, (b 0 : E) = y := by
  classical
  -- The line `ℤ • y` inside `L`, and the quotient `M = L ⧸ ℤ • y`.
  set Zy : Submodule ℤ L := Submodule.span ℤ ({⟨y, hy⟩} : Set L) with hZy
  set M := L ⧸ Zy with hM
  -- `⟨y, hy⟩` is killed by the quotient map.
  have hyker : Zy.mkQ (⟨y, hy⟩ : L) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span (Set.mem_singleton _)
  have hLfin : Module.Finite ℤ L := inferInstance
  have hMfin : Module.Finite ℤ M :=
    Module.Finite.of_surjective (Submodule.mkQ Zy) (Submodule.mkQ_surjective Zy)
  haveI := hMfin
  -- ## `M` is torsion-free, because `y` is primitive
  have hMtors : Module.IsTorsionFree ℤ M := by
    refine Module.IsTorsionFree.of_smul_eq_zero ?_
    intro r x hrx
    obtain ⟨x', rfl⟩ := Zy.mkQ_surjective x
    rw [← map_zsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hZy,
      Submodule.mem_span_singleton] at hrx
    obtain ⟨k, hk⟩ := hrx
    rcases eq_or_ne r 0 with hr | hr
    · exact Or.inl hr
    refine Or.inr ?_
    have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr
    -- In `E`: `k • y = r • x'`.
    have hkE : (k : ℝ) • y = (r : ℝ) • (x' : E) := by
      have h := congrArg (Subtype.val) hk
      simp only [SetLike.val_smul] at h
      rw [Int.cast_smul_eq_zsmul ℝ k y, Int.cast_smul_eq_zsmul ℝ r (x' : E)]
      exact h
    -- Hence `x' = (k / r) • y` over `ℝ`.
    have hx'E : (x' : E) = ((k : ℝ) / (r : ℝ)) • y := by
      have h3 := congrArg (fun w : E => (r : ℝ)⁻¹ • w) hkE
      rw [smul_smul, smul_smul, inv_mul_cancel₀ hrR, one_smul] at h3
      rw [← h3, div_eq_mul_inv, mul_comm]
    -- Primitivity makes the coefficient an integer.
    obtain ⟨m, hm⟩ := hprim (x' : E) x'.2 ((k : ℝ) / (r : ℝ)) hx'E
    have hx'm : (x' : L) = m • (⟨y, hy⟩ : L) := by
      refine Subtype.ext ?_
      show (x' : E) = (m : ℤ) • y
      rw [hx'E, hm, Int.cast_smul_eq_zsmul ℝ m y]
    rw [hx'm, map_zsmul, hyker, smul_zero]
  haveI := hMtors
  -- ## A `ℤ`-basis of `M`, and lifts of its vectors to `L`
  obtain ⟨n, c⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := M)
  choose z hz using fun i : Fin n => Zy.mkQ_surjective (c i)
  -- ## The candidate family `(y, z 0, …)` in `L`
  set v : Fin (n + 1) → L := Fin.cons ⟨y, hy⟩ z with hv
  have hv_zero : v 0 = (⟨y, hy⟩ : L) := by simp [hv]
  have hv_succ : ∀ i : Fin n, v i.succ = z i := fun i => by simp [hv]
  -- `⟨y, hy⟩` lies in the span of the family.
  have hyspan : (⟨y, hy⟩ : L) ∈ Submodule.span ℤ (Set.range v) :=
    Submodule.subset_span ⟨0, hv_zero.symm⟩
  -- ## The family spans `L`
  have hspan : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    intro x _
    have hzy : Zy ≤ Submodule.span ℤ (Set.range v) := by
      rw [hZy, Submodule.span_le]
      intro w hw
      rw [Set.mem_singleton_iff] at hw
      exact hw ▸ hyspan
    have hker : (x - ∑ i, c.repr (Zy.mkQ x) i • z i) ∈ Zy := by
      have h : Zy.mkQ (x - ∑ i, c.repr (Zy.mkQ x) i • z i) = 0 := by
        simp only [map_sub, map_sum, map_zsmul, hz, c.sum_repr, sub_self]
      rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
    have h1 : (x - ∑ i, c.repr (Zy.mkQ x) i • z i) ∈ Submodule.span ℤ (Set.range v) :=
      hzy hker
    have h2 : (∑ i, c.repr (Zy.mkQ x) i • z i) ∈ Submodule.span ℤ (Set.range v) := by
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨i.succ, (hv_succ i).symm⟩
    simpa using Submodule.add_mem _ h1 h2
  -- ## The family is `ℤ`-independent
  have hli : LinearIndependent ℤ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    -- project a relation to the free module `M`
    have hsum : ∑ i : Fin n, g i.succ • c i = 0 := by
      have h0 : Zy.mkQ (∑ j : Fin (n + 1), g j • v j) = 0 := by rw [hg, map_zero]
      rw [map_sum] at h0
      simp only [map_zsmul] at h0
      rw [Fin.sum_univ_succ] at h0
      have hz0 : Zy.mkQ (v 0) = 0 := by rw [hv_zero]; exact hyker
      have hzs : ∀ i : Fin n, Zy.mkQ (v i.succ) = c i := fun i => by
        rw [hv_succ]; exact hz i
      simp only [hz0, smul_zero, zero_add] at h0
      rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => by rw [hzs i])] at h0
      exact h0
    have hc : ∀ i : Fin n, g i.succ = 0 :=
      (Fintype.linearIndependent_iff.mp c.linearIndependent) (fun i => g i.succ) hsum
    -- the remaining coefficient is killed by torsion-freeness of `E`
    have hg0 : g 0 = 0 := by
      have hz0 : g 0 • v 0 = 0 := by
        have h := hg
        rw [Fin.sum_univ_succ] at h
        rw [Finset.sum_eq_zero (fun i (_ : i ∈ Finset.univ) => by
          rw [hc i, zero_smul])] at h
        simpa using h
      have hcast : ((g 0 : ℤ) : ℝ) • (v 0 : E) = 0 := by
        have h := congrArg (Subtype.val) hz0
        simp only [SetLike.val_smul] at h
        rw [Int.cast_smul_eq_zsmul ℝ (g 0) (v 0 : E)]
        exact h
      rcases NoZeroSMulDivisors.eq_zero_or_eq_zero_of_smul_eq_zero hcast with h | h
      · exact Int.cast_eq_zero.mp h
      · exact absurd h (by rw [hv_zero]; exact hy0)
    intro j
    match j with
    | ⟨0, _⟩ => exact hg0
    | ⟨k + 1, hk⟩ => exact hc ⟨k, by omega⟩
  -- ## The basis of `L` and its index type
  set b : Basis (Fin (n + 1)) ℤ L := Basis.mk hli hspan with hb
  have hbcoe : ∀ i, b i = v i := fun i => by rw [hb, Basis.coe_mk]
  have hb0 : (b 0 : E) = y := by rw [hbcoe 0, hv_zero]
  have hcard : n + 1 = finrank ℝ E := by
    have h1 : finrank ℤ L = Fintype.card (Fin (n + 1)) := Module.finrank_eq_card_basis b
    have h2 : finrank ℤ L = finrank ℝ E := ZLattice.rank ℝ L
    simpa using h1.symm.trans h2
  refine ⟨b.reindex (finCongr hcard), ?_⟩
  have h0 : (finCongr hcard).symm (0 : Fin (finrank ℝ E)) = (0 : Fin (n + 1)) := by
    simp [finCongr]
  simp only [Basis.coe_reindex, Function.comp_apply, h0]
  exact hb0

/-- **A primitive vector extends to a `ℤ`-basis**, statement without the `NeZero` instance
argument (which is implied by the other hypotheses): the first basis vector is `y`. -/
theorem exists_zbasis_cons' (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {y : E} (hy : y ∈ L) (hy0 : y ≠ 0)
    (hprim : ∀ z ∈ L, ∀ c : ℝ, z = c • y → ∃ m : ℤ, c = m) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℤ L, ∀ h : 0 < finrank ℝ E, ((b ⟨0, h⟩ : L) : E) = y := by
  haveI : Nontrivial E := ⟨⟨y, 0, hy0⟩⟩
  have hpos : 0 < finrank ℝ E := Module.finrank_pos
  haveI : NeZero (finrank ℝ E) := ⟨hpos.ne'⟩
  obtain ⟨b, hb⟩ := exists_zbasis_cons L hy hy0 hprim
  exact ⟨b, fun _ => hb⟩

/-- **A primitive vector extends to a `ℤ`-basis**, with the first basis vector regarded as an
element of `L`. -/
theorem exists_zbasis_cons_subtype [NeZero (finrank ℝ E)] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {y : E} (hy : y ∈ L) (hy0 : y ≠ 0)
    (hprim : ∀ z ∈ L, ∀ c : ℝ, z = c • y → ∃ m : ℤ, c = m) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℤ L, b 0 = ⟨y, hy⟩ := by
  obtain ⟨b, hb⟩ := exists_zbasis_cons L hy hy0 hprim
  exact ⟨b, Subtype.ext hb⟩

/-- **A primitive vector extends to a `ℤ`-basis**, with index type `Fin (finrank ℝ yᗮ + 1)`
(the shape used by the covolume computation, `finrank ℝ yᗮ + 1 = finrank ℝ E`).
No `NeZero` instance argument is needed here, since `Fin (m + 1)` is inhabited. -/
theorem exists_zbasis_cons_orthLat (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {y : E} (hy : y ∈ L) (hy0 : y ≠ 0)
    (hprim : ∀ z ∈ L, ∀ c : ℝ, z = c • y → ∃ m : ℤ, c = m) :
    ∃ b : Basis (Fin (finrank ℝ ↥((ℝ ∙ y)ᗮ) + 1)) ℤ L, (b 0 : E) = y := by
  have hfr : finrank ℝ ↥((ℝ ∙ y)ᗮ) + 1 = finrank ℝ E := by
    have h := Submodule.finrank_add_finrank_orthogonal (K := ℝ ∙ y) (𝕜 := ℝ)
    rw [finrank_span_singleton hy0] at h
    omega
  haveI : Nontrivial E := ⟨⟨y, 0, hy0⟩⟩
  haveI : NeZero (finrank ℝ E) := ⟨Module.finrank_pos.ne'⟩
  obtain ⟨b, hb⟩ := exists_zbasis_cons L hy hy0 hprim
  refine ⟨b.reindex (finCongr hfr.symm), ?_⟩
  have h0 : (finCongr hfr.symm).symm (0 : Fin (finrank ℝ ↥((ℝ ∙ y)ᗮ) + 1))
      = (0 : Fin (finrank ℝ E)) := by simp [finCongr]
  simp only [Basis.coe_reindex, Function.comp_apply, h0]
  exact hb

end CountingOMinimal.MinkowskiFinal

namespace CountingOMinimal.MinkowskiFinal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The rounding lemma, in a form that needs no inner product.**  For any `w : E` there is an
integer `m` such that the "vertical" part of `w - m • y` (its component along `y`) has norm at
most `‖y‖/2`. -/
theorem exists_int_norm_sub_proj_le_half (y : E) (w : E) :
    ∃ m : ℤ, ‖w - (m : ℝ) • y -
        ((orthLat y).orthogonalProjectionOnto (w - (m : ℝ) • y) : E)‖ ≤ ‖y‖ / 2 := by
  -- `w - π w` is a multiple of `y`; round its coefficient
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (sub_proj_mem_span (y := y) (w := w))
  refine ⟨round a, ?_⟩
  -- the projection kills the `y`-component
  have hπy : (orthLat y).orthogonalProjectionOnto ((round a : ℝ) • y) = 0 := by
    rw [map_smul]
    rw [orthogonalProjectionOnto_apply_of_mem_orthogonal (K := orthLat y) mem_orthogonal_orthLat]
    simp
  have hπ : (orthLat y).orthogonalProjectionOnto (w - (round a : ℝ) • y)
      = (orthLat y).orthogonalProjectionOnto w := by
    rw [map_sub, hπy, sub_zero]
  -- the vertical part is `(a - round a) • y`
  have hsub : w - (round a : ℝ) • y -
      ((orthLat y).orthogonalProjectionOnto (w - (round a : ℝ) • y) : E)
      = (a - (round a : ℝ)) • y := by
    have e : w - (round a : ℝ) • y - ((orthLat y).orthogonalProjectionOnto w : E)
        = (w - ((orthLat y).orthogonalProjectionOnto w : E)) - (round a : ℝ) • y := by
      abel
    rw [hπ, e, ← ha, sub_smul]
  rw [hsub, norm_smul, Real.norm_eq_abs]
  have hround := abs_sub_round a
  nlinarith [hround, abs_nonneg (a - (round a : ℝ)), norm_nonneg y]

/-- **The gap at zero in the projected lattice.**  If `y ≠ 0` is a shortest non-zero vector of
`L`, then every non-zero element of the orthogonal projection of `L` onto `y^⊥` has norm at
least `(√3/2)·‖y‖`. -/
theorem sqrt_three_div_two_mul_norm_le_of_mem_projLat {L : Submodule ℤ E} {y : E}
    (hy : y ∈ L) (hy0 : y ≠ 0) (hshort : ∀ v ∈ L, v ≠ 0 → ‖y‖ ≤ ‖v‖)
    {v : orthLat y} (hv : v ∈ projLat L y) (hv0 : v ≠ 0) :
    (Real.sqrt 3 / 2) * ‖y‖ ≤ ‖v‖ := by
  obtain ⟨w, hwL, hwv⟩ := mem_projLat.mp hv
  obtain ⟨m, hm⟩ := exists_int_norm_sub_proj_le_half y w
  -- the rounded-down lattice vector
  set g : E := w - (m : ℝ) • y with hgE
  have hgz : g = w - (m : ℤ) • y := by rw [hgE, Int.cast_smul_eq_zsmul]
  have hgL : g ∈ L := by
    rw [hgz]; exact L.sub_mem hwL (L.smul_mem m hy)
  have hπg : (orthLat y).orthogonalProjectionOnto g = v := by
    rw [hgE, map_sub, map_smul,
      orthogonalProjectionOnto_apply_of_mem_orthogonal (K := orthLat y) mem_orthogonal_orthLat,
      smul_zero, sub_zero, ← hwv]
  have hg0 : g ≠ 0 := by
    intro h0
    refine hv0 ?_
    rw [← hπg, h0, map_zero]
  -- Pythagoras plus minimality of `y`
  have hpyth := norm_sq_decomp (y := y) (w := g)
  have hvc : ‖(v : E)‖ = ‖v‖ := (Submodule.norm_coe v).symm
  rw [hπg, hvc] at hpyth
  have hshortg : ‖y‖ ≤ ‖g‖ := hshort g hgL hg0
  have hg2b : ‖y‖ ^ 2 ≤ ‖g‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hshortg 2
  have hcomp2 : ‖g - (v : E)‖ ^ 2 ≤ (‖y‖ / 2) ^ 2 := by
    have hm' : ‖g - (v : E)‖ ≤ ‖y‖ / 2 := by rw [← hπg]; exact hm
    exact pow_le_pow_left₀ (norm_nonneg _) hm' 2
  have hquarter : (‖y‖ / 2) ^ 2 = ‖y‖ ^ 2 / 4 := by ring
  have hv2 : (3 / 4) * ‖y‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    nlinarith [hpyth, hg2b, hcomp2, hquarter]
  -- take square roots
  have hsq : (Real.sqrt 3 / 2 * ‖y‖) ^ 2 ≤ ‖v‖ ^ 2 := by
    have e : (Real.sqrt 3 / 2 * ‖y‖) ^ 2 = (3 / 4) * ‖y‖ ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    rw [e]; exact hv2
  have hnn : 0 ≤ Real.sqrt 3 / 2 * ‖y‖ := by positivity
  have habs : |Real.sqrt 3 / 2 * ‖y‖| ≤ |‖v‖| := sq_le_sq.mp hsq
  simpa [abs_of_nonneg hnn, abs_of_nonneg (norm_nonneg v)] using habs

/-- **The projection of a lattice onto the orthogonal complement of a shortest vector is
discrete.**  No discreteness of `L` is needed: the shortest vector `y` is a hypothesis. -/
theorem discreteTopology_projLat {L : Submodule ℤ E} {y : E}
    (hy : y ∈ L) (hy0 : y ≠ 0) (hshort : ∀ v ∈ L, v ≠ 0 → ‖y‖ ≤ ‖v‖) :
    DiscreteTopology (projLat L y) := by
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  refine DiscreteTopology.of_forall_le_dist (r := Real.sqrt 3 / 4 * ‖y‖) (by positivity) ?_
  intro x1 x2 hne
  have hsub : ((x1 : orthLat y) - (x2 : orthLat y)) ∈ projLat L y :=
    (projLat L y).sub_mem x1.2 x2.2
  have hne0 : ((x1 : orthLat y) - (x2 : orthLat y)) ≠ 0 := by
    intro h
    exact hne (Subtype.ext (sub_eq_zero.mp h))
  have h1 : (Real.sqrt 3 / 2) * ‖y‖ ≤ ‖(x1 : orthLat y) - (x2 : orthLat y)‖ :=
    sqrt_three_div_two_mul_norm_le_of_mem_projLat hy hy0 hshort hsub hne0
  have hdist : dist x1 x2 = ‖(x1 : orthLat y) - (x2 : orthLat y)‖ := by
    rw [dist_eq_norm]
    exact norm_coe (s := projLat L y) (x1 - x2)
  rw [hdist]
  nlinarith [h1, hyn, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]

/-- **`hdiscP`.**  The discreteness hypothesis of
`CountingOMinimal.exists_minkowski_second_of_disc_covol`, discharged. -/
theorem hdiscP :
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (L : Submodule ℤ E) [DiscreteTopology L], IsZLattice ℝ L → ∀ y ∈ L, y ≠ 0 →
      (∀ v ∈ L, v ≠ 0 → ‖y‖ ≤ ‖v‖) → DiscreteTopology (projLat L y) := by
  intro E _ _ _ L _ _ y hy hy0 hshort
  exact discreteTopology_projLat hy hy0 hshort

/-- **Minkowski's second theorem with the discreteness of the projection discharged.**  Compared
with `exists_minkowski_second_of_disc_covol`, `hdiscP` is gone: exactly one hypothesis is left,
the covolume identity `covol L = ‖y‖ · covol (π L)`. -/
theorem exists_minkowski_second_of_covol
    (hcovol : ∀ (N : ℕ) (L : Submodule ℤ (EuclideanSpace ℝ (Fin (N + 2)))), ∀ [DiscreteTopology L],
      IsZLattice ℝ L → ∀ y ∈ L, y ≠ 0 → (∀ v ∈ L, v ≠ 0 → ‖y‖ ≤ ‖v‖) →
      ∀ (e : OrthonormalBasis (Fin (N + 1)) ℝ (orthLat y)),
      ZLattice.covolume L
        = ‖y‖ * ZLattice.covolume (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap))
    (n : ℕ) (hn : 0 < n) :
    ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ Λ : Lattice n,
      (∏ i : Fin n, Λ.successiveMin i) ≤ N₀ * Λ.covol :=
  exists_minkowski_second_of_disc_covol hdiscP hcovol n hn

end CountingOMinimal.MinkowskiFinal

open MeasureTheory Module Submodule

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace CountingOMinimal.MinkowskiFinal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Stage 1: a shortest non-zero vector is primitive -/

/-- **A shortest non-zero vector is primitive.** If `y ∈ L` minimises the norm among the
non-zero vectors of `L`, then `L ∩ ℝ•y = ℤ•y`: every `z ∈ L` on the line `ℝ•y` is an integer
multiple of `y`. -/
theorem primitive_of_shortest {L : Submodule ℤ E} {y : E} (hy : y ∈ L) (hy0 : y ≠ 0)
    (hmin : ∀ v ∈ L, v ≠ 0 → ‖y‖ ≤ ‖v‖) :
    ∀ z ∈ L, ∀ c : ℝ, z = c • y → ∃ m : ℤ, c = m := by
  intro z hz c hc
  obtain ⟨m, hm⟩ : ∃ m : ℤ, |c - (m : ℝ)| ≤ 1 / 2 := by
    refine ⟨⌊c + 1 / 2⌋, ?_⟩
    have h1 : ((⌊c + 1 / 2⌋ : ℤ) : ℝ) ≤ c + 1 / 2 := Int.floor_le _
    have h2 : c + 1 / 2 < ((⌊c + 1 / 2⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
    rw [abs_le]
    constructor <;> linarith
  refine ⟨m, ?_⟩
  set g : E := z - (m : ℤ) • y with hg
  have hgL : g ∈ L := L.sub_mem hz (L.smul_mem m hy)
  have hgy : g = (c - (m : ℝ)) • y := by
    rw [hg, hc, ← Int.cast_smul_eq_zsmul ℝ, sub_smul]
  by_cases hzero : g = 0
  · have : (c - (m : ℝ)) • y = 0 := by rw [← hgy]; exact hzero
    rcases smul_eq_zero.mp this with h | h
    · linarith [sub_eq_zero.mp h]
    · exact absurd h hy0
  · exfalso
    have hnorm : ‖g‖ = |c - (m : ℝ)| * ‖y‖ := by
      rw [hgy, norm_smul, Real.norm_eq_abs]
    have hle : ‖g‖ ≤ 1 / 2 * ‖y‖ := by
      rw [hnorm]
      exact mul_le_mul_of_nonneg_right hm (norm_nonneg y)
    have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have := hmin g hgL hzero
    nlinarith

/-! ## Stage 2: the fundamental domain of an orthonormal basis has volume `1` -/

/-- The fundamental domain of an orthonormal basis of a finite-dimensional real inner product
space has volume `1`. (The fundamental domain agrees almost everywhere with the parallelepiped
spanned by the basis, and that has volume `1` by
`OrthonormalBasis.volume_parallelepiped`.) -/
theorem volume_real_fundamentalDomain_orthonormalBasis {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (b : OrthonormalBasis ι ℝ F) :
    volume.real (ZSpan.fundamentalDomain b.toBasis) = 1 := by
  rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped b.toBasis (volume : Measure F)),
    measureReal_def, OrthonormalBasis.coe_toBasis, b.volume_parallelepiped, ENNReal.toReal_one]


/-- The `ℤ`-linear projection `L → π L`, `z ↦ π z`. -/
def projMap (L : Submodule ℤ E) (y : E) : L →ₗ[ℤ] projLat L y :=
  LinearMap.codRestrict (projLat L y)
    ((((orthLat y).orthogonalProjectionOnto : E →ₗ[ℝ] orthLat y)).restrictScalars ℤ ∘ₗ
      Submodule.subtype L)
    (fun z => (mem_projLat).mpr ⟨(z : E), z.2, rfl⟩)

@[simp]
theorem projMap_apply (L : Submodule ℤ E) (y : E) (z : L) :
    ((projMap L y z : projLat L y) : E) = (orthLat y).orthogonalProjectionOnto (z : E) := rfl

theorem projLat_exists_basis {L : Submodule ℤ E} {y : E}
    (hprim : ∀ z ∈ L, ∀ c : ℝ, z = c • y → ∃ m : ℤ, c = m)
    {n : ℕ} (b : Basis (Fin (n + 1)) ℤ L) (hb0 : ((b 0 : L) : E) = y) :
    ∃ bp : Basis (Fin n) ℤ (projLat L y), ∀ i : Fin n,
      ((bp i : projLat L y) : E) = (orthLat y).orthogonalProjectionOnto ((b i.succ : L) : E) := by
  classical
  have hzero : (orthLat y).orthogonalProjectionOnto y = 0 := proj_y_eq_zero_local y
  have hb00 : (projMap L y (b 0) : projLat L y) = 0 := by
    ext
    simp only [projMap_apply, Submodule.coe_zero, hb0, hzero]
  set w : Fin n → projLat L y := fun i => projMap L y (b i.succ) with hwdef
  have hind : LinearIndependent ℤ w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    -- push the sum inside `projMap`
    set Z : L := ∑ i : Fin n, g i • b i.succ with hZdef
    have hgZ : projMap L y Z = 0 := by
      rw [hZdef, map_sum]
      simpa only [map_smul, hwdef] using hg
    -- the projection of `Z` vanishes
    have hprojZ : (orthLat y).orthogonalProjectionOnto ((Z : L) : E) = 0 := by
      refine Subtype.ext ?_
      have h := congrArg (fun t : projLat L y => (t : E)) hgZ
      simpa only [projMap_apply, Submodule.coe_zero] using h
    -- hence `Z` lies on the line `ℝ • y`
    have hstarZ : (orthLat y).starProjection ((Z : L) : E) = 0 := by
      rw [← Submodule.coe_orthogonalProjectionOnto_apply]
      simp only [hprojZ, Submodule.coe_zero]
    have hZorth : ((Z : L) : E) ∈ (orthLat y)ᗮ := by
      have h' := Submodule.sub_starProjection_mem_orthogonal (K := orthLat y) ((Z : L) : E)
      simpa only [hstarZ, sub_zero] using h'
    rw [orthLat_orthogonal] at hZorth
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hZorth
    obtain ⟨m, hm⟩ := hprim ((Z : L) : E) Z.2 c hc.symm
    -- `Z = m • b 0`
    have hZm : Z = m • b 0 := by
      refine Subtype.coe_injective ?_
      calc ((Z : L) : E) = c • y := hc.symm
        _ = (m : ℝ) • y := by rw [hm]
        _ = (m : ℤ) • y := Int.cast_smul_eq_zsmul ℝ m y
        _ = ((m • b 0 : L) : E) := by rw [Submodule.coe_smul, hb0]
    -- conclude with the linear independence of `b`
    have hli := (Fintype.linearIndependent_iff.mp b.linearIndependent) (Fin.cons (-m) g) ?_
    · intro i
      simpa using hli i.succ
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hZdef] at hZm
      rw [hZm, neg_smul]
      simp
  -- spanning
  have hspan : ⊤ ≤ Submodule.span ℤ (Set.range w) := by
    intro x _
    obtain ⟨z, hzL, hz⟩ := (mem_projLat).mp x.2
    have hx : x = projMap L y ⟨z, hzL⟩ := Subtype.ext hz.symm
    rw [hx, ← b.sum_repr ⟨z, hzL⟩, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    induction i using Fin.cases with
    | zero => rw [hb00, smul_zero]; exact Submodule.zero_mem _
    | succ j =>
      rw [hwdef]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  refine ⟨Basis.mk hind hspan, fun i => ?_⟩
  rw [Basis.coe_mk]
  simp only [hwdef, projMap_apply]


/-- The orthonormal basis of `E` obtained by adjoining the unit vector `‖y‖⁻¹ • y` to an
orthonormal basis `e` of `y^⊥`. -/
theorem exists_onb_cons {n : ℕ} {y : E} (hy0 : y ≠ 0) (e : OrthonormalBasis (Fin n) ℝ (orthLat y)) :
    ∃ u : OrthonormalBasis (Fin (n + 1)) ℝ E,
      u 0 = (‖y‖ : ℝ)⁻¹ • y ∧ ∀ i : Fin n, u i.succ = ((e i : orthLat y) : E) := by
  classical
  have hy : (‖y‖ : ℝ) ≠ 0 := by simpa using hy0
  set v : Fin (n + 1) → E :=
    Fin.cons ((‖y‖ : ℝ)⁻¹ • y) (fun i : Fin n => ((e i : orthLat y) : E)) with hvdef
  have hv0 : v 0 = (‖y‖ : ℝ)⁻¹ • y := by simp [hvdef]
  have hvs : ∀ i : Fin n, v i.succ = ((e i : orthLat y) : E) := by
    intro i; simp [hvdef]
  have hnorm_unit : ‖(‖y‖ : ℝ)⁻¹ • y‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg y), inv_mul_cancel₀ hy]
  have h00 : inner ℝ ((‖y‖ : ℝ)⁻¹ • y) ((‖y‖ : ℝ)⁻¹ • y) = 1 := by
    rw [real_inner_self_eq_norm_sq, hnorm_unit]
    norm_num
  have h0s : ∀ j : Fin n, inner ℝ ((‖y‖ : ℝ)⁻¹ • y) ((e j : orthLat y) : E) = 0 := by
    intro j
    have h1 : inner ℝ y ((e j : orthLat y) : E) = 0 := by
      rw [real_inner_comm]
      exact inner_orthLat_eq_zero (e j).2
    simp only [inner_smul_left, h1, mul_zero]
  have hs0 : ∀ i : Fin n, inner ℝ ((e i : orthLat y) : E) ((‖y‖ : ℝ)⁻¹ • y) = 0 := by
    intro i
    have h1 : inner ℝ ((e i : orthLat y) : E) y = 0 := inner_orthLat_eq_zero (e i).2
    simp only [inner_smul_right, h1, mul_zero]
  have hss : ∀ i j : Fin n, inner ℝ ((e i : orthLat y) : E) ((e j : orthLat y) : E) =
      if i = j then 1 else 0 := by
    intro i j
    have h := (orthonormal_iff_ite.mp e.orthonormal) i j
    simpa using h
  have horth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simpa [hv0] using h00
      | succ j =>
        rw [hv0, hvs j, h0s j]
        exact (if_neg (Ne.symm (Fin.succ_ne_zero j))).symm
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        rw [hv0, hvs i, hs0 i]
        exact (if_neg (Fin.succ_ne_zero i)).symm
      | succ j => rw [hvs i, hvs j, hss i j]; simp [Fin.succ_inj]
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    have hmem : ∀ w ∈ (orthLat y : Submodule ℝ E), w ∈ Submodule.span ℝ (Set.range v) := by
      intro w hw
      have hsum := e.sum_repr (⟨w, hw⟩ : orthLat y)
      have hcoe : w = ∑ i : Fin n, ((e.repr ⟨w, hw⟩).ofLp i) • ((e i : orthLat y) : E) := by
        have h2 := congrArg (fun t : orthLat y => (t : E)) hsum
        simpa [OrthonormalBasis.repr_apply_apply] using h2.symm
      rw [hcoe]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨i.succ, (hvs i).symm⟩
    have hspan_y : y ∈ Submodule.span ℝ (Set.range v) := by
      have hy' : y = (‖y‖ : ℝ) • ((‖y‖ : ℝ)⁻¹ • y) := by
        rw [smul_smul, mul_inv_cancel₀ hy, one_smul]
      rw [hy']
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, hv0.symm⟩)
    intro x _
    have hx : x = ((orthLat y).orthogonalProjectionOnto x : E) +
        (x - ((orthLat y).orthogonalProjectionOnto x : E)) := by abel
    rw [hx]
    refine Submodule.add_mem _ (hmem _ ((orthLat y).orthogonalProjectionOnto x).2) ?_
    have hperp : x - ((orthLat y).orthogonalProjectionOnto x : E) ∈ (orthLat y)ᗮ :=
      Submodule.sub_starProjection_mem_orthogonal x
    rw [orthLat_orthogonal] at hperp
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hperp
    rw [← hc]
    exact Submodule.smul_mem _ c hspan_y
  refine ⟨OrthonormalBasis.mk horth hspan, ?_, ?_⟩
  · rw [OrthonormalBasis.coe_mk]; exact hv0
  · intro i; rw [OrthonormalBasis.coe_mk]; exact hvs i


/-- The equivalence `Fin (n+1) ≃ Fin 1 ⊕ Fin n` sending `0` to the left and `i+1` to `i`. -/
def finSuccEquiv (n : ℕ) : Fin (n + 1) ≃ Fin 1 ⊕ Fin n where
  toFun i := Fin.cases (Sum.inl 0) (fun j => Sum.inr j) i
  invFun s := Sum.elim (fun _ => 0) (fun j => j.succ) s
  left_inv := by
    intro i
    induction i using Fin.cases with
    | zero => simp
    | succ j => simp
  right_inv := by
    intro s
    rcases s with i | j
    · have hi : i = 0 := by omega
      subst hi
      simp
    · simp

@[simp]
theorem finSuccEquiv_zero (n : ℕ) : finSuccEquiv n 0 = Sum.inl 0 := rfl

@[simp]
theorem finSuccEquiv_succ (n : ℕ) (j : Fin n) : finSuccEquiv n j.succ = Sum.inr j := rfl

@[simp]
theorem finSuccEquiv_symm_inl (n : ℕ) (i : Fin 1) : (finSuccEquiv n).symm (Sum.inl i) = 0 := by
  have hi : i = 0 := by omega
  subst hi
  simp [finSuccEquiv]

@[simp]
theorem finSuccEquiv_symm_inr (n : ℕ) (j : Fin n) : (finSuccEquiv n).symm (Sum.inr j) = j.succ := by
  simp [finSuccEquiv]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The block determinant.** If `(b 0, b 1, …)` is a `ℤ`-basis of `L` with `b 0 = y`, the
`b i` project onto a `ℤ`-basis `bp` of the projected lattice `π L`, and `u = (ŷ, e)` is the
orthonormal basis obtained by adjoining `ŷ = ‖y‖⁻¹ • y` to an orthonormal basis `e` of `y^⊥`, then
the determinant of the matrix of `b` in the basis `u` splits off a factor `‖y‖`, the remaining
block being the matrix of `bp` in the basis `e`. -/
theorem det_split {n : ℕ} {y : F} (hy0 : y ≠ 0) {L : Submodule ℤ F}
    (b : Basis (Fin (n + 1)) ℤ L) (hb0 : ((b 0 : L) : F) = y)
    (bp : Basis (Fin n) ℤ (projLat L y))
    (hbp : ∀ i, ((bp i : projLat L y) : F) =
      (orthLat y).orthogonalProjectionOnto ((b i.succ : L) : F))
    (e : OrthonormalBasis (Fin n) ℝ (orthLat y))
    (u : OrthonormalBasis (Fin (n + 1)) ℝ F) (hu0 : u 0 = (‖y‖ : ℝ)⁻¹ • y)
    (hus : ∀ i : Fin n, u i.succ = ((e i : orthLat y) : F)) :
    (u.toBasis.toMatrix fun i => ((b i : L) : F)).det =
      ‖y‖ * (e.toBasis.toMatrix fun i => ((bp i : projLat L y) : orthLat y)).det := by
  classical
  have hy : (‖y‖ : ℝ) ≠ 0 := by simpa using hy0
  set B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    u.toBasis.toMatrix fun i => ((b i : L) : F) with hBdef
  set D : Matrix (Fin n) (Fin n) ℝ :=
    e.toBasis.toMatrix fun i => ((bp i : projLat L y) : orthLat y) with hDdef
  have hB : ∀ j i : Fin (n + 1), B j i = inner ℝ (u j) ((b i : L) : F) := by
    intro j i
    rw [hBdef, Module.Basis.toMatrix_apply]
    simp [OrthonormalBasis.repr_apply_apply]
  have hD : ∀ j i : Fin n, D j i = inner ℝ (e j) (bp i) := by
    intro j i
    rw [hDdef, Module.Basis.toMatrix_apply]
    simp [OrthonormalBasis.repr_apply_apply]
  -- the entries of the four blocks
  have h11 : B 0 0 = ‖y‖ := by
    rw [hB, hu0, hb0, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have h21 : ∀ j : Fin n, B j.succ 0 = 0 := by
    intro j
    rw [hB, hus j, hb0, inner_orthLat_eq_zero (e j).2]
  have h22 : ∀ (j i : Fin n), B j.succ i.succ = D j i := by
    intro j i
    rw [hB, hus j, hD]
    have hz : ((b i.succ : L) : F) - ((bp i : projLat L y) : F) ∈ (orthLat y)ᗮ := by
      rw [hbp i]
      exact Submodule.sub_starProjection_mem_orthogonal _
    have hinner : inner ℝ ((e j : orthLat y) : F)
        (((b i.succ : L) : F) - ((bp i : projLat L y) : F)) = 0 :=
      Submodule.inner_right_of_mem_orthogonal (e j).2 hz
    rw [inner_sub_right, sub_eq_zero] at hinner
    exact hinner
  -- the block matrix and the reindexing
  set Bblk : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℝ :=
    Matrix.fromBlocks (Matrix.of (fun (_ : Fin 1) (_ : Fin 1) => ‖y‖))
      (Matrix.of (fun (_ : Fin 1) (j : Fin n) => B 0 j.succ))
      (0 : Matrix (Fin n) (Fin 1) ℝ) D with hBblkdef
  have hreindex : Matrix.reindex (finSuccEquiv n) (finSuccEquiv n) B = Bblk := by
    ext x y
    rcases x with i | j <;> rcases y with i' | j'
    · rw [Matrix.reindex_apply, Matrix.submatrix_apply, finSuccEquiv_symm_inl,
        finSuccEquiv_symm_inl, hBblkdef]
      simp only [Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl]
      exact h11
    · rw [Matrix.reindex_apply, Matrix.submatrix_apply, finSuccEquiv_symm_inl,
        finSuccEquiv_symm_inr, hBblkdef]
      simp only [Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    · rw [Matrix.reindex_apply, Matrix.submatrix_apply, finSuccEquiv_symm_inl,
        finSuccEquiv_symm_inr, hBblkdef]
      simp only [Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
        Matrix.zero_apply]
      exact h21 j
    · rw [Matrix.reindex_apply, Matrix.submatrix_apply, finSuccEquiv_symm_inr,
        finSuccEquiv_symm_inr, hBblkdef]
      simp only [Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inr]
      exact h22 j j'
  have hdet : B.det = Bblk.det := by
    have h := Matrix.det_reindex (finSuccEquiv n) (finSuccEquiv n) B
    rw [hreindex] at h
    have hsign : (finSuccEquiv n).trans (finSuccEquiv n).symm = Equiv.refl (Fin (n + 1)) := by
      ext x; simp
    rw [hsign] at h
    simp only [Equiv.Perm.sign_refl, Units.val_one, Int.cast_one, one_mul] at h
    exact h.symm
  have hBblkdet : Bblk.det = ‖y‖ * D.det := by
    rw [hBblkdef, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_one]
    simp
  rw [← hBdef, ← hDdef] at *
  rw [hdet, hBblkdet]

/-- **The covolume identity** `covol L = ‖y‖ * covol (π L)`, for `y` primitive, from the
primitive-vector extension lemma `hext`. -/
theorem covolume_eq_norm_mul_covolume_of_primitive
    (hext : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [NeZero (finrank ℝ E)]
      (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {y : E} (hy : y ∈ L) (hy0 : y ≠ 0),
      (∀ z ∈ L, ∀ c : ℝ, z = c • y → ∃ m : ℤ, c = m) →
      ∃ b : Basis (Fin (finrank ℝ E)) ℤ L, (b 0 : E) = y)
    {N : ℕ} {L : Submodule ℤ (EuclideanSpace ℝ (Fin (N + 2)))} [DiscreteTopology L]
    [IsZLattice ℝ L] {y : EuclideanSpace ℝ (Fin (N + 2))} (hy : y ∈ L) (hy0 : y ≠ 0)
    (hprim : ∀ z ∈ L, ∀ c : ℝ, z = c • y → ∃ m : ℤ, c = m)
    (e : OrthonormalBasis (Fin (N + 1)) ℝ (orthLat y)) :
    ZLattice.covolume L =
      ‖y‖ * ZLattice.covolume (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap) := by
  classical
  -- the rank of the ambient space
  have hfr : finrank ℝ (EuclideanSpace ℝ (Fin (N + 2))) = N + 2 := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  -- a `ℤ`-basis of `L` starting at `y`
  haveI hNe : NeZero (finrank ℝ (EuclideanSpace ℝ (Fin (N + 2)))) := ⟨by rw [hfr]; omega⟩
  obtain ⟨b₀, hb₀⟩ := hext (E := EuclideanSpace ℝ (Fin (N + 2))) L hy hy0 hprim
  set b : Basis (Fin (N + 2)) ℤ L :=
    b₀.reindex (finCongr hfr) with hbdef
  have hb : ((b 0 : L) : EuclideanSpace ℝ (Fin (N + 2))) = y := by
    rw [hbdef, Module.Basis.reindex_apply]
    have h0 : (finCongr hfr).symm (0 : Fin (N + 2)) = 0 := by
      apply Fin.ext
      simp [finCongr]
    rw [h0]
    exact hb₀
  -- the orthonormal basis `ŷ, e` of `E`
  obtain ⟨u, hu0, hus⟩ := exists_onb_cons hy0 e
  -- the `ℤ`-basis of the projected lattice
  obtain ⟨bp, hbp⟩ := projLat_exists_basis hprim b hb
  -- the block determinant
  have hdet := det_split hy0 b hb bp hbp e u hu0 hus
  -- covolume of `L` as a determinant
  have hLcov : ZLattice.covolume L =
      |(u.toBasis.toMatrix fun i => ((b i : L) : EuclideanSpace ℝ (Fin (N + 2)))).det| := by
    rw [ZLattice.covolume_eq_det_mul_measureReal L volume b u.toBasis,
      volume_real_fundamentalDomain_orthonormalBasis u, mul_one, Module.Basis.det_apply]
    rfl
  -- an `ℝ`-basis of `y^⊥` carried by the `ℤ`-basis of the projected lattice
  have hcard : Fintype.card (Fin (N + 1)) = finrank ℝ (orthLat y) := by
    rw [Fintype.card_fin]
    have h1 : finrank ℝ (orthLat y) + 1 = N + 2 := by
      have h := finrank_orthLat (E := EuclideanSpace ℝ (Fin (N + 2))) hy0
      rw [hfr] at h
      exact h
    omega
  have hspan_bp : ⊤ ≤ Submodule.span ℝ (Set.range fun i : Fin (N + 1) => (bp i : orthLat y)) := by
    rw [← span_projLat L y]
    refine Submodule.span_le.mpr ?_
    intro x hx
    set v : projLat L y := ⟨x, hx⟩ with hv
    have hvx : (v : orthLat y) = x := rfl
    have h := bp.sum_repr v
    have h2 := congrArg (fun t : projLat L y => (t : orthLat y)) h
    simp only [hvx, Submodule.coe_sum, Submodule.coe_smul] at h2
    have hxeq : x = ∑ i, ((bp.repr v i : ℤ) : ℝ) • (bp i : orthLat y) := by
      rw [← h2]
      exact Finset.sum_congr rfl fun i _ => (Int.cast_smul_eq_zsmul ℝ _ _).symm
    rw [hxeq]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  set cB : Basis (Fin (N + 1)) ℝ (orthLat y) :=
    basisOfTopLeSpanOfCardEqFinrank (fun i : Fin (N + 1) => (bp i : orthLat y)) hspan_bp hcard
    with hcBdef
  have hcB : ⇑cB = fun i : Fin (N + 1) => (bp i : orthLat y) :=
    coe_basisOfTopLeSpanOfCardEqFinrank _ _ _
  -- the corresponding `ℝ`-basis of `EuclideanSpace ℝ (Fin (N+1))`
  set c : Basis (Fin (N + 1)) ℝ (EuclideanSpace ℝ (Fin (N + 1))) :=
    cB.map e.repr.toLinearEquiv with hcdef
  have hc_apply : ∀ i : Fin (N + 1), c i = e.repr ((bp i : projLat L y) : orthLat y) := by
    intro i
    rw [hcdef, Module.Basis.map_apply, hcB]
    rfl
  -- its `ℤ`-span is the projected lattice, transported to `EuclideanSpace ℝ (Fin (N+1))`
  have hcomap : ∀ x : EuclideanSpace ℝ (Fin (N + 1)),
      x ∈ (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap :
        Set (EuclideanSpace ℝ (Fin (N + 1)))) ↔ e.repr.symm x ∈ projLat L y := by
    intro x
    rw [ZLattice.coe_comap]
    rfl
  have hM : Submodule.span ℤ (Set.range ⇑c) =
      ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap := by
    refine le_antisymm ?_ ?_
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      rw [hcomap, hc_apply i, LinearIsometryEquiv.symm_apply_apply]
      exact (bp i).2
    · intro x hx
      have hx' : e.repr.symm x ∈ projLat L y := (hcomap x).mp hx
      set v : projLat L y := ⟨e.repr.symm x, hx'⟩ with hv
      have hv_val : (v : orthLat y) = e.repr.symm x := rfl
      have h1 := bp.sum_repr v
      have h2 := congrArg (fun t : projLat L y => e.repr (t : orthLat y)) h1
      simp only [hv_val, map_sum, map_smul, LinearIsometryEquiv.apply_symm_apply,
        Submodule.coe_sum, Submodule.coe_smul] at h2
      rw [← h2]
      simp only [map_zsmul]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨i, hc_apply i⟩
  -- covolume of the projected lattice as a determinant
  have hMcov : ZLattice.covolume (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap) =
      |(e.toBasis.toMatrix fun i => ((bp i : projLat L y) : orthLat y)).det| := by
    rw [← hM]
    haveI : DiscreteTopology ↥(Submodule.span ℤ (Set.range ⇑c)) := inferInstance
    haveI : IsZLattice ℝ (Submodule.span ℤ (Set.range ⇑c)) := by
      refine IsZLattice.mk ?_
      rw [eq_top_iff, ← c.span_eq]
      exact Submodule.span_le.mpr fun x hx => by simpa using Submodule.subset_span hx
    rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
      (ZSpan.isAddFundamentalDomain c volume)]
    rw [ZSpan.measureReal_fundamentalDomain c volume
      (EuclideanSpace.basisFun (Fin (N + 1)) ℝ).toBasis,
      volume_real_fundamentalDomain_orthonormalBasis (EuclideanSpace.basisFun (Fin (N + 1)) ℝ),
      mul_one]
    congr 1
    rw [Module.Basis.det_apply]
    have hmat : (EuclideanSpace.basisFun (Fin (N + 1)) ℝ).toBasis.toMatrix ⇑c =
        e.toBasis.toMatrix fun i => ((bp i : projLat L y) : orthLat y) := by
      ext j i
      rw [Module.Basis.toMatrix_apply, Module.Basis.toMatrix_apply,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        EuclideanSpace.basisFun_repr, hc_apply]
    rw [hmat]
  rw [hLcov, hMcov, hdet, abs_mul, abs_of_nonneg (norm_nonneg y)]

/-- **The covolume identity, for a shortest vector.** The minimality hypothesis is only used to
derive primitivity. -/
theorem covolume_eq_norm_mul_covolume_of_shortest
    (hext : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [NeZero (finrank ℝ E)]
      (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {y : E} (hy : y ∈ L) (hy0 : y ≠ 0),
      (∀ z ∈ L, ∀ c : ℝ, z = c • y → ∃ m : ℤ, c = m) →
      ∃ b : Basis (Fin (finrank ℝ E)) ℤ L, (b 0 : E) = y)
    {N : ℕ} {L : Submodule ℤ (EuclideanSpace ℝ (Fin (N + 2)))} [DiscreteTopology L]
    [IsZLattice ℝ L] {y : EuclideanSpace ℝ (Fin (N + 2))} (hy : y ∈ L) (hy0 : y ≠ 0)
    (hmin : ∀ v ∈ L, v ≠ 0 → ‖y‖ ≤ ‖v‖)
    (e : OrthonormalBasis (Fin (N + 1)) ℝ (orthLat y)) :
    ZLattice.covolume L =
      ‖y‖ * ZLattice.covolume (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap) :=
  covolume_eq_norm_mul_covolume_of_primitive hext hy hy0 (primitive_of_shortest hy hy0 hmin) e

/-- **`hcovol` is discharged.** The covolume hypothesis of
`CountingOMinimal.exists_minkowski_second_of_disc_covol`, proved from the primitive-vector
extension lemma `hext`. -/
theorem hcovol_holds
    (hext : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [NeZero (finrank ℝ E)]
      (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {y : E} (hy : y ∈ L) (hy0 : y ≠ 0),
      (∀ z ∈ L, ∀ c : ℝ, z = c • y → ∃ m : ℤ, c = m) →
      ∃ b : Basis (Fin (finrank ℝ E)) ℤ L, (b 0 : E) = y) :
    ∀ (N : ℕ) (L : Submodule ℤ (EuclideanSpace ℝ (Fin (N + 2)))), ∀ [DiscreteTopology L],
      IsZLattice ℝ L → ∀ y ∈ L, y ≠ 0 → (∀ v ∈ L, v ≠ 0 → ‖y‖ ≤ ‖v‖) →
      ∀ (e : OrthonormalBasis (Fin (N + 1)) ℝ (orthLat y)),
      ZLattice.covolume L =
        ‖y‖ * ZLattice.covolume (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap) := by
  intro N L _ hZL y hy hy0 hmin e
  haveI := hZL
  exact covolume_eq_norm_mul_covolume_of_shortest hext hy hy0 hmin e

/-- **Minkowski's second theorem with the covolume hypothesis discharged.** -/
theorem exists_minkowski_second_of_disc_and_extension
    (hext : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [NeZero (finrank ℝ E)]
      (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {y : E} (hy : y ∈ L) (hy0 : y ≠ 0),
      (∀ z ∈ L, ∀ c : ℝ, z = c • y → ∃ m : ℤ, c = m) →
      ∃ b : Basis (Fin (finrank ℝ E)) ℤ L, (b 0 : E) = y)
    (hdiscP : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (L : Submodule ℤ E) [DiscreteTopology L], IsZLattice ℝ L → ∀ y ∈ L, y ≠ 0 →
      (∀ v ∈ L, v ≠ 0 → ‖y‖ ≤ ‖v‖) → DiscreteTopology (projLat L y))
    (n : ℕ) (hn : 0 < n) :
    ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ Λ : Lattice n,
      (∏ i : Fin n, Λ.successiveMin i) ≤ N₀ * Λ.covol :=
  exists_minkowski_second_of_disc_covol hdiscP (hcovol_holds hext) n hn

/-- **`hcovol` from the extension lemma with the `0`-index written as `⟨0, h⟩`.** If the extension
lemma is available in the form `∃ b, ∀ h : 0 < finrank ℝ E, (b ⟨0, h⟩ : E) = y` (which needs no
`NeZero` instance), this is the covolume identity. -/
theorem hcovol_holds_of_ext_zero
    (hext : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {y : E} (hy : y ∈ L) (hy0 : y ≠ 0),
      (∀ z ∈ L, ∀ c : ℝ, z = c • y → ∃ m : ℤ, c = m) →
      ∃ b : Basis (Fin (finrank ℝ E)) ℤ L, ∀ h : 0 < finrank ℝ E, (b ⟨0, h⟩ : E) = y) :
    ∀ (N : ℕ) (L : Submodule ℤ (EuclideanSpace ℝ (Fin (N + 2)))), ∀ [DiscreteTopology L],
      IsZLattice ℝ L → ∀ y ∈ L, y ≠ 0 → (∀ v ∈ L, v ≠ 0 → ‖y‖ ≤ ‖v‖) →
      ∀ (e : OrthonormalBasis (Fin (N + 1)) ℝ (orthLat y)),
      ZLattice.covolume L =
        ‖y‖ * ZLattice.covolume (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap) := by
  refine hcovol_holds (fun {E} _ _ _ _ L _ _ {y} hy hy0 hprim => ?_)
  obtain ⟨b, hb⟩ := hext L hy hy0 hprim
  refine ⟨b, ?_⟩
  have hpos : 0 < finrank ℝ E := NeZero.pos _
  have h0 : (0 : Fin (finrank ℝ E)) = ⟨0, hpos⟩ := Fin.ext rfl
  rw [h0]
  exact hb hpos

end

end CountingOMinimal.MinkowskiFinal

#print axioms CountingOMinimal.MinkowskiFinal.primitive_of_shortest
#print axioms CountingOMinimal.MinkowskiFinal.projLat_exists_basis
#print axioms CountingOMinimal.MinkowskiFinal.det_split
#print axioms CountingOMinimal.MinkowskiFinal.covolume_eq_norm_mul_covolume_of_primitive
#print axioms CountingOMinimal.MinkowskiFinal.hcovol_holds
#print axioms CountingOMinimal.MinkowskiFinal.exists_minkowski_second_of_disc_and_extension
#print axioms CountingOMinimal.MinkowskiFinal.hcovol_holds_of_ext_zero

namespace CountingOMinimal.MinkowskiFinal

theorem hcovol_unconditional :
    ∀ (N : ℕ) (L : Submodule ℤ (EuclideanSpace ℝ (Fin (N + 2)))), ∀ [DiscreteTopology L],
      IsZLattice ℝ L → ∀ y ∈ L, y ≠ 0 → (∀ v ∈ L, v ≠ 0 → ‖y‖ ≤ ‖v‖) →
      ∀ (e : OrthonormalBasis (Fin (N + 1)) ℝ (orthLat y)),
      ZLattice.covolume L =
        ‖y‖ * ZLattice.covolume (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap) :=
  hcovol_holds_of_ext_zero
    (fun {E} _ _ _ L _ _ {y} hy hy0 hprim => exists_zbasis_cons' L hy hy0 hprim)

/-- **Minkowski's second theorem, unconditionally** (in this compilation unit). -/
theorem exists_minkowski_second_unconditional (n : ℕ) (hn : 0 < n) :
    ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ Λ : Lattice n,
      (∏ i : Fin n, Λ.successiveMin i) ≤ N₀ * Λ.covol :=
  exists_minkowski_second_of_disc_covol hdiscP hcovol_unconditional n hn

#print axioms CountingOMinimal.MinkowskiFinal.hcovol_unconditional
#print axioms CountingOMinimal.MinkowskiFinal.exists_minkowski_second_unconditional

end CountingOMinimal.MinkowskiFinal
