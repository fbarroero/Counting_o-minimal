import CountingOMinimal.Section2.Primitive
import CountingOMinimal.Section2.ProjLat

open Submodule Module MeasureTheory

namespace CountingOMinimal.MinkowskiAlternate

/-- A shortest non-zero vector of a `ℤ`-submodule of a normed space is primitive. -/
theorem primitive_of_shortest {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Submodule ℤ E} {y : E} (hy : y ∈ L) (hy0 : y ≠ 0)
    (hmin : ∀ v ∈ L, v ≠ 0 → ‖y‖ ≤ ‖v‖) :
    ∀ z ∈ L, ∀ c : ℝ, z = c • y → ∃ m : ℤ, c = m := by
  intro z hz c hzc
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  obtain ⟨m, hm⟩ : ∃ m : ℤ, |c - (m : ℝ)| ≤ 1 / 2 := ⟨round c, abs_sub_round c⟩
  have hz' : z - (m : ℝ) • y ∈ L := by
    refine L.sub_mem hz ?_
    rw [Int.cast_smul_eq_zsmul ℝ m y]
    exact L.smul_mem m hy
  have hdecomp : z - (m : ℝ) • y = (c - (m : ℝ)) • y := by rw [hzc, sub_smul]
  have hlt : ‖z - (m : ℝ) • y‖ < ‖y‖ := by
    rw [hdecomp, norm_smul, Real.norm_eq_abs]
    nlinarith [norm_nonneg y, hm]
  have hzero : z - (m : ℝ) • y = 0 := by
    by_contra hne
    have := hmin _ hz' hne
    linarith
  have hc : (c - (m : ℝ)) • y = 0 := by rw [← hdecomp]; exact hzero
  have hcz : c - (m : ℝ) = 0 := by
    rcases smul_eq_zero.mp hc with h | h
    · exact h
    · exact absurd h hy0
  exact ⟨m, by linarith⟩

/-- The extension lemma as an explicit hypothesis (it is `CountingOMinimal.exists_zbasis_cons` in
`Section2/Primitive.lean`, modulo the `NeZero` instance binder). -/
abbrev ExtLemma : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {y : E} (hy : y ∈ L) (hy0 : y ≠ 0)
    [NeZero (finrank ℝ E)],
    (∀ z ∈ L, ∀ c : ℝ, z = c • y → ∃ m : ℤ, c = m) →
    ∃ b : Basis (Fin (finrank ℝ E)) ℤ L, (b 0 : E) = y


noncomputable section

open scoped Classical

variable {N : ℕ}

/-- The projection of `y` onto `yᗮ` vanishes. -/
theorem proj_orthLat_self_eq_zero_covol {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (y : E) : (orthLat y).orthogonalProjectionOnto y = 0 := by
  apply Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
  rw [orthLat_orthogonal]
  exact Submodule.mem_span_singleton_self y

/-- The orthogonal projection of a `ℤ`-basis `(b 0, b 1, …)` of `L` with `b 0 = y` to `yᗮ` is a
`ℤ`-basis of the projected lattice `projLat L y`. -/
theorem projLat_basis {L : Submodule ℤ (EuclideanSpace ℝ (Fin (N + 2)))}
    {y : EuclideanSpace ℝ (Fin (N + 2))} (hy : y ∈ L) (hy0 : y ≠ 0)
    (hprim : ∀ z ∈ L, ∀ c : ℝ, z = c • y → ∃ m : ℤ, c = m)
    (b : Basis (Fin (N + 2)) ℤ L) (hb : (b 0 : EuclideanSpace ℝ (Fin (N + 2))) = y) :
    ∃ c : Basis (Fin (N + 1)) ℤ (projLat L y),
      ∀ i : Fin (N + 1), ((c i : orthLat y) : EuclideanSpace ℝ (Fin (N + 2)))
        = (orthLat y).orthogonalProjectionOnto ((b i.succ : L) : EuclideanSpace ℝ (Fin (N + 2))) := by
  classical
  have hPy : (orthLat y).orthogonalProjectionOnto y = 0 := proj_orthLat_self_eq_zero_covol y
  have hzmem : ∀ j : Fin (N + 2),
      (orthLat y).orthogonalProjectionOnto ((b j : L) : EuclideanSpace ℝ (Fin (N + 2)))
        ∈ projLat L y := by
    intro j
    exact mem_projLat.mpr ⟨_, (b j).2, rfl⟩
  -- `z i` is the projection of the `(i+1)`-st basis vector
  set z : Fin (N + 1) → projLat L y := fun i =>
    ⟨(orthLat y).orthogonalProjectionOnto ((b i.succ : L) : EuclideanSpace ℝ (Fin (N + 2))),
      hzmem i.succ⟩ with hz
  -- the coordinate map
  set F : (Fin (N + 1) → ℤ) →ₗ[ℤ] projLat L y :=
    { toFun := fun x => ∑ i, x i • z i
      map_add' := by
        intro x x'
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro m x
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] } with hF
  have hFz : ∀ x : Fin (N + 1) → ℤ, ((F x : projLat L y) : orthLat y)
      = ∑ i, x i • ((z i : projLat L y) : orthLat y) := by
    intro x
    simp [hF]
  -- coercion of a `ℤ`-linear combination out of `L`
  have hcoe_sum : ∀ {ι : Type} [Fintype ι] (c : ι → ℤ) (f : ι → L),
      ((∑ i, c i • f i : L) : EuclideanSpace ℝ (Fin (N + 2)))
        = ∑ i, c i • ((f i : L) : EuclideanSpace ℝ (Fin (N + 2))) := by
    intro ι _ c f
    simp
  -- ## Surjectivity
  have hsurj : Function.Surjective F := by
    intro v
    obtain ⟨w, hw, hwv⟩ := mem_projLat.mp v.2
    set k : Fin (N + 2) → ℤ := fun j => b.repr ⟨w, hw⟩ j with hk
    have hsumE : (∑ j : Fin (N + 2), k j • ((b j : L) : EuclideanSpace ℝ (Fin (N + 2)))) = w := by
      rw [← hcoe_sum (ι := Fin (N + 2)) k (fun j => b j)]
      have h := congrArg (fun t : L => (t : EuclideanSpace ℝ (Fin (N + 2)))) (b.sum_repr ⟨w, hw⟩)
      simpa [hk] using h
    have hPw : (orthLat y).orthogonalProjectionOnto w
        = ∑ j : Fin (N + 2), k j •
            (orthLat y).orthogonalProjectionOnto ((b j : L) : EuclideanSpace ℝ (Fin (N + 2))) := by
      conv_lhs => rw [← hsumE]
      rw [map_sum]
      simp
    have h0 : (orthLat y).orthogonalProjectionOnto ((b 0 : L) : EuclideanSpace ℝ (Fin (N + 2)))
        = 0 := by
      rw [hb]; exact hPy
    have hsplit : (∑ j : Fin (N + 2), k j •
          (orthLat y).orthogonalProjectionOnto ((b j : L) : EuclideanSpace ℝ (Fin (N + 2))))
        = ∑ i : Fin (N + 1), k i.succ •
            (orthLat y).orthogonalProjectionOnto
              ((b i.succ : L) : EuclideanSpace ℝ (Fin (N + 2))) := by
      rw [Fin.sum_univ_succ]
      rw [h0, smul_zero, zero_add]
    refine ⟨fun i => k i.succ, ?_⟩
    apply Subtype.ext
    rw [hFz]
    rw [show (∑ i : Fin (N + 1), k i.succ • ((z i : projLat L y) : orthLat y))
        = ∑ i : Fin (N + 1), k i.succ •
            (orthLat y).orthogonalProjectionOnto
              ((b i.succ : L) : EuclideanSpace ℝ (Fin (N + 2))) from by simp [hz]]
    rw [← hsplit, ← hPw, hwv]
  -- ## Injectivity
  have hinj : Function.Injective F := by
    have key : ∀ x : Fin (N + 1) → ℤ, F x = 0 → x = 0 := by
      intro x hx
      set gL : L := ∑ i : Fin (N + 1), x i • b i.succ with hgL
      -- the projection of the lift vanishes
      have hgP : (orthLat y).orthogonalProjectionOnto ((gL : L) : EuclideanSpace ℝ (Fin (N + 2)))
          = 0 := by
        have h1 : ((F x : projLat L y) : orthLat y)
            = ∑ i, x i • ((z i : projLat L y) : orthLat y) := hFz x
        rw [hx] at h1
        simp only [ZeroMemClass.coe_zero] at h1
        have h2 : (orthLat y).orthogonalProjectionOnto
              ((gL : L) : EuclideanSpace ℝ (Fin (N + 2)))
            = ∑ i : Fin (N + 1), x i • ((z i : projLat L y) : orthLat y) := by
          have hcoe2 : ((gL : L) : EuclideanSpace ℝ (Fin (N + 2)))
              = ∑ i : Fin (N + 1), x i • ((b i.succ : L) : EuclideanSpace ℝ (Fin (N + 2))) := by
            rw [hgL]
            exact hcoe_sum (ι := Fin (N + 1)) x (fun i => b i.succ)
          rw [hcoe2, map_sum]
          simp [hz, map_smul]
        rw [h2, ← h1]
      -- hence the lift lies on the line `ℝy`
      have hline : ((gL : L) : EuclideanSpace ℝ (Fin (N + 2))) ∈ Submodule.span ℝ {y} := by
        have hstar : (orthLat y).starProjection ((gL : L) : EuclideanSpace ℝ (Fin (N + 2))) = 0 := by
          rw [← Submodule.coe_orthogonalProjectionOnto_apply, hgP]
          rfl
        have hperp := Submodule.sub_starProjection_mem_orthogonal (K := orthLat y)
          ((gL : L) : EuclideanSpace ℝ (Fin (N + 2)))
        rw [hstar, sub_zero] at hperp
        rwa [orthLat_orthogonal] at hperp
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hline
      obtain ⟨m, hm⟩ := hprim ((gL : L) : EuclideanSpace ℝ (Fin (N + 2))) gL.2 c hc.symm
      -- the lift is `m • y`
      have hgE : ((gL : L) : EuclideanSpace ℝ (Fin (N + 2))) = (m : ℤ) • y := by
        rw [← hc, hm, Int.cast_smul_eq_zsmul]
      have hgLeq : gL = m • b 0 := by
        apply Subtype.ext
        rw [hgE]
        rw [Submodule.coe_smul, hb]
      -- the coefficient vector `Fin.cases (-m) x` gives a relation
      have hrel : (∑ j : Fin (N + 2), (Fin.cases (motive := fun _ => ℤ) (-m) x) j • b j) = 0 := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cases_zero, Fin.cases_succ]
        have hsum : (∑ i : Fin (N + 1), x i • b i.succ) = gL := hgL.symm
        rw [hsum, hgLeq, neg_smul, neg_add_cancel]
      have hli := b.linearIndependent
      rw [Fintype.linearIndependent_iff] at hli
      funext i
      have := hli (Fin.cases (motive := fun _ => ℤ) (-m) x) hrel (Fin.succ i)
      simpa using this
    intro x x' hxx
    have hsub : F (x - x') = 0 := by rw [map_sub, hxx, sub_self]
    have := key (x - x') hsub
    exact sub_eq_zero.mp this
  -- ## Assemble the basis
  have hsingle : ∀ i : Fin (N + 1), F (Pi.single i 1) = z i := by
    intro i
    change ∑ j : Fin (N + 1), (Pi.single i 1) j • z j = z i
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, one_smul]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, zero_smul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  refine ⟨(Pi.basisFun ℤ (Fin (N + 1))).map (LinearEquiv.ofBijective F ⟨hinj, hsurj⟩),
    fun i => ?_⟩
  show ((((Pi.basisFun ℤ (Fin (N + 1))).map (LinearEquiv.ofBijective F ⟨hinj, hsurj⟩)) i :
      projLat L y) : EuclideanSpace ℝ (Fin (N + 2)))
    = (orthLat y).orthogonalProjectionOnto ((b i.succ : L) : EuclideanSpace ℝ (Fin (N + 2)))
  rw [Basis.map_apply, Pi.basisFun_apply]
  have hval : ((LinearEquiv.ofBijective F ⟨hinj, hsurj⟩) (Pi.single i 1) : projLat L y)
      = z i := hsingle i
  rw [hval]

end

section OnbCons

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The orthonormal basis of `E` obtained by adjoining the unit vector `‖y‖⁻¹ • y` to an
orthonormal basis `e` of `y^⊥`. -/
theorem exists_onb_cons_covol {n : ℕ} {y : E} (hy0 : y ≠ 0) (e : OrthonormalBasis (Fin n) ℝ (orthLat y)) :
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


end OnbCons

/-- From the extension lemma: a shortest vector of a lattice in `ℝ^{N+2}` starts a `ℤ`-basis. -/
theorem exists_zbasis_of_shortest (hext : ExtLemma) {N : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin (N + 2)))) [DiscreteTopology L] [IsZLattice ℝ L]
    {y : EuclideanSpace ℝ (Fin (N + 2))} (hy : y ∈ L) (hy0 : y ≠ 0)
    (hmin : ∀ v ∈ L, v ≠ 0 → ‖y‖ ≤ ‖v‖) :
    ∃ b : Basis (Fin (N + 2)) ℤ L, (b 0 : EuclideanSpace ℝ (Fin (N + 2))) = y := by
  haveI : NeZero (finrank ℝ (EuclideanSpace ℝ (Fin (N + 2)))) := ⟨by simp⟩
  obtain ⟨b, hb⟩ := hext (EuclideanSpace ℝ (Fin (N + 2))) (L := L) (y := y) hy hy0
    (primitive_of_shortest (L := L) (y := y) hy hy0 hmin)
  refine ⟨b.reindex (finCongr ?_), ?_⟩
  · simp
  · rw [Basis.reindex_apply]
    simpa using hb


/-! ## Discreteness of the projected lattice

This is the content of `Section2/ProjDisc` (`hdiscP_proved`); copied here (with `_covol` suffixes)
so that this file is self-contained modulo `Section2`. In the merged tree it can be replaced by an
`import CountingOMinimal.Section2.ProjDisc`. -/

section DiscCopy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The quantitative core of the discreteness proof.** If `y` is a shortest non-zero vector of
`L`, the projection onto `yᗮ` of any element of `L` whose projection is non-zero has norm at
least `‖y‖ / 2` (rounding the `y`-coordinate). -/
theorem half_norm_le_norm_proj_covol {L : Submodule ℤ E} {y w : E} (hy : y ∈ L) (hy0 : y ≠ 0)
    (hmin : ∀ v ∈ L, v ≠ 0 → ‖y‖ ≤ ‖v‖) (hw : w ∈ L)
    (hne : (orthLat y).orthogonalProjectionOnto w ≠ 0) :
    ‖y‖ / 2 ≤ ‖(orthLat y).orthogonalProjectionOnto w‖ := by
  have hPy : (orthLat y).orthogonalProjectionOnto y = 0 := proj_orthLat_self_eq_zero_covol y
  obtain ⟨t, ht⟩ : ∃ t : ℝ, w - ((orthLat y).orthogonalProjectionOnto w : E) = t • y := by
    have h := sub_proj_mem_span (y := y) (w := w)
    rw [Submodule.mem_span_singleton] at h
    obtain ⟨c, hc⟩ := h
    exact ⟨c, hc.symm⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, |t - (m : ℝ)| ≤ 1 / 2 := ⟨round t, abs_sub_round t⟩
  set g : E := w - (m : ℝ) • y with hgdef
  have hgL : g ∈ L := by
    rw [hgdef]
    refine L.sub_mem hw ?_
    rw [Int.cast_smul_eq_zsmul ℝ m y]
    exact L.smul_mem m hy
  have hPg : (orthLat y).orthogonalProjectionOnto g = (orthLat y).orthogonalProjectionOnto w := by
    rw [hgdef, map_sub, map_smul, hPy, smul_zero, sub_zero]
  have hgnz : g ≠ 0 := by
    intro h0
    apply hne
    have hzero : (orthLat y).orthogonalProjectionOnto g = 0 := by rw [h0, map_zero]
    rwa [hPg] at hzero
  have hmin' : ‖y‖ ≤ ‖g‖ := hmin g hgL hgnz
  have hwP : w = ((orthLat y).orthogonalProjectionOnto w : E) + t • y := by
    rw [← ht]; abel
  have h2 : w - (m : ℝ) • y
      = ((orthLat y).orthogonalProjectionOnto w : E) + (t - (m : ℝ)) • y := by
    conv_lhs => rw [hwP]
    rw [add_sub_assoc, ← sub_smul]
  have hdecomp : g = ((orthLat y).orthogonalProjectionOnto g : E) + (t - (m : ℝ)) • y := by
    conv_lhs => rw [hgdef]
    rw [h2, ← hPg]
  have hle : ‖((orthLat y).orthogonalProjectionOnto g : E) + (t - (m : ℝ)) • y‖
      ≤ ‖(orthLat y).orthogonalProjectionOnto w‖ + ‖y‖ / 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [Submodule.norm_coe, hPg, norm_smul, Real.norm_eq_abs]
    have habs : |t - (m : ℝ)| * ‖y‖ ≤ ‖y‖ / 2 := by
      nlinarith [hm, norm_nonneg y]
    exact add_le_add (le_refl _) habs
  have hnorm : ‖g‖ ≤ ‖(orthLat y).orthogonalProjectionOnto w‖ + ‖y‖ / 2 := by
    rw [show ‖g‖ = ‖((orthLat y).orthogonalProjectionOnto g : E) + (t - (m : ℝ)) • y‖
      from congrArg norm hdecomp]
    exact hle
  linarith

/-- **Discreteness of the projected lattice.** If `y ≠ 0` is a shortest vector of the lattice
`L`, then `projLat L y ⊆ yᗮ` is discrete. -/
theorem discreteTopology_projLat_covol (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {y : E} (hy : y ∈ L) (hy0 : y ≠ 0) (hmin : ∀ v ∈ L, v ≠ 0 → ‖y‖ ≤ ‖v‖) :
    DiscreteTopology (projLat L y) := by
  have hε : 0 < ‖y‖ / 2 := by positivity
  refine discreteTopology_iff_isOpen_singleton_zero.mpr
    ⟨Metric.ball 0 (‖y‖ / 2), Metric.isOpen_ball, ?_⟩
  ext v
  rw [Set.mem_preimage, Set.mem_singleton_iff, Metric.mem_ball, dist_zero_right]
  constructor
  · intro hv
    by_contra hne0
    have hvne : (v : orthLat y) ≠ 0 := fun h => hne0 (Subtype.ext h)
    obtain ⟨w, hw, hwv⟩ := mem_projLat.mp v.2
    have hne : (orthLat y).orthogonalProjectionOnto w ≠ 0 := by
      rw [hwv]; exact hvne
    have hkey := half_norm_le_norm_proj_covol hy hy0 hmin hw hne
    rw [hwv, Submodule.norm_coe] at hkey
    have hv' : ‖v‖ < ‖y‖ / 2 := by simpa using hv
    linarith
  · intro hv
    rw [hv]
    simpa using hε


end DiscCopy

/-! ## The covolume identity of the projection -/

namespace CovolStep

variable {N : ℕ}


/-- The fundamental domain of an orthonormal basis of a finite-dimensional real inner product
space has volume `1` (the general form of `volumeReal_fundamentalDomain_orthonormalBasis`, which
the repository states for `EuclideanSpace`). -/
theorem volumeReal_fundamentalDomain_onb {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (b : OrthonormalBasis ι ℝ F) :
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

/-- **The covolume identity**: for a shortest vector `y` of a `ℤ`-lattice `L` in `ℝ^{N+2}`,
`covol L = ‖y‖ · covol (π L)`, the covolume on the right computed for the projected lattice
transported to `ℝ^{N+1}` along an orthonormal basis `e` of `yᗮ`. -/
theorem covolume_eq_norm_mul_covolume (hext : ExtLemma)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin (N + 2)))) [DiscreteTopology L] [IsZLattice ℝ L]
    {y : EuclideanSpace ℝ (Fin (N + 2))} (hy : y ∈ L) (hy0 : y ≠ 0)
    (hmin : ∀ v ∈ L, v ≠ 0 → ‖y‖ ≤ ‖v‖)
    (e : OrthonormalBasis (Fin (N + 1)) ℝ (orthLat y)) :
    ZLattice.covolume L
      = ‖y‖ * ZLattice.covolume
          (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap) := by
  classical
  haveI hdisc : DiscreteTopology (projLat L y) := discreteTopology_projLat_covol L hy hy0 hmin
  haveI hZLproj : IsZLattice ℝ (projLat L y) := ⟨span_projLat L y⟩
  haveI hdiscC : DiscreteTopology (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap) := by
    refine ZLattice.comap_discreteTopology ℝ (projLat L y) ?_ e.repr.symm.injective
    exact LinearMap.continuous_of_finiteDimensional _
  haveI hZL : IsZLattice ℝ (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap) := by
    refine ⟨?_⟩
    exact ZLattice.comap_span_top ℝ (projLat L y) (span_projLat L y)
      (fun v _ => ⟨e.repr v, by simp⟩)
  have hprim := primitive_of_shortest (L := L) (y := y) hy hy0 hmin
  obtain ⟨b, hb⟩ := exists_zbasis_of_shortest hext L hy hy0 hmin
  obtain ⟨c, hc⟩ := projLat_basis (N := N) hy hy0 hprim b hb
  obtain ⟨u, hu0, hus⟩ := exists_onb_cons_covol (n := N + 1) hy0 e
  -- ## The two matrices
  set M : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ :=
    u.toBasis.toMatrix (fun j => ((b j : L) : EuclideanSpace ℝ (Fin (N + 2)))) with hM
  set C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Matrix.of (fun i j => e.repr (c j) i) with hC
  have hMentry : ∀ i j, M i j
      = inner ℝ (u i) ((b j : L) : EuclideanSpace ℝ (Fin (N + 2))) := by
    intro i j
    rw [hM, Basis.toMatrix_apply]
    rw [show u.toBasis.repr ((b j : L) : EuclideanSpace ℝ (Fin (N + 2))) i
      = u.repr ((b j : L) : EuclideanSpace ℝ (Fin (N + 2))) i from rfl]
    rw [OrthonormalBasis.repr_apply_apply]
  have hM00 : M 0 0 = ‖y‖ := by
    rw [hMentry, hu0, hb, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hne : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
    field_simp
  have hMzero : ∀ i : Fin (N + 1), M i.succ 0 = 0 := by
    intro i
    rw [hMentry, hb, hus i]
    exact inner_orthLat_eq_zero (e i).2
  have hMblock : ∀ i j : Fin (N + 1), M i.succ j.succ = C i j := by
    intro i j
    rw [hMentry, hus i, hC, Matrix.of_apply]
    have hdiff : ((b j.succ : L) : EuclideanSpace ℝ (Fin (N + 2)))
        - ((c j : orthLat y) : EuclideanSpace ℝ (Fin (N + 2))) ∈ (orthLat y)ᗮ := by
      have h := Submodule.sub_starProjection_mem_orthogonal (K := orthLat y)
        ((b j.succ : L) : EuclideanSpace ℝ (Fin (N + 2)))
      rwa [show (orthLat y).starProjection ((b j.succ : L) : EuclideanSpace ℝ (Fin (N + 2)))
        = ((c j : orthLat y) : EuclideanSpace ℝ (Fin (N + 2))) from ?_] at h
      rw [← Submodule.coe_orthogonalProjectionOnto_apply, hc j]
    have h1 : inner ℝ ((e i : orthLat y) : EuclideanSpace ℝ (Fin (N + 2)))
        (((b j.succ : L) : EuclideanSpace ℝ (Fin (N + 2)))
          - ((c j : orthLat y) : EuclideanSpace ℝ (Fin (N + 2)))) = 0 :=
      Submodule.inner_right_of_mem_orthogonal (e i).2 hdiff
    have hsplit : inner ℝ ((e i : orthLat y) : EuclideanSpace ℝ (Fin (N + 2)))
        ((b j.succ : L) : EuclideanSpace ℝ (Fin (N + 2)))
        = inner ℝ ((e i : orthLat y) : EuclideanSpace ℝ (Fin (N + 2)))
            ((c j : orthLat y) : EuclideanSpace ℝ (Fin (N + 2))) := by
      rw [← sub_eq_zero, ← inner_sub_right, h1]
    rw [hsplit, OrthonormalBasis.repr_apply_apply]
    rfl
  -- ## The determinant splits off `‖y‖`
  have hsub : M.submatrix Fin.succ Fin.succ = C := by
    ext i j
    rw [Matrix.submatrix_apply, hMblock]
  have hdet : M.det = ‖y‖ * C.det := by
    rw [Matrix.det_succ_column_zero]
    rw [Finset.sum_eq_single (0 : Fin (N + 2))]
    · rw [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hM00, hsub]
    · intro i _ hi
      induction i using Fin.cases with
      | zero => exact absurd rfl hi
      | succ i => rw [hMzero i, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ 0) h
  -- ## The covolume of `L`
  have hA : ZLattice.covolume L = |M.det| := by
    have h := ZLattice.covolume_eq_det_mul_measureReal L volume b u.toBasis
    rw [h, volumeReal_fundamentalDomain_orthonormalBasis u, mul_one]
    rfl
  -- ## The covolume of the transported projected lattice: undo the transport, then use the
  -- orthonormal basis `e` of `yᗮ`
  have hcomap : ZLattice.covolume (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap)
      = ZLattice.covolume (projLat L y) := by
    have h := ZLattice.covolume_comap (L := projLat L y) (μ := volume) (ν := volume)
      (e := e.repr.symm.toContinuousLinearEquiv) (he := e.repr.symm.measurePreserving)
    exact h
  have hB : ZLattice.covolume (projLat L y) = |C.det| := by
    have h := ZLattice.covolume_eq_det_mul_measureReal (L := projLat L y) volume c e.toBasis
    rw [h, volumeReal_fundamentalDomain_onb e, mul_one]
    congr 1
  -- ## Assembly
  rw [hA, hdet, abs_mul, abs_of_pos (norm_pos_iff.mpr hy0), ← hB, ← hcomap]

/-- `hdiscP` of `exists_minkowski_second_of_disc_covol`, built from the local copy of the
discreteness proof. -/
theorem hdiscP_covol :
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (L : Submodule ℤ E) [DiscreteTopology L], IsZLattice ℝ L → ∀ y ∈ L, y ≠ 0 →
      (∀ v ∈ L, v ≠ 0 → ‖y‖ ≤ ‖v‖) → DiscreteTopology (projLat L y) := by
  intro E _ _ _ L _ _ y hy hy0 hmin
  exact discreteTopology_projLat_covol L hy hy0 hmin

/-- **`hcovol` of `exists_minkowski_second_of_disc_covol`, in that exact shape.** The only
hypothesis is the primitive-vector extension lemma `hext` (`ExtLemma`), which is
`CountingOMinimal.exists_zbasis_cons` of `Section2/Primitive.lean`. -/
theorem hcovol_proved (hext : ExtLemma) :
    ∀ (N : ℕ) (L : Submodule ℤ (EuclideanSpace ℝ (Fin (N + 2)))), ∀ [DiscreteTopology L],
      IsZLattice ℝ L → ∀ y ∈ L, y ≠ 0 → (∀ v ∈ L, v ≠ 0 → ‖y‖ ≤ ‖v‖) →
      ∀ (e : OrthonormalBasis (Fin (N + 1)) ℝ (orthLat y)),
      ZLattice.covolume L
        = ‖y‖ * ZLattice.covolume
            (ZLattice.comap ℝ (projLat L y) (e.repr.symm).toLinearMap) := by
  intro N L _ _ y hy hy0 hmin e
  exact covolume_eq_norm_mul_covolume hext L hy hy0 hmin e

/-- **Minkowski's second theorem for `Lattice n`, from the primitive-vector extension lemma.**
Both remaining hypotheses of `exists_minkowski_second_of_disc_covol` are discharged; `hext` is
the only input. -/
theorem exists_minkowski_second_of_extension (hext : ExtLemma) (n : ℕ) (hn : 0 < n) :
    ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ Λ : Lattice n,
      (∏ i : Fin n, Λ.successiveMin i) ≤ N₀ * Λ.covol :=
  exists_minkowski_second_of_disc_covol hdiscP_covol (hcovol_proved hext) n hn

#print axioms CountingOMinimal.MinkowskiAlternate.CovolStep.covolume_eq_norm_mul_covolume
#print axioms CountingOMinimal.MinkowskiAlternate.CovolStep.hcovol_proved
#print axioms CountingOMinimal.MinkowskiAlternate.CovolStep.exists_minkowski_second_of_extension

end CovolStep

#print axioms CountingOMinimal.MinkowskiAlternate.primitive_of_shortest

end CountingOMinimal.MinkowskiAlternate


namespace CountingOMinimal.MinkowskiAlternate

/-- The extension lemma of `Section2/Primitive.lean`, in the form `ExtLemma` used above. -/
theorem extLemma_holds : ExtLemma := by
  intro E _ _ _ L _ _ y hy hy0 _ hprim
  exact exists_zbasis_cons L hy hy0 hprim

/-- **Minkowski's second theorem, unconditionally.** No hypothesis: `hdiscP` and `hcovol` of
`exists_minkowski_second_of_disc_covol` are discharged, and the primitive-vector extension lemma
they rest on is `CountingOMinimal.exists_zbasis_cons` of `Section2/Primitive.lean`. -/
theorem minkowski_second_unconditional (n : ℕ) (hn : 0 < n) :
    ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ Λ : Lattice n,
      (∏ i : Fin n, Λ.successiveMin i) ≤ N₀ * Λ.covol :=
  CovolStep.exists_minkowski_second_of_extension extLemma_holds n hn

#print axioms CountingOMinimal.MinkowskiAlternate.extLemma_holds
#print axioms CountingOMinimal.MinkowskiAlternate.minkowski_second_unconditional

end CountingOMinimal.MinkowskiAlternate
