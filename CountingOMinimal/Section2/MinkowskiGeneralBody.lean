/-
Copyright: TBD (the repository has no licence or copyright holder yet).

# Minkowski's second theorem with the sharp constant: the general-body reduction

This file reduces Minkowski's second theorem for an arbitrary full lattice `L ⊆ ℝⁿ` and an
arbitrary convex symmetric body `K` to the *coordinate* (`ℤⁿ`) folding inequality
(`CoordFoldInput` below), in the form in which Davenport's argument produces it.

* `eq_of_mem_smul_image`: the gauge hypothesis (`gauge K v < g j → v ∈ span (a 0, …, a (j-1))`)
  becomes the coordinate separation hypothesis of the folding argument after passing to
  coordinates `φ` in which `L = ℤⁿ` and the flag `span (a 0, …, a (j-1))` is the coordinate flag.
* `volumeReal_image_linear`: the change of variables `volume.real (f '' s) = |det f| * volume.real s`.
* `prod_mul_volumeReal_interior_le_two_pow_mul_covol`: `(∏ i, g i) * volume.real (interior K) ≤
  2 ^ n * covolume L` for `K` convex, symmetric, absorbent and bounded.
-/
import Mathlib
import CountingOMinimal.Section2.Lemma22Reduction
import CountingOMinimal.Section2.BallVolume
import CountingOMinimal.Section2.FoldingCore
import CountingOMinimal.Section2.AdaptedBasis
import CountingOMinimal.Section2.MinkowskiSharp

noncomputable section

open MeasureTheory Set Module
open CountingOMinimal.BallVolume
open scoped ENNReal Pointwise

namespace CountingOMinimal.MinkowskiSharpAssembly

variable {n : ℕ}

/-! ## The folding input -/

/-- **The coordinate (`ℤⁿ`) form of Minkowski's second theorem.**  If `C ⊆ ℝⁿ` is convex and
measurable, `g` is positive and monotone, and any two points of `g j • C` whose difference is an
integer vector have the same `j`-th coordinate, then `(∏ i, g i) * vol C ≤ 1`.

This is exactly what Davenport's folding argument produces for `C = (1/2) • K`; it is the only
analytic input used below. -/
def CoordFoldInput : Prop :=
  ∀ (n : ℕ) (C : Set (Space n)) (g : Fin n → ℝ),
    MeasurableSet C → Convex ℝ C → (∀ i, 0 < g i) → Monotone g →
    (∀ j : Fin n, ∀ x ∈ g j • C, ∀ y ∈ g j • C,
      (∀ i, ∃ k : ℤ, x i - y i = (k : ℝ)) → x j = y j) →
    ENNReal.ofReal (∏ i, g i) * volume C ≤ 1

/-! ## From the gauge hypothesis to the coordinate separation -/

/-- **Separation in coordinates.**  Let `L ⊆ E` be a `ℤ`-lattice, `K ⊆ E` convex symmetric and
absorbent, and `φ : E ≃ ℝⁿ` a linear equivalence with `v ∈ L ↔ φ v ∈ ℤⁿ`.  If the `j`-th
coordinate of `φ v` vanishes for every `v ∈ L` with `gauge K v < t`, then two points of
`t • φ '' ((1/2) • interior K)` whose difference is an integer vector have the same `j`-th
coordinate.

Indeed their difference is `φ w` with `w = (t/2) • (u - u')`, `u, u' ∈ interior K`; then
`gauge K w < t` by subadditivity and positive homogeneity of the gauge, so `φ w j = 0`. -/
theorem eq_of_mem_smul_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Submodule ℤ E} {K : Set E} (hK : Convex ℝ K) (hKs : ∀ x ∈ K, -x ∈ K)
    (hKabs : Absorbent ℝ K) {n : ℕ} (φ : E ≃ₗ[ℝ] (Fin n → ℝ))
    (hmemL : ∀ v, v ∈ L ↔ ∀ i, φ v i ∈ Set.range ((↑) : ℤ → ℝ)) (j : Fin n) {t : ℝ} (ht : 0 < t)
    (hgap : ∀ v ∈ L, gauge K v < t → φ v j = 0) {x y : Fin n → ℝ}
    (hx : x ∈ t • (φ '' ((1 / 2 : ℝ) • interior K)))
    (hy : y ∈ t • (φ '' ((1 / 2 : ℝ) • interior K)))
    (hxy : ∀ i, ∃ k : ℤ, x i - y i = (k : ℝ)) :
    x j = y j := by
  obtain ⟨z, hzS, hzx⟩ := hx
  obtain ⟨c, hc, hcz⟩ := hzS
  obtain ⟨u, hu, hcu⟩ := hc
  obtain ⟨z', hzS', hzy⟩ := hy
  obtain ⟨c', hc', hcz'⟩ := hzS'
  obtain ⟨u', hu', hcu'⟩ := hc'
  have hx' : x = t • φ ((1 / 2 : ℝ) • u) := by rw [← hzx, ← hcz, ← hcu]
  have hy' : y = t • φ ((1 / 2 : ℝ) • u') := by rw [← hzy, ← hcz', ← hcu']
  -- the image of the lattice vector `w = (t/2) • (u - u')` is `x - y`
  have hcoord : ∀ i, φ ((t / 2 : ℝ) • (u - u')) i = x i - y i := by
    intro i
    have hxi : x i = t * (φ ((1 / 2 : ℝ) • u) i) := by rw [hx']; rfl
    have hyi : y i = t * (φ ((1 / 2 : ℝ) • u') i) := by rw [hy']; rfl
    rw [hxi, hyi]
    simp only [map_smul, map_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  -- the gauge bound for `u`, `u'`
  have hgu : gauge K u < 1 := interior_subset_gauge_lt_one K hu
  have hgu' : gauge K u' < 1 := interior_subset_gauge_lt_one K hu'
  have htri : gauge K (u - u') ≤ gauge K u + gauge K u' := by
    have h1 := gauge_add_le hK hKabs u (-u')
    rw [gauge_neg hKs u'] at h1
    simpa [sub_eq_add_neg] using h1
  have hwL : (t / 2 : ℝ) • (u - u') ∈ L := by
    rw [hmemL]
    intro i
    obtain ⟨k, hk⟩ := hxy i
    exact ⟨k, by rw [hcoord i, hk]⟩
  have hwgauge : gauge K ((t / 2 : ℝ) • (u - u')) < t := by
    rw [gauge_smul_of_nonneg (by linarith : (0 : ℝ) ≤ t / 2)]
    have hsm : (t / 2) • gauge K (u - u') = t / 2 * gauge K (u - u') := rfl
    rw [hsm]
    nlinarith
  have hzero := hgap _ hwL hwgauge
  rw [hcoord j] at hzero
  exact sub_eq_zero.mp hzero

/-! ## The change of variables -/

/-- **Linear images scale volumes by the determinant.** -/
theorem volumeReal_image_linearEquiv {n : ℕ} (e : Space n ≃ₗ[ℝ] Space n)
    (s : Set (Space n)) :
    volume.real (e '' s) = |((LinearEquiv.det e) : ℝ)| * volume.real s := by
  have h1 : volume (e '' s) = ENNReal.ofReal |((LinearEquiv.det e) : ℝ)| * volume s := by
    rw [LinearEquiv.coe_det e]
    exact Measure.addHaar_image_linearMap volume (e : Space n →ₗ[ℝ] Space n) s
  rw [measureReal_def, measureReal_def, h1, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]

/-- **The covolume is the inverse determinant of the coordinate map.** -/
theorem covolume_mul_abs_det (n : ℕ) (L : Submodule ℤ (Space n)) [DiscreteTopology L]
    [IsZLattice ℝ L] (b : Basis (Fin n) ℤ L) :
    ZLattice.covolume L *
      |((LinearEquiv.det ((b.ofZLatticeBasis ℝ L).equivFun)) : ℝ)| = 1 := by
  rw [ZLattice.covolume_eq_det_inv L b]
  simpa using inv_mul_cancel_left₀
    (abs_ne_zero.mpr (Units.ne_zero (LinearEquiv.det ((b.ofZLatticeBasis ℝ L).equivFun)))) 1

/-! ## The general-body theorem -/

/-- **Minkowski's second theorem for a general lattice and a general body, from the coordinate
folding inequality.** -/
theorem prod_mul_volumeReal_interior_le_two_pow_mul_covol
    (hfold : CoordFoldInput) (n : ℕ) (L : Submodule ℤ (Space n)) [DiscreteTopology L]
    [IsZLattice ℝ L] (b : Basis (Fin n) ℤ L) {K : Set (Space n)} (hK : Convex ℝ K)
    (hKs : ∀ x ∈ K, -x ∈ K) (hKabs : Absorbent ℝ K) (hKb : Bornology.IsBounded K)
    {a : Fin n → Space n}
    (hadapt : ∀ k : Fin n, Submodule.span ℝ ((b.ofZLatticeBasis ℝ L) '' Set.Iio k) =
      Submodule.span ℝ (a '' Set.Iio k))
    {g : Fin n → ℝ} (hg0 : ∀ i, 0 < g i) (hgm : Monotone g)
    (hgap : ∀ j, ∀ v ∈ L, gauge K v < g j → v ∈ Submodule.span ℝ (a '' Set.Iio j)) :
    (∏ i, g i) * volume.real (interior K) ≤ 2 ^ n * ZLattice.covolume L := by
  classical
  -- `L` is the preimage of `ℤⁿ` under `φ`
  have hmemL : ∀ v : Space n, v ∈ L ↔
      ∀ i, (b.ofZLatticeBasis ℝ L).equivFun v i ∈ Set.range ((↑) : ℤ → ℝ) := by
    have hmem_span : ∀ v : Space n,
        v ∈ Submodule.span ℤ (Set.range (b.ofZLatticeBasis ℝ L)) ↔
        ∀ i, (b.ofZLatticeBasis ℝ L).equivFun v i ∈ Set.range ((↑) : ℤ → ℝ) := by
      intro v
      rw [(b.ofZLatticeBasis ℝ L).mem_span_iff_repr_mem ℤ v]
      constructor
      · intro h i
        obtain ⟨k, hk⟩ := h i
        exact ⟨k, by simpa [Basis.equivFun_apply] using hk⟩
      · intro h i
        obtain ⟨k, hk⟩ := h i
        exact ⟨k, by simpa [Basis.equivFun_apply] using hk⟩
    intro v
    rw [← hmem_span v, Basis.ofZLatticeBasis_span ℝ L b]
  -- the coordinate form of the gap hypothesis
  have hgapcoord : ∀ (j : Fin n) (v : Space n), v ∈ L →
      gauge K v < g j → (b.ofZLatticeBasis ℝ L).equivFun v j = 0 := by
    intro j v hv hlt
    have hmem := hgap j v hv hlt
    rw [← hadapt j] at hmem
    have hzero : ∀ w ∈ Submodule.span ℝ ((b.ofZLatticeBasis ℝ L) '' Set.Iio j),
        (b.ofZLatticeBasis ℝ L).equivFun w j = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
          obtain ⟨i, hi, rfl⟩ := hx
          have hne : i ≠ j := ne_of_lt hi
          simp only [Basis.equivFun_self, hne, ite_false]
      | zero => simp
      | add x y _ _ hx hy => simp only [map_add, Pi.add_apply, hx, hy, add_zero]
      | smul c x _ hx => simp only [map_smul, Pi.smul_apply, hx, smul_zero]
    exact hzero v hmem
  -- the folded set: an open convex set
  have hCopen : IsOpen ((b.ofZLatticeBasis ℝ L).equivFun '' ((1 / 2 : ℝ) • interior K)) :=
    (LinearEquiv.toContinuousLinearEquiv ((b.ofZLatticeBasis ℝ L).equivFun)).toHomeomorph.isOpenMap _
      (isOpen_interior.smul₀ (by norm_num))
  have hCmeas : MeasurableSet ((b.ofZLatticeBasis ℝ L).equivFun '' ((1 / 2 : ℝ) • interior K)) :=
    hCopen.measurableSet
  have hCconv : Convex ℝ ((b.ofZLatticeBasis ℝ L).equivFun '' ((1 / 2 : ℝ) • interior K)) :=
    (hK.interior.smul (1 / 2)).linear_image ((b.ofZLatticeBasis ℝ L).equivFun).toLinearMap
  have hsep : ∀ j : Fin n,
      ∀ x ∈ g j • ((b.ofZLatticeBasis ℝ L).equivFun '' ((1 / 2 : ℝ) • interior K)),
      ∀ y ∈ g j • ((b.ofZLatticeBasis ℝ L).equivFun '' ((1 / 2 : ℝ) • interior K)),
      (∀ i, ∃ k : ℤ, x i - y i = (k : ℝ)) → x j = y j := by
    intro j x hx y hy hxy
    exact eq_of_mem_smul_image hK hKs hKabs _ hmemL j (hg0 j) (hgapcoord j) hx hy hxy
  have hkey := hfold n _ g hCmeas hCconv hg0 hgm hsep
  -- finiteness of the volumes involved
  have hVne : volume (interior K) ≠ ⊤ :=
    ne_top_of_le_ne_top hKb.measure_lt_top.ne (measure_mono interior_subset)
  have hsmulne : volume ((1 / 2 : ℝ) • interior K) ≠ ⊤ := by
    rw [Measure.addHaar_smul_of_nonneg volume (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVne
  have hCcne : volume ((b.ofZLatticeBasis ℝ L).equivFun '' ((1 / 2 : ℝ) • interior K)) ≠ ⊤ := by
    have h := Measure.addHaar_image_linearMap volume
      ((b.ofZLatticeBasis ℝ L).equivFun : Space n →ₗ[ℝ] Space n) ((1 / 2 : ℝ) • interior K)
    have h' : volume ((b.ofZLatticeBasis ℝ L).equivFun '' ((1 / 2 : ℝ) • interior K)) =
        ENNReal.ofReal |LinearMap.det
            ((b.ofZLatticeBasis ℝ L).equivFun : Space n →ₗ[ℝ] Space n)| *
          volume ((1 / 2 : ℝ) • interior K) := h
    rw [h']
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsmulne
  -- the real form of the folding inequality
  have hreal : (∏ i, g i) *
      volume.real ((b.ofZLatticeBasis ℝ L).equivFun '' ((1 / 2 : ℝ) • interior K)) ≤ 1 := by
    have h1 : ENNReal.ofReal ((∏ i, g i) *
        volume.real ((b.ofZLatticeBasis ℝ L).equivFun '' ((1 / 2 : ℝ) • interior K))) ≤ 1 := by
      rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => (hg0 i).le), measureReal_def,
        ENNReal.ofReal_toReal hCcne]
      exact hkey
    rwa [ENNReal.ofReal_le_one] at h1
  -- scaling
  have hscale : volume.real ((1 / 2 : ℝ) • interior K) =
      (1 / 2 : ℝ) ^ n * volume.real (interior K) := by
    rw [measureReal_def, Measure.addHaar_smul_of_nonneg volume (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← measureReal_def,
      Module.finrank_fin_fun]
  rw [volumeReal_image_linearEquiv, hscale] at hreal
  -- the final arithmetic
  have hD : 0 < |((LinearEquiv.det ((b.ofZLatticeBasis ℝ L).equivFun)) : ℝ)| :=
    abs_pos.mpr (Units.ne_zero _)
  have hd2 : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  have hinv : ZLattice.covolume L =
      (|((LinearEquiv.det ((b.ofZLatticeBasis ℝ L).equivFun)) : ℝ)|)⁻¹ :=
    eq_inv_of_mul_eq_one_left (covolume_mul_abs_det n L b)
  have hstep : (∏ i, g i) * ((1 / 2 : ℝ) ^ n * volume.real (interior K)) ≤
      ZLattice.covolume L := by
    rw [hinv, inv_eq_one_div, le_div_iff₀ hD]
    calc (∏ i, g i) * ((1 / 2 : ℝ) ^ n * volume.real (interior K)) *
          |((LinearEquiv.det ((b.ofZLatticeBasis ℝ L).equivFun)) : ℝ)|
        = (∏ i, g i) * (|((LinearEquiv.det
            ((b.ofZLatticeBasis ℝ L).equivFun)) : ℝ)| *
              ((1 / 2 : ℝ) ^ n * volume.real (interior K))) := by ring
      _ ≤ 1 := hreal
  have heq : (∏ i, g i) * volume.real (interior K) =
      ((∏ i, g i) * ((1 / 2 : ℝ) ^ n * volume.real (interior K))) * 2 ^ n := by
    have h1 : ((∏ i, g i) * ((1 / 2 : ℝ) ^ n * volume.real (interior K))) * 2 ^ n =
        (∏ i, g i) * volume.real (interior K) * ((1 / 2 : ℝ) ^ n * 2 ^ n) := by ring
    rw [h1, hd2, mul_one]
  have hfin : ((∏ i, g i) * ((1 / 2 : ℝ) ^ n * volume.real (interior K))) * 2 ^ n ≤
      2 ^ n * ZLattice.covolume L := by
    nlinarith [hstep, pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) n]
  rw [heq]
  exact hfin

/-! ## The Euclidean unit ball -/

/-- Gauges are carried along linear equivalences. -/
theorem gauge_image_linearEquiv {E : Type*} [AddCommGroup E] [Module ℝ E]
    {F : Type*} [AddCommGroup F] [Module ℝ F] (e : E ≃ₗ[ℝ] F) (s : Set E) (x : E) :
    gauge (e '' s) (e x) = gauge s x := by
  have hpre : e '' s = e.symm ⁻¹' s := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩; simpa using hw
    · intro hy; exact ⟨e.symm y, hy, by simp⟩
  rw [gauge_def', gauge_def', hpre]
  congr 1
  ext r
  simp only [Set.mem_sep_iff]
  rw [Set.mem_preimage, map_smul, LinearEquiv.symm_apply_apply]

/-- The gauge of the Euclidean unit ball is `eucNorm`. -/
theorem gauge_unitBall (n : ℕ) (x : Space n) : gauge (unitBall n) x = eucNorm x := by
  have himg : toE '' unitBall n = Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa [mem_unitBall, Metric.mem_closedBall, dist_eq_norm, eucNorm_eq] using hz
    · intro hy
      refine ⟨toE.symm y, ?_, by simp⟩
      rw [mem_unitBall, eucNorm_symm]
      simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  rw [← gauge_image_linearEquiv toE (unitBall n) x, himg,
    gauge_closedBall (by norm_num : (0 : ℝ) ≤ 1)]
  rw [div_one, ← eucNorm_eq]

/-- The interior of the Euclidean unit ball is the open ball. -/
theorem interior_unitBall (n : ℕ) : interior (unitBall n) = {x : Space n | eucNorm x < 1} := by
  apply Set.Subset.antisymm
  · intro x hx
    have h := interior_subset_gauge_lt_one (unitBall n) hx
    simpa [gauge_unitBall] using h
  · intro x hx
    have hopen : IsOpen {y : Space n | eucNorm y < 1} := by
      have hset : {y : Space n | eucNorm y < 1} =
          toE ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        ext y
        simp [Metric.mem_ball, dist_eq_norm, eucNorm_eq]
      rw [hset]
      exact Metric.isOpen_ball.preimage (LinearEquiv.toContinuousLinearEquiv toE).continuous
    have hsub : {y : Space n | eucNorm y < 1} ⊆ unitBall n := fun y hy => by
      simpa [mem_unitBall] using le_of_lt hy
    exact interior_maximal hsub hopen hx

theorem unitBall_mem_nhds (n : ℕ) : unitBall n ∈ nhds (0 : Space n) := by
  have h : (0 : Space n) ∈ interior (unitBall n) := by
    rw [interior_unitBall]
    simp [eucNorm]
  exact Filter.mem_of_superset (IsOpen.mem_nhds isOpen_interior h) interior_subset

theorem convex_unitBall (n : ℕ) : Convex ℝ (unitBall n) := by
  have hset : unitBall n = toE.symm '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    ext x
    constructor
    · intro hx
      exact ⟨toE x, by simpa [Metric.mem_closedBall, dist_eq_norm, eucNorm_eq] using hx, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      rw [mem_unitBall, eucNorm_symm]
      simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  rw [hset]
  exact (convex_closedBall _ _).linear_image toE.symm.toLinearMap

theorem neg_mem_unitBall (n : ℕ) {x : Space n} (hx : x ∈ unitBall n) : -x ∈ unitBall n := by
  rw [mem_unitBall] at hx ⊢
  rw [eucNorm_eq, map_neg, norm_neg, ← eucNorm_eq]
  exact hx

theorem absorbent_unitBall (n : ℕ) : Absorbent ℝ (unitBall n) :=
  absorbent_nhds_zero (unitBall_mem_nhds n)

theorem isBounded_unitBall (n : ℕ) : Bornology.IsBounded (unitBall n) := by
  refine (Metric.isBounded_closedBall (x := (0 : Space n)) (r := 1)).subset (fun x hx => ?_)
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_eucNorm x).trans (by simpa [mem_unitBall] using hx)

/-- The volume of the interior of the Euclidean unit ball is `unitBallVolume n`. -/
theorem volumeReal_interior_unitBall (n : ℕ) (hn : 1 ≤ n) :
    volume.real (interior (unitBall n)) = unitBallVolume n := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hpre : interior (unitBall n) = toE ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [interior_unitBall]
    ext x
    simp [Metric.mem_ball, dist_eq_norm, eucNorm_eq]
  calc volume.real (interior (unitBall n))
      = volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
        rw [measureReal_def, measureReal_def, hpre,
          (measurePreserving_toE n).measure_preimage measurableSet_ball.nullMeasurableSet]
    _ = volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
        rw [measureReal_def, measureReal_def,
          Measure.addHaar_closedBall_eq_addHaar_ball volume 0 1]
    _ = volume.real (unitBall n) := (volumeReal_unitBall_eq_closedBall n).symm
    _ = unitBallVolume n := (unitBallVolume_eq_measureReal n).symm

/-! ## `MinkowskiSharp` from the three inputs -/

/-- **The assembly**: Minkowski's second theorem with the sharp constant follows from

* the coordinate folding inequality `CoordFoldInput` (`ℤⁿ`);
* the existence of a `ℤ`-basis of a lattice adapted to the flag spanned by given independent
  lattice vectors;
* the successive-minima gap theorem: an independent lattice family realising the successive
  minima exists, and lattice vectors shorter than `λ_j` lie in the span of the first `j`. -/
theorem minkowskiSharp_of_inputs
    (hfold : CoordFoldInput)
    (hadapt : ∀ {n : ℕ} (L : Submodule ℤ (Space n)) [DiscreteTopology L] [IsZLattice ℝ L]
        (a : Fin n → Space n), (∀ i, a i ∈ L) → LinearIndependent ℝ a →
        ∃ b : Basis (Fin n) ℤ L, ∀ k : Fin n,
          Submodule.span ℝ ((b.ofZLatticeBasis ℝ L) '' Set.Iio k) =
            Submodule.span ℝ (a '' Set.Iio k))
    (hbridge : ∀ {n : ℕ} (Λ : Lattice n),
        ∃ a : Fin n → Space n, LinearIndependent ℝ a ∧ (∀ i, a i ∈ Λ.toSubmodule) ∧
          (∀ i, eucNorm (a i) = Λ.successiveMin i) ∧
          (∀ (j : Fin n) (v : Space n), v ∈ Λ.toSubmodule →
            eucNorm v < Λ.successiveMin j → v ∈ Submodule.span ℝ (a '' Set.Iio j))) :
    Statement.MinkowskiSharp := by
  intro j hj Λ
  obtain ⟨a, haind, haL, haval, hagap⟩ := hbridge Λ
  obtain ⟨b, hadapt'⟩ := hadapt Λ.toSubmodule a haL haind
  have hmain := prod_mul_volumeReal_interior_le_two_pow_mul_covol hfold j Λ.toSubmodule b
    (convex_unitBall j) (fun x hx => neg_mem_unitBall j hx) (absorbent_unitBall j)
    (isBounded_unitBall j) hadapt'
    (fun i => successiveMin_pos Λ i) (fun i k hik => successiveMin_mono Λ hik)
    (fun j' v hv hlt => by
      rw [gauge_unitBall] at hlt
      exact hagap j' v hv hlt)
  rw [volumeReal_interior_unitBall j hj] at hmain
  have hvol : 0 < unitBallVolume j := unitBallVolume_pos j
  have hcov : Λ.covol = ZLattice.covolume Λ.toSubmodule := rfl
  rw [hcov, div_mul_eq_mul_div, le_div_iff₀ hvol]
  exact hmain

/-! ## Discharging the inputs: an independent proof of `MinkowskiSharp`

The three inputs are available in the tree:

* `CoordFoldInput` is the Fin-indexed form of `CountingOMinimal.Folding.prod_mul_volume_le_one_fin`
  (the Davenport folding argument for `ℤⁿ`, m2's direction d1);
* the adapted `ℤ`-basis is `CountingOMinimal.AdaptedBasis.exists_basis_span_image_eq` (m8's d2);
* the successive-minima bridge, in the form of an `ℝ`-basis of lattice vectors realising the
  minima and satisfying the gap property, is
  `CountingOMinimal.Lattice.exists_basis_eucNorm_eq_successiveMin_flag` (m3's d3).

Everything else below (the gauge/separation step, the covolume/determinant bookkeeping and the
arithmetic) is proved in this file.  The resulting proof of `Statement.MinkowskiSharp` is
independent of the assembly in `Section2/MinkowskiSharp.lean`: the only declaration used from that
file is the bridge lemma `exists_basis_eucNorm_eq_successiveMin_flag`, not its `minkowskiSharp`. -/

/-- The folding core gives `CoordFoldInput`. -/
theorem coordFoldInput_holds : CoordFoldInput :=
  fun n C g hCmeas hCconv hg0 hgmono hsep =>
    CountingOMinimal.Folding.prod_mul_volume_le_one_fin hCmeas hCconv g hg0 hgmono hsep

/-- The adapted `ℤ`-basis, for a real basis of lattice vectors. -/
theorem adaptedBasis_holds :
    ∀ {n : ℕ} (L : Submodule ℤ (Space n)) [DiscreteTopology L] [IsZLattice ℝ L]
      (e : Basis (Fin n) ℝ (Space n)), (∀ i, e i ∈ L) →
      ∃ b : Basis (Fin n) ℤ L, ∀ k : Fin n,
        Submodule.span ℝ ((b.ofZLatticeBasis ℝ L) '' Set.Iio k) =
          Submodule.span ℝ (e '' Set.Iio k) := by
  intro n L _ _ e he
  obtain ⟨b, hb⟩ := CountingOMinimal.AdaptedBasis.exists_basis_span_image_eq (L := L) e he
  refine ⟨b, fun k => ?_⟩
  have h := hb k.val k.isLt.le
  simp only [Basis.ofZLatticeBasis_apply]
  convert h using 2
  · ext j
    exact Iff.rfl
  · ext j
    exact Iff.rfl

/-- The successive-minima bridge, as an `ℝ`-basis of lattice vectors. -/
theorem bridgeBasis_holds :
    ∀ {n : ℕ} (Λ : Lattice n), ∃ e : Basis (Fin n) ℝ (Space n),
      (∀ i, e i ∈ Λ.toSubmodule) ∧ (∀ i, eucNorm (e i) = Λ.successiveMin i) ∧
      ∀ (j : Fin n) (v : Space n), v ∈ Λ.toSubmodule → eucNorm v < Λ.successiveMin j →
        v ∈ Submodule.span ℝ (e '' Set.Iio j) := by
  intro n Λ
  obtain ⟨b, hbL, hbval, -⟩ := Lattice.exists_basis_eucNorm_eq_successiveMin Λ
  exact ⟨b, hbL, hbval, fun j v hvL hv =>
    Lattice.mem_span_image_Iio_of_eucNorm_lt_successiveMin Λ b.linearIndependent hbL
      (fun i => (hbval i).le) hvL hv⟩

/-- **Minkowski's second theorem with the sharp constant**, by the general-body route:
`Statement.MinkowskiSharp`. -/
theorem minkowskiSharp_generalBody : Statement.MinkowskiSharp := by
  intro j hj Λ
  obtain ⟨e, heL, heval, hegap⟩ := bridgeBasis_holds Λ
  obtain ⟨b, hb⟩ := adaptedBasis_holds Λ.toSubmodule e heL
  have hmain := prod_mul_volumeReal_interior_le_two_pow_mul_covol coordFoldInput_holds j
    Λ.toSubmodule b (convex_unitBall j) (fun x hx => neg_mem_unitBall j hx)
    (absorbent_unitBall j) (isBounded_unitBall j) hb
    (fun i => successiveMin_pos Λ i) (fun i k hik => successiveMin_mono Λ hik)
    (fun j' v hv hlt => by
      rw [gauge_unitBall] at hlt
      exact hegap j' v hv hlt)
  rw [volumeReal_interior_unitBall j hj] at hmain
  have hvol : 0 < unitBallVolume j := unitBallVolume_pos j
  rw [show Λ.covol = ZLattice.covolume Λ.toSubmodule from rfl, div_mul_eq_mul_div,
    le_div_iff₀ hvol]
  exact hmain

/-! ## Axiom checks -/

#print axioms CountingOMinimal.MinkowskiSharpAssembly.eq_of_mem_smul_image
#print axioms CountingOMinimal.MinkowskiSharpAssembly.volumeReal_image_linearEquiv
#print axioms CountingOMinimal.MinkowskiSharpAssembly.covolume_mul_abs_det
#print axioms CountingOMinimal.MinkowskiSharpAssembly.prod_mul_volumeReal_interior_le_two_pow_mul_covol
#print axioms CountingOMinimal.MinkowskiSharpAssembly.gauge_unitBall
#print axioms CountingOMinimal.MinkowskiSharpAssembly.volumeReal_interior_unitBall
#print axioms CountingOMinimal.MinkowskiSharpAssembly.minkowskiSharp_of_inputs
#print axioms CountingOMinimal.MinkowskiSharpAssembly.coordFoldInput_holds
#print axioms CountingOMinimal.MinkowskiSharpAssembly.adaptedBasis_holds
#print axioms CountingOMinimal.MinkowskiSharpAssembly.bridgeBasis_holds
#print axioms CountingOMinimal.MinkowskiSharpAssembly.minkowskiSharp_generalBody

end CountingOMinimal.MinkowskiSharpAssembly
