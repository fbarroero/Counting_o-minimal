/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
/-
# The `Lattice n` ↔ Mathlib `Submodule ℤ E` transfer, extracted from the crude path

Every declaration in this file is copied verbatim from
`CountingOMinimal/Section2/MinkowskiTransport.lean` (lines 50–142 and 344–432), with no change
other than this header.  It is the part of the "crude rounding path" that is *not* about
Minkowski's second theorem and therefore is not retirable by any general theorem: it is the
dictionary between

* `Submodule ℤ E` with Mathlib's `ZLattice.covolume` and the Euclidean norm on
  `E := EuclideanSpace ℝ (Fin n)` (TauCeti's setting), and
* the repository's bundled `Lattice n` on `Space n = Fin n → ℝ` with `eucNorm` and `Λ.covol`
  (the statement layer's setting, which must not change).

If the new §2 proves Minkowski II for `Submodule ℤ E` (as TauCeti does) it needs exactly this
file to discharge the bundled statement: `succMin_subE` and `covol_subE`.

Nothing here depends on `minkowski_step`, `minkowski_abs`, `exists_minkowski_second`,
`succMin_projLat_le` or any other part of the crude induction; the import is `Foundation` only.

**This module is a replacement for those two sections, not an addition to them:** it declares the
same names, so it cannot be imported together with `MinkowskiTransport.lean`.  It is what §2 needs
once that file is deleted.  In particular `eucNorm_eq_norm` below is the one declaration that the
*sharp* theorem's cone still uses (`MinkowskiSharp.lean`'s `eucNorm_add_le`/`eucNorm_smul'`), and
in the current tree it reaches it through `BallVolume → MinkowskiTransport`.
-/
import Mathlib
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

omit [InnerProductSpace ℝ E] in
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
    exact (le_of_not_gt fun hcon => hne0 (hzero _ (hv _) hcon)).trans (hb _)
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

end

end CountingOMinimal

#print axioms CountingOMinimal.succMin_subE
#print axioms CountingOMinimal.covol_subE
#print axioms CountingOMinimal.smSet_nonempty_of_isZLattice
#print axioms CountingOMinimal.succMin_pos
