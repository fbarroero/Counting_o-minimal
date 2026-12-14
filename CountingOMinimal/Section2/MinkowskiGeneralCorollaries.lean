/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# The general-body corollaries of Minkowski's second theorem, in TauCeti's shape

This is an ordinary module: it imports `Section2.SuccMinGen` (which declares
`Lattice.successiveMinGen`, the successive minima measured by the gauge of a convex body),
`Section2.MinkowskiGeneralBody` (Davenport's folding for an arbitrary convex symmetric body) and
`Section2.BallVolume`.  It does **not** import `Section2.MinkowskiSharp`: the ball case of the
general theorem is derived here, and the two lemmas `MinkowskiSharp.lean` supplies to
`MinkowskiGeneralBody` (`exists_basis_eucNorm_eq_successiveMin_flag`,
`mem_span_image_Iio_of_eucNorm_lt_successiveMin`) are reproved from `successiveMinGen` at the end of
this file (`bridgeBasis_of_successiveMinGen`).

## Main results

* `prod_successiveMinGen_mul_volumeReal_interior_le_two_pow_mul_covol`: Minkowski's second theorem,
  upper bound, for an arbitrary convex symmetric body with `0` in its interior,
  `(∏ i, λᵢ(K)) · volume.real (interior K) ≤ 2ⁿ · covol`.
* `prod_successiveMinGen_mul_volumeReal_le_two_pow_mul_covol`: the same with `volume.real K`.
* `minkowskiSharp_of_generalBody`: `Statement.MinkowskiSharp`, the paper's sharp ball bound, as the
  case `K = unitBall` of the general theorem.
* `exists_minkowski_second_unconditional_of_generalBody`: the `∃ N₀` form (`N₀ = 2ⁿ/Bₙ`).
* `lemma_2_2_of_generalBody`: the paper's Lemma 2.2.
* `successiveMinGen_pow_mul_volumeReal_le_two_pow_mul_covol`: Minkowski's **first** theorem on the
  successive minima for a general body, `λ₀ⁿ · vol K ≤ 2ⁿ · covol`, as a corollary of the second.
* `prod_successiveMinGen_le_covol_of_two_pow_le_measure`: `2ⁿ ≤ vol K → λ₀ ⋯ λₙ₋₁ ≤ covol`.
-/
import Mathlib
import CountingOMinimal.Basic
import CountingOMinimal.Section2.BallVolume
import CountingOMinimal.Section2.MinkowskiSecondUpper
import CountingOMinimal.Section2.Lemma22Reduction
import CountingOMinimal.Section2.SuccMinGen

open MeasureTheory Set Function Module
open CountingOMinimal.BallVolume
open scoped Pointwise Topology ENNReal

namespace CountingOMinimal.CorollaryGen

noncomputable section

variable {n : ℕ}

/-! ## Four elementary lemmas -/

/-- A nonnegative family dominated by its first member: the `n`-th power of the first member is
bounded by the product. -/
theorem pow_zero_le_prod (g : Fin n → ℝ) (hn : 0 < n) (hg0 : ∀ i, 0 ≤ g i)
    (hle : ∀ i, g ⟨0, hn⟩ ≤ g i) :
    g ⟨0, hn⟩ ^ n ≤ ∏ i, g i := by
  have hconst : g ⟨0, hn⟩ ^ n = ∏ _i : Fin n, g ⟨0, hn⟩ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hconst]
  exact Finset.prod_le_prod₀ (fun _ _ => hg0 ⟨0, hn⟩) (fun i _ => hle i)

/-- **Minkowski's first theorem from the second**, for an arbitrary family `g`: `g 0 ^ n · vol K ≤
2ⁿ · covol`.  The hypotheses are exactly the two available for `successiveMinGen` — nonnegativity
and monotonicity in the index. -/
theorem pow_zero_mul_measure_le_of_prod_mul_measure_le
    {g : Fin n → ℝ} {K : Set (Space n)} {c : ℝ} (hn : 0 < n)
    (hg0 : ∀ i, 0 ≤ g i) (hle : ∀ i, g ⟨0, hn⟩ ≤ g i)
    (h : (∏ i, g i) * volume.real K ≤ (2 : ℝ) ^ n * c) :
    g ⟨0, hn⟩ ^ n * volume.real K ≤ (2 : ℝ) ^ n * c :=
  le_trans (mul_le_mul_of_nonneg_right (pow_zero_le_prod g hn hg0 hle) measureReal_nonneg) h

/-- **TauCeti's `prod_successiveMin_le_covolume_of_two_pow_finrank_le`**, for an arbitrary family
`g`: if `2ⁿ ≤ vol K` then `∏ g ≤ covol`. -/
theorem prod_le_covol_of_two_pow_le_measure
    {g : Fin n → ℝ} {c V : ℝ}
    (h : (∏ i, g i) * V ≤ (2 : ℝ) ^ n * c)
    (hg : 0 ≤ ∏ i, g i) (h2 : (2 : ℝ) ^ n ≤ V) :
    (∏ i, g i) ≤ c := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hstep : (∏ i, g i) * (2 : ℝ) ^ n ≤ c * (2 : ℝ) ^ n := by
    calc (∏ i, g i) * (2 : ℝ) ^ n ≤ (∏ i, g i) * V := mul_le_mul_of_nonneg_left h2 hg
      _ ≤ (2 : ℝ) ^ n * c := h
      _ = c * (2 : ℝ) ^ n := by ring
  exact le_of_mul_le_mul_right hstep hpow

/-- **`volume.real (interior K) = volume.real K` for a convex set**: a convex set differs from its
interior by a subset of its frontier, which is null (`Convex.addHaar_frontier`). -/
theorem volumeReal_interior_eq_of_convex {K : Set (Space n)} (hK : Convex ℝ K) :
    volume.real (interior K) = volume.real K := by
  have hnull : volume (K \ interior K) = 0 :=
    measure_mono_null (fun x hx => ?_) (hK.addHaar_frontier volume)
  · rw [measureReal_def, measureReal_def,
      measure_eq_measure_of_null_sdiff interior_subset hnull]
  · exact ⟨subset_closure hx.1, hx.2⟩

/-! ## The general-body upper bound in terms of `successiveMinGen` -/

/-- **Minkowski's second theorem, upper bound, for an arbitrary convex symmetric body.** With
`g = λᵢ(K)` the successive minima measured by the gauge of `K`, the product of the minima times the
volume of `K` is at most `2ⁿ · det Λ`. This is TauCeti's
`prod_mul_measure_le_two_pow_mul_covolume` specialised to the successive minima. -/
theorem prod_successiveMinGen_mul_volumeReal_le_two_pow_mul_covol
    (Λ : Lattice n) {K : Set (Space n)} (hK : Convex ℝ K)
    (hK0 : (0 : Space n) ∈ interior K) (hKs : ∀ x ∈ K, -x ∈ K)
    (hKb : Bornology.IsBounded K) :
    (∏ i, Lattice.successiveMinGen Λ K i) * volume.real K ≤ 2 ^ n * Λ.covol := by
  obtain ⟨b, hb⟩ := Lattice.exists_basis_mem_flag_of_gauge_lt_successiveMinGen Λ hK hK0 hKb
  have hgap : ∀ j : Fin n, ∀ v ∈ (Λ.toSubmodule : Set (Space n)),
      gauge K v < Lattice.successiveMinGen Λ K j →
      v ∈ Submodule.span ℝ
        ((⇑(b.ofZLatticeBasis ℝ Λ.toSubmodule) : Fin n → Space n) '' Set.Iio j) := by
    intro j v hv hvlt
    have h := hb j v hv hvlt
    rw [Basis.flag] at h
    convert h using 2
    ext k
    simp [Fin.castSucc_lt_castSucc_iff]
  have hmain := MinkowskiSecondUpper.prod_mul_volumeReal_le_two_pow_mul_covolume n Λ.toSubmodule
    hK hKs (a := (⇑(b.ofZLatticeBasis ℝ Λ.toSubmodule) : Fin n → Space n))
    (fun i => by simpa using (b i).2) (b.ofZLatticeBasis ℝ Λ.toSubmodule).linearIndependent
    (g := fun i => Lattice.successiveMinGen Λ K i)
    (fun i => (Lattice.successiveMinGen_pos Λ hK hK0 hKb i).le) hgap
  rw [show Λ.covol = ZLattice.covolume Λ.toSubmodule from rfl]
  exact hmain

/-- The same bound with `volume.real (interior K)`. -/
theorem prod_successiveMinGen_mul_volumeReal_interior_le_two_pow_mul_covol
    (Λ : Lattice n) {K : Set (Space n)} (hK : Convex ℝ K)
    (hK0 : (0 : Space n) ∈ interior K) (hKs : ∀ x ∈ K, -x ∈ K)
    (hKb : Bornology.IsBounded K) :
    (∏ i, Lattice.successiveMinGen Λ K i) * volume.real (interior K) ≤
      2 ^ n * Λ.covol := by
  rw [volumeReal_interior_eq_of_convex hK]
  exact prod_successiveMinGen_mul_volumeReal_le_two_pow_mul_covol Λ hK hK0 hKs hKb

/-! ## The paper's ball-case statements, as corollaries -/

/-- **Minkowski's second theorem with the sharp constant**, `Statement.MinkowskiSharp`, as the case
`K = unitBall` of the general-body theorem (where `gauge (unitBall n) = eucNorm` and
`successiveMinGen Λ (unitBall n) = Λ.successiveMin`). -/
theorem minkowskiSharp_of_generalBody : Statement.MinkowskiSharp := by
  intro j _hj Λ
  have hmain := prod_successiveMinGen_mul_volumeReal_le_two_pow_mul_covol (n := j) Λ
    (convex_unitBall j) (zero_mem_interior_unitBall j)
    (fun x hx => by
      simp only [BallVolume.unitBall, Set.mem_ofPred_eq, eucNorm, Pi.neg_apply, neg_sq] at hx ⊢
      exact hx) (isBounded_unitBall j)
  simp only [Lattice.successiveMinGen_unitBall] at hmain
  rw [div_mul_eq_mul_div, le_div_iff₀ (unitBallVolume_pos j)]
  exact hmain

/-- **The `∃ N₀` form of Minkowski's second theorem**, from the general-body theorem. -/
theorem exists_minkowski_second_unconditional_of_generalBody (n : ℕ) (hn : 0 < n) :
    ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ Λ : Lattice n,
      (∏ i : Fin n, Λ.successiveMin i) ≤ N₀ * Λ.covol :=
  ⟨(2 : ℝ) ^ n / unitBallVolume n,
    div_pos (pow_pos (by norm_num) n) (unitBallVolume_pos n),
    fun Λ => minkowskiSharp_of_generalBody n hn Λ⟩

/-- The paper's Lemma 2.2 from the general-body theorem. -/
theorem lemma_2_2_of_generalBody {n : ℕ} (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n))
    (hΛ : Λ.toSubmodule = Submodule.span ℤ (Set.range b))
    (hCassels : ∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i)
    (D : Set (Space n)) (hD : IsCompact D) (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n - 1) :
    V n (b.equivFun '' D) j ≤
      ∑ I ∈ Finset.powersetCard j Finset.univ,
        (2 : ℝ) ^ j * Statement.volDI b D I /
          (unitBallVolume j * ∏ i : Fin j, Λ.successiveMin (Fin.castLE (by omega) i)) :=
  Statement.lemma_2_2_of_minkowskiSharp minkowskiSharp_of_generalBody Λ b hΛ hCassels D hD j hj hjn

/-! ## Minkowski's first theorem and the `2ⁿ ≤ vol K` corollary, for a general body -/

/-- **Minkowski's first theorem on the successive minima** for an arbitrary convex symmetric body,
as a corollary of the second: `λ₀ⁿ · vol K ≤ 2ⁿ · covol`. -/
theorem successiveMinGen_pow_mul_volumeReal_le_two_pow_mul_covol
    (Λ : Lattice n) (hn : 0 < n) {K : Set (Space n)} (hK : Convex ℝ K)
    (hK0 : (0 : Space n) ∈ interior K) (hKs : ∀ x ∈ K, -x ∈ K)
    (hKb : Bornology.IsBounded K) :
    Lattice.successiveMinGen Λ K ⟨0, hn⟩ ^ n * volume.real K ≤ 2 ^ n * Λ.covol :=
  pow_zero_mul_measure_le_of_prod_mul_measure_le hn
    (fun i => Lattice.successiveMinGen_nonneg Λ K i)
    (fun i => Lattice.successiveMinGen_mono Λ hK0 (Fin.le_def.mpr (Nat.zero_le _)))
    (prod_successiveMinGen_mul_volumeReal_le_two_pow_mul_covol Λ hK hK0 hKs hKb)

/-- **Minkowski's second theorem for bodies of volume at least `2ⁿ`**: if `2ⁿ ≤ vol K` then
`λ₀ ⋯ λₙ₋₁ ≤ covol`. -/
theorem prod_successiveMinGen_le_covol_of_two_pow_le_measure
    (Λ : Lattice n) {K : Set (Space n)} (hK : Convex ℝ K)
    (hK0 : (0 : Space n) ∈ interior K) (hKs : ∀ x ∈ K, -x ∈ K)
    (hKb : Bornology.IsBounded K) (h2 : (2 : ℝ) ^ n ≤ volume.real K) :
    (∏ i, Lattice.successiveMinGen Λ K i) ≤ Λ.covol :=
  prod_le_covol_of_two_pow_le_measure
    (prod_successiveMinGen_mul_volumeReal_le_two_pow_mul_covol Λ hK hK0 hKs hKb)
    (Finset.prod_nonneg fun i _ => Lattice.successiveMinGen_nonneg Λ K i) h2

/-! ## Appendix: the ball bridge, from `successiveMinGen`

When this file was written, `MinkowskiGeneralBody.lean` took exactly two declarations from the then
918-line `MinkowskiSharp.lean`, through its `bridgeBasis_holds`. Both are the ball case of the
`successiveMinGen` API, and the two declarations below prove them from it. The replacement this
prepared has since been made: `MinkowskiGeneralBody.lean` was deleted in `d1dd7e9`, superseded by
`Section2/MinkowskiSecondUpper.lean`, and `MinkowskiSharp.lean` is now the three lines that name
`minkowskiSharp_of_generalBody` (`4c81f3a`).
-/

/-- `b.flag i.castSucc` has dimension `i`. -/
theorem finrank_flag_castSucc {n : ℕ} (b : Basis (Fin n) ℝ (Space n)) (i : Fin n) :
    finrank ℝ (b.flag i.castSucc) = i.val := by
  have hflag : b.flag i.castSucc = Submodule.span ℝ (b '' Set.Iio i) := by
    simp only [Basis.flag, Fin.castSucc_lt_castSucc_iff, Set.Iio_def]
  rw [hflag]
  have hli : LinearIndependent ℝ (fun k : Set.Iio i => b (k : Fin n)) :=
    b.linearIndependent.comp (fun k : Set.Iio i => (k : Fin n)) (fun _ _ h => Subtype.ext h)
  have hrange : Set.range (fun k : Set.Iio i => b (k : Fin n)) = b '' Set.Iio i := by
    rw [← Set.image_eq_range]
  rw [← hrange, finrank_span_eq_card hli]
  simp

/-- **The ball bridge**: an `ℝ`-basis of lattice vectors realising the successive minima, with the
gap property — the statement of `bridgeBasis_holds` in the deleted `MinkowskiGeneralBody.lean`,
proved from `successiveMinGen`. -/
theorem bridgeBasis_of_successiveMinGen {n : ℕ} (Λ : Lattice n) :
    ∃ e : Basis (Fin n) ℝ (Space n), (∀ i, e i ∈ Λ.toSubmodule) ∧
      (∀ i, eucNorm (e i) = Λ.successiveMin i) ∧
      ∀ (j : Fin n) (v : Space n), v ∈ Λ.toSubmodule → eucNorm v < Λ.successiveMin j →
        v ∈ Submodule.span ℝ (e '' Set.Iio j) := by
  obtain ⟨e, heL, heg, heflag⟩ := Lattice.exists_basis_gauge_eq_successiveMinGen Λ
    (convex_unitBall n) (zero_mem_interior_unitBall n) (isBounded_unitBall n)
  refine ⟨e, heL, fun i => ?_, fun j v hvL hv => ?_⟩
  · rw [← Lattice.successiveMinGen_unitBall Λ i, ← heg i, gauge_unitBall]
  · have hlt : gauge (unitBall n) v < Lattice.successiveMinGen Λ (unitBall n) j := by
      simpa only [gauge_unitBall, Lattice.successiveMinGen_unitBall] using hv
    have h := heflag j v hvL hlt
    rw [Basis.flag] at h
    convert h using 2
    ext k
    simp [Fin.castSucc_lt_castSucc_iff]

end

end CountingOMinimal.CorollaryGen

#print axioms CountingOMinimal.CorollaryGen.pow_zero_le_prod
#print axioms CountingOMinimal.CorollaryGen.pow_zero_mul_measure_le_of_prod_mul_measure_le
#print axioms CountingOMinimal.CorollaryGen.prod_le_covol_of_two_pow_le_measure
#print axioms CountingOMinimal.CorollaryGen.volumeReal_interior_eq_of_convex
#print axioms CountingOMinimal.CorollaryGen.prod_successiveMinGen_mul_volumeReal_interior_le_two_pow_mul_covol
#print axioms CountingOMinimal.CorollaryGen.prod_successiveMinGen_mul_volumeReal_le_two_pow_mul_covol
#print axioms CountingOMinimal.CorollaryGen.minkowskiSharp_of_generalBody
#print axioms CountingOMinimal.CorollaryGen.exists_minkowski_second_unconditional_of_generalBody
#print axioms CountingOMinimal.CorollaryGen.lemma_2_2_of_generalBody
#print axioms CountingOMinimal.CorollaryGen.successiveMinGen_pow_mul_volumeReal_le_two_pow_mul_covol
#print axioms CountingOMinimal.CorollaryGen.prod_successiveMinGen_le_covol_of_two_pow_le_measure
#print axioms CountingOMinimal.CorollaryGen.finrank_flag_castSucc
#print axioms CountingOMinimal.CorollaryGen.bridgeBasis_of_successiveMinGen
