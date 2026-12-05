/-
Copyright: TBD (the repository has no licence or copyright holder yet).
-/
import Mathlib
import CountingOMinimal.Davenport.Defs
import CountingOMinimal.Davenport.Main
import CountingOMinimal.Statement.Basic
import CountingOMinimal.Statement.Section2

/-!
# §2 of Barroero--Widmer: the bookkeeping layer

The lemmas of this file are the algebraic, lattice-theoretic and measure-theoretic bookkeeping
that the four arguments of §2 of

* F. Barroero and M. Widmer, *Counting Lattice Points and O-Minimal Structures*,
  International Mathematics Research Notices 2014 (18), 4932--4957,

use and none of them states: the conventions `V_0 = V'_0 = 1` and `λ_1⋯λ_0 = 1`, the
non-negativity, positivity and monotonicity of the successive minima and of their products, the
compactness of the transport `Ψ = b.equivFun`, the covolume/determinant bridge
`det Λ = |det(v₁, …, vₙ)|` used in the proof of Lemma 2.1, and the correspondence, stated in the
proof of Lemma 2.2, between the coordinate projections of `Ψ(D)` and the sets `D_I` of §2.

Everything here is proved: there is no `sorry` in this file, and `#print axioms` on every item
below reports only `[propext, Classical.choice, Quot.sound]`.

## Main results

* `V_apply_zero`, `V'_apply_zero`, `V_nonneg`, and the homogeneity `V_smul`:
  `V_j(c • D) = |c|^j V_j(D)` (`projVolume_smul`, `volume_real_smul_pi`).
* `successiveMinSet`, `successiveMinSet_nonempty`, `successiveMinSet_mono`, `successiveMin_nonneg`,
  `successiveMin_pos`, `successiveMin_mono`.
* `lambdaProd_of_val_eq_zero`, `lambdaProd_nonneg`, `lambdaProd_pos`.
* `abs_apply_le_eucNorm`, `unitBallVolume_pos`: `|xᵢ| ≤ |x|` and `B_j = Vol_j(B₀(1)) > 0`.
* `isCompact_equivFun_image`.
* `latticeBasis`, `latticeBasis_mem`, `zBasis`, `covol_eq_abs_det`: `det Λ = |det(v₁, …, vₙ)|`
  for any `ℤ`-basis `v₁, …, vₙ` of `Λ` (Lemma 2.1's `|det Ψ|⁻¹ = det Λ`).
* `Statement.restrict_image_equivFun`, `Statement.V_eq_sum_coordProjection`,
  `Statement.volDI_nonneg`: the projections of `Ψ(D)` are the sets `D_I` of Lemma 2.2.
* `Davenport.isUnionOfIntervals_mono`, `IsDavenportConstant.mono`, `mainSum_nonneg`,
  `mainSum_pos`: the error term of Theorem 1.3 and the enlargement of Davenport constants.
-/

open MeasureTheory Set Function Module

open scoped Pointwise

namespace Davenport

/-- `IsUnionOfIntervals` is monotone in the number of intervals: a union of `h` intervals is a
union of `h'` intervals for every `h' ≥ h`.  (So a Davenport constant may always be enlarged,
which is what §7 uses when Lemma 4.1 supplies a uniform one.) -/
theorem isUnionOfIntervals_mono {h h' : ℕ} (hh : h ≤ h') {S : Set ℝ}
    (H : IsUnionOfIntervals h S) : IsUnionOfIntervals h' S := by
  obtain ⟨I, hI, hS⟩ := H
  refine ⟨fun k : Fin h' => if hk : k.val < h then I ⟨k.val, hk⟩ else ∅, ?_, ?_⟩
  · intro k
    by_cases hk : k.val < h
    · simpa [hk] using hI ⟨k.val, hk⟩
    · simp only [hk]
      exact ordConnected_empty
  · rw [hS]
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨⟨k.val, lt_of_lt_of_le k.isLt hh⟩, by simp [k.isLt, hk]⟩
    · rintro ⟨k, hk⟩
      by_cases hk' : k.val < h
      · exact ⟨⟨k.val, hk'⟩, by simpa [hk'] using hk⟩
      · simp [hk'] at hk

end Davenport

namespace CountingOMinimal

noncomputable section

/-! ## `V_j` and `V'_j` at `j = 0` -/

/-- `V_0(D) = 1`: the paper's convention, built into the definition of `V`. -/
@[simp]
theorem V_apply_zero {n : ℕ} (D : Set (Space n)) : V n D 0 = 1 := by
  simp [V]

/-- `V'_0(D) = 1`: Definition 2.3. -/
@[simp]
theorem V'_apply_zero {n : ℕ} (D : Set (Space n)) : V' n D 0 = 1 := by
  simp [V']

/-- `V_j(D) ≥ 0`: a sum of volumes. -/
theorem V_nonneg {n : ℕ} (D : Set (Space n)) (j : ℕ) : 0 ≤ V n D j := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · simp only [V, ite_eq_right hj]
    exact Finset.sum_nonneg fun s _ => ENNReal.toReal_nonneg

/-! ## Homogeneity under scaling -/

/-- Scaling a set in `ι → ℝ` by `c` multiplies its measure by `|c| ^ #ι|`: `H^j` and `Vol^j` are
homogeneous of degree `j` (used to normalise by the successive minima). -/
theorem volume_real_smul_pi {ι : Type*} [Fintype ι] (c : ℝ) (X : Set (ι → ℝ)) :
    volume.real (c • X) = |c| ^ Fintype.card ι * volume.real X := by
  simp only [measureReal_def]
  rw [Measure.addHaar_smul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg (c ^ finrank ℝ (ι → ℝ))), abs_pow,
    finrank_fintype_fun_eq_card]

/-- Restricting to a set of coordinates commutes with scaling. -/
theorem restrict_smul_image {n : ℕ} (I : Finset (Fin n)) (c : ℝ) (D : Set (Space n)) :
    I.restrict '' (c • D) = c • (I.restrict '' D) := by
  ext t
  constructor
  · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨I.restrict y, ⟨y, hy, rfl⟩, by ext i; rfl⟩
  · rintro ⟨u, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨c • y, ⟨y, hy, rfl⟩, by ext i; rfl⟩

/-- **`V_m` is homogeneous of degree `m`**: `V_m(c • D) = |c|^m V_m(D)`. -/
theorem projVolume_smul {n : ℕ} (c : ℝ) (D : Set (Space n)) (m : ℕ) :
    Davenport.projVolume (c • D) m = |c| ^ m * Davenport.projVolume D m := by
  simp only [Davenport.projVolume, Finset.mul_sum]
  exact Finset.sum_congr rfl fun I hI => by
    rw [restrict_smul_image, volume_real_smul_pi, Fintype.card_coe,
      (Finset.mem_powersetCard.mp hI).2]

/-- **`V_j` is homogeneous of degree `j`** (with the convention `V_0 = 1`, so also at `j = 0`). -/
theorem V_smul {n : ℕ} (c : ℝ) (D : Set (Space n)) (j : ℕ) :
    V n (c • D) j = |c| ^ j * V n D j := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp [V]
  · simp only [V, ite_eq_right hj, projVolume_smul]

/-! ## A lattice is a `ℤ`-lattice, and it has an `ℝ`-basis of lattice vectors -/

/-- A `Lattice` in the sense of §1 is a `ℤ`-lattice in the sense of Mathlib's `ZLattice`
(discrete and of full rank, `Lattice.discrete` and `Lattice.span_top`). -/
instance Lattice.instIsZLattice {n : ℕ} (Λ : Lattice n) : IsZLattice ℝ Λ.toSubmodule where
  span_top := Λ.span_top

/-- An `ℝ`-basis of `ℝⁿ` consisting of vectors of `Λ`, obtained from a `ℤ`-basis of `Λ`. -/
noncomputable def latticeBasis {n : ℕ} (Λ : Lattice n) : Basis (Fin n) ℝ (Space n) :=
  (IsZLattice.basis Λ.toSubmodule).ofZLatticeBasis ℝ Λ.toSubmodule

theorem latticeBasis_mem {n : ℕ} (Λ : Lattice n) (i : Fin n) :
    latticeBasis Λ i ∈ Λ.toSubmodule := by
  rw [latticeBasis, Module.Basis.ofZLatticeBasis_apply]
  exact (IsZLattice.basis Λ.toSubmodule i).2

theorem latticeBasis_linearIndependent {n : ℕ} (Λ : Lattice n) :
    LinearIndependent ℝ (latticeBasis Λ) :=
  (latticeBasis Λ).linearIndependent

/-! ## The successive minima and their products

`λ_{i+1} = Lattice.successiveMin Λ i` is the infimum of the `lam` for which `lam • B₀` contains
`i + 1` linearly independent lattice vectors (paper §1). -/

/-- The set whose infimum is the successive minimum `λ_{i+1}` (paper §1). -/
def successiveMinSet {n : ℕ} (Λ : Lattice n) (i : Fin n) : Set ℝ :=
  {lam : ℝ | ∃ v : Fin (i.val + 1) → Space n,
    (∀ k, v k ∈ Λ.toSubmodule) ∧ LinearIndependent ℝ v ∧ ∀ k, eucNorm (v k) ≤ lam}

theorem successiveMin_eq_sInf {n : ℕ} (Λ : Lattice n) (i : Fin n) :
    Lattice.successiveMin Λ i = sInf (successiveMinSet Λ i) := rfl

/-- The set defining `λ_{i+1}` is non-empty: `Λ` has full rank, so it contains `i + 1` linearly
independent vectors (take `i + 1` vectors of a `ℤ`-basis of `Λ`). -/
theorem successiveMinSet_nonempty {n : ℕ} (Λ : Lattice n) (i : Fin n) :
    (successiveMinSet Λ i).Nonempty := by
  refine ⟨∑ k : Fin (i.val + 1), eucNorm (latticeBasis Λ ⟨k.val, by omega⟩),
    (fun k => latticeBasis Λ ⟨k.val, by omega⟩), fun k => latticeBasis_mem Λ _, ?_, fun k => ?_⟩
  · exact (latticeBasis Λ).linearIndependent.comp _
      fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)
  · exact Finset.single_le_sum (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ k)

/-- Every element of `successiveMinSet Λ i` is non-negative. -/
theorem successiveMinSet_nonneg {n : ℕ} (Λ : Lattice n) (i : Fin n) {lam : ℝ}
    (hlam : lam ∈ successiveMinSet Λ i) : 0 ≤ lam := by
  obtain ⟨v, -, -, hv⟩ := hlam
  exact (Real.sqrt_nonneg _).trans (hv ⟨0, Nat.succ_pos _⟩)

/-- `0` bounds `successiveMinSet Λ i` below. -/
theorem successiveMinSet_bddBelow {n : ℕ} (Λ : Lattice n) (i : Fin n) :
    BddBelow (successiveMinSet Λ i) :=
  ⟨0, fun _ hx => successiveMinSet_nonneg Λ i hx⟩

/-- The set defining `λ_{i+1}` decreases with `i`: an `(i+1)`-tuple is an initial segment of a
`(j+1)`-tuple for `i ≤ j`. -/
theorem successiveMinSet_mono {n : ℕ} (Λ : Lattice n) {i j : Fin n} (hij : i ≤ j) :
    successiveMinSet Λ j ⊆ successiveMinSet Λ i := by
  rintro lam ⟨v, hv, hli, hb⟩
  refine ⟨fun k => v ⟨k.val, by omega⟩, fun k => hv _, ?_, fun k => hb _⟩
  exact hli.comp _ fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)

/-- `λ_i ≥ 0` (paper §1). -/
theorem successiveMin_nonneg {n : ℕ} (Λ : Lattice n) (i : Fin n) :
    0 ≤ Lattice.successiveMin Λ i := by
  rw [successiveMin_eq_sInf]
  exact Real.sInf_nonneg fun _ hx => successiveMinSet_nonneg Λ i hx

/-- `λ_1 ≤ λ_2 ≤ ⋯ ≤ λ_n` (paper §1). -/
theorem successiveMin_mono {n : ℕ} (Λ : Lattice n) {i j : Fin n} (hij : i ≤ j) :
    Lattice.successiveMin Λ i ≤ Lattice.successiveMin Λ j := by
  have h := csInf_le_csInf (s := successiveMinSet Λ j) (t := successiveMinSet Λ i)
    (successiveMinSet_bddBelow Λ i) (successiveMinSet_nonempty Λ j)
    (successiveMinSet_mono Λ hij)
  simpa only [successiveMin_eq_sInf] using h

theorem abs_apply_le_eucNorm {n : ℕ} (x : Space n) (i : Fin n) : |x i| ≤ eucNorm x := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

/-- The volume of the `j`-dimensional Euclidean unit ball `B_j` is positive: it contains the cube
of side `2/√j`.  (Needed for the constants of Lemmas 2.2 and 2.4, in which `B_j` occurs in a
denominator.) -/
theorem unitBallVolume_pos (j : ℕ) : 0 < unitBallVolume j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have huniv : {x : Space 0 | eucNorm x ≤ 1} = Set.univ := by
      ext x
      simp [eucNorm]
    rw [unitBallVolume, huniv, measureReal_def, volume_pi, Measure.pi_univ]
    simp
  · have hj' : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
    have hsqrt : 0 < Real.sqrt (j : ℝ) := Real.sqrt_pos.mpr hj'
    have hpos : 0 < 1 / Real.sqrt (j : ℝ) := div_pos one_pos hsqrt
    set a : Space j := fun _ => -(1 / Real.sqrt (j : ℝ)) with ha
    set b : Space j := fun _ => 1 / Real.sqrt (j : ℝ) with hb
    have hle : a ≤ b := by
      intro i
      simp only [ha, hb]
      linarith
    have hbox : Set.Icc a b ⊆ {x : Space j | eucNorm x ≤ 1} := by
      rintro x hx
      simp only [Set.mem_Icc, Set.mem_ofPred_eq] at hx ⊢
      have hx2 : ∀ i, (x i) ^ 2 ≤ 1 / (j : ℝ) := by
        intro i
        have h1 : -(1 / Real.sqrt (j : ℝ)) ≤ x i := hx.1 i
        have h2 : x i ≤ 1 / Real.sqrt (j : ℝ) := hx.2 i
        have habs : |x i| ≤ 1 / Real.sqrt (j : ℝ) := abs_le.mpr ⟨by linarith, h2⟩
        have hsq : (x i) ^ 2 = |x i| ^ 2 := (sq_abs _).symm
        rw [hsq]
        calc |x i| ^ 2 ≤ (1 / Real.sqrt (j : ℝ)) ^ 2 := by
              exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = 1 / (j : ℝ) := by
              rw [div_pow, one_pow, Real.sq_sqrt hj'.le]
      calc eucNorm x = Real.sqrt (∑ i, (x i) ^ 2) := rfl
        _ ≤ Real.sqrt (∑ _i : Fin j, 1 / (j : ℝ)) :=
            Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => hx2 i)
        _ = Real.sqrt ((j : ℝ) * (1 / (j : ℝ))) := by
            simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = 1 := by rw [mul_one_div, div_self hj'.ne', Real.sqrt_one]
    have hfin : volume ({x : Space j | eucNorm x ≤ 1}) ≠ ⊤ := by
      have hbig : volume (Set.Icc (fun _ : Fin j => -(1 : ℝ)) (fun _ => 1)) ≠ ⊤ := by
        rw [Real.volume_Icc_pi]
        simp
      have hsub2 : {x : Space j | eucNorm x ≤ 1} ⊆ Set.Icc (fun _ => -(1 : ℝ)) (fun _ => 1) := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx
        have h1 : ∀ i, |x i| ≤ 1 := fun i => (abs_apply_le_eucNorm x i).trans hx
        exact ⟨fun i => (abs_le.mp (h1 i)).1, fun i => (abs_le.mp (h1 i)).2⟩
      exact ne_top_of_le_ne_top hbig (measure_mono hsub2)
    have hreal : volume.real (Set.Icc a b) = ∏ i, (b i - a i) := by
      simp only [measureReal_def]
      rw [Real.volume_Icc_pi_toReal hle]
    calc 0 < volume.real (Set.Icc a b) := by
          rw [hreal]
          refine Finset.prod_pos fun i _ => ?_
          simp only [ha, hb]
          linarith
      _ ≤ volume.real {x : Space j | eucNorm x ≤ 1} := measureReal_mono hbox hfin

/-- The sup norm of a point of `ℝⁿ` is bounded by its Euclidean length. -/
theorem norm_le_eucNorm {n : ℕ} (x : Space n) : ‖x‖ ≤ eucNorm x := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

/-- **A lattice has no non-zero vector of arbitrarily small length**: discreteness of `Λ` gives a
radius `r > 0` such that `0` is the only vector of `Λ` of length `< r`. -/
theorem exists_norm_pos {n : ℕ} (Λ : Lattice n) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : Space n, x ∈ Λ.toSubmodule → ‖x‖ < r → x = 0 := by
  have hopen : IsOpen ({0} : Set ↥Λ.toSubmodule) := isOpen_discrete _
  rw [isOpen_induced_iff] at hopen
  obtain ⟨U, hU, hUeq⟩ := hopen
  have h0 : (⟨0, Λ.toSubmodule.zero_mem⟩ : Λ.toSubmodule) ∈ Subtype.val ⁻¹' U := by
    rw [hUeq]; exact rfl
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU 0 h0
  refine ⟨r, hr, fun x hx hlt => ?_⟩
  have hx' : x ∈ Metric.ball (0 : Space n) r := by
    simpa [Metric.mem_ball, dist_eq_norm] using hlt
  have hxU : x ∈ U := hrU hx'
  have hx0 : (⟨x, hx⟩ : ↥Λ.toSubmodule) ∈ ({0} : Set ↥Λ.toSubmodule) := by
    rw [← hUeq]; exact hxU
  simpa using hx0

/-- `λ_i > 0` (paper §1). -/
theorem successiveMin_pos {n : ℕ} (Λ : Lattice n) (i : Fin n) :
    0 < Lattice.successiveMin Λ i := by
  obtain ⟨r, hr, hzero⟩ := exists_norm_pos Λ
  rw [successiveMin_eq_sInf]
  refine lt_of_lt_of_le hr (le_csInf (successiveMinSet_nonempty Λ i) ?_)
  rintro lam ⟨v, hv, hli, hb⟩
  by_contra hlt
  rw [not_le] at hlt
  have hne : v ⟨0, Nat.succ_pos _⟩ ≠ 0 := LinearIndependent.ne_zero _ hli
  have hsmall : ‖v ⟨0, Nat.succ_pos _⟩‖ < r :=
    lt_of_le_of_lt (norm_le_eucNorm _) (lt_of_le_of_lt (hb _) hlt)
  exact hne (hzero _ (hv _) hsmall)

/-- `λ_1 ⋯ λ_0 = 1`: the empty product. -/
@[simp]
theorem lambdaProd_of_val_eq_zero {n : ℕ} (Λ : Lattice n) (i : Fin n) (hi : i.val = 0) :
    Lattice.lambdaProd Λ i = 1 := by
  simp [Lattice.lambdaProd, hi]

/-- `λ_1 ⋯ λ_j ≥ 0`. -/
theorem lambdaProd_nonneg {n : ℕ} (Λ : Lattice n) (i : Fin n) :
    0 ≤ Lattice.lambdaProd Λ i :=
  Finset.prod_nonneg fun _ _ => successiveMin_nonneg Λ _

/-- `λ_1 ⋯ λ_j > 0`. -/
theorem lambdaProd_pos {n : ℕ} (Λ : Lattice n) (i : Fin n) :
    0 < Lattice.lambdaProd Λ i :=
  Finset.prod_pos fun _ _ => successiveMin_pos Λ _

/-! ## The transport `Ψ = b.equivFun`

`Ψ` of §2 is the automorphism of `ℝⁿ` sending the basis `v₁, …, vₙ` of `Λ` to the standard
basis; in Mathlib it is the linear equivalence `Basis.equivFun`.  The proof of Lemma 2.1 uses
that `Ψ(D)` is compact for compact `D`: "as `D` is compact also `Ψ(D)` is compact". -/

/-- `Ψ(D)` is compact for compact `D` (proof of Lemma 2.1). -/
theorem isCompact_equivFun_image {n : ℕ} (b : Basis (Fin n) ℝ (Space n)) {D : Set (Space n)}
    (hD : IsCompact D) : IsCompact (b.equivFun '' D) :=
  hD.image b.equivFun.continuous_of_finiteDimensional

/-! ## The covolume/determinant bridge

`det Λ = |det(v₁, …, vₙ)|` for any `ℤ`-basis `v₁, …, vₙ` of `Λ`; this is
`ZLattice.covolume_eq_det`, in the form in which the proof of Lemma 2.1 uses it
(`|det Ψ|⁻¹ = det Λ`). -/

/-- A `ℤ`-basis of `Λ` from a `ℝ`-basis `b` of `ℝⁿ` whose `ℤ`-span is `Λ`. -/
noncomputable def zBasis {n : ℕ} (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n))
    (hΛ : Λ.toSubmodule = Submodule.span ℤ (Set.range b)) : Basis (Fin n) ℤ Λ.toSubmodule := by
  have hmem : ∀ i, b i ∈ Λ.toSubmodule := fun i => by
    rw [hΛ]; exact Submodule.subset_span (Set.mem_range_self i)
  set v : Fin n → Λ.toSubmodule := fun i => ⟨b i, hmem i⟩ with hv
  have hliZ : LinearIndependent ℤ (fun i => ((v i : Λ.toSubmodule) : Space n)) :=
    b.linearIndependent.restrict_scalars' (R := ℤ)
  have hli : LinearIndependent ℤ v := LinearIndependent.of_comp Λ.toSubmodule.subtype hliZ
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    intro x _
    have hx : (x : Space n) ∈ Submodule.span ℤ (Set.range b) := hΛ ▸ x.2
    have hle : Submodule.span ℤ (Set.range b) ≤
        Submodule.map Λ.toSubmodule.subtype (Submodule.span ℤ (Set.range v)) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨v i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hle hx
    have hyx' : y = x := Subtype.ext hyx
    rwa [← hyx']
  exact Basis.mk hli hsp

/-- **The covolume is the determinant of a `ℤ`-basis**: `det Λ = |det(v₁, …, vₙ)|`
(`ZLattice.covolume_eq_det`).  In the proof of Lemma 2.1 this is `|det Ψ|⁻¹ = det Λ`, since the
inverse of `Ψ` has matrix with columns `v₁, …, vₙ`. -/
theorem covol_eq_abs_det {n : ℕ} (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n))
    (hΛ : Λ.toSubmodule = Submodule.span ℤ (Set.range b)) :
    Λ.covol = |(Matrix.of b).det| := by
  have hmat : (Matrix.of ((↑) ∘ zBasis Λ b hΛ)) = Matrix.of b := by
    ext i j
    simp [zBasis, Basis.coe_mk]
  rw [Lattice.covol, ZLattice.covolume_eq_det Λ.toSubmodule (zBasis Λ b hΛ), hmat]

/-! ## Davenport constants and the error term `mainSum` -/


/-- A Davenport constant may always be enlarged: `IsDavenportConstant h D → IsDavenportConstant h' D`
for `h ≤ h'`. -/
theorem IsDavenportConstant.mono {n : ℕ} {h h' : ℕ} (hh : h ≤ h') {D : Set (Space n)}
    (H : IsDavenportConstant h D) : IsDavenportConstant h' D where
  line S i hi x := Davenport.isUnionOfIntervals_mono hh (H.line S i hi x)

/-- Each summand `V_j(D)/(λ_1⋯λ_j)` of the error term `mainSum` is non-negative. -/
theorem mainSum_term_nonneg {n : ℕ} (Λ : Lattice n) (D : Set (Space n)) (i : Fin n) :
    0 ≤ V n D i.val / Lattice.lambdaProd Λ i :=
  div_nonneg (V_nonneg D _) (lambdaProd_pos Λ i).le

/-- The error term `mainSum` of Theorem 1.3 is non-negative. -/
theorem mainSum_nonneg {n : ℕ} (Λ : Lattice n) (D : Set (Space n)) : 0 ≤ mainSum Λ D :=
  Finset.sum_nonneg fun i _ => mainSum_term_nonneg Λ D i

/-- The error term `mainSum` is positive when `n > 0`: its `j = 0` term is
`V_0(Z_T)/(λ_1⋯λ_0) = 1`. -/
theorem mainSum_pos {n : ℕ} (hn : 0 < n) (Λ : Lattice n) (D : Set (Space n)) :
    0 < mainSum Λ D := by
  have h := Finset.single_le_sum (f := fun i : Fin n => V n D i.val / Lattice.lambdaProd Λ i)
    (fun i _ => mainSum_term_nonneg Λ D i) (Finset.mem_univ (⟨0, hn⟩ : Fin n))
  have h0 : V n D (⟨0, hn⟩ : Fin n).val / Lattice.lambdaProd Λ ⟨0, hn⟩ = 1 := by
    rw [show (⟨0, hn⟩ : Fin n).val = 0 from rfl, V_apply_zero,
      lambdaProd_of_val_eq_zero Λ ⟨0, hn⟩ rfl, div_one]
  rw [h0] at h
  exact lt_of_lt_of_le one_pos (by simpa [mainSum] using h)

end

namespace Statement

variable {n : ℕ}

/-! ## The projections `D_I` of §2 -/

/-- The sum over `I` plus the sum over its complement is the sum over all coordinates. -/
theorem sum_coe_add_sum_coe_compl (I : Finset (Fin n)) (c : Fin n → Space n) :
    (∑ i : I, c i) + (∑ j : (Iᶜ : Finset (Fin n)), c j) = ∑ k, c k := by
  rw [Finset.sum_coe_sort, Finset.sum_coe_sort]
  rw [← Finset.sum_union (disjoint_compl_right : Disjoint I Iᶜ), Finset.union_compl]

/-- The coordinates of a vector of the coordinate subspace `Σ_I`. -/
theorem equivFun_sum_apply (b : Basis (Fin n) ℝ (Space n)) (I : Finset (Fin n)) (t : I → ℝ)
    (k : Fin n) :
    b.equivFun (∑ i : I, t i • b (i : Fin n)) k = if h : k ∈ I then t ⟨k, h⟩ else 0 := by
  rw [map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Basis.equivFun_self,
    mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro c _ hc
      have hck : (c : Fin n) ≠ k := fun hck => hc (Subtype.ext hck)
      simp [hck]
    · intro hc
      exact absurd (Finset.mem_univ _) hc
  · refine Finset.sum_eq_zero fun c _ => ?_
    have hck : (c : Fin n) ≠ k := fun hck => h (hck ▸ c.2)
    simp [hck]

/-- The point `∑_{i ∈ I} t i • vᵢ + ∑_{j ∈ Iᶜ} s j • vⱼ`, written as a single sum over the
coordinates of `ℝⁿ`. -/
noncomputable def combine (b : Basis (Fin n) ℝ (Space n)) (I : Finset (Fin n)) (t : I → ℝ)
    (s : (Iᶜ : Finset (Fin n)) → ℝ) : Space n :=
  ∑ k : Fin n, (if h : k ∈ I then t ⟨k, h⟩ else s ⟨k, Finset.mem_compl.mpr h⟩) • b k

theorem combine_eq_sum (b : Basis (Fin n) ℝ (Space n)) (I : Finset (Fin n)) (t : I → ℝ)
    (s : (Iᶜ : Finset (Fin n)) → ℝ) :
    combine b I t s = (∑ i : I, t i • b (i : Fin n)) +
      (∑ j : (Iᶜ : Finset (Fin n)), s j • b (j : Fin n)) := by
  rw [combine, ← sum_coe_add_sum_coe_compl (I := I)
    (c := fun k => (if h : k ∈ I then t ⟨k, h⟩ else s ⟨k, Finset.mem_compl.mpr h⟩) • b k)]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by simp
  · exact Finset.sum_congr rfl fun j _ => by
      have hj : (j : Fin n) ∉ I := Finset.mem_compl.mp j.2
      simp [hj]

theorem equivFun_combine (b : Basis (Fin n) ℝ (Space n)) (I : Finset (Fin n)) (t : I → ℝ)
    (s : (Iᶜ : Finset (Fin n)) → ℝ) :
    b.equivFun (combine b I t s) = fun k =>
      if h : k ∈ I then t ⟨k, h⟩ else s ⟨k, Finset.mem_compl.mpr h⟩ := by
  rw [combine_eq_sum, map_add]
  funext k
  rw [Pi.add_apply, equivFun_sum_apply, equivFun_sum_apply]
  simp only [Finset.mem_compl]
  split_ifs with h
  · simp
  · simp

/-- **The projections of `Ψ(D)` are the sets `D_I` of §2**: the projection of `Ψ(D) = b.equivFun ''
D` onto the coordinates in `I` is the projection `D_I` of `D` to `Σ_I` along `Σ_{Iᶜ}`, written in
the coordinates of the basis `(vᵢ)_{i ∈ I}`.

This is the identity "the orthogonal projection of `Ψ(D)` to the coordinate subspace spanned by
`eᵢ`, `i ∈ I`, corresponds to the projection `D_I` of `D` to `Σ_I` with respect to `Σ_{Iᶜ}`" used
at the start of the proof of Lemma 2.2. -/
theorem restrict_image_equivFun (b : Basis (Fin n) ℝ (Space n)) (D : Set (Space n))
    (I : Finset (Fin n)) : I.restrict '' (b.equivFun '' D) = coordProjection b D I := by
  ext t
  constructor
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨(Iᶜ : Finset (Fin n)).restrict (b.equivFun x), ?_⟩
    have hsplit : (∑ i : I, (I.restrict (b.equivFun x)) i • b (i : Fin n)) +
        (∑ j : (Iᶜ : Finset (Fin n)),
          ((Iᶜ : Finset (Fin n)).restrict (b.equivFun x)) j • b (j : Fin n)) = x := by
      have h := sum_coe_add_sum_coe_compl (I := I) (fun k : Fin n => (b.equivFun x) k • b k)
      simpa [Finset.restrict] using h.trans (Basis.sum_equivFun b x)
    rw [hsplit]
    exact hx
  · rintro ⟨s, hs⟩
    have hs' : combine b I t s ∈ D := by rw [combine_eq_sum]; exact hs
    refine ⟨b.equivFun (combine b I t s), ⟨combine b I t s, hs', rfl⟩, ?_⟩
    funext i
    rw [equivFun_combine]
    simp [Finset.restrict]

/-- **`V_j(Ψ(D)) = ∑_{|I| = j} Vol_j(D_I)`** (proof of Lemma 2.2), for `j ≠ 0`. -/
theorem V_eq_sum_coordProjection (b : Basis (Fin n) ℝ (Space n)) (D : Set (Space n)) (j : ℕ)
    (hj : j ≠ 0) :
    V n (b.equivFun '' D) j =
      ∑ I ∈ Finset.powersetCard j Finset.univ, volume.real (coordProjection b D I) := by
  rw [V, ite_eq_right hj, Davenport.projVolume]
  exact Finset.sum_congr rfl fun I _ => by rw [restrict_image_equivFun]

/-- `Vol_j(D_I) ≥ 0`. -/
theorem volDI_nonneg (b : Basis (Fin n) ℝ (Space n)) (D : Set (Space n)) (I : Finset (Fin n)) :
    0 ≤ volDI b D I :=
  mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg

end Statement

end CountingOMinimal
