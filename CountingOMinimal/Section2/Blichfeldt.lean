/-
Copyright: TBD (the repository has no licence or copyright holder yet).

# Blichfeldt's theorem and Minkowski's first theorem with the sharp constant

This file proves, in the repository's own definitions (`Space n = Fin n → ℝ`, `eucNorm`,
`volume`, `Lattice`) and from `Mathlib` alone, the counting prototype of Davenport's folding
argument together with the sharp form of Minkowski's first theorem.
-/
import Mathlib
import CountingOMinimal.Statement.Basic
import CountingOMinimal.Section2.Glue
import CountingOMinimal.Section2.Foundation

set_option maxHeartbeats 1000000

open MeasureTheory Set Function Module
open scoped ENNReal Pointwise

namespace CountingOMinimal
namespace MinkowskiFirst

noncomputable section

variable {n : ℕ}

/-! ## The Euclidean balls and their volumes -/

/-- The closed Euclidean ball of radius `r` in `Space n`; at `r = 1` this is the set whose
volume is `unitBallVolume n`. -/
def eucBall (n : ℕ) (r : ℝ) : Set (Space n) := {x | eucNorm x ≤ r}

@[simp]
theorem mem_eucBall {r : ℝ} {x : Space n} : x ∈ eucBall n r ↔ eucNorm x ≤ r := Iff.rfl

theorem unitBallVolume_eq_volumeReal_eucBall (n : ℕ) :
    unitBallVolume n = volume.real (eucBall n 1) := rfl

/-- `eucNorm` is homogeneous: `|c x| = |c| |x|`. -/
theorem eucNorm_smul (c : ℝ) (x : Space n) : eucNorm (c • x) = |c| * eucNorm x := by
  have h1 : (∑ i : Fin n, ((c • x) i) ^ 2) = c ^ 2 * ∑ i : Fin n, (x i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [eucNorm, h1, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, eucNorm, mul_comm]

/-- `eucNorm` vanishes only at the origin. -/
theorem eucNorm_eq_zero_iff {x : Space n} : eucNorm x = 0 ↔ x = 0 := by
  rw [eucNorm_eq, norm_eq_zero]
  constructor
  · intro h
    exact toE.injective (by rw [h, map_zero])
  · intro h
    rw [h, map_zero]

/-- The Euclidean ball of radius `r ≥ 0` is the dilate of the unit ball. -/
theorem smul_eucBall {r : ℝ} (hr : 0 ≤ r) : r • eucBall n 1 = eucBall n r := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_eucBall] at hy ⊢
    rw [eucNorm_smul, abs_of_nonneg hr]
    exact mul_le_of_le_one_right hr hy
  · intro hx
    rw [mem_eucBall] at hx
    rcases eq_or_lt_of_le hr with h0 | h0
    · have hx0 : x = 0 := by
        refine eucNorm_eq_zero_iff.mp (le_antisymm ?_ (Real.sqrt_nonneg _))
        rw [h0]; exact hx
      subst hx0
      exact ⟨0, by simp [eucBall, eucNorm], by simp⟩
    · refine ⟨r⁻¹ • x, ?_, ?_⟩
      · rw [mem_eucBall, eucNorm_smul, abs_of_nonneg (le_of_lt (inv_pos.mpr h0)),
          inv_mul_le_one₀ h0]
        exact hx
      · show r • (r⁻¹ • x) = x
        rw [smul_smul, mul_inv_cancel₀ (ne_of_gt h0), one_smul]

/-- The volume of the Euclidean ball of radius `r ≥ 0`. -/
theorem volume_real_eucBall {r : ℝ} (hr : 0 ≤ r) :
    volume.real (eucBall n r) = r ^ n * unitBallVolume n := by
  conv_lhs => rw [← smul_eucBall hr]
  rw [volume_real_smul_pi, Fintype.card_fin, abs_of_nonneg hr]
  rfl

/-! ## Blichfeldt's theorem -/

/-- **Blichfeldt's theorem**, counting form, for a lattice in `Space n`: a measurable set `S`
whose volume exceeds the covolume of `L` contains two distinct points whose difference is a
vector of `L`.

The proof is the fundamental-domain pigeonhole.  Let `F` be the fundamental domain of a
`ℤ`-basis of `L`; the pieces `(l +ᵥ S) ∩ F`, `l ∈ L`, are measurable subsets of `F` whose
measures sum to `volume S`.  If no difference of two points of `S` lay in `L`, the pieces would
be pairwise disjoint inside `F`, so `volume S ≤ volume F = det L`, contrary to the hypothesis. -/
theorem exists_ne_of_sub_mem_of_covolume_lt (L : Submodule ℤ (Space n)) [DiscreteTopology L]
    [IsZLattice ℝ L] {S : Set (Space n)} (hS : MeasurableSet S)
    (hvol : ZLattice.covolume L volume < volume.real S) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x - y ∈ L := by
  classical
  obtain ⟨b⟩ : Nonempty (Basis (Fin n) ℤ L) := ⟨IsZLattice.basis L⟩
  set F : Set (Space n) := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ) with hF
  have hFmeas : MeasurableSet F := ZSpan.fundamentalDomain_measurableSet _
  have hfund : IsAddFundamentalDomain L F volume := ZLattice.isAddFundamentalDomain b volume
  have hFvol : volume.real F = ZLattice.covolume L volume :=
    (ZLattice.covolume_eq_measure_fundamentalDomain L volume hfund).symm
  -- The invariance of the ambient Haar measure under the lattice translations.
  have : MeasurableVAdd L (Space n) :=
    (inferInstance : MeasurableVAdd L.toAddSubgroup (Space n))
  have : VAddInvariantMeasure L (Space n) volume :=
    (inferInstance : VAddInvariantMeasure L.toAddSubgroup (Space n) volume)
  -- The pigeonhole pieces `(l +ᵥ S) ∩ F`.
  let A : L → Set (Space n) := fun l => (l +ᵥ S) ∩ F
  have hAmeas : ∀ l, MeasurableSet (A l) := fun l => (hS.const_vadd l).inter hFmeas
  have hAsub : (⋃ l, A l) ⊆ F := by
    intro z hz
    obtain ⟨l, hl⟩ := mem_iUnion.mp hz
    exact hl.2
  have hsum : volume S = ∑' l : L, volume (A l) :=
    IsAddFundamentalDomain.measure_eq_tsum hfund S
  by_contra hcon
  push Not at hcon
  have hdisj : Pairwise (Disjoint on A) := by
    intro l l' hne
    refine disjoint_left.mpr fun z hzl hzl' => ?_
    obtain ⟨s, hsS, hsz⟩ := hzl.1
    obtain ⟨s', hs'S, hs'z⟩ := hzl'.1
    have hsz' : (l : Space n) + s = z := by simpa using hsz
    have hs'z' : (l' : Space n) + s' = z := by simpa using hs'z
    have hsame : (l : Space n) + s = (l' : Space n) + s' := hsz'.trans hs'z'.symm
    have hsub : s - s' = (l' : Space n) - (l : Space n) := by
      calc s - s' = ((l : Space n) + s) - s' - (l : Space n) := by abel
        _ = ((l' : Space n) + s') - s' - (l : Space n) := by rw [hsame]
        _ = (l' : Space n) - (l : Space n) := by abel
    have hne' : s ≠ s' := by
      rintro rfl
      apply hne
      exact Subtype.ext (add_right_cancel (hsz'.trans hs'z'.symm))
    refine absurd ?_ (hcon s hsS s' hs'S hne')
    rw [hsub]
    exact L.sub_mem l'.2 l.2
  have hle : volume (⋃ l, A l) ≤ volume F := measure_mono hAsub
  rw [measure_iUnion hdisj hAmeas] at hle
  have hSF : volume S ≤ volume F := hsum.trans_le hle
  -- Compare the two sides as reals.
  have hpos : 0 < ZLattice.covolume L volume := ZLattice.covolume_pos L volume
  have hSne : volume S ≠ ⊤ := by
    intro h
    have h0 : volume.real S = 0 := by rw [measureReal_def, h, ENNReal.toReal_top]
    linarith
  have hFne : volume F ≠ ⊤ := by
    intro h
    have h0 : volume.real F = 0 := by rw [measureReal_def, h, ENNReal.toReal_top]
    rw [hFvol] at h0
    linarith
  have hSend : volume S = ENNReal.ofReal (volume.real S) := by
    rw [measureReal_def, ENNReal.ofReal_toReal hSne]
  have hFend : volume F = ENNReal.ofReal (ZLattice.covolume L volume) := by
    rw [← hFvol, measureReal_def, ENNReal.ofReal_toReal hFne]
  rw [hSend, hFend, ENNReal.ofReal_le_ofReal_iff hpos.le] at hSF
  linarith


/-! ## Geometry of the Euclidean balls -/

theorem eucNorm_neg (x : Space n) : eucNorm (-x) = eucNorm x := by
  rw [eucNorm_eq, eucNorm_eq, map_neg, norm_neg]

theorem measurableSet_eucBall (n : ℕ) (r : ℝ) : MeasurableSet (eucBall n r) := by
  have h : eucBall n r = toE ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r := by
    ext x
    simp only [eucBall, Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_closedBall,
      dist_zero_right, eucNorm_eq]
  rw [h]
  exact measurableSet_closedBall.preimage toE.continuous_of_finiteDimensional.measurable

theorem convex_eucBall (n : ℕ) (r : ℝ) : Convex ℝ (eucBall n r) := by
  have h : eucBall n r = toE ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r := by
    ext x
    simp only [eucBall, Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_closedBall,
      dist_zero_right, eucNorm_eq]
  rw [h]
  exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) r).linear_preimage toE.toLinearMap

theorem neg_mem_eucBall {r : ℝ} {x : Space n} (hx : x ∈ eucBall n r) :
    -x ∈ eucBall n r := by
  rw [mem_eucBall] at hx ⊢
  rwa [eucNorm_neg]

/-! ## Minkowski's convex body theorem -/

/-- **Minkowski's convex body theorem** (first theorem) with the sharp constant: a convex,
symmetric, measurable set of volume larger than `2 ^ n * det L` contains a non-zero point of
`L`.  Concretely: for `Λ : Lattice n` and `C` convex, symmetric about `0` and measurable, if
`2 ^ n * det Λ < volume.real C` then `C` meets `Λ` away from `0`.

The proof is Blichfeldt's theorem applied to `(1/2) C`: two points of `(1/2) C` whose difference
lies in `Λ` give, by convexity and symmetry, a non-zero point of `Λ ∩ C`. -/
theorem exists_ne_zero_mem_of_two_pow_mul_covol_lt (L : Submodule ℤ (Space n)) [DiscreteTopology L]
    [IsZLattice ℝ L] {C : Set (Space n)} (hC : Convex ℝ C) (hneg : ∀ x ∈ C, -x ∈ C)
    (hmeas : MeasurableSet C) (h : (2 : ℝ) ^ n * ZLattice.covolume L volume < volume.real C) :
    ∃ v ∈ L, v ≠ 0 ∧ v ∈ C := by
  have hcov : 0 < ZLattice.covolume L volume := ZLattice.covolume_pos L volume
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hcovC : ZLattice.covolume L volume < volume.real C := by
    have h2' : (1 : ℝ) * ZLattice.covolume L volume
        ≤ (2 : ℝ) ^ n * ZLattice.covolume L volume :=
      mul_le_mul_of_nonneg_right h2 hcov.le
    rw [one_mul] at h2'
    linarith
  -- the half-body, as an explicit image so that its points can be read off
  set S : Set (Space n) := (fun y : Space n => (1 / 2 : ℝ) • y) '' C with hS
  have hSsmul : S = (1 / 2 : ℝ) • C := by
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
  have hSpre : S = (fun x : Space n => (2 : ℝ) • x) ⁻¹' C := by
    rw [hS]
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa using ha
    · intro hz
      exact ⟨(2 : ℝ) • z, hz, by simp⟩
  have hmeasS : MeasurableSet S := by
    rw [hSpre]
    exact hmeas.preimage (continuous_const_smul (2 : ℝ)).measurable
  have hvol : ZLattice.covolume L volume < volume.real S := by
    rw [hSsmul, volume_real_smul_pi, Fintype.card_fin,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hhalf : (1 / 2 : ℝ) ^ n * ((2 : ℝ) ^ n * ZLattice.covolume L volume)
        = ZLattice.covolume L volume := by
      rw [← mul_assoc, ← mul_pow, show ((1 : ℝ) / 2 * 2) = 1 by norm_num, one_pow, one_mul]
    calc ZLattice.covolume L volume
        = (1 / 2 : ℝ) ^ n * ((2 : ℝ) ^ n * ZLattice.covolume L volume) := hhalf.symm
      _ < (1 / 2 : ℝ) ^ n * volume.real C :=
          mul_lt_mul_of_pos_left h (pow_pos (by norm_num) n)
  obtain ⟨x, hxS, y, hyS, hxy, hmem⟩ :=
    exists_ne_of_sub_mem_of_covolume_lt L hmeasS hvol
  rw [hS] at hxS hyS
  obtain ⟨a, haC, rfl⟩ := hxS
  obtain ⟨b, hbC, rfl⟩ := hyS
  refine ⟨(1 / 2 : ℝ) • a - (1 / 2 : ℝ) • b, hmem, ?_, ?_⟩
  · intro h0
    exact hxy (eq_of_sub_eq_zero h0)
  · have hv : (1 / 2 : ℝ) • a - (1 / 2 : ℝ) • b
        = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • (-b) := by
      rw [smul_neg]; abel
    rw [hv]
    exact hC haC (hneg b hbC) (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)

/-! ## Minkowski's first theorem with the sharp constant -/

/-- The first successive minimum as the least `t` bounding a non-zero lattice vector: every
non-zero vector of `L` has `eucNorm` at least `succMinZero`. -/
theorem succMinZero_le_eucNorm {n : ℕ} (hn : 0 < n) (Λ : Lattice n) {v : Space n}
    (hv : v ∈ Λ.toSubmodule) (hv0 : v ≠ 0) :
    Λ.successiveMin ⟨0, hn⟩ ≤ eucNorm v := by
  have hmem : eucNorm v ∈ successiveMinSet Λ ⟨0, hn⟩ := by
    refine ⟨fun _ => v, fun _ => hv, ?_, fun _ => le_rfl⟩
    simpa using hv0
  exact (successiveMin_eq_sInf Λ ⟨0, hn⟩).trans_le
    (csInf_le (successiveMinSet_bddBelow Λ _) hmem)

/-- **Minkowski's first theorem**, with the sharp constant `2 ^ n / B_n`:
`λ₁(Λ) ^ n * B_n ≤ 2 ^ n * det Λ`.

If the reverse inequality held, the closed ball of a suitable radius `r < λ₁` would have volume
`r ^ n B_n > 2 ^ n det Λ`, so by the convex body theorem it would contain a non-zero lattice
vector of `eucNorm ≤ r < λ₁`, contradicting the definition of `λ₁`. -/
theorem successiveMin_zero_pow_mul_unitBallVolume_le {n : ℕ} (hn : 0 < n) (Λ : Lattice n) :
    Λ.successiveMin ⟨0, hn⟩ ^ n * unitBallVolume n ≤ (2 : ℝ) ^ n * Λ.covol := by
  set lam := Λ.successiveMin ⟨0, hn⟩ with hlam
  set B := unitBallVolume n with hB
  have hBpos : 0 < B := unitBallVolume_pos n
  have hcov : 0 < Λ.covol := Λ.covol_pos
  have hlamp : 0 < lam := successiveMin_pos Λ _
  by_contra hcon
  push Not at hcon
  have hcB : 0 < (2 : ℝ) ^ n * Λ.covol / B := by positivity
  have hlt : (2 : ℝ) ^ n * Λ.covol / B < lam ^ n := by
    rw [div_lt_iff₀ hBpos]; linarith
  obtain ⟨s, hs1, hs2⟩ := exists_between hlt
  have hspos : 0 < s := hcB.trans hs1
  -- a radius strictly below `λ` whose ball already has the required volume
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ^ n = s :=
    ⟨s ^ ((n : ℝ)⁻¹), Real.rpow_nonneg hspos.le _, Real.rpow_inv_natCast_pow hspos.le (Nat.pos_iff_ne_zero.mp hn)⟩
  have hrpos : 0 < r := by
    rcases eq_or_lt_of_le hrdef.1 with h0 | h0
    · rw [← h0, zero_pow (Nat.pos_iff_ne_zero.mp hn)] at hrdef
      linarith [hrdef.2]
    · exact h0
  have hrlt : r < lam := by
    refine (pow_lt_pow_iff_left₀ hrdef.1 hlamp.le (Nat.pos_iff_ne_zero.mp hn)).mp ?_
    rw [hrdef.2]; exact hs2
  -- the convex body theorem at radius `r`
  have hvolr : (2 : ℝ) ^ n * Λ.covol < volume.real (eucBall n r) := by
    rw [volume_real_eucBall hrdef.1, hrdef.2]
    rw [div_lt_iff₀ hBpos] at hs1
    linarith
  obtain ⟨v, hvL, hv0, hvr⟩ :=
    exists_ne_zero_mem_of_two_pow_mul_covol_lt Λ.toSubmodule (convex_eucBall n r)
      (fun x hx => neg_mem_eucBall hx) (measurableSet_eucBall n r) hvolr
  have h1 : lam ≤ eucNorm v := succMinZero_le_eucNorm hn Λ hvL hv0
  rw [mem_eucBall] at hvr
  linarith

end

/-- **The convex body theorem at the Euclidean ball**: if the ball of radius `r ≥ 0` has volume
larger than `2 ^ n * det Λ`, then it contains a non-zero lattice vector. -/
theorem exists_ne_zero_mem_eucBall_of_lt {n : ℕ} (Λ : Lattice n) {r : ℝ} (hr : 0 ≤ r)
    (h : (2 : ℝ) ^ n * Λ.covol < r ^ n * unitBallVolume n) :
    ∃ v ∈ Λ.toSubmodule, v ≠ 0 ∧ eucNorm v ≤ r := by
  have hvol : (2 : ℝ) ^ n * ZLattice.covolume Λ.toSubmodule volume
      < volume.real (eucBall n r) := by
    rw [volume_real_eucBall hr]; exact h
  obtain ⟨v, hvL, hv0, hvr⟩ :=
    exists_ne_zero_mem_of_two_pow_mul_covol_lt Λ.toSubmodule (convex_eucBall n r)
      (fun x hx => neg_mem_eucBall hx) (measurableSet_eucBall n r) hvol
  exact ⟨v, hvL, hv0, hvr⟩

/-! ## Axiom checks and statements of the main results -/

#print axioms CountingOMinimal.MinkowskiFirst.eucNorm_smul
#print axioms CountingOMinimal.MinkowskiFirst.volume_real_eucBall
#print axioms CountingOMinimal.MinkowskiFirst.exists_ne_of_sub_mem_of_covolume_lt
#print axioms CountingOMinimal.MinkowskiFirst.exists_ne_zero_mem_of_two_pow_mul_covol_lt
#print axioms CountingOMinimal.MinkowskiFirst.succMinZero_le_eucNorm
#print axioms CountingOMinimal.MinkowskiFirst.successiveMin_zero_pow_mul_unitBallVolume_le

#check @CountingOMinimal.MinkowskiFirst.exists_ne_of_sub_mem_of_covolume_lt
#check @CountingOMinimal.MinkowskiFirst.exists_ne_zero_mem_of_two_pow_mul_covol_lt
#check @CountingOMinimal.MinkowskiFirst.successiveMin_zero_pow_mul_unitBallVolume_le
