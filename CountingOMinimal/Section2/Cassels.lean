/-
Copyright: TBD (the repository has no licence or copyright holder yet).

# Cassels' Lemma 8 (Barroero--Widmer, §2)

Every lattice `Λ ⊆ ℝⁿ` has a `ℤ`-basis `v₀, …, v_{n-1}` with `|v_i| ≤ (3/2)^i λ_{i+1}`.

The construction is the classical Minkowski-reduced (greedy) basis: `v_k` is a vector of `Λ`
outside `W_k = span_ℝ(v₀,…,v_{k-1})` whose distance to `W_k` is minimal, chosen of minimal
norm in its coset modulo `Λ ∩ W_k`.  The minimality of the distance is exactly what makes the
construction a basis (`Λ ∩ (W_k + ℝv_k) = (Λ ∩ W_k) + ℤv_k`), and the rounding of coordinates
in the previous basis vectors gives the length bound.

No Minkowski theorem, no covolume, no orthogonal projections and no Gram--Schmidt is used; the
only inputs are the triangle inequality for the Euclidean norm, `|cx| = |c||x|`, the finiteness
of `Λ` in a ball, and the closedness of a subspace of a finite-dimensional space.
-/
import Mathlib
import CountingOMinimal.Section2.Foundation

namespace CountingOMinimal

noncomputable section

open Set Function Module
open scoped Pointwise

variable {n : ℕ}

/-! ## The Euclidean norm on `Space n` -/

theorem eucNorm_nonneg' (x : Space n) : 0 ≤ eucNorm x := Real.sqrt_nonneg _

theorem eucNorm_zero : eucNorm (0 : Space n) = 0 := by
  simp [eucNorm]

theorem eucNorm_eq_zero_iff {x : Space n} : eucNorm x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [eucNorm, h]⟩
  have hS : (∑ i, (x i) ^ 2) = 0 :=
    (Real.sqrt_eq_zero (Finset.sum_nonneg fun i _ => sq_nonneg _)).mp h
  funext i
  have hx : (x i) ^ 2 = 0 := by
    have h0 := Finset.sum_eq_zero_iff_of_nonneg (f := fun i => (x i) ^ 2)
      (fun j _ => sq_nonneg _) |>.mp hS i (Finset.mem_univ i)
    exact h0
  exact pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp hx

theorem eucNorm_smul (c : ℝ) (x : Space n) : eucNorm (c • x) = |c| * eucNorm x := by
  have h1 : (∑ i, ((c • x) i) ^ 2) = c ^ 2 * ∑ i, (x i) ^ 2 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  simp only [eucNorm, h1]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]

theorem eucNorm_neg (x : Space n) : eucNorm (-x) = eucNorm x := by
  rw [show -x = (-1 : ℝ) • x from by simp, eucNorm_smul]
  simp

theorem eucNorm_add_le (x y : Space n) : eucNorm (x + y) ≤ eucNorm x + eucNorm y := by
  set A := ∑ i, (x i) ^ 2 with hA
  set B := ∑ i, (y i) ^ 2 with hB
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hCS : (∑ i, (x i) * (y i)) ≤ Real.sqrt A * Real.sqrt B :=
    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have hexp : (∑ i, ((x + y) i) ^ 2) = A + 2 * (∑ i, (x i) * (y i)) + B := by
    have : ∀ i, ((x + y) i) ^ 2 = (x i) ^ 2 + 2 * (x i * y i) + (y i) ^ 2 := by
      intro i; simp only [Pi.add_apply]; ring
    simp only [this, Finset.sum_add_distrib, hA, hB, Finset.mul_sum]
  have hsq : (Real.sqrt A + Real.sqrt B) ^ 2
      = A + 2 * (Real.sqrt A * Real.sqrt B) + B := by
    rw [add_sq, Real.sq_sqrt hA0, Real.sq_sqrt hB0]; ring
  calc eucNorm (x + y) = Real.sqrt (∑ i, ((x + y) i) ^ 2) := rfl
    _ ≤ Real.sqrt ((Real.sqrt A + Real.sqrt B) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        rw [hexp, hsq]; linarith
    _ = Real.sqrt A + Real.sqrt B := Real.sqrt_sq (by positivity)
    _ = eucNorm x + eucNorm y := by simp only [eucNorm, hA, hB]

theorem eucNorm_sub_le (x y z : Space n) :
    eucNorm (x - y) ≤ eucNorm (x - z) + eucNorm (z - y) := by
  rw [show x - y = (x - z) + (z - y) from by abel]
  exact eucNorm_add_le _ _

/-! ## The lattice is finite in a ball -/

theorem finite_lattice_inter_eucBall (Λ : Lattice n) (R : ℝ) :
    Set.Finite {x : Space n | x ∈ Λ.toSubmodule ∧ eucNorm x ≤ R} := by
  have hfin : (Metric.closedBall (0 : Space n) R ∩ (Λ.toSubmodule : Set (Space n))).Finite := by
    have hdisc : DiscreteTopology ↥Λ.toSubmodule := Λ.discrete
    have h1 : IsDiscrete (Λ.toSubmodule : Set (Space n)) := DiscreteTopology.isDiscrete
    have h2 : IsClosed (Λ.toSubmodule : Set (Space n)) := by
      have h := AddSubgroup.isClosed_of_discreteTopology (U := Λ.toSubmodule.toAddSubgroup)
      simpa using h
    exact Metric.finite_isBounded_inter_isClosed h1 Metric.isBounded_closedBall h2
  refine hfin.subset ?_
  rintro x ⟨hx, hR⟩
  refine ⟨?_, hx⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_eucNorm x).trans hR

theorem finite_of_subset_lattice (Λ : Lattice n) {S : Set (Space n)}
    (hS : S ⊆ (Λ.toSubmodule : Set (Space n))) (R : ℝ) :
    Set.Finite {x : Space n | x ∈ S ∧ eucNorm x ≤ R} :=
  (finite_lattice_inter_eucBall Λ R).subset (fun _ hx => ⟨hS hx.1, hx.2⟩)

/-! ## Distance to a subspace -/

/-- The Euclidean distance from `x` to the subspace `W`, as the infimum of the lengths
`|x - w|`, `w ∈ W`. -/
def eucDist (x : Space n) (W : Submodule ℝ (Space n)) : ℝ :=
  sInf {r : ℝ | ∃ w ∈ W, eucNorm (x - w) ≤ r}

theorem eucDist_nonneg (x : Space n) (W : Submodule ℝ (Space n)) : 0 ≤ eucDist x W :=
  Real.sInf_nonneg fun r hr => by obtain ⟨w, hw, hwr⟩ := hr; exact (eucNorm_nonneg' _).trans hwr

theorem eucDist_set_nonempty (x : Space n) (W : Submodule ℝ (Space n)) :
    {r : ℝ | ∃ w ∈ W, eucNorm (x - w) ≤ r}.Nonempty :=
  ⟨eucNorm x, 0, zero_mem W, by simp⟩

theorem eucDist_bddBelow (x : Space n) (W : Submodule ℝ (Space n)) :
    BddBelow {r : ℝ | ∃ w ∈ W, eucNorm (x - w) ≤ r} :=
  ⟨0, fun r hr => by obtain ⟨w, hw, hwr⟩ := hr; exact (eucNorm_nonneg' _).trans hwr⟩

theorem eucDist_le {x : Space n} {W : Submodule ℝ (Space n)} {w : Space n} (hw : w ∈ W) :
    eucDist x W ≤ eucNorm (x - w) :=
  csInf_le (eucDist_bddBelow x W) ⟨w, hw, le_rfl⟩

theorem le_eucDist {x : Space n} {W : Submodule ℝ (Space n)} {a : ℝ}
    (h : ∀ w ∈ W, a ≤ eucNorm (x - w)) : a ≤ eucDist x W :=
  le_csInf (eucDist_set_nonempty x W) fun b hb => by
    obtain ⟨w, hw, hbw⟩ := hb; exact (h w hw).trans hbw

theorem eucDist_eq_zero_of_mem {x : Space n} {W : Submodule ℝ (Space n)} (hx : x ∈ W) :
    eucDist x W = 0 := by
  refine le_antisymm ?_ (eucDist_nonneg x W)
  have h := eucDist_le (x := x) (W := W) hx
  rw [show x - x = 0 from sub_self x, eucNorm_zero] at h
  exact h

theorem eucDist_eq_zero_iff {x : Space n} {W : Submodule ℝ (Space n)} :
    eucDist x W = 0 ↔ x ∈ W := by
  refine ⟨fun h => ?_, eucDist_eq_zero_of_mem⟩
  have hmem : x ∈ closure (W : Set (Space n)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_contra hcon
    have hcon' : ∀ w ∈ W, ε ≤ dist x w := by
      intro w hw
      by_contra hlt
      exact hcon ⟨w, hw, not_le.mp hlt⟩
    have hle : ε ≤ eucDist x W :=
      le_eucDist fun w hw => (hcon' w hw).trans (by
        rw [dist_eq_norm]; exact norm_le_eucNorm (x - w))
    rw [h] at hle
    linarith
  have hclosed : IsClosed (W : Set (Space n)) := Submodule.isClosed_of_finiteDimensional W
  rwa [hclosed.closure_eq] at hmem

theorem eucDist_pos_iff {x : Space n} {W : Submodule ℝ (Space n)} :
    0 < eucDist x W ↔ x ∉ W := by
  constructor
  · intro h hx
    rw [eucDist_eq_zero_of_mem hx] at h
    exact lt_irrefl _ h
  · intro hx
    rcases lt_trichotomy (eucDist x W) 0 with h | h | h
    · exact absurd h (not_lt.mpr (eucDist_nonneg x W))
    · rw [eucDist_eq_zero_iff] at h
      exact absurd h hx
    · exact h

theorem eucDist_add_mem (x : Space n) (W : Submodule ℝ (Space n)) {l : Space n} (hl : l ∈ W) :
    eucDist (x + l) W = eucDist x W := by
  have hset : {r : ℝ | ∃ w ∈ W, eucNorm (x + l - w) ≤ r}
      = {r : ℝ | ∃ w ∈ W, eucNorm (x - w) ≤ r} := by
    ext r
    constructor
    · rintro ⟨w, hw, h⟩
      exact ⟨w - l, sub_mem hw hl, by rwa [show x - (w - l) = x + l - w from by abel]⟩
    · rintro ⟨w, hw, h⟩
      exact ⟨w + l, add_mem hw hl, by rwa [show x + l - (w + l) = x - w from by abel]⟩
  simp only [eucDist, hset]

/-! ## Two minimisation lemmas -/

/-- **Minimum of the norm in a coset.** For a lattice `L` (a `ℤ`-submodule of `Λ`) and any `x`,
the function `l ↦ |x + l|` attains its minimum on `L`. -/
theorem exists_min_norm_add (Λ : Lattice n) {L : Submodule ℤ (Space n)} (hL : L ≤ Λ.toSubmodule)
    (x : Space n) :
    ∃ l ∈ L, ∀ l' ∈ L, eucNorm (x + l) ≤ eucNorm (x + l') := by
  have hbase : Set.Finite {l : Space n | l ∈ (L : Set (Space n)) ∧ eucNorm l ≤ 2 * eucNorm x} :=
    finite_of_subset_lattice Λ (S := (L : Set (Space n))) hL (2 * eucNorm x)
  have hfin' : Set.Finite {l : Space n | l ∈ (L : Set (Space n)) ∧ eucNorm (x + l) ≤ eucNorm x} := by
    refine hbase.subset ?_
    rintro l ⟨hlL, hl⟩
    refine ⟨hlL, ?_⟩
    rw [show l = (x + l) + (-x) from by abel]
    calc eucNorm ((x + l) + -x) ≤ eucNorm (x + l) + eucNorm (-x) := eucNorm_add_le _ _
      _ = eucNorm (x + l) + eucNorm x := by rw [eucNorm_neg]
      _ ≤ eucNorm x + eucNorm x := by linarith
      _ = 2 * eucNorm x := by ring
  obtain ⟨l, hl, hmin⟩ := Finset.exists_min_image hfin'.toFinset (fun l => eucNorm (x + l))
    ⟨0, by rw [Set.Finite.mem_toFinset]; exact ⟨zero_mem L, by simp⟩⟩
  have hlm : l ∈ (L : Set (Space n)) ∧ eucNorm (x + l) ≤ eucNorm x := by
    have h := hl
    rw [Set.Finite.mem_toFinset] at h
    exact h
  refine ⟨l, hlm.1, fun l' hl' => ?_⟩
  by_contra hcon
  rw [not_le] at hcon
  have hmem : l' ∈ hfin'.toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨hl', hcon.le.trans hlm.2⟩
  exact absurd (hmin l' hmem) (not_le.mpr hcon)

/-- **The greedy step.** Let `Λ` be a lattice, `W ⊊ ℝⁿ` a subspace and `L ⊆ Λ ∩ W` a
`ℤ`-submodule that is a "rounding net" for `W` of radius `C`. Then there is a vector
`v ∈ Λ \ W` whose distance to `W` is minimal among all vectors of `Λ \ W`, which is of minimal
norm in its coset modulo `L`, and whose norm satisfies `|v| ≤ dist(v,W) + C`. -/
theorem exists_greedy_step (Λ : Lattice n) (W : Submodule ℝ (Space n)) (L : Submodule ℤ (Space n))
    (hLW : ∀ x ∈ L, (x : Space n) ∈ W) (hLΛ : L ≤ Λ.toSubmodule)
    (C : ℝ) (hcover : ∀ w ∈ W, ∃ l ∈ L, eucNorm (w - l) ≤ C) (hW : W ≠ ⊤) :
    ∃ v : Space n, v ∈ Λ.toSubmodule ∧ v ∉ W ∧
      (∀ x ∈ Λ.toSubmodule, x ∉ W → eucDist v W ≤ eucDist x W) ∧
      (eucNorm v ≤ eucDist v W + C) ∧
      (∀ l ∈ L, eucNorm v ≤ eucNorm (v + l)) := by
  have hΛW : ∃ x ∈ Λ.toSubmodule, x ∉ W := by
    by_contra hcon
    simp only [not_exists, not_and] at hcon
    have hle : (Λ.toSubmodule : Set (Space n)) ⊆ (W : Set (Space n)) := by
      intro x hx
      by_contra hxW
      exact hcon x hx hxW
    have htop : (⊤ : Submodule ℝ (Space n)) ≤ W := by
      rw [← Λ.span_top]
      exact Submodule.span_le.mpr hle
    exact hW (top_le_iff.mp htop)
  obtain ⟨x₀, hx₀Λ, hx₀W⟩ := hΛW
  -- moving a vector of `Λ \ W` by an element of `L` keeps it in `Λ \ W`, its distance to `W`
  -- and (up to `C`) its norm
  have hstep : ∀ x ∈ Λ.toSubmodule, x ∉ W → ∃ l ∈ L, x - l ∈ Λ.toSubmodule ∧ x - l ∉ W ∧
      eucDist (x - l) W = eucDist x W ∧ eucNorm (x - l) ≤ eucDist x W + C + 1 := by
    intro x hxΛ hxW
    obtain ⟨w, hwW, hw⟩ : ∃ w ∈ W, eucNorm (x - w) ≤ eucDist x W + 1 := by
      by_contra hcon
      have hle : eucDist x W + 1 ≤ eucDist x W :=
        le_eucDist fun w hw => by
          by_contra hlt
          exact hcon ⟨w, hw, le_of_lt (not_le.mp hlt)⟩
      linarith
    obtain ⟨l, hlL, hlw⟩ := hcover w hwW
    refine ⟨l, hlL, sub_mem hxΛ (hLΛ hlL), ?_, ?_, ?_⟩
    · intro hmem
      have hx : x = (x - l) + l := by abel
      exact hxW (hx ▸ add_mem hmem (hLW l hlL))
    · rw [sub_eq_add_neg, eucDist_add_mem x W (neg_mem (hLW l hlL))]
    · calc eucNorm (x - l) ≤ eucNorm (x - w) + eucNorm (w - l) := eucNorm_sub_le _ _ _
        _ ≤ (eucDist x W + 1) + C := by linarith
        _ = eucDist x W + C + 1 := by ring
  set d₀ : ℝ := eucDist x₀ W with hd₀
  obtain ⟨l₁, hl₁L, hx₁Λ, hx₁W, hx₁d, hx₁n⟩ := hstep x₀ hx₀Λ hx₀W
  set x₁ : Space n := x₀ - l₁ with hx₁def
  have hx₁dist : eucDist x₁ W = d₀ := by rw [hx₁def, hd₀]; exact hx₁d
  have hx₁norm : eucNorm x₁ ≤ d₀ + C + 1 := by rw [hd₀]; exact hx₁n
  -- the finite set of candidates
  have hTfin : Set.Finite {x : Space n |
      x ∈ Λ.toSubmodule ∧ x ∉ W ∧ eucNorm x ≤ d₀ + C + 1} :=
    (finite_lattice_inter_eucBall Λ (d₀ + C + 1)).subset (fun x hx => ⟨hx.1, hx.2.2⟩)
  obtain ⟨v₁, hv₁, hmin⟩ := Finset.exists_min_image hTfin.toFinset (fun x => eucDist x W)
    ⟨x₁, by rw [Set.Finite.mem_toFinset]; exact ⟨hx₁Λ, hx₁W, hx₁norm⟩⟩
  have hv₁' : v₁ ∈ Λ.toSubmodule ∧ v₁ ∉ W ∧ eucNorm v₁ ≤ d₀ + C + 1 := by
    have h := hv₁
    rw [Set.Finite.mem_toFinset] at h
    exact h
  have hv₁min : ∀ x ∈ Λ.toSubmodule, x ∉ W → eucDist v₁ W ≤ eucDist x W := by
    intro x hxΛ hxW
    rcases le_total d₀ (eucDist x W) with hge | hlt
    · have hmem : x₁ ∈ hTfin.toFinset := by
        rw [Set.Finite.mem_toFinset]
        exact ⟨hx₁Λ, hx₁W, hx₁norm⟩
      calc eucDist v₁ W ≤ eucDist x₁ W := hmin _ hmem
        _ = d₀ := hx₁dist
        _ ≤ eucDist x W := hge
    · obtain ⟨l, hlL, hlΛ, hlW, hld, hln⟩ := hstep x hxΛ hxW
      have hmem : x - l ∈ hTfin.toFinset := by
        rw [Set.Finite.mem_toFinset]
        refine ⟨hlΛ, hlW, ?_⟩
        calc eucNorm (x - l) ≤ eucDist x W + C + 1 := hln
          _ ≤ d₀ + C + 1 := by linarith
      calc eucDist v₁ W ≤ eucDist (x - l) W := hmin _ hmem
        _ = eucDist x W := hld
  obtain ⟨l₀, hl₀L, hl₀min⟩ := exists_min_norm_add Λ hLΛ v₁
  have hv₀W : v₁ + l₀ ∉ W := by
    intro hmem
    have h : v₁ = (v₁ + l₀) + (-l₀) := by abel
    exact hv₁'.2.1 (by rw [h]; exact add_mem hmem (neg_mem (hLW l₀ hl₀L)))
  have hdist : eucDist (v₁ + l₀) W = eucDist v₁ W := eucDist_add_mem v₁ W (hLW l₀ hl₀L)
  refine ⟨v₁ + l₀, add_mem hv₁'.1 (hLΛ hl₀L), hv₀W, ?_, ?_, ?_⟩
  · rw [hdist]; exact hv₁min
  · have key : eucNorm (v₁ + l₀) - C ≤ eucDist (v₁ + l₀) W := by
      refine le_eucDist fun w hw => ?_
      obtain ⟨l, hlL, hlw⟩ := hcover w hw
      have hvle : eucNorm (v₁ + l₀) ≤ eucNorm (v₁ + l₀ - l) := by
        have h := hl₀min (l₀ - l) (sub_mem hl₀L hlL)
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h
      have h2 : eucNorm (v₁ + l₀ - l) ≤ eucNorm (v₁ + l₀ - w) + C :=
        (eucNorm_sub_le (v₁ + l₀) l w).trans (by linarith)
      linarith
    rw [hdist] at key
    linarith
  · intro l hl
    have h := hl₀min (l₀ + l) (add_mem hl₀L hl)
    simpa [add_assoc] using h

/-! ## The greedy construction -/

/-- The distance from a point to a subspace is approximated arbitrarily well. -/
theorem exists_eucDist_le_add (x : Space n) (W : Submodule ℝ (Space n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ W, eucNorm (x - w) ≤ eucDist x W + ε := by
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  have hle : eucDist x W + ε ≤ eucDist x W :=
    le_eucDist fun w hw => by
      by_contra hlt
      exact hcon w hw (le_of_lt (not_le.mp hlt))
  linarith

/-- Homogeneity of the distance to a subspace, in the easy direction. -/
theorem eucDist_smul_le (c : ℝ) (x : Space n) (W : Submodule ℝ (Space n)) :
    eucDist (c • x) W ≤ |c| * eucDist x W := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, eucDist_eq_zero_of_mem (zero_mem W)]; simp
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨w, hw, hwle⟩ := exists_eucDist_le_add x W (ε := ε / |c|) (by positivity)
    have hmem : c • w ∈ W := Submodule.smul_mem W c hw
    have h1 : eucDist (c • x) W ≤ eucNorm (c • x - c • w) := eucDist_le hmem
    have h2 : eucNorm (c • x - c • w) = |c| * eucNorm (x - w) := by
      rw [← smul_sub, eucNorm_smul]
    have h3 : |c| * eucNorm (x - w) ≤ |c| * eucDist x W + ε := by
      have h4 : |c| * eucNorm (x - w) ≤ |c| * (eucDist x W + ε / |c|) :=
        mul_le_mul_of_nonneg_left hwle (abs_nonneg c)
      have h5 : |c| * (eucDist x W + ε / |c|) = |c| * eucDist x W + ε := by
        rw [mul_add, mul_div_cancel₀ ε (abs_ne_zero.mpr hc)]
      linarith
    linarith

/-- The range of `Fin.snoc`. -/
theorem range_finSnoc {k : ℕ} {v : Fin k → Space n} {x : Space n} :
    Set.range (Fin.snoc v x) = insert x (Set.range v) := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | h
    · rw [Fin.snoc_castSucc]
      exact Set.mem_insert_of_mem _ ⟨j, rfl⟩
    · rw [h, Fin.snoc_last]
      exact Set.mem_insert _ _
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨Fin.last k, by rw [Fin.snoc_last]⟩
    · exact ⟨j.castSucc, by rw [Fin.snoc_castSucc]⟩

/-- The property of a "good" partial Minkowski basis of length `k`. -/
structure GreedyPred (Λ : Lattice n) (k : ℕ) (v : Fin k → Space n) : Prop where
  /-- the vectors are lattice vectors -/
  mem : ∀ i, v i ∈ Λ.toSubmodule
  /-- they are `ℝ`-independent -/
  indep : LinearIndependent ℝ v
  /-- `Λ ∩ span_ℝ{v} = span_ℤ{v}` -/
  inter : ∀ x : Space n, x ∈ Λ.toSubmodule →
    (x ∈ Submodule.span ℝ (Set.range v) ↔ x ∈ Submodule.span ℤ (Set.range v))
  /-- the `ℤ`-span is a rounding net of `span_ℝ{v}` with radius `½ ∑ |v i|` -/
  round : ∀ w ∈ Submodule.span ℝ (Set.range v), ∃ l ∈ Submodule.span ℤ (Set.range v),
    eucNorm (w - l) ≤ ∑ i : Fin k, eucNorm (v i) / 2
  /-- the length bound -/
  bound : ∀ i : Fin k, ∀ h : i.val < n,
    eucNorm (v i) ≤ (3 / 2 : ℝ) ^ (i : ℕ) * Λ.successiveMin ⟨i.val, h⟩

theorem greedyPred_zero (Λ : Lattice n) : GreedyPred Λ 0 Fin.elim0 where
  mem := fun i => i.elim0
  indep := linearIndependent_empty_type
  inter := by
    intro x hx
    have hspanR : Submodule.span ℝ (Set.range (Fin.elim0 : Fin 0 → Space n)) = ⊥ := by
      rw [Set.range_eq_empty, Submodule.span_empty]
    have hspanZ : Submodule.span ℤ (Set.range (Fin.elim0 : Fin 0 → Space n)) = ⊥ := by
      rw [Set.range_eq_empty, Submodule.span_empty]
    rw [hspanR, hspanZ, Submodule.mem_bot, Submodule.mem_bot]
  round := by
    intro w hw
    refine ⟨0, zero_mem _, ?_⟩
    have h : w = 0 := by
      rwa [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at hw
    rw [h]
    simp [eucNorm]
  bound := fun i => i.elim0

theorem greedyPred_succ (Λ : Lattice n) {k : ℕ} {v : Fin k → Space n}
    (hv : GreedyPred Λ k v) (hk : k < n) :
    ∃ v' : Fin (k + 1) → Space n, GreedyPred Λ (k + 1) v' := by
  classical
  set W : Submodule ℝ (Space n) := Submodule.span ℝ (Set.range v) with hWdef
  set L : Submodule ℤ (Space n) := Submodule.span ℤ (Set.range v) with hLdef
  set C : ℝ := ∑ i : Fin k, eucNorm (v i) / 2 with hCdef
  have hLW : ∀ x ∈ L, (x : Space n) ∈ W := by
    intro x hx
    rw [hLdef] at hx
    have hle : Submodule.span ℤ (Set.range v) ≤ W.restrictScalars ℤ := by
      rw [hWdef]
      exact Submodule.span_le.mpr (fun y hy => by
        obtain ⟨i, rfl⟩ := hy
        exact Submodule.subset_span (Set.mem_range_self i))
    exact hle hx
  have hLΛ : L ≤ Λ.toSubmodule := by
    rw [hLdef]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hv.mem)
  have hWfr : Module.finrank ℝ ↥W = k := by
    rw [hWdef, finrank_span_eq_card hv.indep]
    simp
  have hW : W ≠ ⊤ := by
    intro htop
    have h2 : Module.finrank ℝ ↥(⊤ : Submodule ℝ (Space n)) = n := by
      simp [Module.finrank_fintype_fun_eq_card]
    rw [htop, h2] at hWfr
    omega
  obtain ⟨vk, hvkΛ, hvkW, hvkmin, hvknorm, hvkcoset⟩ :=
    exists_greedy_step Λ W L hLW hLΛ C hv.round hW
  set v' : Fin (k + 1) → Space n := Fin.snoc (α := fun _ => Space n) v vk with hv'def
  have hv'cast : ∀ j : Fin k, v' j.castSucc = v j := fun j => by
    rw [hv'def]; exact Fin.snoc_castSucc (α := fun _ => Space n) vk v j
  have hv'last : v' (Fin.last k) = vk := by
    rw [hv'def]; exact Fin.snoc_last (α := fun _ => Space n) vk v
  have hrange : Set.range v' = insert vk (Set.range v) := by
    rw [hv'def]; exact range_finSnoc
  have hW' : Submodule.span ℝ (Set.range v') = W ⊔ ℝ ∙ vk := by
    rw [hrange, Submodule.span_insert, hWdef, sup_comm]
  have hL' : Submodule.span ℤ (Set.range v') = L ⊔ ℤ ∙ vk := by
    rw [hrange, Submodule.span_insert, hLdef, sup_comm]
  have hmem : ∀ i : Fin (k + 1), v' i ∈ Λ.toSubmodule := by
    intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | h
    · rw [hv'cast]; exact hv.mem j
    · rw [h, hv'last]; exact hvkΛ
  have hindep : LinearIndependent ℝ v' := by
    rw [hv'def]
    exact hv.indep.finSnoc hvkW
  have hinter : ∀ x : Space n, x ∈ Λ.toSubmodule →
      (x ∈ Submodule.span ℝ (Set.range v') ↔ x ∈ Submodule.span ℤ (Set.range v')) := by
    intro x hxΛ
    constructor
    · intro hxW'
      rw [hW'] at hxW'
      obtain ⟨y, hyW, z, hz, hyz⟩ := Submodule.mem_sup.mp hxW'
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz
      have hyz' : y + t • vk = x := hyz
      set m : ℤ := round t with hm
      have hsabs : |t - (m : ℝ)| ≤ 1 / 2 := by rw [hm]; exact abs_sub_round t
      rcases eq_or_ne (t - (m : ℝ)) 0 with hsz | hsnz
      · have ht : t = (m : ℝ) := by linarith
        have hyΛ : y ∈ Λ.toSubmodule := by
          have hx' : y = x - m • vk := by
            rw [← hyz', ht]
            simp only [Int.cast_smul_eq_zsmul]
            abel
          rw [hx']
          exact Submodule.sub_mem _ hxΛ (zsmul_mem hvkΛ m)
        have hyL : y ∈ L := (hv.inter y hyΛ).mp hyW
        have hmem' : m • vk ∈ ℤ ∙ vk := Submodule.mem_span_singleton.mpr ⟨m, rfl⟩
        rw [hL']
        refine Submodule.mem_sup.mpr ⟨y, hyL, m • vk, hmem', ?_⟩
        rw [← hyz', ht]
        simp only [Int.cast_smul_eq_zsmul]
      · exfalso
        have hmemΛ : y + (t - (m : ℝ)) • vk ∈ Λ.toSubmodule := by
          have h1 : y + (t - (m : ℝ)) • vk = x - m • vk := by
            rw [sub_smul, ← Int.cast_smul_eq_zsmul ℝ m vk, ← hyz']
            abel
          rw [h1]
          exact Submodule.sub_mem _ hxΛ (zsmul_mem hvkΛ m)
        have hmemW : y + (t - (m : ℝ)) • vk ∉ W := by
          intro h
          have h1 : (t - (m : ℝ)) • vk ∈ W := by
            have h1' : (t - (m : ℝ)) • vk = (y + (t - (m : ℝ)) • vk) - y := by abel
            rw [h1']; exact Submodule.sub_mem _ h hyW
          have h2 : vk ∈ W := by
            have h3 := Submodule.smul_mem W (t - (m : ℝ))⁻¹ h1
            rwa [smul_smul, inv_mul_cancel₀ hsnz, one_smul] at h3
          exact hvkW h2
        have h1 := hvkmin _ hmemΛ hmemW
        have h2 : eucDist (y + (t - (m : ℝ)) • vk) W ≤
            |t - (m : ℝ)| * eucDist vk W := by
          rw [show y + (t - (m : ℝ)) • vk = (t - (m : ℝ)) • vk + y from by abel,
            eucDist_add_mem _ W hyW]
          exact eucDist_smul_le _ _ _
        have h3 : |t - (m : ℝ)| * eucDist vk W ≤ (1 / 2) * eucDist vk W :=
          mul_le_mul_of_nonneg_right hsabs (eucDist_nonneg _ _)
        have hpos : 0 < eucDist vk W := eucDist_pos_iff.mpr hvkW
        linarith
    · intro hxL'
      rw [hL'] at hxL'
      rw [hW']
      have hle : L ⊔ ℤ ∙ vk ≤ (W ⊔ ℝ ∙ vk).restrictScalars ℤ := by
        refine sup_le ?_ ?_
        · intro y hy
          exact Submodule.mem_sup.mpr ⟨y, hLW y hy, 0, zero_mem _, by simp⟩
        · intro y hy
          rw [Submodule.mem_span_singleton] at hy
          obtain ⟨m, rfl⟩ := hy
          refine Submodule.mem_sup.mpr ⟨0, zero_mem _, (m : ℝ) • vk, ?_, ?_⟩
          · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton vk))
          · rw [Int.cast_smul_eq_zsmul ℝ m vk]; simp
      exact hle hxL'
  have hround : ∀ w ∈ Submodule.span ℝ (Set.range v'), ∃ l ∈ Submodule.span ℤ (Set.range v'),
      eucNorm (w - l) ≤ ∑ i : Fin (k + 1), eucNorm (v' i) / 2 := by
    intro w hw
    rw [hW'] at hw
    obtain ⟨y, hyW, z, hz, hyz⟩ := Submodule.mem_sup.mp hw
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz
    obtain ⟨l, hlL, hlw⟩ := hv.round y hyW
    refine ⟨l + (round t : ℤ) • vk, ?_, ?_⟩
    · rw [hL']
      exact Submodule.mem_sup.mpr ⟨l, hlL, (round t : ℤ) • vk,
        Submodule.mem_span_singleton.mpr ⟨_, rfl⟩, rfl⟩
    · have hsub : y + t • vk - (l + (round t : ℤ) • vk) =
          (y - l) + (t - (round t : ℝ)) • vk := by
        simp only [Int.cast_smul_eq_zsmul, sub_smul]; abel
      rw [← hyz, hsub]
      calc eucNorm ((y - l) + (t - (round t : ℝ)) • vk)
          ≤ eucNorm (y - l) + eucNorm ((t - (round t : ℝ)) • vk) := eucNorm_add_le _ _
        _ = eucNorm (y - l) + |t - (round t : ℝ)| * eucNorm vk := by rw [eucNorm_smul]
        _ ≤ C + (1 / 2) * eucNorm vk := by
            have h1 : |t - (round t : ℝ)| ≤ 1 / 2 := abs_sub_round t
            have h2 := mul_le_mul_of_nonneg_right h1 (eucNorm_nonneg' vk)
            linarith
        _ = ∑ i : Fin (k + 1), eucNorm (v' i) / 2 := by
            rw [Fin.sum_univ_castSucc]
            simp only [hv'cast, hv'last, ← hCdef]
            ring
  have hbound : ∀ i : Fin (k + 1), ∀ h : i.val < n,
      eucNorm (v' i) ≤ (3 / 2 : ℝ) ^ (i : ℕ) * Λ.successiveMin ⟨i.val, h⟩ := by
    intro i h
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | hlast
    · rw [hv'cast]
      exact hv.bound j h
    · subst hlast
      rw [hv'last]
      simp only [Fin.val_last]
      have hd : eucDist vk W ≤ Λ.successiveMin ⟨k, hk⟩ := by
        rw [successiveMin_eq_sInf]
        refine le_csInf (successiveMinSet_nonempty Λ ⟨k, hk⟩) ?_
        rintro lam ⟨vv, hvvΛ, hvvli, hvvle⟩
        have hex : ∃ j : Fin (k + 1), vv j ∉ W := by
          by_contra hcon
          simp only [not_exists, not_not] at hcon
          have hle : Submodule.span ℝ (Set.range vv) ≤ W :=
            Submodule.span_le.mpr (Set.range_subset_iff.mpr hcon)
          have h1 : Module.finrank ℝ ↥(Submodule.span ℝ (Set.range vv)) = k + 1 := by
            rw [finrank_span_eq_card hvvli]; simp
          have h3 := Submodule.finrank_mono hle
          rw [h1, hWfr] at h3
          omega
        obtain ⟨j, hj⟩ := hex
        calc eucDist vk W ≤ eucDist (vv j) W := hvkmin _ (hvvΛ j) hj
          _ ≤ eucNorm (vv j) := by
              have h5 := eucDist_le (x := vv j) (W := W) (zero_mem W)
              simpa using h5
          _ ≤ lam := hvvle j
      have hC : C ≤ ((3 / 2 : ℝ) ^ k - 1) * Λ.successiveMin ⟨k, hk⟩ := by
        rw [hCdef]
        have hterm : ∀ i : Fin k, eucNorm (v i) / 2 ≤
            (3 / 2 : ℝ) ^ (i : ℕ) * Λ.successiveMin ⟨k, hk⟩ / 2 := by
          intro i
          have h1 : eucNorm (v i) ≤ (3 / 2 : ℝ) ^ (i : ℕ) *
              Λ.successiveMin ⟨i.val, lt_trans i.isLt hk⟩ := hv.bound i (lt_trans i.isLt hk)
          have h2 : Λ.successiveMin ⟨i.val, lt_trans i.isLt hk⟩ ≤ Λ.successiveMin ⟨k, hk⟩ :=
            successiveMin_mono Λ (by rw [Fin.le_def]; exact le_of_lt i.isLt)
          have h3 : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ (i : ℕ) := by positivity
          have h4 : (3 / 2 : ℝ) ^ (i : ℕ) * Λ.successiveMin ⟨i.val, lt_trans i.isLt hk⟩ ≤
              (3 / 2 : ℝ) ^ (i : ℕ) * Λ.successiveMin ⟨k, hk⟩ :=
            mul_le_mul_of_nonneg_left h2 h3
          linarith
        calc ∑ i : Fin k, eucNorm (v i) / 2
            ≤ ∑ i : Fin k, (3 / 2 : ℝ) ^ (i : ℕ) * Λ.successiveMin ⟨k, hk⟩ / 2 :=
              Finset.sum_le_sum fun i _ => hterm i
          _ = ((3 / 2 : ℝ) ^ k - 1) * Λ.successiveMin ⟨k, hk⟩ := by
              rw [Fin.sum_univ_eq_sum_range (fun j => (3 / 2 : ℝ) ^ j *
                Λ.successiveMin ⟨k, hk⟩ / 2) k]
              have hstep : ∀ j, (3 / 2 : ℝ) ^ j * Λ.successiveMin ⟨k, hk⟩ / 2 =
                  (3 / 2 : ℝ) ^ j * (Λ.successiveMin ⟨k, hk⟩ / 2) := fun j => by ring
              simp only [hstep, ← Finset.sum_mul]
              rw [geom_sum_eq (by norm_num : (3 / 2 : ℝ) ≠ 1)]
              field_simp
              ring
      have hfin : eucNorm vk ≤ Λ.successiveMin ⟨k, hk⟩ + ((3 / 2 : ℝ) ^ k - 1) *
          Λ.successiveMin ⟨k, hk⟩ := by linarith
      have heq : Λ.successiveMin ⟨k, hk⟩ + ((3 / 2 : ℝ) ^ k - 1) *
          Λ.successiveMin ⟨k, hk⟩ = (3 / 2 : ℝ) ^ k * Λ.successiveMin ⟨k, hk⟩ := by ring
      linarith [heq ▸ hfin]
  exact ⟨v', hmem, hindep, hinter, hround, hbound⟩


/-! ## The greedy family for every `k ≤ n`, and Cassels' lemma -/

theorem exists_greedyPred (Λ : Lattice n) :
    ∀ (k : ℕ), k ≤ n → ∃ v : Fin k → Space n, GreedyPred Λ k v := by
  intro k
  induction k with
  | zero => intro _; exact ⟨Fin.elim0, greedyPred_zero Λ⟩
  | succ k ih =>
      intro hk
      obtain ⟨v, hv⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨v', hv'⟩ := greedyPred_succ Λ hv (Nat.lt_of_succ_le hk)
      exact ⟨v', hv'⟩

/-- **Cassels' Lemma 8**, with the explicit constant `(3/2)^i`.  Every lattice `Λ ⊆ ℝⁿ` has a
`ℤ`-basis `v₀, …, v_{n-1}` with `|v_i| ≤ (3/2)^i λ_{i+1}`. -/
theorem exists_cassels_basis (Λ : Lattice n) :
    ∃ b : Basis (Fin n) ℝ (Space n), Λ.toSubmodule = Submodule.span ℤ (Set.range b) ∧
      ∀ i : Fin n, eucNorm (b i) ≤ (3 / 2 : ℝ) ^ (i : ℕ) * Λ.successiveMin i := by
  classical
  obtain ⟨v, hv⟩ := exists_greedyPred Λ n le_rfl
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ := by
    have hfr : Module.finrank ℝ ↥(Submodule.span ℝ (Set.range v)) = n := by
      rw [finrank_span_eq_card hv.indep]
      simp
    have h2 : Module.finrank ℝ (Space n) = n := by
      rw [Module.finrank_fintype_fun_eq_card]; simp
    exact Submodule.eq_top_of_finrank_eq (by rw [hfr, h2])
  have hle : Submodule.span ℤ (Set.range v) ≤ Λ.toSubmodule :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hv.mem)
  have hmem : ∀ x : Space n, x ∈ Λ.toSubmodule ↔ x ∈ Submodule.span ℤ (Set.range v) := by
    intro x
    refine ⟨fun hx => (hv.inter x hx).mp ?_, fun hx => hle hx⟩
    rw [hspan]
    exact Submodule.mem_top
  have hb : (⇑(Basis.mk hv.indep hspan.ge) : Fin n → Space n) = v := Basis.coe_mk _ _
  refine ⟨Basis.mk hv.indep hspan.ge, ?_, ?_⟩
  · have hspan' : Submodule.span ℤ (Set.range (⇑(Basis.mk hv.indep hspan.ge) : Fin n → Space n))
        = Submodule.span ℤ (Set.range v) := by rw [hb]
    rw [hspan']
    exact SetLike.ext hmem
  · intro i
    rw [hb]
    exact hv.bound i i.isLt

/-- **Cassels' Lemma 8** in the relaxed form needed by Barroero--Widmer: the constant depends
only on the index `i` (here `C i = (3/2)^i`), uniformly in the dimension. -/
theorem exists_cassels_basis_relaxed (Λ : Lattice n) :
    ∃ C : ℕ → ℝ, (∀ i, 0 < C i) ∧ ∃ b : Basis (Fin n) ℝ (Space n),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) ∧
      ∀ i : Fin n, eucNorm (b i) ≤ C (i : ℕ) * Λ.successiveMin i := by
  obtain ⟨b, hb, hlen⟩ := exists_cassels_basis Λ
  refine ⟨fun i => (3 / 2 : ℝ) ^ i, fun i => by positivity, b, hb, fun i => ?_⟩
  exact hlen i

end

end CountingOMinimal
