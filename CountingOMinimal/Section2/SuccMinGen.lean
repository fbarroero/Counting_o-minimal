/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Successive minima with respect to a convex body, on TauCeti's architecture

This file is direction 1 of the §2 consolidation: the port of
`TauCeti/SuccessiveMinima.lean` to `Space n = Fin n → ℝ`, for an arbitrary convex body
`K : Set (Space n)` with `0` in its interior, together with the bridge to the paper-interface
`Lattice.successiveMin` (the ball case).

`Lattice.successiveMinGen Λ K i` is the `i`-th successive minimum of `Λ` measured by the gauge of
`K`: the infimum of the `t` for which `t • K` contains `i + 1` `ℝ`-linearly independent vectors of
`Λ`, equivalently the infimum of the `lam` for which `i + 1` independent vectors of `Λ` have
`gauge K (v k) ≤ lam`.

Nothing here is proved by `sorry`; every item reports `#print axioms` `⊆ [propext,
Classical.choice, Quot.sound]` at the end of the file.
-/
import Mathlib
import CountingOMinimal.Basic
import CountingOMinimal.Section2.AdaptedBasis
import CountingOMinimal.Section2.BallVolume

noncomputable section

set_option maxHeartbeats 800000

open MeasureTheory Set Function Module
open scoped Pointwise Topology ENNReal

open CountingOMinimal.BallVolume

namespace CountingOMinimal

variable {n : ℕ}

/-! ## Gauge bookkeeping

Mathlib's gauge API (`Mathlib/Analysis/Convex/Gauge.lean`) already contains everything TauCeti's
`Analysis/Convex/Gauge/Basic.lean` adds except the translations between the gauge and the dilates
`t • K` that TauCeti states for a `ConvexBody`.  We restate the ones we need for a convex set `K`
containing `0` (and, for positivity, bounded): they follow from `setOfPred_gauge_lt_eq`,
`setOfPred_gauge_le_eq` and `gauge_pos`.  The non-strict form `gauge K v ≤ t → v ∈ t • K` needs `K`
closed, which TauCeti gets from its `ConvexBody` bundle; here it is never needed, because the gap
lemma is applied with a strict inequality.
-/

/-- The gauge of a set containing `0` in its interior is absorbent. -/
theorem absorbent_of_zero_mem_interior {K : Set (Space n)} (hK : (0 : Space n) ∈ interior K) :
    Absorbent ℝ K :=
  absorbent_nhds_zero (mem_interior_iff_mem_nhds.1 hK)

/-- **The strict gauge sublevel is the dilate.**  For a convex `K` containing `0` and any `t > 0`,
`gauge K v < t` gives `v ∈ t • K`. -/
theorem mem_smul_of_gauge_lt {K : Set (Space n)} (hK : Convex ℝ K) (h0K : (0 : Space n) ∈ K)
    (habs : Absorbent ℝ K) {t : ℝ} (ht : 0 < t) {v : Space n} (hv : gauge K v < t) :
    v ∈ t • K := by
  have hv' : v ∈ {x : Space n | gauge K x < t} := hv
  rw [setOfPred_gauge_lt_eq habs t] at hv'
  obtain ⟨r, hv'⟩ := Set.mem_iUnion.1 hv'
  obtain ⟨hr, hv'⟩ := Set.mem_iUnion.1 hv'
  obtain ⟨hr0, hrt⟩ := hr
  obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.1 hv'
  refine Set.mem_smul_set.2 ⟨(r / t) • y, hK.smul_mem_of_zero_mem h0K hy ?_, ?_⟩
  · exact ⟨by positivity, (div_le_one ht).2 hrt.le⟩
  · rw [smul_smul, mul_div_cancel₀ r ht.ne']
/-- **The gauge is positive off `0`** for a bounded convex set with `0` in its interior. -/
theorem gauge_pos_of_ne {K : Set (Space n)} (hK0 : (0 : Space n) ∈ interior K)
    (hKb : Bornology.IsBounded K) {v : Space n} (hv : v ≠ 0) : 0 < gauge K v := by
  have hb : Bornology.IsVonNBounded ℝ K := NormedSpace.isVonNBounded_iff ℝ |>.2 hKb
  exact (gauge_pos (absorbent_nhds_zero (mem_interior_iff_mem_nhds.1 hK0)) hb).2 hv

/-- The gauge vanishes only at `0` for a bounded convex set with `0` in its interior. -/
theorem gauge_eq_zero_iff {K : Set (Space n)} (hK0 : (0 : Space n) ∈ interior K)
    (hKb : Bornology.IsBounded K) {v : Space n} : gauge K v = 0 ↔ v = 0 := by
  have hb : Bornology.IsVonNBounded ℝ K := NormedSpace.isVonNBounded_iff ℝ |>.2 hKb
  exact gauge_eq_zero (absorbent_nhds_zero (mem_interior_iff_mem_nhds.1 hK0)) hb


/-! ## The successive minima with respect to a convex body

`Lattice.successiveMinGen Λ K i` is TauCeti's `ZLattice.successiveMin L K i`: the infimum of the
`lam` for which `i + 1` `ℝ`-independent vectors of `Λ` have `gauge K (v k) ≤ lam`.  It is indexed by
`Fin n` like the paper-interface `Lattice.successiveMin` (`λ_{i+1} = successiveMin Λ i`), so that
the two can be compared at the same index. -/

namespace Lattice

variable {Λ : Lattice n} {K : Set (Space n)}

/-- The set whose infimum is the `i`-th successive minimum of `Λ` with respect to `K`. -/
def successiveMinGenSet (Λ : Lattice n) (K : Set (Space n)) (i : Fin n) : Set ℝ :=
  {lam : ℝ | ∃ v : Fin (i.val + 1) → Space n,
    (∀ k, v k ∈ Λ.toSubmodule) ∧ LinearIndependent ℝ v ∧ ∀ k, gauge K (v k) ≤ lam}

/-- **The `i`-th successive minimum** of the lattice `Λ` with respect to the body `K`
(TauCeti's `ZLattice.successiveMin`): the least `t` for which `i + 1` `ℝ`-linearly independent
vectors of `Λ` have gauge at most `t`.  For `K` a convex body with `0` in its interior the infimum
is attained and positive (`successiveMinGen_pos`). -/
noncomputable def successiveMinGen (Λ : Lattice n) (K : Set (Space n)) (i : Fin n) : ℝ :=
  sInf (successiveMinGenSet Λ K i)

theorem successiveMinGen_eq_sInf (Λ : Lattice n) (K : Set (Space n)) (i : Fin n) :
    successiveMinGen Λ K i = sInf (successiveMinGenSet Λ K i) := rfl

/-- Every element of `successiveMinGenSet Λ K i` is non-negative: gauges are non-negative. -/
theorem successiveMinGenSet_nonneg (Λ : Lattice n) (K : Set (Space n)) (i : Fin n)
    {lam : ℝ} (hlam : lam ∈ successiveMinGenSet Λ K i) : 0 ≤ lam := by
  obtain ⟨v, -, -, hv⟩ := hlam
  exact (gauge_nonneg _).trans (hv ⟨0, Nat.succ_pos _⟩)

/-- `0` bounds `successiveMinGenSet Λ K i` below. -/
theorem successiveMinGenSet_bddBelow (Λ : Lattice n) (K : Set (Space n)) (i : Fin n) :
    BddBelow (successiveMinGenSet Λ K i) :=
  ⟨0, fun _ hx => successiveMinGenSet_nonneg Λ K i hx⟩

/-- The set defining `successiveMinGen` is non-empty when `0` lies in the interior of `K`: `Λ` has
full rank, so it contains `i + 1` independent vectors (the `eucNorm`-based
`successiveMinSet_nonempty`), and their gauges are bounded by `(∑ ‖v k‖ + 1) / ρ`, where `ρ` is the
radius of a ball around `0` contained in `K`. -/
theorem successiveMinGenSet_nonempty (Λ : Lattice n) {K : Set (Space n)}
    (hK0 : (0 : Space n) ∈ interior K) (i : Fin n) :
    (successiveMinGenSet Λ K i).Nonempty := by
  obtain ⟨lam₀, v, hvL, hli, -⟩ := successiveMinSet_nonempty Λ i
  obtain ⟨ρ, hρ, hρK⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hK0)
  refine ⟨(∑ k, ‖v k‖ + 1) / ρ, v, hvL, hli, fun k => ?_⟩
  have h1 : ρ * gauge K (v k) ≤ ‖v k‖ := mul_gauge_le_norm hρK
  have h2 : gauge K (v k) ≤ ‖v k‖ / ρ := by
    rw [le_div_iff₀ hρ, mul_comm]
    exact h1
  have h3 : ‖v k‖ ≤ ∑ j, ‖v j‖ :=
    Finset.single_le_sum (f := fun j => ‖v j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
  calc gauge K (v k) ≤ ‖v k‖ / ρ := h2
    _ ≤ (∑ j, ‖v j‖ + 1) / ρ := by
        gcongr
        linarith

/-- `λ_i ≥ 0` with respect to any body. -/
theorem successiveMinGen_nonneg (Λ : Lattice n) (K : Set (Space n)) (i : Fin n) :
    0 ≤ successiveMinGen Λ K i :=
  Real.sInf_nonneg fun _ hx => successiveMinGenSet_nonneg Λ K i hx

/-- **A bounding family bounds the minimum.**  If `i + 1` independent lattice vectors have gauge at
most `t`, then the `i`-th successive minimum is at most `t`. -/
theorem successiveMinGen_le (Λ : Lattice n) (K : Set (Space n)) (i : Fin n) {t : ℝ}
    {v : Fin (i.val + 1) → Space n} (hvL : ∀ k, v k ∈ Λ.toSubmodule)
    (hli : LinearIndependent ℝ v) (hg : ∀ k, gauge K (v k) ≤ t) :
    successiveMinGen Λ K i ≤ t :=
  csInf_le (successiveMinGenSet_bddBelow Λ K i) ⟨v, hvL, hli, hg⟩

/-- The defining sets decrease with the index: an `(i+1)`-tuple is an initial segment of a
`(j+1)`-tuple for `i ≤ j`. -/
theorem successiveMinGenSet_mono (Λ : Lattice n) (K : Set (Space n)) {i j : Fin n}
    (hij : i ≤ j) : successiveMinGenSet Λ K j ⊆ successiveMinGenSet Λ K i := by
  rintro lam ⟨v, hv, hli, hb⟩
  refine ⟨fun k => v ⟨k.val, by omega⟩, fun k => hv _, ?_, fun k => hb _⟩
  exact hli.comp _ fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)

/-- `λ_1 ≤ λ_2 ≤ ⋯ ≤ λ_n` with respect to any body. -/
theorem successiveMinGen_mono (Λ : Lattice n) {K : Set (Space n)} (hK0 : (0 : Space n) ∈ interior K)
    {i j : Fin n} (hij : i ≤ j) : successiveMinGen Λ K i ≤ successiveMinGen Λ K j := by
  rw [successiveMinGen_eq_sInf, successiveMinGen_eq_sInf]
  exact le_csInf (successiveMinGenSet_nonempty Λ hK0 j)
    fun b hb => csInf_le (successiveMinGenSet_bddBelow Λ K i)
      (successiveMinGenSet_mono Λ K hij hb)

/-! ## Finiteness, least gauge, and attainment -/

/-- **Gauge sublevels of a lattice are finite.**  For a lattice `Λ`, a bounded body `K` and any `r`,
only finitely many vectors of `Λ` have gauge at most `r`: they lie in the closure of the bounded
dilate `(max r 0 + 1) • K`, and a closed discrete subgroup meets a bounded set in a finite set. -/
theorem finite_setOf_gauge_le (Λ : Lattice n) {K : Set (Space n)} (hK : Convex ℝ K)
    (hK0 : (0 : Space n) ∈ interior K) (hKb : Bornology.IsBounded K) (r : ℝ) :
    {x : Space n | x ∈ Λ.toSubmodule ∧ gauge K x ≤ r}.Finite := by
  have hdisc : IsDiscrete (Λ.toSubmodule : Set (Space n)) :=
    isDiscrete_iff_discreteTopology.mpr (inferInstance : DiscreteTopology Λ.toSubmodule)
  have hclosed : IsClosed (Λ.toSubmodule : Set (Space n)) := by
    have : DiscreteTopology Λ.toSubmodule.toAddSubgroup := Λ.discrete
    rw [← Submodule.coe_toAddSubgroup]
    exact AddSubgroup.isClosed_of_discreteTopology
  have hbdd : Bornology.IsBounded (closure ((max r 0 + 1) • K)) :=
    (hKb.smul₀ (max r 0 + 1)).closure
  refine (Metric.finite_isBounded_inter_isClosed hdisc hbdd hclosed).subset fun x hx => ⟨?_, hx.1⟩
  have habs := absorbent_of_zero_mem_interior hK0
  have hmem : x ∈ ⋂ (ρ : ℝ) (_ : max r 0 < ρ), ρ • K := by
    rw [← setOfPred_gauge_le_eq hK (interior_subset hK0) habs (le_max_right r 0)]
    exact hx.2.trans (le_max_left r 0)
  exact subset_closure (Set.mem_iInter.1 (Set.mem_iInter.1 hmem _) (lt_add_one _))

/-- **Outside a proper subspace, a lattice has a vector of least gauge.** -/
theorem exists_mem_notMem_forall_gauge_le (Λ : Lattice n) {K : Set (Space n)} (hK : Convex ℝ K)
    (hK0 : (0 : Space n) ∈ interior K) (hKb : Bornology.IsBounded K)
    {V : Submodule ℝ (Space n)} (hV : V ≠ ⊤) :
    ∃ w ∈ Λ.toSubmodule, w ∉ V ∧
      ∀ y ∈ Λ.toSubmodule, y ∉ V → gauge K w ≤ gauge K y := by
  obtain ⟨y₀, hy₀L, hy₀V⟩ : ∃ y : Space n, y ∈ Λ.toSubmodule ∧ y ∉ V := by
    by_contra h
    push Not at h
    exact hV (eq_top_iff.2 (by rw [← Λ.span_top]; exact Submodule.span_le.2 h))
  set c : ℝ := gauge K y₀ with hc
  set S : Set (Space n) := {y | y ∈ Λ.toSubmodule ∧ y ∉ V ∧ gauge K y ≤ c} with hS
  have hSfin : S.Finite :=
    (finite_setOf_gauge_le Λ hK hK0 hKb c).subset fun y hy => ⟨hy.1, hy.2.2⟩
  obtain ⟨w, hw, hwmin⟩ :=
    Set.exists_min_image S (fun y => gauge K y) hSfin ⟨y₀, hy₀L, hy₀V, le_rfl⟩
  refine ⟨w, hw.1, hw.2.1, fun y hyL hyV => ?_⟩
  rcases le_total (gauge K y) c with h | h
  · exact hwmin y ⟨hyL, hyV, h⟩
  · exact hw.2.2.trans h

/-- If `w` has least gauge among the lattice vectors outside the span of `a`, and `m + 1`
independent lattice vectors have gauge at most that of `w`, then the gauge of `w` is the `m`-th
successive minimum. -/
private theorem gauge_eq_successiveMinGen_of_forall_le (Λ : Lattice n) {K : Set (Space n)}
    (hK0 : (0 : Space n) ∈ interior K) {m : ℕ} (hm : m < n) {a : Fin m → Space n} {w : Space n}
    (hwmin : ∀ y ∈ Λ.toSubmodule, y ∉ Submodule.span ℝ (Set.range a) → gauge K w ≤ gauge K y)
    {v : Fin (m + 1) → Space n} (hv : LinearIndependent ℝ v)
    (hvL : ∀ j, v j ∈ Λ.toSubmodule) (hvw : ∀ j, gauge K (v j) ≤ gauge K w) :
    gauge K w = successiveMinGen Λ K ⟨m, hm⟩ := by
  refine le_antisymm ?_ (successiveMinGen_le Λ K ⟨m, hm⟩ hvL hv hvw)
  rw [successiveMinGen_eq_sInf]
  refine le_csInf (successiveMinGenSet_nonempty Λ hK0 ⟨m, hm⟩) ?_
  rintro t ⟨u, huL, hui, hut⟩
  obtain ⟨j, hj⟩ : ∃ j, u j ∉ Submodule.span ℝ (Set.range a) := by
    by_contra h
    push Not at h
    have hle : Submodule.span ℝ (Set.range u) ≤ Submodule.span ℝ (Set.range a) :=
      Submodule.span_le.2 (Set.range_subset_iff.2 h)
    have h1 : finrank ℝ (Submodule.span ℝ (Set.range u)) = m + 1 := by
      simpa only [Fintype.card_fin] using finrank_span_eq_card hui
    have h2 : finrank ℝ (Submodule.span ℝ (Set.range a)) ≤ m := by
      simpa only [Set.finrank, Fintype.card_fin] using finrank_range_le_card (R := ℝ) a
    have h3 := Submodule.finrank_mono hle
    omega
  exact (hwmin _ (huL j) hj).trans (hut j)

set_option maxHeartbeats 2000000 in
/-- **The greedy construction of vectors attaining the successive minima.**  Each new vector has
least gauge among the lattice vectors outside the span of the previous ones; its gauge is the next
successive minimum, and it is no larger than the gauge of any vector outside the span. -/
private theorem exists_linearIndependent_gauge_eq_successiveMinGen_aux (Λ : Lattice n)
    {K : Set (Space n)} (hK : Convex ℝ K) (hK0 : (0 : Space n) ∈ interior K)
    (hKb : Bornology.IsBounded K) :
    ∀ (m : ℕ) (hm : m ≤ n), ∃ a : Fin m → Space n, LinearIndependent ℝ a ∧
      (∀ j : Fin m, a j ∈ Λ.toSubmodule ∧
        gauge K (a j) = successiveMinGen Λ K ⟨j.val, j.isLt.trans_le hm⟩) ∧
      ∀ y ∈ Λ.toSubmodule, y ∉ Submodule.span ℝ (Set.range a) → ∀ j : Fin m,
        gauge K (a j) ≤ gauge K y := by
  intro m
  induction m with
  | zero =>
    intro hm
    exact ⟨Fin.elim0, linearIndependent_empty_type, fun j => j.elim0, fun y _ _ j => j.elim0⟩
  | succ m ih =>
    intro hm
    obtain ⟨a, ha, haL, hamin⟩ := ih (by omega)
    have hspan : Submodule.span ℝ (Set.range a) ≠ ⊤ := by
      intro h
      have h1 : finrank ℝ (Submodule.span ℝ (Set.range a)) = n := by
        rw [h, finrank_top]
        simp
      have h2 : finrank ℝ (Submodule.span ℝ (Set.range a)) ≤ m := by
        simpa only [Set.finrank, Fintype.card_fin] using finrank_range_le_card (R := ℝ) a
      omega
    obtain ⟨w, hwL, hwV, hwmin⟩ := exists_mem_notMem_forall_gauge_le Λ hK hK0 hKb hspan
    have hsnoc : LinearIndependent ℝ (Fin.snoc a w) := ha.finSnoc hwV
    have hsnocL : ∀ j : Fin (m + 1), (Fin.snoc a w : Fin (m + 1) → Space n) j ∈ Λ.toSubmodule :=
      fun j => Fin.lastCases (by simpa using hwL) (fun k => by simpa using (haL k).1) j
    have hsnocN : ∀ j : Fin (m + 1),
        gauge K ((Fin.snoc a w : Fin (m + 1) → Space n) j) ≤ gauge K w :=
      fun j => Fin.lastCases (by simp) (fun k => by simpa using hamin w hwL hwV k) j
    have hweq : gauge K w = successiveMinGen Λ K ⟨m, by omega⟩ :=
      gauge_eq_successiveMinGen_of_forall_le Λ hK0 (m := m) (by omega) hwmin hsnoc hsnocL hsnocN
    refine ⟨Fin.snoc a w, hsnoc, fun j => ⟨hsnocL j, ?_⟩, ?_⟩
    · induction j using Fin.lastCases with
      | last => simpa using hweq
      | cast k => simpa using (haL k).2
    · intro y hyL hy j
      have hyS : y ∉ Submodule.span ℝ (Set.range a) := fun h =>
        hy (Submodule.span_mono
          (by rintro _ ⟨k, rfl⟩; exact ⟨Fin.castSucc k, by simp⟩) h)
      induction j using Fin.lastCases with
      | last => simpa using hwmin y hyL hyS
      | cast k => simpa using hamin y hyL hyS k

/-- **The successive minima are attained simultaneously.**  There are `ℝ`-linearly independent
lattice vectors `a i` with `gauge K (a i) = successiveMinGen Λ K i` for every `i`.  They need not
form a `ℤ`-basis of `Λ`. -/
theorem exists_linearIndependent_gauge_eq_successiveMinGen (Λ : Lattice n) {K : Set (Space n)}
    (hK : Convex ℝ K) (hK0 : (0 : Space n) ∈ interior K) (hKb : Bornology.IsBounded K) :
    ∃ a : Fin n → Space n, LinearIndependent ℝ a ∧
      ∀ i, a i ∈ Λ.toSubmodule ∧ gauge K (a i) = successiveMinGen Λ K i := by
  obtain ⟨a, ha, haL, -⟩ :=
    exists_linearIndependent_gauge_eq_successiveMinGen_aux Λ hK hK0 hKb n le_rfl
  exact ⟨a, ha, haL⟩

/-- **The successive minima are positive** for a bounded body with `0` in its interior. -/
theorem successiveMinGen_pos (Λ : Lattice n) {K : Set (Space n)}
    (hK : Convex ℝ K) (hK0 : (0 : Space n) ∈ interior K) (hKb : Bornology.IsBounded K)
    (i : Fin n) : 0 < successiveMinGen Λ K i := by
  obtain ⟨a, ha, haL⟩ := exists_linearIndependent_gauge_eq_successiveMinGen Λ hK hK0 hKb
  rw [← (haL i).2]
  exact gauge_pos_of_ne hK0 hKb (ha.ne_zero i)


/-! ## The gap property -/

set_option maxHeartbeats 2000000 in
/-- **Lattice vectors below a minimum lie in the flag.**  Let `a` be independent lattice vectors
with `gauge K (a i) ≤ successiveMinGen Λ K i`.  Then every vector of `Λ` of gauge below the `j`-th
minimum lies in `span ℝ (a '' Iio j)`.

This is the hypothesis `gauge K v < g j → v ∈ span (a '' Iio j)` of Davenport's folding argument
(`prod_mul_volumeReal_interior_le_two_pow_mul_covol` in `MinkowskiGeneralBody`): if `t = gauge K v`
is below the `j`-th minimum, let `m ≤ j` be the least index with `t < λ_m`; then `a 0, …, a (m-1)`
and `v` are `m + 1` independent lattice vectors of gauge at most `t`, so `λ_m ≤ t`. -/
theorem mem_span_image_Iio_of_gauge_lt_successiveMinGen (Λ : Lattice n) {K : Set (Space n)}
    {a : Fin n → Space n} (ha : LinearIndependent ℝ a) (haL : ∀ i, a i ∈ Λ.toSubmodule)
    (hag : ∀ i, gauge K (a i) ≤ successiveMinGen Λ K i) {j : Fin n} {v : Space n}
    (hvL : v ∈ Λ.toSubmodule) (hv : gauge K v < successiveMinGen Λ K j) :
    v ∈ Submodule.span ℝ (a '' Set.Iio j) := by
  classical
  by_contra hvS
  have hex : ∃ k : ℕ, ∃ hk : k < n, gauge K v < successiveMinGen Λ K ⟨k, hk⟩ :=
    ⟨j.val, j.isLt, hv⟩
  obtain ⟨hmn, htm⟩ := Nat.find_spec hex
  have hmj : Nat.find hex ≤ j.val := Nat.find_min' hex ⟨j.isLt, hv⟩
  have hle : ∀ i : Fin (Nat.find hex), gauge K (a (Fin.castLE hmn.le i)) ≤ gauge K v := by
    intro i
    have h := Nat.find_min hex i.isLt
    push Not at h
    exact (hag _).trans (h _)
  have hsub : Set.range (fun i : Fin (Nat.find hex) => a (Fin.castLE hmn.le i)) ⊆
      a '' Set.Iio j := by
    rintro _ ⟨i, rfl⟩
    exact ⟨Fin.castLE hmn.le i, by simp only [Set.mem_Iio, Fin.lt_def, Fin.val_castLE]; omega,
      rfl⟩
  have hvS' : v ∉ Submodule.span ℝ
      (Set.range fun i : Fin (Nat.find hex) => a (Fin.castLE hmn.le i)) :=
    fun h => hvS (Submodule.span_mono hsub h)
  have hw : LinearIndependent ℝ
      (Fin.snoc (fun i : Fin (Nat.find hex) => a (Fin.castLE hmn.le i)) v) :=
    (ha.comp _ (Fin.castLE_injective _)).finSnoc hvS'
  have hwL : ∀ k : Fin (Nat.find hex + 1),
      (Fin.snoc (fun i : Fin (Nat.find hex) => a (Fin.castLE hmn.le i)) v :
        Fin (Nat.find hex + 1) → Space n) k ∈ Λ.toSubmodule :=
    fun k => Fin.lastCases (by simpa using hvL) (fun i => by simpa using haL _) k
  have hwN : ∀ k : Fin (Nat.find hex + 1),
      gauge K ((Fin.snoc (fun i : Fin (Nat.find hex) => a (Fin.castLE hmn.le i)) v :
        Fin (Nat.find hex + 1) → Space n) k) ≤ gauge K v :=
    fun k => Fin.lastCases (by simp) (fun i => by simpa using hle i) k
  exact absurd (successiveMinGen_le Λ K ⟨Nat.find hex, hmn⟩ hwL hw hwN) (not_le.2 htm)

/-- **The gap property, packaged with the attaining family.**  There is an `ℝ`-independent family
`a` of lattice vectors with `gauge K (a i) = successiveMinGen Λ K i` such that every lattice vector
of gauge below `λ_j` lies in `span ℝ (a '' Iio j)`. -/
theorem exists_linearIndependent_gauge_eq_successiveMinGen_gap (Λ : Lattice n) {K : Set (Space n)}
    (hK : Convex ℝ K) (hK0 : (0 : Space n) ∈ interior K) (hKb : Bornology.IsBounded K) :
    ∃ a : Fin n → Space n, LinearIndependent ℝ a ∧ (∀ i, a i ∈ Λ.toSubmodule) ∧
      (∀ i, gauge K (a i) = successiveMinGen Λ K i) ∧
      ∀ (j : Fin n) (v : Space n), v ∈ Λ.toSubmodule →
        gauge K v < successiveMinGen Λ K j → v ∈ Submodule.span ℝ (a '' Set.Iio j) := by
  obtain ⟨a, ha, haL⟩ := exists_linearIndependent_gauge_eq_successiveMinGen Λ hK hK0 hKb
  exact ⟨a, ha, fun i => (haL i).1, fun i => (haL i).2,
    fun j v hvL hv => mem_span_image_Iio_of_gauge_lt_successiveMinGen Λ ha (fun i => (haL i).1)
      (fun i => (haL i).2.le) hvL hv⟩

/-! ## Flags and bases -/

/-- **A real basis attaining the successive minima.**  There is a basis `b` of `ℝⁿ` over `ℝ` made of
lattice vectors with `gauge K (b i) = successiveMinGen Λ K i`, and every lattice vector of gauge
below the `i`-th minimum lies in the flag `b.flag i.castSucc`. -/
theorem exists_basis_gauge_eq_successiveMinGen (Λ : Lattice n) {K : Set (Space n)}
    (hK : Convex ℝ K) (hK0 : (0 : Space n) ∈ interior K) (hKb : Bornology.IsBounded K) :
    ∃ b : Basis (Fin n) ℝ (Space n), (∀ i, b i ∈ Λ.toSubmodule) ∧
      (∀ i, gauge K (b i) = successiveMinGen Λ K i) ∧
      ∀ (i : Fin n) (x : Space n), x ∈ Λ.toSubmodule →
        gauge K x < successiveMinGen Λ K i → x ∈ b.flag i.castSucc := by
  obtain ⟨a, ha, haL, hag, hgap⟩ := exists_linearIndependent_gauge_eq_successiveMinGen_gap Λ hK hK0 hKb
  have hb : ⇑(basisOfLinearIndependentOfCardEqFinrank' a ha (by simp)) = a :=
    coe_basisOfLinearIndependentOfCardEqFinrank' a ha _
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' a ha (by simp), fun i => ?_, fun i => ?_,
    fun i x hxL hx => ?_⟩
  · rw [hb]; exact haL i
  · rw [hb]; exact hag i
  · have hflag : (basisOfLinearIndependentOfCardEqFinrank' a ha (by simp)).flag i.castSucc =
        Submodule.span ℝ (a '' Set.Iio i) := by
      simp only [Basis.flag, hb, Fin.castSucc_lt_castSucc_iff, Set.Iio_def]
    rw [hflag]
    exact hgap i x hxL hx

/-- **A `ℤ`-basis of the lattice adapted to the minima** (Cassels, Ch. VIII, Lemma 2): a `ℤ`-basis
`b` of `Λ` such that every lattice vector of gauge below the `i`-th minimum lies in the real flag
`(b.ofZLatticeBasis ℝ Λ) '' Iio i`.  This is the hypothesis `hadapt` of
`prod_mul_volumeReal_interior_le_two_pow_mul_covol`. -/
theorem exists_basis_mem_flag_of_gauge_lt_successiveMinGen (Λ : Lattice n) {K : Set (Space n)}
    (hK : Convex ℝ K) (hK0 : (0 : Space n) ∈ interior K) (hKb : Bornology.IsBounded K) :
    ∃ b : Basis (Fin n) ℤ Λ.toSubmodule, ∀ (i : Fin n) (x : Space n), x ∈ Λ.toSubmodule →
      gauge K x < successiveMinGen Λ K i →
        x ∈ (b.ofZLatticeBasis ℝ Λ.toSubmodule).flag i.castSucc := by
  obtain ⟨e, heL, -, he⟩ := exists_basis_gauge_eq_successiveMinGen Λ hK hK0 hKb
  obtain ⟨b, hb⟩ := CountingOMinimal.AdaptedBasis.exists_basis_span_image_eq_flag e heL
  have hcoe : ⇑(b.ofZLatticeBasis ℝ Λ.toSubmodule) = fun j => ((b j : Λ.toSubmodule) : Space n) := by
    funext j
    simp
  refine ⟨b, fun i x hxL hx => ?_⟩
  have hflag : (b.ofZLatticeBasis ℝ Λ.toSubmodule).flag i.castSucc = e.flag i.castSucc := by
    rw [Basis.flag, hcoe, ← hb i.castSucc]
  rw [hflag]
  exact he i x hxL hx

/-- **Enlarging the lattice decreases the successive minima.** -/
theorem successiveMinGen_antitone_lattice {Λ M : Lattice n} (hΛM : Λ.toSubmodule ≤ M.toSubmodule)
    {K : Set (Space n)} (hK0 : (0 : Space n) ∈ interior K) (i : Fin n) :
    successiveMinGen M K i ≤ successiveMinGen Λ K i :=
  le_csInf (successiveMinGenSet_nonempty Λ hK0 i) fun t ht => by
    obtain ⟨v, hv, hli, hg⟩ := ht
    exact successiveMinGen_le M K i (fun k => hΛM (hv k)) hli hg

end Lattice

/-! ## The Euclidean unit ball: the bridge to the paper's `Lattice.successiveMin`

The general theory above becomes the paper's ball-case theory under `K = unitBall n`, because the
gauge of the closed Euclidean unit ball is `eucNorm`.  We also record the three body hypotheses for
the ball (`convex_unitBall`, `zero_mem_interior_unitBall`, `isBounded_unitBall`), since they are
what the general Minkowski theorems need in order to be applied to it.
-/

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

/-- The `WithLp` identification `Space n ≃ᵐ EuclideanSpace ℝ (Fin n)` is a homeomorphism. -/
theorem unitBall_eq_preimage (n : ℕ) :
    unitBall n = toE ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  ext x
  simp [unitBall, eucNorm_eq, Metric.mem_closedBall, dist_eq_norm]

/-- **The gauge of the Euclidean unit ball is `eucNorm`.** -/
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
  rw [← gauge_image_linearEquiv (toE (n := n)) (unitBall n) x, himg,
    gauge_closedBall (by norm_num : (0 : ℝ) ≤ 1), div_one, ← eucNorm_eq]

/-- The closed Euclidean unit ball is convex. -/
theorem convex_unitBall (n : ℕ) : Convex ℝ (unitBall n) := by
  rw [unitBall_eq_preimage]
  exact convex_closedBall _ _ |>.linear_preimage (toE (n := n)).toLinearMap

/-- The closed Euclidean unit ball is a neighbourhood of `0`. -/
theorem unitBall_mem_nhds_zero (n : ℕ) : unitBall n ∈ 𝓝 (0 : Space n) := by
  have hcont : Continuous (fun x : Space n => toE x) :=
    (LinearEquiv.toContinuousLinearEquiv (toE (n := n))).continuous
  have h : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ∈ 𝓝 (toE 0) := by
    simpa using Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) one_pos
  rw [unitBall_eq_preimage]
  exact hcont.continuousAt.preimage_mem_nhds h

/-- The interior of the closed Euclidean unit ball is the open ball. -/
theorem interior_unitBall (n : ℕ) : interior (unitBall n) = {x : Space n | eucNorm x < 1} := by
  rw [← setOfPred_gauge_lt_one_eq_interior (convex_unitBall n) (unitBall_mem_nhds_zero n)]
  ext x
  simp [gauge_unitBall]

/-- `0` is in the interior of the closed Euclidean unit ball. -/
theorem zero_mem_interior_unitBall (n : ℕ) : (0 : Space n) ∈ interior (unitBall n) := by
  rw [interior_unitBall]
  simp [eucNorm]

/-- The closed Euclidean unit ball is bounded. -/
theorem isBounded_unitBall (n : ℕ) : Bornology.IsBounded (unitBall n) :=
  (Metric.isBounded_closedBall (x := (0 : Space n)) (r := 1)).subset fun x hx => by
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_eucNorm x).trans hx

namespace Lattice

/-- **The ball bridge**: on the closed Euclidean unit ball, the general successive minima are the
paper-interface ones.  This is what lets a theorem about `successiveMinGen` discharge a statement
about `Lattice.successiveMin`. -/
theorem successiveMinGen_unitBall (Λ : Lattice n) (i : Fin n) :
    successiveMinGen Λ (unitBall n) i = Λ.successiveMin i := by
  rw [successiveMinGen_eq_sInf, CountingOMinimal.successiveMin_eq_sInf]
  congr 1
  ext lam
  simp only [successiveMinGenSet, successiveMinSet, gauge_unitBall]

/-- **The infimum defining the successive minimum is attained.**  The `i`-th successive minimum is
the least element of the set of `lam` for which `i + 1` independent lattice vectors have gauge at
most `lam`. -/
theorem successiveMinGen_isLeast (Λ : Lattice n) {K : Set (Space n)} (hK : Convex ℝ K)
    (hK0 : (0 : Space n) ∈ interior K) (hKb : Bornology.IsBounded K) (i : Fin n) :
    IsLeast (successiveMinGenSet Λ K i) (successiveMinGen Λ K i) := by
  obtain ⟨a, ha, haL⟩ := exists_linearIndependent_gauge_eq_successiveMinGen Λ hK hK0 hKb
  have hmem : successiveMinGen Λ K i ∈ successiveMinGenSet Λ K i := by
    refine ⟨fun k => a (Fin.castLE i.isLt k), fun k => (haL _).1, ?_, fun k => ?_⟩
    · exact ha.comp _ (Fin.castLE_injective _)
    · calc gauge K (a (Fin.castLE i.isLt k)) = successiveMinGen Λ K (Fin.castLE i.isLt k) :=
            (haL _).2
        _ ≤ successiveMinGen Λ K i :=
            successiveMinGen_mono Λ hK0 (Fin.le_def.2 (by simp only [Fin.val_castLE]; omega))
  exact ⟨hmem, fun t ht => csInf_le (successiveMinGenSet_bddBelow Λ K i) ht⟩

/-- **The successive minima as thresholds.**  The `i`-th successive minimum is at most `t` exactly
when `i + 1` independent lattice vectors have gauge at most `t` (no hypothesis on `t`). -/
theorem successiveMinGen_le_iff (Λ : Lattice n) {K : Set (Space n)} (hK : Convex ℝ K)
    (hK0 : (0 : Space n) ∈ interior K) (hKb : Bornology.IsBounded K) {i : Fin n} {t : ℝ} :
    successiveMinGen Λ K i ≤ t ↔ ∃ v : Fin (i.val + 1) → Space n,
      (∀ k, v k ∈ Λ.toSubmodule) ∧ LinearIndependent ℝ v ∧ ∀ k, gauge K (v k) ≤ t := by
  refine ⟨fun hle => ?_, fun ⟨v, hv, hli, hg⟩ => successiveMinGen_le Λ K i hv hli hg⟩
  obtain ⟨v, hv, hli, hg⟩ := (successiveMinGen_isLeast Λ hK hK0 hKb i).1
  exact ⟨v, hv, hli, fun k => (hg k).trans hle⟩


/-- **Enlarging the body decreases the successive minima.** -/
theorem successiveMinGen_antitone_body (Λ : Lattice n) {K K' : Set (Space n)}
    (hK0 : (0 : Space n) ∈ interior K) (hKK' : K ⊆ K') (i : Fin n) :
    successiveMinGen Λ K' i ≤ successiveMinGen Λ K i :=
  le_csInf (successiveMinGenSet_nonempty Λ hK0 i) fun t ht => by
    obtain ⟨v, hv, hli, hg⟩ := ht
    exact successiveMinGen_le Λ K' i hv hli fun k =>
      (gauge_mono (absorbent_of_zero_mem_interior hK0) hKK' (v k)).trans (hg k)

/-- **The full input of Davenport's folding argument, from the successive minima.**  There are

* a `ℤ`-basis `b` of `Λ`,
* an `ℝ`-basis `a` of `ℝⁿ` of lattice vectors with `gauge K (a i) = successiveMinGen Λ K i`,
* the monotone positive function `g i = gauge K (a i) = λ_{i+1}`,

such that the flag of `b` is the flag of `a` and every lattice vector of gauge below `g j` lies in
`span ℝ (a '' Iio j)`.  This is exactly the hypothesis tuple of
`prod_mul_volumeReal_interior_le_two_pow_mul_covol` (`hadapt`, `hg0`, `hgm`, `hgap`). -/
theorem exists_folding_input (Λ : Lattice n) {K : Set (Space n)} (hK : Convex ℝ K)
    (hK0 : (0 : Space n) ∈ interior K) (hKb : Bornology.IsBounded K) :
    ∃ (b : Basis (Fin n) ℤ Λ.toSubmodule) (a : Fin n → Space n) (g : Fin n → ℝ),
      (∀ i, a i ∈ Λ.toSubmodule) ∧ LinearIndependent ℝ a ∧
      (∀ i, g i = successiveMinGen Λ K i) ∧ (∀ i, 0 < g i) ∧ Monotone g ∧
      (∀ k : Fin n, Submodule.span ℝ (b.ofZLatticeBasis ℝ Λ.toSubmodule '' Set.Iio k) =
        Submodule.span ℝ (a '' Set.Iio k)) ∧
      (∀ (j : Fin n) (v : Space n), v ∈ Λ.toSubmodule → gauge K v < g j →
        v ∈ Submodule.span ℝ (a '' Set.Iio j)) := by
  obtain ⟨e, heL, -, hegap⟩ := exists_basis_gauge_eq_successiveMinGen Λ hK hK0 hKb
  obtain ⟨b, hb⟩ := CountingOMinimal.AdaptedBasis.exists_basis_span_image_eq_flag e heL
  have hcoe : ⇑(b.ofZLatticeBasis ℝ Λ.toSubmodule) = fun j => ((b j : Λ.toSubmodule) : Space n) := by
    funext j
    simp
  refine ⟨b, e, fun i => successiveMinGen Λ K i, heL, e.linearIndependent, fun i => rfl,
    fun i => successiveMinGen_pos Λ hK hK0 hKb i, fun i j hij => successiveMinGen_mono Λ hK0 hij,
    fun k => ?_, fun j v hvL hv => ?_⟩
  · rw [hcoe]
    have h1 : {j : Fin n | j.castSucc < k.castSucc} = Set.Iio k := by
      ext j
      simp only [Set.mem_setOf_eq, Set.mem_Iio, Fin.lt_def, Fin.val_castSucc]
    rw [← h1]
    exact hb k.castSucc
  · have h := hegap j v hvL hv
    have h1 : {i : Fin n | i.castSucc < j.castSucc} = Set.Iio j := by
      ext i
      simp only [Set.mem_setOf_eq, Set.mem_Iio, Fin.lt_def, Fin.val_castSucc]
    rw [Basis.flag, h1] at h
    exact h

end Lattice

end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.absorbent_of_zero_mem_interior
#print axioms CountingOMinimal.mem_smul_of_gauge_lt
#print axioms CountingOMinimal.gauge_pos_of_ne
#print axioms CountingOMinimal.Lattice.successiveMinGen_nonneg
#print axioms CountingOMinimal.Lattice.successiveMinGenSet_nonempty
#print axioms CountingOMinimal.Lattice.successiveMinGen_le
#print axioms CountingOMinimal.Lattice.successiveMinGen_mono
#print axioms CountingOMinimal.Lattice.finite_setOf_gauge_le
#print axioms CountingOMinimal.Lattice.exists_mem_notMem_forall_gauge_le
#print axioms CountingOMinimal.Lattice.exists_linearIndependent_gauge_eq_successiveMinGen
#print axioms CountingOMinimal.Lattice.successiveMinGen_pos
#print axioms CountingOMinimal.Lattice.mem_span_image_Iio_of_gauge_lt_successiveMinGen
#print axioms CountingOMinimal.Lattice.exists_linearIndependent_gauge_eq_successiveMinGen_gap
#print axioms CountingOMinimal.Lattice.exists_basis_gauge_eq_successiveMinGen
#print axioms CountingOMinimal.Lattice.exists_basis_mem_flag_of_gauge_lt_successiveMinGen
#print axioms CountingOMinimal.Lattice.successiveMinGen_isLeast
#print axioms CountingOMinimal.Lattice.successiveMinGen_le_iff
#print axioms CountingOMinimal.Lattice.successiveMinGen_antitone_body
#print axioms CountingOMinimal.Lattice.successiveMinGen_antitone_lattice
#print axioms CountingOMinimal.gauge_unitBall
#print axioms CountingOMinimal.convex_unitBall
#print axioms CountingOMinimal.zero_mem_interior_unitBall
#print axioms CountingOMinimal.isBounded_unitBall
#print axioms CountingOMinimal.interior_unitBall
#print axioms CountingOMinimal.Lattice.successiveMinGen_unitBall
#print axioms CountingOMinimal.Lattice.exists_folding_input
