/-
Copyright: TBD (the repository has no licence or copyright holder yet).
-/
import Mathlib
import CountingOMinimal.Section2.Lemma22Reduction
import CountingOMinimal.Section2.FoldingCore
import CountingOMinimal.Section2.BallVolume
import CountingOMinimal.Section2.Transfer
import CountingOMinimal.Section2.AdaptedBasis

/-!
# Minkowski's second theorem with the sharp constant

`Statement.MinkowskiSharp` — `λ₁ ⋯ λₙ ≤ (2ⁿ / Bₙ) det Λ` — and hence the paper's Lemma 2.2,
proved from three inputs:

* `Section2/FoldingCore.lean`: Davenport's folding argument for `ℤⁿ` (the coordinate form of the
  sharp bound);
* `Section2/AdaptedBasis.lean`: a `ℤ`-basis of a lattice adapted to the real flag spanned by given
  lattice vectors, which is what moves the coordinate form to an arbitrary lattice;
* the successive-minima bridge below: the minima are attained, and a lattice vector shorter than
  `λ_j` lies in the span of the first `j` minimising vectors.

The interfaces `FoldCore` and `SuccMinBridge` isolate the two inputs as `Prop`s, so that the
assembly `minkowskiSharp_of` is independent of how they are proved.
-/

/-! ## The successive-minima bridge (member m3's file, included verbatim) -/


open MeasureTheory Set Function Module

namespace CountingOMinimal

noncomputable section

set_option linter.style.haveILetI false

/-! ## The Euclidean norm of `Space n` -/

-- (The tree already has `CountingOMinimal.eucNorm_nonneg`, `eucNorm_eq_zero` and
-- `continuous_eucNorm` — in `Section2/Lemma24.lean`, `Section2/CasselsInduction.lean` and
-- `Section2/CasselsOrbit.lean` — so they are deliberately *not* redeclared here, to keep this
-- file landable in the tree without a duplicate-declaration clash.)

theorem continuous_eucNorm_aux {n : ℕ} : Continuous (eucNorm : Space n → ℝ) := by
  unfold eucNorm
  fun_prop

theorem isBounded_eucNorm_le {n : ℕ} (r : ℝ) :
    Bornology.IsBounded {x : Space n | eucNorm x ≤ r} :=
  (Metric.isBounded_closedBall (x := (0 : Space n)) (r := r)).subset fun x hx => by
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_eucNorm x).trans hx

theorem isClosed_eucNorm_le {n : ℕ} (r : ℝ) : IsClosed {x : Space n | eucNorm x ≤ r} :=
  isClosed_le continuous_eucNorm_aux continuous_const

theorem isCompact_eucNorm_le {n : ℕ} (r : ℝ) : IsCompact {x : Space n | eucNorm x ≤ r} :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_eucNorm_le r) (isBounded_eucNorm_le r)

/-- `Λ` has only finitely many vectors of length at most `r`: `Λ` is discrete, and the vectors of
length at most `r` are bounded. -/
theorem finite_setOf_mem_eucNorm_le {n : ℕ} (Λ : Lattice n) (r : ℝ) :
    {x : Space n | x ∈ Λ.toSubmodule ∧ eucNorm x ≤ r}.Finite := by
  have hdisc : IsDiscrete (Λ.toSubmodule : Set (Space n)) :=
    isDiscrete_iff_discreteTopology.mpr (inferInstance : DiscreteTopology Λ.toSubmodule)
  have hclosed : IsClosed (Λ.toSubmodule : Set (Space n)) := by
    haveI : DiscreteTopology Λ.toSubmodule.toAddSubgroup := Λ.discrete
    rw [← Submodule.coe_toAddSubgroup]
    exact AddSubgroup.isClosed_of_discreteTopology
  exact (Metric.finite_isBounded_inter_isClosed hdisc (isBounded_eucNorm_le r) hclosed).subset
    fun x hx => ⟨hx.2, hx.1⟩

/-- The largest of the lengths of the members of a family `v : Fin (m + 1) → Space n`. -/
def supNorm {n : ℕ} (m : ℕ) (v : Fin (m + 1) → Space n) : ℝ :=
  Finset.univ.sup' ⟨⟨0, Nat.succ_pos m⟩, Finset.mem_univ _⟩ fun k => eucNorm (v k)

theorem le_supNorm {n m : ℕ} (v : Fin (m + 1) → Space n) (k : Fin (m + 1)) :
    eucNorm (v k) ≤ supNorm m v :=
  Finset.le_sup' (fun k => eucNorm (v k)) (Finset.mem_univ k)

theorem supNorm_le {n m : ℕ} {v : Fin (m + 1) → Space n} {t : ℝ}
    (h : ∀ k, eucNorm (v k) ≤ t) : supNorm m v ≤ t :=
  Finset.sup'_le _ _ fun k _ => h k

theorem supNorm_nonneg {n m : ℕ} (v : Fin (m + 1) → Space n) : 0 ≤ supNorm m v :=
  (Real.sqrt_nonneg _).trans (le_supNorm v ⟨0, Nat.succ_pos m⟩)

/-! ## The infimum is attained -/

namespace Lattice

variable {n : ℕ}

/-- **The `sInf` defining `λ_{i+1}` is attained.** Among the `lam` for which `ℝⁿ` has `i + 1`
linearly independent vectors of `Λ` of length at most `lam`, there is a least one, and it is
`sInf`.  The proof is the pigeonhole principle: the candidates are bounded by any member `lam₀` of
the set, so each of their `i + 1` entries lies in the finite set of lattice vectors of length at
most `lam₀`; a tuple minimizing the largest entry is the witness. -/
theorem successiveMin_isLeast (Λ : Lattice n) (i : Fin n) :
    IsLeast (successiveMinSet Λ i) (successiveMin Λ i) := by
  obtain ⟨lam₀, v₀, hv₀L, hv₀li, hv₀b⟩ := successiveMinSet_nonempty Λ i
  set S : Set (Space n) := {x | x ∈ Λ.toSubmodule ∧ eucNorm x ≤ lam₀} with hSdef
  have hSfin : S.Finite := finite_setOf_mem_eucNorm_le Λ lam₀
  set A : Set (Fin (i.val + 1) → Space n) :=
    {v | (∀ k, v k ∈ S) ∧ LinearIndependent ℝ v} with hAdef
  have hAfin : A.Finite := by
    refine (Set.Finite.pi (fun _ => hSfin)).subset ?_
    intro v hv
    simpa using hv.1
  have hAne : A.Nonempty := ⟨v₀, fun k => ⟨hv₀L k, hv₀b k⟩, hv₀li⟩
  obtain ⟨v, hvA, hvmin⟩ :=
    Set.exists_min_image A (fun v => supNorm i.val v) hAfin hAne
  have hmem : supNorm i.val v ∈ successiveMinSet Λ i :=
    ⟨v, fun k => (hvA.1 k).1, hvA.2, fun k => le_supNorm v k⟩
  have hle : ∀ t ∈ successiveMinSet Λ i, supNorm i.val v ≤ t := by
    rintro t ⟨u, huL, huli, hub⟩
    rcases le_total t lam₀ with ht | ht
    · exact (hvmin u ⟨fun k => ⟨huL k, (hub k).trans ht⟩, huli⟩).trans (supNorm_le hub)
    · exact (supNorm_le fun k => (hvA.1 k).2).trans ht
  have hsinf : successiveMin Λ i = supNorm i.val v :=
    le_antisymm (csInf_le (successiveMinSet_bddBelow Λ i) hmem) (le_csInf ⟨_, hmem⟩ hle)
  refine ⟨hsinf ▸ hmem, fun t ht => by rw [hsinf]; exact hle t ht⟩

/-- The least element of `successiveMinSet Λ i` is a member of it. -/
theorem successiveMin_mem_successiveMinSet (Λ : Lattice n) (i : Fin n) :
    successiveMin Λ i ∈ successiveMinSet Λ i :=
  (successiveMin_isLeast Λ i).1

/-- **`λ_{i+1}` is achieved.** There are `i + 1` linearly independent vectors of `Λ` of length at
most `successiveMin Λ i`. -/
theorem exists_linearIndependent_eucNorm_le (Λ : Lattice n) (i : Fin n) :
    ∃ v : Fin (i.val + 1) → Space n, (∀ k, v k ∈ Λ.toSubmodule) ∧ LinearIndependent ℝ v ∧
      ∀ k, eucNorm (v k) ≤ successiveMin Λ i := by
  obtain ⟨v, hvL, hli, hb⟩ := successiveMin_mem_successiveMinSet Λ i
  exact ⟨v, hvL, hli, hb⟩

/-- **`λ_{i+1}` as a threshold.** For any `t`, `successiveMin Λ i ≤ t` exactly when `Λ` has
`i + 1` linearly independent vectors of length at most `t`. -/
theorem successiveMin_le_iff (Λ : Lattice n) (i : Fin n) {t : ℝ} :
    successiveMin Λ i ≤ t ↔ ∃ v : Fin (i.val + 1) → Space n,
      (∀ k, v k ∈ Λ.toSubmodule) ∧ LinearIndependent ℝ v ∧ ∀ k, eucNorm (v k) ≤ t := by
  refine ⟨fun h => ?_, fun ⟨v, hvL, hli, hb⟩ => ?_⟩
  · obtain ⟨v, hvL, hli, hb⟩ := exists_linearIndependent_eucNorm_le Λ i
    exact ⟨v, hvL, hli, fun k => (hb k).trans h⟩
  · exact csInf_le (successiveMinSet_bddBelow Λ i) ⟨v, hvL, hli, hb⟩

end Lattice
/-! ## Vectors of least length outside a subspace, and the greedy construction -/

namespace Lattice

variable {n : ℕ}

/-- **Outside a proper subspace, a lattice has a vector of least length.** -/
theorem exists_mem_notMem_forall_eucNorm_le (Λ : Lattice n)
    {V : Submodule ℝ (Space n)} (hV : V ≠ ⊤) :
    ∃ w ∈ Λ.toSubmodule, w ∉ V ∧
      ∀ y ∈ Λ.toSubmodule, y ∉ V → eucNorm w ≤ eucNorm y := by
  obtain ⟨y₀, hy₀L, hy₀V⟩ : ∃ y : Space n, y ∈ Λ.toSubmodule ∧ y ∉ V := by
    by_contra h
    push Not at h
    exact hV (eq_top_iff.2 (by rw [← Λ.span_top]; exact Submodule.span_le.2 h))
  set c : ℝ := eucNorm y₀ with hc
  set S : Set (Space n) := {y | y ∈ Λ.toSubmodule ∧ y ∉ V ∧ eucNorm y ≤ c} with hS
  have hSfin : S.Finite :=
    (finite_setOf_mem_eucNorm_le Λ c).subset fun y hy => ⟨hy.1, hy.2.2⟩
  obtain ⟨w, hw, hwmin⟩ :=
    Set.exists_min_image S (fun y => eucNorm y) hSfin ⟨y₀, hy₀L, hy₀V, le_rfl⟩
  refine ⟨w, hw.1, hw.2.1, fun y hyL hyV => ?_⟩
  rcases le_total (eucNorm y) c with h | h
  · exact hwmin y ⟨hyL, hyV, h⟩
  · exact hw.2.2.trans h

/-- If `w` has least length among the lattice vectors outside the span of `a`, and `m + 1`
independent lattice vectors are no longer than `w`, then `w` has the length of the `m`-th
successive minimum. -/
private theorem eucNorm_eq_successiveMin_of_forall_le (Λ : Lattice n) {m : ℕ} (hm : m < n)
    {a : Fin m → Space n} {w : Space n}
    (hwmin : ∀ y ∈ Λ.toSubmodule, y ∉ Submodule.span ℝ (Set.range a) → eucNorm w ≤ eucNorm y)
    {v : Fin (m + 1) → Space n} (hv : LinearIndependent ℝ v) (hvL : ∀ j, v j ∈ Λ.toSubmodule)
    (hvw : ∀ j, eucNorm (v j) ≤ eucNorm w) :
    eucNorm w = successiveMin Λ ⟨m, hm⟩ := by
  refine le_antisymm ?_ ((successiveMin_le_iff Λ ⟨m, hm⟩).2 ⟨v, hvL, hv, hvw⟩)
  refine le_csInf (successiveMinSet_nonempty Λ ⟨m, hm⟩) ?_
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

/-- **The successive minima are attained simultaneously**, by a greedily chosen family: each new
vector has least length among the lattice vectors outside the span of the previous ones, and its
length is the next successive minimum. -/
private theorem exists_linearIndependent_eucNorm_eq_successiveMin_aux (Λ : Lattice n) :
    ∀ (m : ℕ) (hm : m ≤ n), ∃ a : Fin m → Space n, LinearIndependent ℝ a ∧
      (∀ j : Fin m, a j ∈ Λ.toSubmodule ∧
        eucNorm (a j) = successiveMin Λ ⟨j.val, j.isLt.trans_le hm⟩) ∧
      ∀ y ∈ Λ.toSubmodule, y ∉ Submodule.span ℝ (Set.range a) → ∀ j : Fin m,
        eucNorm (a j) ≤ eucNorm y := by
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
    obtain ⟨w, hwL, hwV, hwmin⟩ := exists_mem_notMem_forall_eucNorm_le Λ hspan
    have hsnoc : LinearIndependent ℝ (Fin.snoc a w) := ha.finSnoc hwV
    have hsnocL : ∀ j : Fin (m + 1), (Fin.snoc a w : Fin (m + 1) → Space n) j ∈ Λ.toSubmodule :=
      fun j => Fin.lastCases (by simpa using hwL) (fun k => by simpa using (haL k).1) j
    have hsnocN : ∀ j : Fin (m + 1),
        eucNorm ((Fin.snoc a w : Fin (m + 1) → Space n) j) ≤ eucNorm w :=
      fun j => Fin.lastCases (by simp) (fun k => by simpa using hamin w hwL hwV k) j
    have hweq : eucNorm w = successiveMin Λ ⟨m, by omega⟩ :=
      eucNorm_eq_successiveMin_of_forall_le Λ (m := m) (by omega) hwmin hsnoc hsnocL hsnocN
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

/-- **The successive minima are attained simultaneously** by an `ℝ`-independent family of lattice
vectors `a : Fin n → Space n` with `eucNorm (a i) = successiveMin Λ i` for every `i`. -/
theorem exists_linearIndependent_eucNorm_eq_successiveMin (Λ : Lattice n) :
    ∃ a : Fin n → Space n, LinearIndependent ℝ a ∧
      ∀ i, a i ∈ Λ.toSubmodule ∧ eucNorm (a i) = successiveMin Λ i := by
  obtain ⟨a, ha, haL, -⟩ := exists_linearIndependent_eucNorm_eq_successiveMin_aux Λ n le_rfl
  exact ⟨a, ha, haL⟩

/-! ## The gap property -/

/-- **Lattice vectors shorter than `λ_{j+1}` lie in the flag.**  Let `a` be independent lattice
vectors with `eucNorm (a i) ≤ successiveMin Λ i`.  Then every vector of `Λ` shorter than the
`j`-th successive minimum lies in the span of `a 0, …, a (j-1)`.

This is the hypothesis `gauge K v < g j → v ∈ span (a '' Iio j)` of Davenport's folding argument
(`ZLattice.prod_mul_measure_le_two_pow_mul_covolume` in the ported argument): if `t = eucNorm v`
is below `λ_{j+1}`, let `m ≤ j` be the least index with `t < λ_{m+1}`; then `a 0, …, a (m-1)` and
`v` are `m + 1` independent lattice vectors of length at most `t`, so `λ_{m+1} ≤ t`. -/
theorem mem_span_image_Iio_of_eucNorm_lt_successiveMin (Λ : Lattice n) {a : Fin n → Space n}
    (ha : LinearIndependent ℝ a) (haL : ∀ i, a i ∈ Λ.toSubmodule)
    (hag : ∀ i, eucNorm (a i) ≤ successiveMin Λ i) {j : Fin n} {v : Space n}
    (hvL : v ∈ Λ.toSubmodule) (hv : eucNorm v < successiveMin Λ j) :
    v ∈ Submodule.span ℝ (a '' Set.Iio j) := by
  classical
  by_contra hvS
  have hex : ∃ k : ℕ, ∃ hk : k < n, eucNorm v < successiveMin Λ ⟨k, hk⟩ := ⟨j.val, j.isLt, hv⟩
  obtain ⟨hmn, htm⟩ := Nat.find_spec hex
  have hmj : Nat.find hex ≤ j.val := Nat.find_min' hex ⟨j.isLt, hv⟩
  have hle : ∀ i : Fin (Nat.find hex),
      eucNorm (a (Fin.castLE hmn.le i)) ≤ eucNorm v := by
    intro i
    have h := Nat.find_min hex i.isLt
    push Not at h
    exact (hag _).trans (h _)
  have hsub : Set.range (fun i : Fin (Nat.find hex) => a (Fin.castLE hmn.le i)) ⊆
      a '' Set.Iio j := by
    rintro _ ⟨i, rfl⟩
    refine ⟨Fin.castLE hmn.le i, ?_, rfl⟩
    rw [Set.mem_Iio, Fin.lt_def, Fin.val_castLE]
    omega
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
      eucNorm ((Fin.snoc (fun i : Fin (Nat.find hex) => a (Fin.castLE hmn.le i)) v :
        Fin (Nat.find hex + 1) → Space n) k) ≤ eucNorm v :=
    fun k => Fin.lastCases (by simp) (fun i => by simpa using hle i) k
  exact absurd ((successiveMin_le_iff Λ ⟨Nat.find hex, hmn⟩).2 ⟨_, hwL, hw, hwN⟩) (not_le.2 htm)

/-- **The gap property, packaged with the existence of the attaining family.**  There is an
`ℝ`-independent family `a : Fin n → Space n` of lattice vectors with `eucNorm (a i) =
successiveMin Λ i` such that every lattice vector shorter than `λ_{j+1}` lies in the span of
`a 0, …, a (j-1)`.  This is the input of the adapted-basis construction. -/
theorem exists_linearIndependent_eucNorm_eq_successiveMin_gap (Λ : Lattice n) :
    ∃ a : Fin n → Space n, LinearIndependent ℝ a ∧ (∀ i, a i ∈ Λ.toSubmodule) ∧
      (∀ i, eucNorm (a i) = successiveMin Λ i) ∧
      ∀ (j : Fin n) (v : Space n), v ∈ Λ.toSubmodule →
        eucNorm v < successiveMin Λ j → v ∈ Submodule.span ℝ (a '' Set.Iio j) := by
  obtain ⟨a, ha, haL⟩ := exists_linearIndependent_eucNorm_eq_successiveMin Λ
  exact ⟨a, ha, fun i => (haL i).1, fun i => (haL i).2,
    fun j v hvL hv => mem_span_image_Iio_of_eucNorm_lt_successiveMin Λ ha (fun i => (haL i).1)
      (fun i => (haL i).2.le) hvL hv⟩

/-- **The gap property in the form used by the folding argument**: a lattice vector shorter than
`a j` itself lies in `span (a 0, …, a (j-1))`, where `eucNorm (a i) = successiveMin Λ i`.  This is
`gauge K v < g j → v ∈ span (a '' Iio j)` with `g j = eucNorm (a j)`. -/
theorem mem_span_image_Iio_of_eucNorm_lt (Λ : Lattice n) {a : Fin n → Space n}
    (ha : LinearIndependent ℝ a) (haL : ∀ i, a i ∈ Λ.toSubmodule)
    (hag : ∀ i, eucNorm (a i) = successiveMin Λ i) {j : Fin n} {v : Space n}
    (hvL : v ∈ Λ.toSubmodule) (hv : eucNorm v < eucNorm (a j)) :
    v ∈ Submodule.span ℝ (a '' Set.Iio j) :=
  mem_span_image_Iio_of_eucNorm_lt_successiveMin Λ ha haL (fun i => (hag i).le) hvL
    (hag j ▸ hv)

/-- **The gap property with `g j = eucNorm (a j)`, packaged with the existence of `a`.** -/
theorem exists_linearIndependent_eucNorm_gap (Λ : Lattice n) :
    ∃ a : Fin n → Space n, LinearIndependent ℝ a ∧ (∀ i, a i ∈ Λ.toSubmodule) ∧
      (∀ i, eucNorm (a i) = successiveMin Λ i) ∧
      ∀ (j : Fin n) (v : Space n), v ∈ Λ.toSubmodule → eucNorm v < eucNorm (a j) →
        v ∈ Submodule.span ℝ (a '' Set.Iio j) := by
  obtain ⟨a, ha, haL, hag, -⟩ := exists_linearIndependent_eucNorm_eq_successiveMin_gap Λ
  exact ⟨a, ha, haL, hag, fun j v hvL hv => mem_span_image_Iio_of_eucNorm_lt Λ ha haL hag hvL hv⟩

end Lattice
/-! ## The minima as the flag of a basis of `ℝⁿ`, and as `finrank` thresholds -/

namespace Lattice

variable {n : ℕ}

/-- **The attaining family as a basis of `ℝⁿ`.**  There is a basis `b` of `ℝⁿ` over `ℝ` made of
lattice vectors with `eucNorm (b i) = successiveMin Λ i`, and every lattice vector shorter than
`λ_{j+1}` lies in the `j`-th member of the flag of `b`, i.e. in `span (b 0, …, b (j-1))`. -/
theorem exists_basis_eucNorm_eq_successiveMin (Λ : Lattice n) :
    ∃ b : Basis (Fin n) ℝ (Space n), (∀ i, b i ∈ Λ.toSubmodule) ∧
      (∀ i, eucNorm (b i) = successiveMin Λ i) ∧
      ∀ (j : Fin n) (v : Space n), v ∈ Λ.toSubmodule → eucNorm v < successiveMin Λ j →
        v ∈ b.flag j.castSucc := by
  obtain ⟨a, ha, haL, hag, hgap⟩ := exists_linearIndependent_eucNorm_eq_successiveMin_gap Λ
  have hb : ⇑(basisOfLinearIndependentOfCardEqFinrank' a ha (by simp)) = a :=
    coe_basisOfLinearIndependentOfCardEqFinrank' a ha _
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' a ha (by simp), fun i => ?_, fun i => ?_,
    fun j v hvL hv => ?_⟩
  · rw [hb]; exact haL i
  · rw [hb]; exact hag i
  · have hflag : (basisOfLinearIndependentOfCardEqFinrank' a ha (by simp)).flag j.castSucc =
        Submodule.span ℝ (a '' Set.Iio j) := by
      simp only [Basis.flag, hb, Fin.castSucc_lt_castSucc_iff, Set.Iio_def]
    rw [hflag]
    exact hgap j v hvL hv

/-- **Extracting independent vectors from a finite spanning set**: a finite set of vectors whose
span has dimension `N` contains `N` linearly independent ones. -/
private theorem exists_linearIndependent_finset_card {n : ℕ} (T : Finset (Space n)) :
    ∀ N : ℕ, N ≤ finrank ℝ (Submodule.span ℝ (T : Set (Space n))) →
      ∃ v : Fin N → Space n, LinearIndependent ℝ v ∧ ∀ k, v k ∈ T := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro N hN
    rw [Finset.coe_empty, Submodule.span_empty, finrank_bot] at hN
    obtain rfl : N = 0 := Nat.le_zero.1 hN
    exact ⟨Fin.elim0, linearIndependent_empty_type, fun k => k.elim0⟩
  | insert x T hx ih =>
    intro N hN
    rw [Finset.coe_insert, Submodule.span_insert] at hN
    set W : Submodule ℝ (Space n) := Submodule.span ℝ (T : Set (Space n)) with hW
    by_cases hxW : x ∈ W
    · have hspanx : Submodule.span ℝ {x} ≤ W := Submodule.span_le.2 (by simpa using hxW)
      have hsup : Submodule.span ℝ {x} ⊔ W = W :=
        le_antisymm (sup_le (α := Submodule ℝ (Space n)) hspanx le_rfl) le_sup_right
      rw [hsup] at hN
      obtain ⟨v, hv, hmem⟩ := ih N hN
      exact ⟨v, hv, fun k => Finset.mem_insert_of_mem (hmem k)⟩
    · have hfr : finrank ℝ ↥(Submodule.span ℝ {x} ⊔ W) = finrank ℝ W + 1 := by
        rw [sup_comm]
        exact Submodule.finrank_sup_span_singleton (p := W) (v := x) hxW
      rw [hfr] at hN
      rcases Nat.lt_or_ge (finrank ℝ W) N with hlt | hge
      · have hN1 : N = finrank ℝ W + 1 := by omega
        subst hN1
        obtain ⟨v, hv, hmem⟩ := ih (finrank ℝ W) le_rfl
        have hsubW : (Set.range v : Set (Space n)) ⊆ W := by
          rintro _ ⟨k, rfl⟩
          exact hW ▸ Submodule.subset_span (by simpa using hmem k)
        have hxspan : x ∉ Submodule.span ℝ (Set.range v) := fun h =>
          hxW (Submodule.span_le.2 hsubW h)
        refine ⟨Fin.snoc v x, hv.finSnoc hxspan, fun k => ?_⟩
        induction k using Fin.lastCases with
        | last => simp
        | cast k => simpa using Finset.mem_insert_of_mem (hmem k)
      · obtain ⟨v, hv, hmem⟩ := ih N hge
        exact ⟨v, hv, fun k => Finset.mem_insert_of_mem (hmem k)⟩

/-- **The successive minima as `finrank` thresholds.**  For any `t`, `λ_{i+1} ≤ t` exactly when
the vectors of `Λ` of length at most `t` span a subspace of dimension at least `i + 1`. -/
theorem successiveMin_le_iff_finrank (Λ : Lattice n) (i : Fin n) {t : ℝ} :
    successiveMin Λ i ≤ t ↔ i.val + 1 ≤ finrank ℝ
      (Submodule.span ℝ {x : Space n | x ∈ Λ.toSubmodule ∧ eucNorm x ≤ t}) := by
  constructor
  · intro h
    obtain ⟨v, hvL, hli, hb⟩ := (successiveMin_le_iff Λ i).1 h
    have hsub : Set.range v ⊆ {x : Space n | x ∈ Λ.toSubmodule ∧ eucNorm x ≤ t} := by
      rintro _ ⟨k, rfl⟩
      exact ⟨hvL k, hb k⟩
    have h1 : finrank ℝ (Submodule.span ℝ (Set.range v)) = i.val + 1 := by
      simpa only [Fintype.card_fin] using finrank_span_eq_card hli
    rw [← h1]
    exact Submodule.finrank_mono (Submodule.span_mono (Set.range_subset_iff.2 fun k => hsub ⟨k, rfl⟩))
  · intro h
    set S : Set (Space n) := {x | x ∈ Λ.toSubmodule ∧ eucNorm x ≤ t} with hS
    have hSfin : S.Finite := finite_setOf_mem_eucNorm_le Λ t
    have hcoe : ((hSfin.toFinset : Finset (Space n)) : Set (Space n)) = S := hSfin.coe_toFinset
    have hspan : Submodule.span ℝ ((hSfin.toFinset : Finset (Space n)) : Set (Space n)) =
        Submodule.span ℝ S := by rw [hcoe]
    rw [← hspan] at h
    obtain ⟨v, hv, hmem⟩ := exists_linearIndependent_finset_card hSfin.toFinset (i.val + 1) h
    refine (successiveMin_le_iff Λ i).2 ⟨v, fun k => ?_, hv, fun k => ?_⟩
    · exact (hSfin.mem_toFinset.1 (hmem k)).1
    · exact (hSfin.mem_toFinset.1 (hmem k)).2

/-- **The flag of the attaining family has the right dimensions.**  If `a : Fin n → Space n` is
`ℝ`-independent then the span of `a 0, …, a (j-1)` has dimension `j` (the `j`-th member of the
flag is `j`-dimensional, so the flags form a complete flag of `ℝⁿ`).  This is what the
adapted-basis construction needs in order to match the lattice basis to this flag. -/
theorem finrank_span_image_Iio {n : ℕ} {a : Fin n → Space n} (ha : LinearIndependent ℝ a)
    (j : Fin n) :
    finrank ℝ (Submodule.span ℝ (a '' Set.Iio j)) = j.val := by
  have hli : LinearIndependent ℝ (fun k : Set.Iio j => a (k : Fin n)) :=
    ha.comp (fun k : Set.Iio j => (k : Fin n)) (fun _ _ h => Subtype.ext h)
  have hrange : Set.range (fun k : Set.Iio j => a (k : Fin n)) = a '' Set.Iio j := by
    rw [← Set.image_eq_range]
  rw [← hrange, finrank_span_eq_card hli]
  simp

/-- **The gap property with the flag of a basis.**  The basis of `ℝⁿ` attaining the successive
minima has flags containing every lattice vector shorter than the corresponding minimum, and the
`j`-th flag has dimension `j`. -/
theorem exists_basis_eucNorm_eq_successiveMin_flag (Λ : Lattice n) :
    ∃ b : Basis (Fin n) ℝ (Space n), (∀ i, b i ∈ Λ.toSubmodule) ∧
      (∀ i, eucNorm (b i) = successiveMin Λ i) ∧
      (∀ i : Fin n, finrank ℝ (b.flag i.castSucc) = i.val) ∧
      ∀ (j : Fin n) (v : Space n), v ∈ Λ.toSubmodule → eucNorm v < successiveMin Λ j →
        v ∈ b.flag j.castSucc := by
  obtain ⟨b, hbL, hbn, hbflag⟩ := exists_basis_eucNorm_eq_successiveMin Λ
  refine ⟨b, hbL, hbn, fun (i : Fin n) => ?_, hbflag⟩
  have hflag : b.flag i.castSucc = Submodule.span ℝ (b '' Set.Iio i) := by
    simp only [Basis.flag, Fin.castSucc_lt_castSucc_iff, Set.Iio_def]
  rw [hflag]
  exact finrank_span_image_Iio b.linearIndependent i

/-- The product of the lengths of a family attaining the successive minima is the product of the
successive minima — the form in which the product enters Minkowski's second theorem. -/
theorem prod_eucNorm_eq_prod_successiveMin {n : ℕ} (Λ : Lattice n) {a : Fin n → Space n}
    (ha : ∀ i, eucNorm (a i) = successiveMin Λ i) :
    ∏ i, eucNorm (a i) = ∏ i, successiveMin Λ i :=
  Finset.prod_congr rfl fun i _ => ha i

/-- The lengths of a family attaining the successive minima increase, so `i ↦ eucNorm (a i)` is
monotone — the hypothesis `g` monotone of Davenport's folding argument. -/
theorem monotone_eucNorm_of_eq_successiveMin {n : ℕ} (Λ : Lattice n) {a : Fin n → Space n}
    (hag : ∀ i, eucNorm (a i) = successiveMin Λ i) :
    Monotone fun i : Fin n => eucNorm (a i) := fun _ _ hij => by
  show eucNorm (a _) ≤ eucNorm (a _)
  rw [hag, hag]
  exact successiveMin_mono Λ hij

theorem eucNorm_pos_of_eq_successiveMin {n : ℕ} (Λ : Lattice n) {a : Fin n → Space n}
    (hag : ∀ i, eucNorm (a i) = successiveMin Λ i) (i : Fin n) : 0 < eucNorm (a i) := by
  rw [hag i]
  exact successiveMin_pos Λ i

/-- **The lattice side of Davenport's folding argument, in one statement.**  There is an
`ℝ`-independent family `a : Fin n → Space n` of lattice vectors such that, with
`g i = eucNorm (a i)`:

* `g` is positive and monotone, and `g i = successiveMin Λ i`, so `∏ i, g i` is the product of
  the successive minima (`prod_eucNorm_eq_prod_successiveMin`);
* every lattice vector shorter than `g j` lies in `span (a 0, …, a (j-1))` — the separation
  hypothesis of the folding argument.

The `a i` are also the flag of the adapted `ℤ`-basis of `Λ`. -/
theorem exists_linearIndependent_eucNorm_folding_input (Λ : Lattice n) :
    ∃ a : Fin n → Space n, LinearIndependent ℝ a ∧ (∀ i, a i ∈ Λ.toSubmodule) ∧
      (∀ i, 0 < eucNorm (a i)) ∧ Monotone (fun i => eucNorm (a i)) ∧
      (∀ i, eucNorm (a i) = successiveMin Λ i) ∧
      ∀ (j : Fin n) (v : Space n), v ∈ Λ.toSubmodule → eucNorm v < eucNorm (a j) →
        v ∈ Submodule.span ℝ (a '' Set.Iio j) := by
  obtain ⟨a, ha, haL, hag, hgap⟩ := exists_linearIndependent_eucNorm_gap Λ
  exact ⟨a, ha, haL, fun i => eucNorm_pos_of_eq_successiveMin Λ hag i,
    monotone_eucNorm_of_eq_successiveMin Λ hag, hag, hgap⟩

/-- **The successive-minima bridge in the form in which the reduction of `MinkowskiSharp` to the
`ℤⁿ` coordinate theorem uses it.**  This is `SuccessiveMinExists` of the direction-4 file
`MinkowskiSharpReduction.lean`, verbatim up to unfolding of the `def` (so that file's
`minkowskiSharp_of_foldCore hfold hadapt successiveMinExists` applies): there is an
`ℝ`-independent family of lattice vectors such that every lattice vector shorter than `λ_{i+1}`
lies in the span of its first `i` members. -/
theorem successiveMinExists :
    ∀ {n : ℕ} (Λ : Lattice n), ∃ a : Fin n → Space n,
      (∀ i, a i ∈ Λ.toSubmodule) ∧ LinearIndependent ℝ a ∧
      (∀ (i : Fin n) (v : Space n), v ∈ Λ.toSubmodule → eucNorm v < Λ.successiveMin i →
        v ∈ Submodule.span ℝ (a '' {k : Fin n | k < i})) := by
  intro n Λ
  obtain ⟨a, ha, haL, -, hgap⟩ := exists_linearIndependent_eucNorm_eq_successiveMin_gap Λ
  exact ⟨a, haL, ha, hgap⟩

/-- The strong form (with `eucNorm (a i) = λ_{i+1}`) as a `∀`-statement; this matches the
hypothesis of `successiveMinExists_of_norm_eq` in the direction-4 file. -/
theorem exists_linearIndependent_eucNorm_eq_successiveMin_gap' :
    ∀ {n : ℕ} (Λ : Lattice n), ∃ a : Fin n → Space n,
      (∀ i, a i ∈ Λ.toSubmodule) ∧ LinearIndependent ℝ a ∧
      (∀ i, eucNorm (a i) = Λ.successiveMin i) ∧
      (∀ (i : Fin n) (v : Space n), v ∈ Λ.toSubmodule → eucNorm v < Λ.successiveMin i →
        v ∈ Submodule.span ℝ (a '' {k : Fin n | k < i})) := by
  intro n Λ
  obtain ⟨a, ha, haL, hag, hgap⟩ := exists_linearIndependent_eucNorm_eq_successiveMin_gap Λ
  exact ⟨a, haL, ha, hag, hgap⟩

end Lattice

end
end CountingOMinimal


/-! ## The `eucNorm` toolkit and the assembly (member m4) -/
open MeasureTheory Set Submodule Module
open scoped Pointwise

namespace CountingOMinimal

set_option maxHeartbeats 2000000

noncomputable section

/-! ## The Euclidean norm on `Space n` -/

variable {n : ℕ}

/-- `eucNorm` is the norm of the corresponding element of `EuclideanSpace`. -/
theorem eucNorm_add_le (x y : Space n) : eucNorm (x + y) ≤ eucNorm x + eucNorm y := by
  have h1 : eucNorm (x + y) = ‖(WithLp.toLp 2 (x + y) : EuclideanSpace ℝ (Fin n))‖ :=
    eucNorm_eq_norm _
  have h2 : (WithLp.toLp 2 (x + y) : EuclideanSpace ℝ (Fin n))
      = WithLp.toLp 2 x + WithLp.toLp 2 y := by simp
  have h3 : eucNorm x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ := eucNorm_eq_norm _
  have h4 : eucNorm y = ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ := eucNorm_eq_norm _
  rw [h1, h2, h3, h4]
  exact norm_add_le _ _

theorem eucNorm_smul' (c : ℝ) (x : Space n) : eucNorm (c • x) = |c| * eucNorm x := by
  have h1 : eucNorm (c • x) = ‖(WithLp.toLp 2 (c • x) : EuclideanSpace ℝ (Fin n))‖ :=
    eucNorm_eq_norm _
  have h2 : (WithLp.toLp 2 (c • x) : EuclideanSpace ℝ (Fin n)) = c • WithLp.toLp 2 x := by simp
  have h3 : eucNorm x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ := eucNorm_eq_norm _
  rw [h1, h2, h3, norm_smul, Real.norm_eq_abs]

theorem eucNorm_neg' (x : Space n) : eucNorm (-x) = eucNorm x := by
  have h1 : eucNorm (-x) = ‖(WithLp.toLp 2 (-x) : EuclideanSpace ℝ (Fin n))‖ := eucNorm_eq_norm _
  have h2 : (WithLp.toLp 2 (-x) : EuclideanSpace ℝ (Fin n)) = -(WithLp.toLp 2 x) := by simp
  have h3 : eucNorm x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ := eucNorm_eq_norm _
  rw [h1, h2, h3, norm_neg]

/-- The open Euclidean unit ball of `Space n`. -/
def eucBall (n : ℕ) : Set (Space n) := {x | eucNorm x < 1}

theorem eucBall_eq_preimage (n : ℕ) :
    eucBall n = WithLp.toLp 2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  ext x
  show eucNorm x < 1 ↔ _
  rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right, eucNorm_eq_norm]

theorem isOpen_eucBall (n : ℕ) : IsOpen (eucBall n) := by
  rw [eucBall_eq_preimage]
  exact Metric.isOpen_ball.preimage (LinearMap.continuous_of_finiteDimensional
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap)

theorem convex_eucBall (n : ℕ) : Convex ℝ (eucBall n) := by
  rw [eucBall_eq_preimage]
  exact (convex_ball (0 : EuclideanSpace ℝ (Fin n)) 1).linear_preimage
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap

theorem neg_mem_eucBall {n : ℕ} {x : Space n} (hx : x ∈ eucBall n) : -x ∈ eucBall n := by
  show eucNorm (-x) < 1
  rw [eucNorm_neg']
  exact hx

/-- The unit sphere of `EuclideanSpace` is null. -/
theorem volume_sphere_one :
    volume (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) = 0 := by
  rw [← frontier_closedBall (0 : EuclideanSpace ℝ (Fin n)) (by norm_num : (1 : ℝ) ≠ 0)]
  exact (convex_closedBall _ _).addHaar_frontier volume

/-- The open unit ball of `Space n` has volume `unitBallVolume n`. -/
theorem volume_ball_one :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
      = ENNReal.ofReal (unitBallVolume n) := by
  have hclosed : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
      = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    refine le_antisymm ?_ (measure_mono Metric.ball_subset_closedBall)
    calc volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
        = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1
            ∪ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
          rw [Metric.ball_union_sphere]
      _ ≤ volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
            + volume (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := measure_union_le _ _
      _ = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
          rw [volume_sphere_one, add_zero]
  rw [← hclosed, ← ENNReal.ofReal_toReal (a := volume
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))]
  · congr 1
    rw [CountingOMinimal.BallVolume.unitBallVolume_eq_measureReal,
      CountingOMinimal.BallVolume.volumeReal_unitBall_eq_closedBall, measureReal_def]
  · exact (isCompact_closedBall _ _).measure_lt_top.ne

theorem volume_eucBall (n : ℕ) : volume (eucBall n) = ENNReal.ofReal (unitBallVolume n) := by
  have hpre : (⇑(euclidEquiv n)) ⁻¹' (eucBall n)
      = Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    ext y
    simp only [Set.mem_preimage, eucBall, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right,
      euclidEquiv_apply]
    rw [eucNorm_ofLp]
  have h := (measurePreserving_euclidEquiv n).measure_preimage (s := eucBall n)
    (isOpen_eucBall n).measurableSet.nullMeasurableSet
  rw [hpre] at h
  rw [← h]
  exact volume_ball_one


/-! ## The two inputs -/

/-- **The Davenport folding theorem for `ℤⁿ`** (the swarm's direction d1). -/
def FoldCore : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (C : Set (Space n)), MeasurableSet C → Convex ℝ C →
    (∀ x ∈ C, -x ∈ C) → ∀ g : Fin n → ℝ, (∀ i, 0 < g i) → Monotone g →
    (∀ (j : Fin n) (x y : Space n), x ∈ g j • C → y ∈ g j • C →
      (∀ i, ∃ k : ℤ, x i - y i = k) → x j = y j) →
    ENNReal.ofReal (∏ i, g i) * volume C ≤ 1

/-- **The adapted `ℤ`-basis**, in the exact form proved in
`.ultramath/smxd8n6qb/m8/AdaptedBasis.lean`: for a `ℤ`-basis adapted to the flag of a real
basis `e` made of lattice vectors, the coordinates past the flag vanish. -/
def AdaptedBasis : Prop :=
  ∀ (n : ℕ) (L : Submodule ℤ (Space n)) [DiscreteTopology L] [IsZLattice ℝ L]
    (e : Basis (Fin n) ℝ (Space n)), (∀ i, e i ∈ L) →
    ∃ b : Basis (Fin n) ℤ L, ∀ (j : Fin n) (v : Space n), v ∈ L →
      v ∈ Submodule.span ℝ (e '' Set.Iio j) →
      (Basis.ofZLatticeBasis ℝ L b).equivFun v j = 0

/-- **The successive-minima bridge** (the swarm's direction d3). -/
def SuccMinBridge : Prop :=
  ∀ (n : ℕ) (Λ : Lattice n),
    ∃ a : Fin n → Space n, (∀ i, a i ∈ Λ.toSubmodule) ∧ LinearIndependent ℝ a ∧
      (∀ i, eucNorm (a i) = Λ.successiveMin i) ∧
      (∀ (j : Fin n) (v : Space n), v ∈ Λ.toSubmodule → eucNorm v < Λ.successiveMin j →
        v ∈ Submodule.span ℝ (a '' Set.Iio j))

/-! ## The separation lemma -/

section Sep

variable {n : ℕ}

/-- If the `j`-th coordinate functional vanishes on lattice vectors of `eucNorm` `< g`, then two
points of `g • φ '' (½ • ball)` whose difference has integer coordinates agree in the `j`-th
coordinate. -/
theorem apply_eq_of_mem_smul_ball (L : Submodule ℤ (Space n))
    (φ : Space n ≃ₗ[ℝ] Space n)
    (hmemL : ∀ v, v ∈ L ↔ ∀ i, φ v i ∈ Set.range ((↑) : ℤ → ℝ))
    {g : ℝ} (hg : 0 < g) {j : Fin n}
    (hcoord : ∀ v ∈ L, eucNorm v < g → φ v j = 0)
    {u u' : Space n} (hu : eucNorm u < 1 / 2) (hu' : eucNorm u' < 1 / 2)
    (hint : ∀ i, ∃ k : ℤ, (g • φ u) i - (g • φ u') i = k) :
    (g • φ u) j = (g • φ u') j := by
  set w : Space n := g • u - g • u' with hw
  have hφw : φ w = g • φ u - g • φ u' := by
    rw [hw, map_sub, map_smul, map_smul]
  have hwL : w ∈ L := by
    rw [hmemL]
    intro i
    rw [hφw, Pi.sub_apply]
    obtain ⟨k, hk⟩ := hint i
    exact ⟨k, hk.symm⟩
  have hwlt : eucNorm w < g := by
    have h1 : eucNorm (g • u) < g / 2 := by
      rw [eucNorm_smul', abs_of_pos hg]
      nlinarith
    have h2 : eucNorm (g • u') < g / 2 := by
      rw [eucNorm_smul', abs_of_pos hg]
      nlinarith
    calc eucNorm w = eucNorm (g • u - g • u') := by rw [hw]
      _ = eucNorm (g • u + -(g • u')) := by rw [sub_eq_add_neg]
      _ ≤ eucNorm (g • u) + eucNorm (-(g • u')) := eucNorm_add_le _ _
      _ = eucNorm (g • u) + eucNorm (g • u') := by rw [eucNorm_neg']
      _ < g := by linarith
  have h0 := hcoord w hwL hwlt
  rw [hφw, Pi.sub_apply, sub_eq_zero] at h0
  exact h0

end Sep

/-! ## The assembly -/

/-- **`MinkowskiSharp` from the folding core and the successive-minima bridge.** -/
theorem minkowskiSharp_of (hfold : FoldCore) (hsm : SuccMinBridge) :
    Statement.MinkowskiSharp := by
  intro n hn Λ
  classical
  haveI hz : IsZLattice ℝ Λ.toSubmodule := inferInstance
  obtain ⟨a, haL, hli, hnorm, hgap⟩ := hsm n Λ
  -- `a` is a basis
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hcard : Fintype.card (Fin n) = finrank ℝ (Space n) := by simp
  obtain ⟨e, he⟩ : ∃ e : Basis (Fin n) ℝ (Space n), ⇑e = a :=
    ⟨basisOfLinearIndependentOfCardEqFinrank (b := a) hli hcard,
      coe_basisOfLinearIndependentOfCardEqFinrank (b := a) hli hcard⟩
  -- the adapted basis (direction d2, via `AdaptedBasis`)
  have hbas : AdaptedBasis := by
    intro m M hd hzL e' he'
    obtain ⟨b, hb⟩ := AdaptedBasis.exists_basis_span_image_eq_flag e' he'
    exact ⟨b, fun j v hv hlt => AdaptedBasis.equivFun_apply_eq_zero hb j hlt⟩
  obtain ⟨b, hb⟩ := hbas n Λ.toSubmodule e (by rw [he]; exact haL)
  set bR : Basis (Fin n) ℝ (Space n) := Basis.ofZLatticeBasis ℝ Λ.toSubmodule b with hbR
  -- integer coordinates
  have hmemL : ∀ v : Space n,
      v ∈ Λ.toSubmodule ↔ ∀ i, bR.equivFun v i ∈ Set.range ((↑) : ℤ → ℝ) := by
    intro v
    rw [← Basis.ofZLatticeBasis_span ℝ Λ.toSubmodule b, hbR]
    have h := bR.mem_span_iff_repr_mem ℤ v
    simpa [Basis.equivFun_apply] using h
  have hcoord : ∀ (j : Fin n) (v : Space n), v ∈ Λ.toSubmodule →
      eucNorm v < Λ.successiveMin j → bR.equivFun v j = 0 := by
    intro j v hv hlt
    exact hb j v hv (by rw [he]; exact hgap j v hv hlt)
  -- the half ball and its image
  set K : Set (Space n) := eucBall n with hK
  set C : Set (Space n) := bR.equivFun '' ((1 / 2 : ℝ) • K) with hC
  have hhalf : ((1 / 2 : ℝ) • K)
      = (fun y : Space n => (2 : ℝ) • y) ⁻¹' K := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      show (2 : ℝ) • ((1 / 2 : ℝ) • z) ∈ K
      rw [show (2 : ℝ) • ((1 / 2 : ℝ) • z) = z by simp]
      exact hz
    · intro hy
      exact ⟨(2 : ℝ) • y, hy, by simp⟩
  have hKmeas : MeasurableSet ((1 / 2 : ℝ) • K) := by
    rw [hhalf]
    exact (isOpen_eucBall n).measurableSet.preimage
      (by fun_prop : Continuous fun y : Space n => (2 : ℝ) • y).measurable
  have hCmeas : MeasurableSet C := by
    rw [hC]
    have heq : bR.equivFun '' ((1 / 2 : ℝ) • K) = bR.equivFun.symm ⁻¹' ((1 / 2 : ℝ) • K) := by
      ext y
      constructor
      · rintro ⟨u, hu, rfl⟩
        show bR.equivFun.symm (bR.equivFun u) ∈ ((1 / 2 : ℝ) • K)
        rwa [LinearEquiv.symm_apply_apply]
      · intro hy
        exact ⟨bR.equivFun.symm y, hy, bR.equivFun.apply_symm_apply y⟩
    rw [heq]
    exact hKmeas.preimage
      (LinearMap.continuous_of_finiteDimensional bR.equivFun.symm.toLinearMap).measurable
  have hCconv : Convex ℝ C := by
    rw [hC]
    exact (convex_eucBall n).smul _ |>.linear_image bR.equivFun.toLinearMap
  have hCsym : ∀ x ∈ C, -x ∈ C := by
    rintro x ⟨u, ⟨z, hz, rfl⟩, rfl⟩
    have hz' : -z ∈ K := neg_mem_eucBall hz
    exact ⟨-((1 / 2 : ℝ) • z), ⟨-z, hz', by simp⟩, by simp⟩
  -- the separation hypothesis
  have hsep : ∀ (j : Fin n) (x y : Space n), x ∈ (fun i : Fin n => Λ.successiveMin i) j • C →
      y ∈ (fun i : Fin n => Λ.successiveMin i) j • C →
      (∀ i, ∃ k : ℤ, x i - y i = k) → x j = y j := by
    intro j x y hx hy hxy
    obtain ⟨ux, hux, rfl⟩ := hx
    obtain ⟨uy, huy, rfl⟩ := hy
    obtain ⟨ux0, hux0, rfl⟩ := hux
    obtain ⟨uy0, huy0, rfl⟩ := huy
    obtain ⟨zx, hzx, rfl⟩ := hux0
    obtain ⟨zy, hzy, rfl⟩ := huy0
    have hzx' : eucNorm zx < 1 := by rw [hK] at hzx; exact hzx
    have hzy' : eucNorm zy < 1 := by rw [hK] at hzy; exact hzy
    have hux' : eucNorm ((1 / 2 : ℝ) • zx) < 1 / 2 := by
      rw [eucNorm_smul']
      have : eucNorm zx < 1 := hzx'
      rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      nlinarith
    have huy' : eucNorm ((1 / 2 : ℝ) • zy) < 1 / 2 := by
      rw [eucNorm_smul']
      have : eucNorm zy < 1 := hzy'
      rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      nlinarith
    exact apply_eq_of_mem_smul_ball Λ.toSubmodule bR.equivFun hmemL (successiveMin_pos Λ j)
      (fun v hv hlt => hcoord j v hv hlt) hux' huy' hxy
  -- monotone positivity
  have hg0 : ∀ i : Fin n, 0 < Λ.successiveMin i := fun i => successiveMin_pos Λ i
  have hmono : Monotone (fun i : Fin n => Λ.successiveMin i) := fun i j hij =>
    successiveMin_mono Λ hij
  have hcore := hfold n hn C hCmeas hCconv hCsym (fun i : Fin n => Λ.successiveMin i)
    hg0 hmono hsep
  -- volume of `C`
  have hKvol : volume ((1 / 2 : ℝ) • K) = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) *
      ENNReal.ofReal (unitBallVolume n) := by
    rw [hK, Measure.addHaar_smul volume (1 / 2 : ℝ) (eucBall n), volume_eucBall,
      abs_of_nonneg (by positivity),
      show finrank ℝ (Space n) = n from by simp]
  have hvolC : volume C = ENNReal.ofReal ((1 / 2 : ℝ) ^ n * unitBallVolume n / Λ.covol) := by
    have h1 : volume C = volume ((1 / 2 : ℝ) • K) / ENNReal.ofReal Λ.covol := by
      rw [hC, ZLattice.volume_image_eq_volume_div_covolume Λ.toSubmodule b
        (s := (1 / 2 : ℝ) • K)]
      rfl
    have hmul : ENNReal.ofReal ((1 / 2 : ℝ) ^ n) * ENNReal.ofReal (unitBallVolume n)
        = ENNReal.ofReal ((1 / 2 : ℝ) ^ n * unitBallVolume n) :=
      (ENNReal.ofReal_mul (p := (1 / 2 : ℝ) ^ n) (q := unitBallVolume n) (by positivity)).symm
    have hdiv : ENNReal.ofReal ((1 / 2 : ℝ) ^ n * unitBallVolume n) / ENNReal.ofReal Λ.covol
        = ENNReal.ofReal ((1 / 2 : ℝ) ^ n * unitBallVolume n / Λ.covol) :=
      (ENNReal.ofReal_div_of_pos (x := (1 / 2 : ℝ) ^ n * unitBallVolume n) (y := Λ.covol)
        Λ.covol_pos).symm
    rw [h1, hKvol, hmul, hdiv]
  -- extract the real inequality
  have hPpos : 0 < ∏ i : Fin n, Λ.successiveMin i := Finset.prod_pos fun i _ => hg0 i
  have hstep : (∏ i : Fin n, Λ.successiveMin i) *
      ((1 / 2 : ℝ) ^ n * unitBallVolume n / Λ.covol) ≤ 1 := by
    have h1 : ENNReal.ofReal ((∏ i : Fin n, Λ.successiveMin i) *
        ((1 / 2 : ℝ) ^ n * unitBallVolume n / Λ.covol)) ≤ 1 := by
      rw [hvolC, ← ENNReal.ofReal_mul (le_of_lt hPpos)] at hcore
      exact hcore
    exact ENNReal.ofReal_le_one.mp h1
  have hmul : ((∏ i : Fin n, Λ.successiveMin i) * (1 / 2 : ℝ) ^ n) *
      unitBallVolume n ≤ Λ.covol := by
    have heq : (∏ i : Fin n, Λ.successiveMin i) *
        ((1 / 2 : ℝ) ^ n * unitBallVolume n / Λ.covol)
        = ((∏ i : Fin n, Λ.successiveMin i) * (1 / 2 : ℝ) ^ n *
            unitBallVolume n) / Λ.covol := by
      field_simp
    rw [heq] at hstep
    have h2 := (div_le_iff₀ Λ.covol_pos).mp hstep
    rw [one_mul] at h2
    exact h2
  have hfinal : (∏ i : Fin n, Λ.successiveMin i) * unitBallVolume n ≤ 2 ^ n * Λ.covol := by
    have hpow : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by
      rw [mul_comm, ← mul_pow]; norm_num
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    calc (∏ i : Fin n, Λ.successiveMin i) * unitBallVolume n
        = ((∏ i : Fin n, Λ.successiveMin i) * unitBallVolume n) *
            ((1 / 2 : ℝ) ^ n * 2 ^ n) := by rw [hpow, mul_one]
      _ = ((∏ i : Fin n, Λ.successiveMin i) * (1 / 2 : ℝ) ^ n) *
            unitBallVolume n * 2 ^ n := by ring
      _ ≤ Λ.covol * 2 ^ n := by
          refine mul_le_mul_of_nonneg_right ?_ (le_of_lt h2)
          simpa [mul_assoc] using hmul
      _ = 2 ^ n * Λ.covol := by ring
  have hgoal : (∏ i : Fin n, Λ.successiveMin i) ≤
      ((2 : ℝ) ^ n / unitBallVolume n) * Λ.covol := by
    have hB := unitBallVolume_pos n
    have heq : ((2 : ℝ) ^ n / unitBallVolume n) * Λ.covol
        = (2 ^ n * Λ.covol) / unitBallVolume n := by ring
    rw [heq, le_div_iff₀ hB]
    exact hfinal
  exact hgoal

/-- The successive-minima bridge holds (member m3's file). -/
theorem succMinBridge_holds : SuccMinBridge := by
  intro n Λ
  obtain ⟨a, ha, haL, hag, hgap⟩ := Lattice.exists_linearIndependent_eucNorm_eq_successiveMin_gap Λ
  exact ⟨a, haL, ha, hag, hgap⟩

/-- **`MinkowskiSharp` from the folding core alone.** -/
theorem minkowskiSharp_of_foldCore (hfold : FoldCore) : Statement.MinkowskiSharp :=
  minkowskiSharp_of hfold succMinBridge_holds


/-! ## Discharging `FoldCore` and the final theorem -/

/-- **The folding core holds** (member m2's `prod_mul_volume_le_one_fin`). -/
theorem foldCore_holds : FoldCore :=
  fun n hn C hCmeas hCconv _hCsym g hg0 hgmono hsep =>
    CountingOMinimal.Folding.prod_mul_volume_le_one_fin hCmeas hCconv g hg0 hgmono
      (fun j x hx y hy hxy => hsep j x y hx hy hxy)

/-- **Minkowski's second theorem with the sharp constant**, unconditionally. -/
theorem minkowskiSharp : Statement.MinkowskiSharp :=
  minkowskiSharp_of_foldCore foldCore_holds

/-- The paper's Lemma 2.2 — the statement layer's last open declaration — from
`minkowskiSharp`, in the shape of `Statement.lemma_2_2_of_minkowskiSharp`. -/
theorem lemma_2_2_sharp {n : ℕ} (Λ : Lattice n) (b : Basis (Fin n) ℝ (Space n))
    (hΛ : Λ.toSubmodule = Submodule.span ℤ (Set.range b))
    (hCassels : ∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i)
    (D : Set (Space n)) (hD : IsCompact D) (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n - 1) :
    V n (b.equivFun '' D) j ≤
      ∑ I ∈ Finset.powersetCard j Finset.univ,
        (2 : ℝ) ^ j * Statement.volDI b D I /
          (unitBallVolume j * ∏ i : Fin j, Λ.successiveMin (Fin.castLE (by omega) i)) :=
  Statement.lemma_2_2_of_minkowskiSharp minkowskiSharp Λ b hΛ hCassels D hD j hj hjn

end

end CountingOMinimal

#print axioms CountingOMinimal.minkowskiSharp
#print axioms CountingOMinimal.lemma_2_2_sharp
#print axioms CountingOMinimal.minkowskiSharp_of
#print axioms CountingOMinimal.succMinBridge_holds
