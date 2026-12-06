/-
Copyright: TBD (the repository has no licence or copyright holder yet).

# Cassels' Lemma 8 (Cassels, *An Introduction to the Geometry of Numbers*, p. 135)

`exists_cassels_basis_literal`: every lattice `Λ ⊆ ℝⁿ` (repo `Lattice n`) has a `ℤ`-basis
`b : Basis (Fin n) ℝ (Space n)` with `Λ.toSubmodule = Submodule.span ℤ (Set.range b)` and

  `eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i`   for all `i : Fin n`,

which is verbatim the paper's statement (`CountingOMinimal/Statement/Section2.lean`; the name
differs only to avoid clashing with the `sorry`-ed statement there).

Nothing is assumed: no Minkowski second theorem, no convex-body theorem, no extra hypothesis.
`#print axioms` reports `[propext, Classical.choice, Quot.sound]`.

## Proof outline

1. *Greedy chain* (`greedyChain`): `w i` is a shortest lattice vector outside
   `V_i = span_ℝ(w 0, …, w (i-1))`.  Its lengths are the successive minima:
   `eucNorm_greedyChain_eq_successiveMin` (`|w i| = λ_{i+1}`), by the sandwich
   `λ_{i+1} ≤ |w i|` (independence of `w 0 … w i`) and `|w i| ≤ λ_{i+1}` (`i+1` independent
   vectors cannot all lie in the `i`-dimensional `V_i`).
2. *Exactness is free of cost*: if the greedy family ℤ-spans `Λ` it is a ℤ-basis with
   `|b i| = λ_{i+1}` (`exists_cassels_basis_of_greedy_span`).
3. *Repair* (`repair`): the `i`-th coordinates of `Λ ∩ V_{i+1}` form `(1/m)ℤ`
   (`exists_coord_generator`: round in the greedy basis, so the coordinate subgroup lies in a
   finite union of translates of `ℤ`).  A shortest vector `b_i` of the coset of coordinate `1/m`
   is the next basis vector, and `Λ ∩ V_{i+1} = (Λ ∩ V_i) ⊕ ℤ b_i`.
4. *The dimension-`i` estimate* (`repair`, bound): rounding the `V_i`-part of a vector of that
   coset in the **greedy** vectors `w 0, …, w (i-1)` — which generate a sublattice of
   `Λ ∩ V_i`, so the covering radius of `Λ ∩ V_i` is at most `½Σ_{j<i}|w j|` — gives
   `|b i| ≤ λ_{i+1}/m + ½Σ_{j<i}λ_{j+1} ≤ λ_{i+1}(1 + i/2) ≤ (i+1)λ_{i+1}`.
   No recursion in `i` is used: the constant is linear.
-/
import Mathlib
import CountingOMinimal.Statement.Basic
import CountingOMinimal.Section2.Foundation

set_option maxHeartbeats 2000000

noncomputable section
namespace CountingOMinimal
open Set Module Function

variable {n : ℕ}


/-! ==================== Stage1 ==================== -/


/-! ## The Euclidean norm `eucNorm` -/

theorem eucNorm_nonneg' {n : ℕ} (x : Space n) : 0 ≤ eucNorm x := Real.sqrt_nonneg _

theorem eucNorm_sq {n : ℕ} (x : Space n) : eucNorm x ^ 2 = ∑ i, (x i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (x i))

theorem eucNorm_eq_zero' {n : ℕ} {x : Space n} (h : eucNorm x = 0) : x = 0 := by
  funext i
  have h2 : ∑ j, (x j) ^ 2 = 0 := by rw [← eucNorm_sq, h]; simp
  have hi : (x i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j))).mp h2 i (Finset.mem_univ i)
  simpa using hi

theorem eucNorm_pos_of_ne_zero {n : ℕ} {x : Space n} (h : x ≠ 0) : 0 < eucNorm x := by
  rcases eq_or_lt_of_le (eucNorm_nonneg' x) with h' | h'
  · exact absurd (eucNorm_eq_zero' h'.symm) h
  · exact h'

theorem eucNorm_smul {n : ℕ} (c : ℝ) (x : Space n) : eucNorm (c • x) = |c| * eucNorm x := by
  simp only [eucNorm, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem eucNorm_neg {n : ℕ} (x : Space n) : eucNorm (-x) = eucNorm x := by
  have := eucNorm_smul (-1 : ℝ) x
  simpa using this

theorem eucNorm_add_le {n : ℕ} (x y : Space n) : eucNorm (x + y) ≤ eucNorm x + eucNorm y := by
  have hcs : ∑ i, x i * y i ≤ eucNorm x * eucNorm y := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n)) x y
    simpa [eucNorm] using h
  have hsq : ∑ i, (x i + y i) ^ 2 ≤ (eucNorm x + eucNorm y) ^ 2 := by
    have h1 : ∑ i, (x i + y i) ^ 2
        = ∑ i, (x i)^2 + 2 * ∑ i, x i * y i + ∑ i, (y i)^2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, ← eucNorm_sq x, ← eucNorm_sq y]
    nlinarith [eucNorm_nonneg' x, eucNorm_nonneg' y]
  calc eucNorm (x + y) = Real.sqrt (∑ i, (x i + y i)^2) := rfl
    _ ≤ Real.sqrt ((eucNorm x + eucNorm y)^2) := Real.sqrt_le_sqrt hsq
    _ = eucNorm x + eucNorm y :=
        Real.sqrt_sq (add_nonneg (eucNorm_nonneg' x) (eucNorm_nonneg' y))

theorem eucNorm_sum_le {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Space n) :
    eucNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, eucNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eucNorm]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (eucNorm_add_le _ _).trans (add_le_add le_rfl ih)

theorem eucNorm_sub_le {n : ℕ} (x y : Space n) :
    eucNorm (x - y) ≤ eucNorm x + eucNorm y := by
  have h : x - y = x + (-y) := by abel
  rw [h]
  exact (eucNorm_add_le _ _).trans (le_of_eq (by rw [eucNorm_neg]))

theorem continuous_eucNorm {n : ℕ} : Continuous (eucNorm : Space n → ℝ) := by
  unfold eucNorm
  continuity

/-! ## A lattice is closed, discrete, and locally finite -/

theorem Lattice.isClosed' {n : ℕ} (Λ : Lattice n) :
    IsClosed (Λ.toSubmodule : Set (Space n)) := by
  have : DiscreteTopology ↥Λ.toSubmodule := Λ.discrete
  exact AddSubgroup.isClosed_of_discreteTopology (U := Λ.toSubmodule.toAddSubgroup)

theorem Lattice.isDiscrete' {n : ℕ} (Λ : Lattice n) :
    IsDiscrete (Λ.toSubmodule : Set (Space n)) := by
  rw [isDiscrete_iff_discreteTopology]
  exact Λ.discrete

theorem Lattice.finite_inter_isBounded {n : ℕ} (Λ : Lattice n) {K : Set (Space n)}
    (hK : Bornology.IsBounded K) : Set.Finite (K ∩ (Λ.toSubmodule : Set (Space n))) :=
  Metric.finite_isBounded_inter_isClosed Λ.isDiscrete' hK Λ.isClosed'

theorem Lattice.finite_inter_closedBall {n : ℕ} (Λ : Lattice n) (R : ℝ) :
    Set.Finite (Metric.closedBall (0 : Space n) R ∩ (Λ.toSubmodule : Set (Space n))) :=
  Λ.finite_inter_isBounded Metric.isBounded_closedBall

/-- The minimum of `eucNorm` over a non-empty closed subset of a lattice is attained. -/
theorem Lattice.exists_min_eucNorm {n : ℕ} (Λ : Lattice n) {S : Set (Space n)}
    (hS : S.Nonempty) (hclosed : IsClosed S) (_hsub : S ⊆ (Λ.toSubmodule : Set (Space n))) :
    ∃ x ∈ S, ∀ y ∈ S, eucNorm x ≤ eucNorm y := by
  obtain ⟨x₀, hx₀⟩ := hS
  set R := eucNorm x₀ with hR
  have hKne : (S ∩ Metric.closedBall (0 : Space n) R).Nonempty := by
    refine ⟨x₀, hx₀, ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_eucNorm x₀
  have hKc : IsCompact (S ∩ Metric.closedBall (0 : Space n) R) := by
    refine Metric.isCompact_of_isClosed_isBounded (hclosed.inter Metric.isClosed_closedBall) ?_
    exact Metric.isBounded_closedBall.subset Set.inter_subset_right
  obtain ⟨x, hx, hmin⟩ := hKc.exists_isMinOn hKne continuous_eucNorm.continuousOn
  refine ⟨x, hx.1, fun y hy => ?_⟩
  by_cases hyK : eucNorm y ≤ R
  · exact hmin ⟨hy, by simpa [Metric.mem_closedBall, dist_zero_right] using le_trans (norm_le_eucNorm y) hyK⟩
  · rw [not_le] at hyK
    exact le_trans (hmin ⟨hx₀, by simpa [Metric.mem_closedBall, dist_zero_right] using norm_le_eucNorm x₀⟩) hyK.le




/-! ==================== Stage2 ==================== -/


variable {n : ℕ}

/-! ## Prefixes, flags, greedy families -/

/-- The prefix of a finite family: its first `i` vectors. -/
def pre {m : ℕ} (w : Fin m → Space n) (i : Fin m) : Fin i.val → Space n :=
  fun j => w ⟨j.val, lt_trans j.isLt i.isLt⟩

theorem pre_snoc_castSucc {m : ℕ} (w : Fin m → Space n) (x : Space n) (i : Fin m) :
    pre (Fin.snoc w x) i.castSucc = pre w i := by
  funext j
  have h : (⟨j.val, lt_trans j.isLt i.castSucc.isLt⟩ : Fin (m + 1))
      = Fin.castSucc ⟨j.val, lt_trans j.isLt i.isLt⟩ := Fin.ext rfl
  simp only [pre, h, Fin.snoc_castSucc]

theorem pre_snoc_last {m : ℕ} (w : Fin m → Space n) (x : Space n) :
    pre (Fin.snoc w x) (Fin.last m) = w := by
  funext j
  have h : (⟨j.val, lt_trans j.isLt (Fin.last m).isLt⟩ : Fin (m + 1))
      = Fin.castSucc j := Fin.ext rfl
  simp only [pre, h, Fin.snoc_castSucc]

/-- The flag `V_i`: the real span of the first `i` members of the family. -/
def flag {m : ℕ} (w : Fin m → Space n) (i : Fin m) : Submodule ℝ (Space n) :=
  Submodule.span ℝ (Set.range (pre w i))

theorem range_pre {m : ℕ} (w : Fin m → Space n) (j : Fin m) :
    Set.range (pre w j) = w '' {k : Fin m | k.val < j.val} := by
  ext y
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨⟨a.val, lt_trans a.isLt j.isLt⟩, a.isLt, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨⟨k.val, hk⟩, by simp only [pre]⟩

theorem flag_snoc_castSucc {m : ℕ} (w : Fin m → Space n) (x : Space n) (i : Fin m) :
    flag (Fin.snoc w x) i.castSucc = flag w i := by
  simp only [flag, pre_snoc_castSucc]

theorem flag_snoc_last {m : ℕ} (w : Fin m → Space n) (x : Space n) :
    flag (Fin.snoc w x) (Fin.last m) = Submodule.span ℝ (Set.range w) := by
  simp only [flag, pre_snoc_last]

/-- A greedy family: lattice vectors, `ℝ`-independent, each one a shortest lattice vector
outside the span of its predecessors. -/
structure IsGreedy (Λ : Lattice n) {m : ℕ} (w : Fin m → Space n) : Prop where
  mem : ∀ i, w i ∈ Λ.toSubmodule
  indep : LinearIndependent ℝ w
  min : ∀ (i : Fin m) (x : Space n), x ∈ Λ.toSubmodule → x ∉ flag w i →
    eucNorm (w i) ≤ eucNorm x

theorem isGreedy_zero (Λ : Lattice n) : IsGreedy Λ (Fin.elim0 : Fin 0 → Space n) :=
  ⟨fun i => i.elim0, linearIndependent_empty_type, fun i => i.elim0⟩

theorem IsGreedy.eucNorm_mono {Λ : Lattice n} {m : ℕ} {w : Fin m → Space n}
    (h : IsGreedy Λ w) {i j : Fin m} (hij : j ≤ i) : eucNorm (w j) ≤ eucNorm (w i) := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · refine h.min j (w i) (h.mem i) ?_
    rw [flag, range_pre]
    set s : Set (Fin m) := {k : Fin m | k.val < j.val} with hs
    have hlio : LinearIndepOn ℝ w s := h.indep.linearIndepOn s
    have hnotin : i ∉ s := by
      simp only [hs, mem_ofPred_eq, not_lt]
      omega
    have hins : LinearIndepOn ℝ w (insert i s) := h.indep.linearIndepOn (insert i s)
    exact (hlio.notMem_span_iff).mpr ⟨hins, hnotin⟩

/-! ## Outside a proper flag there are lattice vectors -/

theorem exists_mem_notMem_span (Λ : Lattice n) {m : ℕ} {w : Fin m → Space n}
    (hli : LinearIndependent ℝ w) (hm : m < n) :
    ∃ x ∈ Λ.toSubmodule, x ∉ Submodule.span ℝ (Set.range w) := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  have hle : (⊤ : Submodule ℝ (Space n)) ≤ Submodule.span ℝ (Set.range w) := by
    rw [← Λ.span_top]
    exact Submodule.span_le.mpr fun x hx => hcon x hx
  have htop : Submodule.span ℝ (Set.range w) = ⊤ := top_le_iff.mp hle
  have h1 : finrank ℝ (Submodule.span ℝ (Set.range w)) = m := by
    rw [finrank_span_eq_card hli]
    simp
  have h2 : finrank ℝ (⊤ : Submodule ℝ (Space n)) = n := by simp
  rw [htop, h2] at h1
  omega

/-! ## The minimum of `eucNorm` over a non-empty set of lattice vectors -/

theorem Lattice.exists_min_eucNorm' (Λ : Lattice n) {S : Set (Space n)} (hS : S.Nonempty)
    (hsub : S ⊆ (Λ.toSubmodule : Set (Space n))) :
    ∃ x ∈ S, ∀ y ∈ S, eucNorm x ≤ eucNorm y := by
  obtain ⟨x₀, hx₀⟩ := hS
  set A : Set (Space n) := {y | y ∈ S ∧ eucNorm y ≤ eucNorm x₀} with hA
  have hAne : A.Nonempty := ⟨x₀, hx₀, le_rfl⟩
  have hfin : A.Finite := by
    have h1 : A ⊆ Metric.closedBall (0 : Space n) (eucNorm x₀) ∩ (Λ.toSubmodule : Set (Space n)) := by
      rintro y ⟨hyS, hy⟩
      exact ⟨by simp only [Metric.mem_closedBall, dist_zero_right]; exact le_trans (norm_le_eucNorm y) hy,
        hsub hyS⟩
    exact (Λ.finite_inter_closedBall (eucNorm x₀)).subset h1
  obtain ⟨x, hxA, hx⟩ := Set.exists_min_image A eucNorm hfin hAne
  refine ⟨x, hxA.1, fun y hy => ?_⟩
  by_cases h : eucNorm y ≤ eucNorm x₀
  · exact hx y ⟨hy, h⟩
  · rw [not_le] at h
    exact le_trans (hx x₀ ⟨hx₀, le_rfl⟩) h.le

/-! ## One greedy step -/

/-- The set of lattice vectors outside the span of the current family. -/
def greedySet (Λ : Lattice n) {m : ℕ} (w : Fin m → Space n) : Set (Space n) :=
  {x | x ∈ Λ.toSubmodule ∧ x ∉ Submodule.span ℝ (Set.range w)}

theorem greedySet_subset (Λ : Lattice n) {m : ℕ} (w : Fin m → Space n) :
    greedySet Λ w ⊆ (Λ.toSubmodule : Set (Space n)) := fun _ h => h.1

/-- The next greedy vector, chosen as a shortest lattice vector outside the span (junk `0`
when there is none). -/
noncomputable def gnext (Λ : Lattice n) {m : ℕ} (w : Fin m → Space n) : Space n := by
  classical
  exact if h : (greedySet Λ w).Nonempty then
    (Λ.exists_min_eucNorm' h (greedySet_subset Λ w)).choose
  else 0

theorem gnext_spec (Λ : Lattice n) {m : ℕ} (w : Fin m → Space n)
    (hne : (greedySet Λ w).Nonempty) :
    gnext Λ w ∈ greedySet Λ w ∧
      ∀ y ∈ greedySet Λ w, eucNorm (gnext Λ w) ≤ eucNorm y := by
  classical
  have h := (Λ.exists_min_eucNorm' hne (greedySet_subset Λ w)).choose_spec
  have hg : gnext Λ w = (Λ.exists_min_eucNorm' hne (greedySet_subset Λ w)).choose := by
    unfold gnext
    exact dif_pos hne
  rw [hg]
  exact h

/-- **The greedy step**: appending a shortest lattice vector outside the span of the current
family keeps the family greedy. -/
theorem isGreedy_snoc (Λ : Lattice n) {m : ℕ} {w : Fin m → Space n} (hw : IsGreedy Λ w)
    (hm : m < n) : IsGreedy Λ (Fin.snoc w (gnext Λ w)) := by
  have hne : (greedySet Λ w).Nonempty := by
    obtain ⟨x, hx1, hx2⟩ := exists_mem_notMem_span Λ hw.indep hm
    exact ⟨x, hx1, hx2⟩
  obtain ⟨hspec, hmin⟩ := gnext_spec Λ w hne
  have hxmem : gnext Λ w ∈ Λ.toSubmodule := hspec.1
  have hxout : gnext Λ w ∉ Submodule.span ℝ (Set.range w) := hspec.2
  refine ⟨?_, ?_, ?_⟩
  · intro i
    cases i using Fin.lastCases with
    | last => simpa using hxmem
    | cast i => simpa using hw.mem i
  · exact hw.indep.finSnoc hxout
  · intro i x hxmem' hxflag
    cases i using Fin.lastCases with
    | last =>
        have hfl : flag (Fin.snoc w (gnext Λ w)) (Fin.last m) = Submodule.span ℝ (Set.range w) :=
          flag_snoc_last w (gnext Λ w)
        rw [hfl] at hxflag
        simp only [Fin.snoc_last]
        exact hmin x ⟨hxmem', hxflag⟩
    | cast i =>
        have hfl : flag (Fin.snoc w (gnext Λ w)) i.castSucc = flag w i :=
          flag_snoc_castSucc w (gnext Λ w) i
        rw [hfl] at hxflag
        simp only [Fin.snoc_castSucc]
        exact hw.min i x hxmem' hxflag

/-! ## The greedy chain -/

/-- The greedy chain: `gpref Λ m` is the family of the first `m` greedy vectors. -/
noncomputable def gpref (Λ : Lattice n) : (m : ℕ) → Fin m → Space n
  | 0 => Fin.elim0
  | (m + 1) => Fin.snoc (gpref Λ m) (gnext Λ (gpref Λ m))

theorem isGreedy_gpref (Λ : Lattice n) : ∀ m : ℕ, m ≤ n → IsGreedy Λ (gpref Λ m)
  | 0, _ => isGreedy_zero Λ
  | (m + 1), hm => by
      have hm' : m < n := by omega
      have := isGreedy_gpref Λ m (by omega)
      exact isGreedy_snoc Λ this hm'

/-- The greedy chain of a lattice of rank `n`. -/
noncomputable def greedyChain (Λ : Lattice n) : Fin n → Space n := gpref Λ n

theorem isGreedy_greedyChain (Λ : Lattice n) : IsGreedy Λ (greedyChain Λ) :=
  isGreedy_gpref Λ n le_rfl




/-! ==================== Stage3 ==================== -/


variable {n : ℕ}

/-- `λ_{i+1} ≤ |w_i|` for a greedy family `w`. -/
theorem successiveMin_le_eucNorm {Λ : Lattice n} {w : Fin n → Space n} (hw : IsGreedy Λ w)
    (i : Fin n) : Λ.successiveMin i ≤ eucNorm (w i) := by
  have hmem : eucNorm (w i) ∈ successiveMinSet Λ i := by
    refine ⟨fun k : Fin (i.val + 1) => w ⟨k.val, by omega⟩,
      fun k => hw.mem _, ?_, fun k => ?_⟩
    · exact hw.indep.comp _ (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
    · exact hw.eucNorm_mono (j := ⟨k.val, by omega⟩) (by show k.val ≤ i.val; omega)
  rw [successiveMin_eq_sInf]
  exact csInf_le (successiveMinSet_bddBelow Λ i) hmem

/-- `|w_i| ≤ λ_{i+1}` for a greedy family `w`: `i + 1` independent lattice vectors of length
`≤ λ_{i+1}` cannot all lie in the `i`-dimensional flag `V_i`. -/
theorem eucNorm_le_successiveMin {Λ : Lattice n} {w : Fin n → Space n} (hw : IsGreedy Λ w)
    (i : Fin n) : eucNorm (w i) ≤ Λ.successiveMin i := by
  rw [successiveMin_eq_sInf]
  refine le_csInf (successiveMinSet_nonempty Λ i) ?_
  rintro lam ⟨u, humem, huind, hub⟩
  have hex : ∃ k : Fin (i.val + 1), u k ∉ flag w i := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have hind_pre : LinearIndependent ℝ (pre w i) :=
      hw.indep.comp (fun j : Fin i.val => (⟨j.val, lt_trans j.isLt i.isLt⟩ : Fin n))
        (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
    have h2 : finrank ℝ (flag w i) = i.val := by
      rw [flag, finrank_span_eq_card hind_pre]
      simp
    have hVle : Submodule.span ℝ (Set.range u) ≤ flag w i :=
      Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hcon k)
    have h1 : finrank ℝ (Submodule.span ℝ (Set.range u)) = i.val + 1 := by
      rw [finrank_span_eq_card huind]
      simp
    have hmono := Submodule.finrank_mono hVle
    omega
  obtain ⟨k, hk⟩ := hex
  exact le_trans (hw.min i (u k) (humem k) hk) (hub k)

/-- **The lengths of the greedy chain are the successive minima**: `|w_i| = λ_{i+1}`. -/
theorem eucNorm_greedyChain_eq_successiveMin (Λ : Lattice n) (i : Fin n) :
    eucNorm (greedyChain Λ i) = Λ.successiveMin i :=
  le_antisymm (eucNorm_le_successiveMin (isGreedy_greedyChain Λ) i)
    (successiveMin_le_eucNorm (isGreedy_greedyChain Λ) i)




/-! ==================== Stage4 ==================== -/


variable {n : ℕ}

theorem greedyChain_span_real (Λ : Lattice n) :
    Submodule.span ℝ (Set.range (greedyChain Λ)) = ⊤ := by
  have hind : LinearIndependent ℝ (greedyChain Λ) := (isGreedy_greedyChain Λ).indep
  have h1 : finrank ℝ (Submodule.span ℝ (Set.range (greedyChain Λ))) = n := by
    rw [finrank_span_eq_card hind]
    simp
  refine Submodule.eq_top_of_finrank_eq ?_
  simp [h1]

/-- **Cassels' bound, reduced to the exactness of the greedy flag.**  If the greedy chain
`w_0, …, w_{n-1}` generates `Λ` over `ℤ`, then it is a `ℤ`-basis of `Λ` whose `i`-th vector has
length exactly `λ_{i+1}`; in particular the literal bound `|b i| ≤ (i+1) λ_{i+1}` holds. -/
theorem exists_cassels_basis_of_greedy_span (Λ : Lattice n)
    (hspan : Λ.toSubmodule = Submodule.span ℤ (Set.range (greedyChain Λ))) :
    ∃ b : Basis (Fin n) ℝ (Space n), Λ.toSubmodule = Submodule.span ℤ (Set.range b) ∧
      ∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i := by
  have hind : LinearIndependent ℝ (greedyChain Λ) := (isGreedy_greedyChain Λ).indep
  set b : Basis (Fin n) ℝ (Space n) :=
    Basis.mk hind (by rw [greedyChain_span_real]) with hbdef
  have hb : ∀ i, b i = greedyChain Λ i := fun i => congrFun (Basis.coe_mk hind _) i
  refine ⟨b, ?_, ?_⟩
  · rw [hspan]
    have : (Set.range b) = Set.range (greedyChain Λ) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨i, (hb i).symm⟩
      · rintro ⟨i, rfl⟩; exact ⟨i, hb i⟩
    rw [this]
  · intro i
    have h := eucNorm_greedyChain_eq_successiveMin Λ i
    rw [hb i, h]
    have hone : (1 : ℝ) ≤ ((i : ℕ) + 1) := by
      have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg i
      linarith
    calc Λ.successiveMin i = 1 * Λ.successiveMin i := (one_mul _).symm
      _ ≤ ((i : ℕ) + 1) * Λ.successiveMin i :=
          mul_le_mul_of_nonneg_right hone (successiveMin_nonneg Λ i)




/-! ==================== Stage5 ==================== -/


variable {n : ℕ}

/-! ## The basis given by the greedy chain -/

/-- The `ℝ`-basis of `ℝⁿ` formed by the greedy chain. -/
noncomputable def greedyBasis (Λ : Lattice n) : Basis (Fin n) ℝ (Space n) :=
  Basis.mk (isGreedy_greedyChain Λ).indep (by rw [greedyChain_span_real])

@[simp]
theorem greedyBasis_apply (Λ : Lattice n) (i : Fin n) :
    greedyBasis Λ i = greedyChain Λ i :=
  congrFun (Basis.coe_mk _ _) i

/-- The `i`-th coefficient functional of the greedy basis. -/
noncomputable def gcoord (Λ : Lattice n) (i : Fin n) : Space n →ₗ[ℝ] ℝ :=
  (greedyBasis Λ).coord i

theorem gcoord_self (Λ : Lattice n) (i : Fin n) : gcoord Λ i (greedyChain Λ i) = 1 := by
  rw [gcoord, Basis.coord_apply, ← greedyBasis_apply, Basis.repr_self]
  simp

theorem gcoord_ne (Λ : Lattice n) {i j : Fin n} (h : i ≠ j) :
    gcoord Λ i (greedyChain Λ j) = 0 := by
  rw [gcoord, Basis.coord_apply, ← greedyBasis_apply, Basis.repr_self]
  simp [h, Ne.symm h]

/-- The flag `V_i = span_ℝ(w_0, …, w_{i-1})`, written as the joint kernel of the coefficient
functionals with index `≥ i`. -/
def gV (Λ : Lattice n) (i : ℕ) : Submodule ℝ (Space n) :=
  ⨅ j : Fin n, ⨅ _hj : i ≤ j.val, LinearMap.ker (gcoord Λ j)

theorem mem_gV {Λ : Lattice n} {i : ℕ} {x : Space n} :
    x ∈ gV Λ i ↔ ∀ j : Fin n, i ≤ j.val → gcoord Λ j x = 0 := by
  simp [gV]

theorem gV_mono {Λ : Lattice n} {i i' : ℕ} (h : i ≤ i') : gV Λ i ≤ gV Λ i' := by
  intro x hx
  rw [mem_gV] at hx ⊢
  exact fun j hj => hx j (le_trans h hj)

theorem gV_zero (Λ : Lattice n) : gV Λ 0 = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [mem_gV] at hx
  have h := hx
  suffices x = 0 by simpa [this]
  have : ∀ j : Fin n, gcoord Λ j x = 0 := fun j => hx j (Nat.zero_le _)
  have hzero : (greedyBasis Λ).repr x = 0 := by
    ext j
    simpa [gcoord] using this j
  exact (greedyBasis Λ).repr.injective (by simpa using hzero)

theorem gV_n (Λ : Lattice n) : gV Λ n = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [mem_gV]
  intro j hj
  omega

theorem gV_apply_mem (Λ : Lattice n) (i : Fin n) (x : Space n) (hx : x ∈ gV Λ i.val) :
    gcoord Λ i x = 0 := by
  rw [mem_gV] at hx
  exact hx i le_rfl

/-- The first `i` vectors of the greedy chain (for `i ≤ n`). -/
def gpre (Λ : Lattice n) (i : ℕ) (hi : i ≤ n) : Fin i → Space n :=
  fun k => greedyChain Λ ⟨k.val, lt_of_lt_of_le k.isLt hi⟩

theorem gpre_val (Λ : Lattice n) {i : ℕ} (hi : i ≤ n) (k : Fin i) :
    gpre Λ i hi k = greedyChain Λ ⟨k.val, lt_of_lt_of_le k.isLt hi⟩ := rfl

/-- The flag `V_i` is spanned by the first `i` greedy vectors. -/
theorem gV_le_span (Λ : Lattice n) {i : ℕ} (hi : i ≤ n) :
    gV Λ i ≤ Submodule.span ℝ (Set.range (gpre Λ i hi)) := by
  intro x hx
  rw [mem_gV] at hx
  have hrepr : x = ∑ j : Fin n, (gcoord Λ j x) • greedyChain Λ j := by
    conv_lhs => rw [← (greedyBasis Λ).sum_repr x]
    exact Finset.sum_congr rfl fun j _ => by rw [gcoord, Basis.coord_apply, greedyBasis_apply]
  rw [hrepr]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : j.val < i
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨⟨j.val, hj⟩, by simp [gpre_val]⟩
  · rw [not_lt] at hj
    rw [hx j hj, zero_smul]
    exact Submodule.zero_mem _

theorem gV_span_le (Λ : Lattice n) {i : ℕ} (hi : i ≤ n) :
    Submodule.span ℝ (Set.range (gpre Λ i hi)) ≤ gV Λ i := by
  rw [Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  change gpre Λ i hi k ∈ gV Λ i
  rw [mem_gV]
  intro j hj
  have hne : (⟨k.val, lt_of_lt_of_le k.isLt hi⟩ : Fin n) ≠ j := by
    intro h
    have hv : i ≤ k.val := by rw [← h] at hj; exact hj
    omega
  rw [gpre_val]
  exact gcoord_ne Λ (Ne.symm hne)

/-! ## Rounding in a lattice basis -/

/-- **Rounding**: every element of the `ℝ`-span of an independent family `b` is within
`½ ∑ |b_j|` of an element of its `ℤ`-span. -/
theorem exists_zsmul_close {m : ℕ} {b : Fin m → Space n} (hb : LinearIndependent ℝ b)
    {x : Space n} (hx : x ∈ Submodule.span ℝ (Set.range b)) :
    ∃ z ∈ Submodule.span ℤ (Set.range b), eucNorm (x - z) ≤ (1 / 2) * ∑ j, eucNorm (b j) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  set z : Space n := ∑ j, ((round (c j) : ℤ) : ℝ) • b j with hz
  have hzmem : z ∈ Submodule.span ℤ (Set.range b) := by
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  refine ⟨z, hzmem, ?_⟩
  have hdiff : x - z = ∑ j, (c j - ((round (c j) : ℤ) : ℝ)) • b j := by
    rw [← hc, hz, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [sub_smul]
  rw [hdiff]
  calc eucNorm (∑ j, (c j - ((round (c j) : ℤ) : ℝ)) • b j)
      ≤ ∑ j, eucNorm ((c j - ((round (c j) : ℤ) : ℝ)) • b j) := eucNorm_sum_le _ _
    _ = ∑ j, |c j - ((round (c j) : ℤ) : ℝ)| * eucNorm (b j) :=
        Finset.sum_congr rfl fun j _ => eucNorm_smul _ _
    _ ≤ ∑ j, (1 / 2) * eucNorm (b j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_right (abs_sub_round (c j)) (eucNorm_nonneg' _)
    _ = (1 / 2) * ∑ j, eucNorm (b j) := by rw [Finset.mul_sum]

/-! ## Subgroups of `ℝ` inside finitely many translates of `ℤ` -/

/-- A subgroup of `ℝ` that contains `1` and is contained in a finite union of translates of `ℤ`
equals `(1/m)ℤ` for a positive integer `m`. -/
theorem subgroup_eq_zmultiples {T : AddSubgroup ℝ} {E : Finset ℝ}
    (hT : ∀ t ∈ T, ∃ e ∈ E, ∃ k : ℤ, t = e + (k : ℝ)) (h1 : (1 : ℝ) ∈ T) :
    ∃ m : ℕ, 0 < m ∧ (∀ t ∈ T, ∃ k : ℤ, t = k * (1 / m)) ∧ (1 / m : ℝ) ∈ T := by
  have hfin : {t : ℝ | t ∈ T ∧ 0 < t ∧ t ≤ 1}.Finite := by
    have hsub : {t : ℝ | t ∈ T ∧ 0 < t ∧ t ≤ 1} ⊆
        ↑(E.biUnion (fun e => (Finset.Icc ⌈-e⌉ ⌊1 - e⌋).image (fun k : ℤ => e + (k : ℝ)))) := by
      rintro t ⟨htT, hpos, hle⟩
      obtain ⟨e, heE, k, rfl⟩ := hT t htT
      refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨e, heE, ?_⟩)
      refine Finset.mem_image.mpr ⟨k, ?_, rfl⟩
      rw [Finset.mem_Icc]
      constructor
      · rw [Int.ceil_le]; linarith
      · rw [Int.le_floor]; push_cast; linarith
    exact (Finset.finite_toSet _).subset hsub
  have hne : {t : ℝ | t ∈ T ∧ 0 < t ∧ t ≤ 1}.Nonempty := ⟨1, h1, one_pos, le_rfl⟩
  obtain ⟨s, ⟨hsT, hspos, hsle⟩, hsmin⟩ :=
    Set.exists_min_image {t : ℝ | t ∈ T ∧ 0 < t ∧ t ≤ 1} id hfin hne
  have hkey : ∀ t ∈ T, 0 < t → ∃ k : ℤ, 0 ≤ k ∧ t = k * s := by
    intro t htT htpos
    set k : ℤ := ⌊t / s⌋ with hk
    have hk1 : (k : ℝ) ≤ t / s := Int.floor_le _
    have hk2 : t / s < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have h0 : (k : ℝ) * s ≤ t := by
      rw [le_div_iff₀ hspos] at hk1; linarith
    have h1' : t < ((k : ℝ) + 1) * s := by
      rw [div_lt_iff₀ hspos] at hk2; linarith
    have hk0 : 0 ≤ k := by
      rcases Int.lt_or_le k 0 with h | h
      · exfalso
        have : ((k : ℝ) + 1) * s ≤ 0 := by
          have : (k : ℝ) + 1 ≤ 0 := by
            have : (k : ℝ) ≤ -1 := by
              have : k ≤ -1 := by omega
              exact_mod_cast this
            linarith
          nlinarith
        linarith
      · exact h
    have hrT : t - (k : ℝ) * s ∈ T := by
      have hz : (k : ℝ) * s = k • s := by rw [zsmul_eq_mul]
      rw [hz]
      exact T.sub_mem htT (T.zsmul_mem hsT k)
    have hr0 : 0 ≤ t - (k : ℝ) * s := by linarith
    have hlt : t - (k : ℝ) * s < s := by linarith
    have hr : t - (k : ℝ) * s = 0 := by
      rcases eq_or_lt_of_le hr0 with h | h
      · exact h.symm
      · exfalso
        have hmem : t - (k : ℝ) * s ∈ {u : ℝ | u ∈ T ∧ 0 < u ∧ u ≤ 1} :=
          ⟨hrT, h, le_trans hlt.le hsle⟩
        have := hsmin (t - (k : ℝ) * s) hmem
        simp only [id] at this
        linarith
    exact ⟨k, hk0, by linarith⟩
  have hmem : ∀ t ∈ T, ∃ k : ℤ, t = k * s := by
    intro t htT
    rcases lt_trichotomy t 0 with h | h | h
    · obtain ⟨k, -, hk⟩ := hkey (-t) (T.neg_mem htT) (by linarith)
      refine ⟨-k, ?_⟩
      rw [show ((↑(-k) : ℝ) * s) = -((k : ℝ) * s) by push_cast; ring, ← hk]
      ring
    · exact ⟨0, by rw [h]; simp⟩
    · obtain ⟨k, -, hk⟩ := hkey t htT h
      exact ⟨k, hk⟩
  obtain ⟨m, hm⟩ := hmem 1 h1
  have hmpos : 0 < m := by
    rcases Int.lt_or_le m 0 with h | h
    · exfalso
      have hle : (m : ℝ) * s ≤ 0 := by
        have : (m : ℝ) ≤ 0 := by exact_mod_cast le_of_lt h
        nlinarith
      linarith
    · rcases eq_or_lt_of_le h with h0 | h0
      · exfalso; rw [← h0] at hm; simp at hm
      · omega
  have hsval : s = 1 / m := by
    field_simp
    linarith [hm]
  have hmcast : ((m : ℤ) : ℝ) = ((m.toNat : ℕ) : ℝ) := by
    have h : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg (le_of_lt hmpos)
    conv_lhs => rw [← h]
    push_cast
    rfl
  refine ⟨m.toNat, by omega, fun t htT => ?_, ?_⟩
  · obtain ⟨k, hk⟩ := hmem t htT
    refine ⟨k, ?_⟩
    rw [hk, hsval, hmcast]
  · have hz : (1 / ((m.toNat : ℕ) : ℝ)) = ((1 : ℤ) • s) := by
      rw [zsmul_eq_mul]
      push_cast
      rw [hsval, hmcast]
      ring
    rw [hz]
    exact T.zsmul_mem hsT 1




/-! ==================== Stage6 ==================== -/


variable {n : ℕ}

/-- The lattice slice `Λ ∩ V_i`. -/
def Lslice (Λ : Lattice n) (i : ℕ) : Set (Space n) :=
  {x | x ∈ Λ.toSubmodule ∧ x ∈ gV Λ i}

/-- The `ℤ`-span of a family is contained in its `ℝ`-span. -/
theorem zspan_subset_rspan {m : ℕ} (b : Fin m → Space n) :
    (Submodule.span ℤ (Set.range b) : Set (Space n)) ⊆ Submodule.span ℝ (Set.range b) := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span hz
  | zero => exact Submodule.zero_mem _
  | add x y hx hy ihx ihy => exact Submodule.add_mem _ ihx ihy
  | smul k x hx ih =>
      have hk : k • x = (k : ℝ) • x := by rw [Int.cast_smul_eq_zsmul]
      rw [hk]
      exact Submodule.smul_mem _ _ ih

/-- **The coordinate set is `(1/m)ℤ`.**  For `i + 1 ≤ n`, the `i`-th coordinates of the lattice
vectors in `V_{i+1}` form `(1/m)ℤ` for some positive integer `m`. -/
theorem exists_coord_generator (Λ : Lattice n) {i : ℕ} (hi : i + 1 ≤ n) :
    ∃ m : ℕ, 0 < m ∧
      (∀ x ∈ Lslice Λ (i + 1), ∃ k : ℤ, gcoord Λ ⟨i, by omega⟩ x = k * (1 / m)) ∧
      (∃ x ∈ Lslice Λ (i + 1), gcoord Λ ⟨i, by omega⟩ x = 1 / m) := by
  classical
  set inn : Fin n := ⟨i, by omega⟩ with hinn
  set c : Space n →ₗ[ℝ] ℝ := gcoord Λ inn with hc
  -- the subgroup of coordinates
  let T : AddSubgroup ℝ :=
    { carrier := c '' (Lslice Λ (i + 1))
      zero_mem' := by
        refine Exists.intro 0 ?_
        refine And.intro ?_ ?_
        · exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
        · simp
      add_mem' := by
        rintro a b ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        refine Exists.intro (x + y) ?_
        refine And.intro ?_ ?_
        · exact ⟨Submodule.add_mem _ hx.1 hy.1, Submodule.add_mem _ hx.2 hy.2⟩
        · simp
      neg_mem' := by
        rintro a ⟨x, hx, rfl⟩
        refine Exists.intro (-x) ?_
        refine And.intro ?_ ?_
        · exact ⟨Submodule.neg_mem _ hx.1, Submodule.neg_mem _ hx.2⟩
        · simp }
  have hT1 : (1 : ℝ) ∈ T := by
    refine Exists.intro (greedyChain Λ inn) ?_
    refine And.intro ?_ ?_
    · refine ⟨(isGreedy_greedyChain Λ).mem _, ?_⟩
      rw [mem_gV]
      intro j hj
      have hne : j ≠ inn := by
        intro h
        have hv : j.val = i := by simpa using congrArg Fin.val h
        omega
      exact gcoord_ne (Λ := Λ) (i := j) (j := inn) hne
    · exact gcoord_self Λ inn
  -- the rounding radius
  set R' : ℝ := (1 / 2) * ∑ k : Fin (i + 1), eucNorm (gpre Λ (i + 1) hi k) with hR'
  set E : Set ℝ := c '' {y : Space n | y ∈ Lslice Λ (i + 1) ∧ eucNorm y ≤ R'} with hE
  have hEfin : E.Finite := by
    have hind : LinearIndependent ℝ (gpre Λ (i + 1) hi) :=
      (isGreedy_greedyChain Λ).indep.comp (Fin.castLE hi)
        (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
    have h1 : {y : Space n | y ∈ Lslice Λ (i + 1) ∧ eucNorm y ≤ R'} ⊆
        Metric.closedBall (0 : Space n) R' ∩ (Λ.toSubmodule : Set (Space n)) := by
      rintro y ⟨⟨hyΛ, -⟩, hy⟩
      refine ⟨?_, hyΛ⟩
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact le_trans (norm_le_eucNorm y) hy
    have h2 : {y : Space n | y ∈ Lslice Λ (i + 1) ∧ eucNorm y ≤ R'}.Finite :=
      (Λ.finite_inter_closedBall R').subset h1
    exact h2.image c
  -- the coordinates of lattice vectors are `E + ℤ`
  have hTsub : ∀ t ∈ T, ∃ e ∈ hEfin.toFinset, ∃ k : ℤ, t = e + (k : ℝ) := by
    rintro t ⟨x, hxL, rfl⟩
    have hxspan : x ∈ Submodule.span ℝ (Set.range (gpre Λ (i + 1) hi)) :=
      gV_le_span Λ hi hxL.2
    have hind : LinearIndependent ℝ (gpre Λ (i + 1) hi) :=
      (isGreedy_greedyChain Λ).indep.comp (Fin.castLE hi)
        (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
    obtain ⟨z, hzmem, hzb⟩ := exists_zsmul_close hind hxspan
    -- `c z` is an integer
    have hzint : ∃ k : ℤ, c z = (k : ℝ) := by
      have hZ : ∀ y ∈ Submodule.span ℤ (Set.range (gpre Λ (i + 1) hi)),
          ∃ k : ℤ, c y = (k : ℝ) := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem y hy =>
            obtain ⟨j, rfl⟩ := hy
            have h1 : gpre Λ (i + 1) hi j = greedyChain Λ (Fin.castLE hi j) := rfl
            rw [h1]
            by_cases h : Fin.castLE hi j = inn
            · exact ⟨1, by rw [h, gcoord_self]; norm_num⟩
            · refine ⟨0, ?_⟩
              have hne : inn ≠ Fin.castLE hi j := fun hh => h hh.symm
              rw [gcoord_ne (Λ := Λ) (i := inn) (j := Fin.castLE hi j) hne]
              norm_num
        | zero => exact ⟨0, by rw [map_zero]; norm_num⟩
        | add x y hx hy ihx ihy =>
            obtain ⟨a, ha⟩ := ihx
            obtain ⟨b, hb⟩ := ihy
            exact ⟨a + b, by rw [map_add, ha, hb]; push_cast; ring⟩
        | smul k x hx ih =>
            obtain ⟨a, ha⟩ := ih
            have hk : k • x = (k : ℝ) • x := by rw [Int.cast_smul_eq_zsmul]
            refine ⟨k * a, ?_⟩
            rw [hk, map_smul, ha]
            push_cast
            ring
      exact hZ z hzmem
    obtain ⟨k, hk⟩ := hzint
    -- the rounded difference
    have hzspan : z ∈ (Submodule.span ℝ (Set.range (gpre Λ (i + 1) hi)) : Set (Space n)) :=
      zspan_subset_rspan _ hzmem
    have hzV : z ∈ gV Λ (i + 1) := gV_span_le Λ hi hzspan
    have hzΛ : z ∈ Λ.toSubmodule := by
      have hle : Submodule.span ℤ (Set.range (gpre Λ (i + 1) hi)) ≤ Λ.toSubmodule := by
        rw [Submodule.span_le]
        rintro y ⟨j, rfl⟩
        exact (isGreedy_greedyChain Λ).mem (Fin.castLE hi j)
      exact hle hzmem
    have hzL : z ∈ Lslice Λ (i + 1) := ⟨hzΛ, hzV⟩
    have hy : x - z ∈ Lslice Λ (i + 1) := ⟨Submodule.sub_mem _ hxL.1 hzL.1, Submodule.sub_mem _ hxL.2 hzL.2⟩
    refine Exists.intro (c (x - z)) ?_
    refine And.intro ?_ ?_
    · refine hEfin.mem_toFinset.mpr ?_
      refine Exists.intro (x - z) ?_
      refine And.intro ?_ rfl
      exact ⟨hy, hzb⟩
    · refine Exists.intro k ?_
      rw [map_sub, hk]
      ring
  obtain ⟨m, hmpos, hmT, hms⟩ := subgroup_eq_zmultiples hTsub hT1
  obtain ⟨x, hx, hcx⟩ := hms
  exact ⟨m, hmpos, fun y hy => hmT (c y) ⟨y, hy, rfl⟩, x, hx, hcx⟩




/-! ==================== Stage7 ==================== -/


variable {n : ℕ}

/-! ## The arithmetic of the constant `2^i` -/

theorem geom_sum_two (i : ℕ) : (∑ j ∈ Finset.range i, (2 : ℝ) ^ j) = (2 : ℝ) ^ i - 1 := by
  have h := geom_sum_eq (x := (2 : ℝ)) (by norm_num) i
  have h2 : (2 : ℝ) - 1 = 1 := by norm_num
  rw [h2, div_one] at h
  exact h

theorem one_add_half_le_pow_two (i : ℕ) :
    1 + (1 / 2) * (∑ j : Fin i, (2 : ℝ) ^ (j : ℕ)) ≤ (2 : ℝ) ^ i := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (2 : ℝ) ^ j) i, geom_sum_two]
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
  linarith

/-! ## The induction -/

/-- **The repair induction**: for every `i ≤ n` the lattice slice `Λ ∩ V_i` has a `ℤ`-basis
`b_0, …, b_{i-1}` which is also an `ℝ`-basis of `V_i`, with `|b_j| ≤ 2^j λ_{j+1}`. -/
theorem repair (Λ : Lattice n) : ∀ (i : ℕ) (hi : i ≤ n), ∃ b : Fin i → Space n,
    (∀ x, x ∈ Submodule.span ℤ (Set.range b) ↔ x ∈ Lslice Λ i) ∧
    (Submodule.span ℝ (Set.range b) = gV Λ i) ∧
    LinearIndependent ℝ b ∧
    (∀ j : Fin i, eucNorm (b j) ≤ (((j : ℕ) + 1 : ℕ) : ℝ) * Λ.successiveMin (Fin.castLE hi j))
  | 0, hi => by
      have h0 : (Submodule.span ℤ (Set.range (Fin.elim0 : Fin 0 → Space n))) = ⊥ := by simp
      refine ⟨Fin.elim0, ?_, ?_, linearIndependent_empty_type, ?_⟩
      · intro x
        simp only [h0, Lslice, gV_zero, Set.mem_setOf_eq, Submodule.mem_bot, Submodule.mem_inf]
        exact ⟨fun hx => ⟨hx ▸ Submodule.zero_mem _, hx⟩, fun hx => hx.2⟩
      · rw [show (Submodule.span ℝ (Set.range (Fin.elim0 : Fin 0 → Space n))) = ⊥ from by simp,
          gV_zero]
      · intro j
        exact j.elim0
  | (i + 1), hi => by
      have hin : i < n := by omega
      have hi' : i ≤ n := by omega
      obtain ⟨b, hbZ, hbR, hbI, hbC⟩ := repair Λ i hi'
      obtain ⟨m, hmpos, hmT, hms⟩ := exists_coord_generator Λ (i := i) hi
      set inn : Fin n := ⟨i, hin⟩ with hinn
      set s : ℝ := 1 / m with hsdef
      have hspos : 0 < s := by rw [hsdef]; positivity
      -- the coset of vectors with coordinate exactly `s`
      have hcoset : (Lslice Λ (i + 1) ∩ {x : Space n | gcoord Λ inn x = s}).Nonempty := by
        obtain ⟨x, hx, hcx⟩ := hms
        exact ⟨x, hx, hcx⟩
      obtain ⟨bx, hbx, hbxmin⟩ := Λ.exists_min_eucNorm'
        (S := Lslice Λ (i + 1) ∩ {x : Space n | gcoord Λ inn x = s}) hcoset
        (fun y hy => hy.1.1)
      obtain ⟨hbxL, hbxc⟩ := hbx
      -- the extended family
      set bfun : Fin (i + 1) → Space n := Fin.snoc b bx with hbfun
      have hbfun_cast : ∀ j : Fin i, bfun j.castSucc = b j := fun j => by
        simp [hbfun]
      have hbfun_last : bfun (Fin.last i) = bx := by simp [hbfun]
      -- membership of the pieces
      have hbVi : ∀ j : Fin i, b j ∈ gV Λ i := fun j =>
        hbR ▸ Submodule.subset_span ⟨j, rfl⟩
      have hbV : ∀ j : Fin i, b j ∈ gV Λ (i + 1) := fun j => gV_mono (by omega) (hbVi j)
      have hbfun_Λ : ∀ k : Fin (i + 1), bfun k ∈ Λ.toSubmodule := by
        intro k
        cases k using Fin.lastCases with
        | last => rw [hbfun_last]; exact hbxL.1
        | cast j => rw [hbfun_cast]; exact ((hbZ (b j)).mp (Submodule.subset_span ⟨j, rfl⟩)).1
      have hbfun_V : ∀ k : Fin (i + 1), bfun k ∈ gV Λ (i + 1) := by
        intro k
        cases k using Fin.lastCases with
        | last => rw [hbfun_last]; exact hbxL.2
        | cast j => rw [hbfun_cast]; exact hbV j
      -- exactness of the `ℤ`-span
      have hb_subset : Submodule.span ℤ (Set.range b) ≤ Submodule.span ℤ (Set.range bfun) := by
        rw [Submodule.span_le]
        rintro y ⟨j, rfl⟩
        exact Submodule.subset_span ⟨Fin.castSucc j, by rw [hbfun_cast]⟩
      have hlast_mem : bx ∈ Submodule.span ℤ (Set.range bfun) :=
        Submodule.subset_span ⟨Fin.last i, by rw [hbfun_last]⟩
      have hZeq : ∀ x, x ∈ Submodule.span ℤ (Set.range bfun) ↔ x ∈ Lslice Λ (i + 1) := by
        intro x
        constructor
        · intro hx
          have hxΛ : x ∈ Λ.toSubmodule := by
            have hle : Submodule.span ℤ (Set.range bfun) ≤ Λ.toSubmodule := by
              rw [Submodule.span_le]
              rintro y ⟨k, rfl⟩
              exact hbfun_Λ k
            exact hle hx
          have hxV : x ∈ gV Λ (i + 1) := by
            have hle : Submodule.span ℝ (Set.range bfun) ≤ gV Λ (i + 1) := by
              rw [Submodule.span_le]
              rintro y ⟨k, rfl⟩
              exact hbfun_V k
            exact hle (zspan_subset_rspan _ hx)
          exact ⟨hxΛ, hxV⟩
        · rintro ⟨hxΛ, hxV⟩
          obtain ⟨k, hk⟩ := hmT x ⟨hxΛ, hxV⟩
          -- `x - k•bx` lies in `Λ ∩ V_i`
          have hsub : x - k • bx ∈ Lslice Λ i := by
            refine ⟨Submodule.sub_mem _ hxΛ (Submodule.smul_mem _ _ hbxL.1), ?_⟩
            rw [mem_gV]
            intro j hj
            by_cases hji : j.val = i
            · have hje : j = inn := Fin.ext hji
              subst hje
              rw [map_sub, map_zsmul, hbxc, hk]
              simp [hsdef]
            · have hge : i + 1 ≤ j.val := by
                have h1 : i < j.val := lt_of_le_of_ne hj (fun hh => hji hh.symm)
                omega
              have hx0 : gcoord Λ j x = 0 := (mem_gV.mp hxV) j hge
              have hb0 : gcoord Λ j bx = 0 := (mem_gV.mp hbxL.2) j hge
              rw [map_sub, map_zsmul, hx0, hb0]
              simp
          have h1 : x - k • bx ∈ Submodule.span ℤ (Set.range bfun) :=
            hb_subset ((hbZ _).mpr hsub)
          have h2 : k • bx ∈ Submodule.span ℤ (Set.range bfun) :=
            Submodule.smul_mem _ _ hlast_mem
          have hxeq : x = (x - k • bx) + k • bx := by abel
          rw [hxeq]
          exact Submodule.add_mem _ h1 h2
      -- the `ℝ`-span
      have hRsup : Submodule.span ℝ (Set.range bfun) ≤ gV Λ (i + 1) := by
        rw [Submodule.span_le]
        rintro y ⟨k, rfl⟩
        exact hbfun_V k
      have hy_i : bx - s • greedyChain Λ inn ∈ Submodule.span ℝ (Set.range b) := by
        rw [hbR]
        rw [mem_gV]
        intro j hj
        by_cases hji : j.val = i
        · have hje : j = inn := Fin.ext hji
          subst hje
          rw [map_sub, map_smul, hbxc, gcoord_self]
          simp [hsdef]
        · have hge : i + 1 ≤ j.val := by
            have h1 : i < j.val := lt_of_le_of_ne hj (fun hh => hji hh.symm)
            omega
          have hb0 : gcoord Λ j bx = 0 := (mem_gV.mp hbxL.2) j hge
          have hw0 : gcoord Λ j (greedyChain Λ inn) = 0 :=
            gcoord_ne (Λ := Λ) (i := j) (j := inn) (fun hh => by have hv : j.val = i := congrArg Fin.val hh; omega)
          rw [map_sub, map_smul, hb0, hw0]
          simp
      have hble : Submodule.span ℝ (Set.range b) ≤ Submodule.span ℝ (Set.range bfun) := by
        rw [Submodule.span_le]
        rintro y ⟨j, rfl⟩
        exact Submodule.subset_span ⟨Fin.castSucc j, by rw [hbfun_cast]⟩
      have hwi_mem : greedyChain Λ inn ∈ Submodule.span ℝ (Set.range bfun) := by
        have hbxspan : bx ∈ Submodule.span ℝ (Set.range bfun) :=
          Submodule.subset_span ⟨Fin.last i, by rw [hbfun_last]⟩
        have hsm : s • greedyChain Λ inn ∈ Submodule.span ℝ (Set.range bfun) := by
          have : s • greedyChain Λ inn = bx - (bx - s • greedyChain Λ inn) := by abel
          rw [this]
          refine Submodule.sub_mem _ hbxspan ?_
          exact hble hy_i
        have hsinv : (1 / s) • (s • greedyChain Λ inn) = greedyChain Λ inn := by
          rw [smul_smul, one_div, inv_mul_cancel₀ (ne_of_gt hspos), one_smul]
        rw [← hsinv]
        exact Submodule.smul_mem _ _ hsm
      have hReq : Submodule.span ℝ (Set.range bfun) = gV Λ (i + 1) := by
        refine le_antisymm hRsup ?_
        intro x hx
        have hsplit : x = gcoord Λ inn x • greedyChain Λ inn + (x - gcoord Λ inn x • greedyChain Λ inn) := by
          abel
        rw [hsplit]
        refine Submodule.add_mem _ (Submodule.smul_mem _ _ hwi_mem) ?_
        have : x - gcoord Λ inn x • greedyChain Λ inn ∈ gV Λ i := by
          rw [mem_gV]
          intro j hj
          by_cases hji : j.val = i
          · have hje : j = inn := Fin.ext hji
            subst hje
            rw [map_sub, map_smul, gcoord_self]
            simp
          · have hge : i + 1 ≤ j.val := by
              have h1 : i < j.val := lt_of_le_of_ne hj (fun hh => hji hh.symm)
              omega
            have hx0 : gcoord Λ j x = 0 := (mem_gV.mp hx) j hge
            have hw0 : gcoord Λ j (greedyChain Λ inn) = 0 :=
              gcoord_ne (Λ := Λ) (i := j) (j := inn) (fun hh => by have hv : j.val = i := congrArg Fin.val hh; omega)
            rw [map_sub, map_smul, hx0, hw0]
            simp
        have hthis : x - gcoord Λ inn x • greedyChain Λ inn ∈ Submodule.span ℝ (Set.range b) := by
          rw [hbR]
          exact this
        exact hble hthis
      refine ⟨bfun, hZeq, hReq, ?_, ?_⟩
      · -- independence
        rw [hbfun]
        refine hbI.finSnoc ?_
        intro hmem
        -- `bx ∉ span ℝ (range b)`: its last coordinate is `s ≠ 0` while vectors in `V_i` have zero
        have hzero : gcoord Λ inn bx = 0 := by
          have : bx ∈ gV Λ i := hbR ▸ hmem
          exact (mem_gV.mp this) inn le_rfl
        rw [hbxc] at hzero
        exact hspos.ne' hzero
      · -- the bounds
        intro j
        cases j using Fin.lastCases with
        | last =>
            rw [hbfun_last]
            obtain ⟨x₁, hx₁L, hx₁c⟩ := hms
            -- `y₁ = x₁ - s•w_i` lies in `V_i`
            have hy₁V : x₁ - s • greedyChain Λ inn ∈ gV Λ i := by
              rw [mem_gV]
              intro j hj
              by_cases hji : j.val = i
              · have hje : j = inn := Fin.ext hji
                subst hje
                rw [map_sub, map_smul, hx₁c, gcoord_self]
                simp [hsdef]
              · have hge : i + 1 ≤ j.val := by
                  have h1 : i < j.val := lt_of_le_of_ne hj (fun hh => hji hh.symm)
                  omega
                have hx0 : gcoord Λ j x₁ = 0 := (mem_gV.mp hx₁L.2) j hge
                have hw0 : gcoord Λ j (greedyChain Λ inn) = 0 :=
                  gcoord_ne (Λ := Λ) (i := j) (j := inn) (fun hh => by have hv : j.val = i := congrArg Fin.val hh; omega)
                rw [map_sub, map_smul, hx0, hw0]
                simp
            -- round `y₁` in the *greedy* family, which generates a sublattice of `Λ ∩ V_i`
            have hy₁span : x₁ - s • greedyChain Λ inn ∈
                Submodule.span ℝ (Set.range (gpre Λ i hi')) := gV_le_span Λ hi' hy₁V
            have hindg : LinearIndependent ℝ (gpre Λ i hi') :=
              (isGreedy_greedyChain Λ).indep.comp (Fin.castLE hi')
                (fun a c hac => Fin.ext (by simpa using congrArg Fin.val hac))
            obtain ⟨z, hzmem, hzb⟩ := exists_zsmul_close hindg hy₁span
            have hzΛ : z ∈ Λ.toSubmodule := by
              have hle : Submodule.span ℤ (Set.range (gpre Λ i hi')) ≤ Λ.toSubmodule := by
                rw [Submodule.span_le]
                rintro y ⟨k, rfl⟩
                exact (isGreedy_greedyChain Λ).mem (Fin.castLE hi' k)
              exact hle hzmem
            have hzV : z ∈ gV Λ i := gV_span_le Λ hi' (zspan_subset_rspan _ hzmem)
            have hcz : gcoord Λ inn z = 0 := gV_apply_mem Λ inn z hzV
            have hcomp : x₁ - z ∈ Lslice Λ (i + 1) ∩ {x : Space n | gcoord Λ inn x = s} := by
              refine ⟨⟨Submodule.sub_mem _ hx₁L.1 hzΛ, ?_⟩, ?_⟩
              · exact Submodule.sub_mem _ hx₁L.2 (gV_mono (by omega) hzV)
              · show gcoord Λ inn (x₁ - z) = s
                rw [map_sub, hx₁c, hcz, sub_zero]
            have hbnd := hbxmin (x₁ - z) hcomp
            have hsplit : x₁ - z = s • greedyChain Λ inn + ((x₁ - s • greedyChain Λ inn) - z) := by
              abel
            have hstep1 : eucNorm (x₁ - z) ≤ s * Λ.successiveMin inn +
                (1 / 2) * ∑ j : Fin i, eucNorm (gpre Λ i hi' j) := by
              rw [hsplit]
              refine (eucNorm_add_le _ _).trans ?_
              have h2 : eucNorm (s • greedyChain Λ inn) = s * Λ.successiveMin inn := by
                rw [eucNorm_smul, abs_of_pos hspos, eucNorm_greedyChain_eq_successiveMin]
              have h3 : eucNorm ((x₁ - s • greedyChain Λ inn) - z) ≤
                  (1 / 2) * ∑ j : Fin i, eucNorm (gpre Λ i hi' j) := hzb
              rw [h2]
              linarith
            have hs1 : s ≤ 1 := by
              rw [hsdef]
              have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmpos
              rw [div_le_one (by linarith)]
              exact hm1
            have hsum : (∑ j : Fin i, eucNorm (gpre Λ i hi' j)) ≤ (i : ℝ) * Λ.successiveMin inn := by
              have hterm : ∀ j : Fin i, eucNorm (gpre Λ i hi' j) = Λ.successiveMin (Fin.castLE hi' j) :=
                fun j => eucNorm_greedyChain_eq_successiveMin Λ (Fin.castLE hi' j)
              calc (∑ j : Fin i, eucNorm (gpre Λ i hi' j))
                  = ∑ j : Fin i, Λ.successiveMin (Fin.castLE hi' j) := Finset.sum_congr rfl fun j _ => hterm j
                _ ≤ ∑ j : Fin i, Λ.successiveMin inn := by
                    refine Finset.sum_le_sum fun j _ => successiveMin_mono Λ ?_
                    show j.val ≤ i
                    omega
                _ = (i : ℝ) * Λ.successiveMin inn := by
                    simp [Finset.sum_const, Finset.card_univ]
            have hgoal : Fin.castLE hi (Fin.last i) = inn := Fin.ext rfl
            rw [hgoal]
            calc eucNorm bx ≤ eucNorm (x₁ - z) := hbnd
              _ ≤ s * Λ.successiveMin inn + (1 / 2) * ∑ j : Fin i, eucNorm (gpre Λ i hi' j) := hstep1
              _ ≤ 1 * Λ.successiveMin inn + (1 / 2) * ((i : ℝ) * Λ.successiveMin inn) := by
                  refine add_le_add ?_ ?_
                  · exact mul_le_mul_of_nonneg_right hs1 (successiveMin_nonneg Λ inn)
                  · exact mul_le_mul_of_nonneg_left hsum (by norm_num)
              _ ≤ (((i : ℕ) + 1 : ℕ) : ℝ) * Λ.successiveMin inn := by
                  have hcoef : (1 : ℝ) + (1 / 2) * (i : ℝ) ≤ ((i : ℕ) + 1 : ℕ) := by
                    push_cast
                    have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
                    linarith
                  calc 1 * Λ.successiveMin inn + (1 / 2) * ((i : ℝ) * Λ.successiveMin inn)
                      = (1 + (1 / 2) * (i : ℝ)) * Λ.successiveMin inn := by ring
                    _ ≤ (((i : ℕ) + 1 : ℕ) : ℝ) * Λ.successiveMin inn :=
                        mul_le_mul_of_nonneg_right hcoef (successiveMin_nonneg Λ inn)
        | cast j =>
            rw [hbfun_cast]
            have hc : Fin.castLE hi j.castSucc = Fin.castLE hi' j := Fin.ext rfl
            rw [hc]
            exact hbC j




/-! ==================== Stage8 ==================== -/


variable {n : ℕ}

/-- **Cassels' Lemma 8**: there is a `ℤ`-basis of `Λ` whose `i`-th vector has length at most
`(i+1) λ_{i+1}`. -/
theorem exists_cassels_basis_literal (Λ : Lattice n) :
    ∃ b : Basis (Fin n) ℝ (Space n), Λ.toSubmodule = Submodule.span ℤ (Set.range b) ∧
      ∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i := by
  obtain ⟨w, hwZ, hwR, hwI, hwC⟩ := repair Λ n le_rfl
  have hspan : Submodule.span ℤ (Set.range w) = Λ.toSubmodule := by
    refine le_antisymm ?_ ?_
    · intro x hx
      exact ((hwZ x).mp hx).1
    · intro x hx
      exact (hwZ x).mpr ⟨hx, by rw [gV_n]; exact Submodule.mem_top⟩
  have htop : Submodule.span ℝ (Set.range w) = ⊤ := by
    rw [hwR, gV_n]
  have htop' : (⊤ : Submodule ℝ (Space n)) ≤ Submodule.span ℝ (Set.range w) := htop ▸ le_rfl
  set b : Basis (Fin n) ℝ (Space n) := Basis.mk hwI htop' with hbdef
  have hb : ∀ i, b i = w i := fun i => congrFun (Basis.coe_mk hwI htop') i
  have hrange : Set.range b = Set.range w := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, (hb i).symm⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, hb i⟩
  refine ⟨b, ?_, ?_⟩
  · rw [hrange, hspan]
  · intro i
    have hc : Fin.castLE (le_refl n) i = i := Fin.ext rfl
    simpa [hb, hc] using hwC i

/-- The same statement, now with the greedy exactness as an explicit hypothesis: then the bound is
sharp, `|b i| = λ_{i+1}`. -/
theorem exists_cassels_basis_of_greedy_span' (Λ : Lattice n)
    (hspan : Λ.toSubmodule = Submodule.span ℤ (Set.range (greedyChain Λ))) :
    ∃ b : Basis (Fin n) ℝ (Space n), Λ.toSubmodule = Submodule.span ℤ (Set.range b) ∧
      ∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i :=
  exists_cassels_basis_of_greedy_span Λ hspan



end CountingOMinimal
