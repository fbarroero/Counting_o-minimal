/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Family-adapted cell decomposition from piecewise continuity, chart-free

Follows the argument of `tonysf/lean-OMIN` (v4.30.0-rc1); the Lean code was written for this
repository: see `NOTICE`.
-/
import CountingOMinimal.Section3.Capstone
import CountingOMinimal.Section3.OCHpc
import CountingOMinimal.Section3.U2LowDim


open Set Function
open scoped Topology

namespace CountingOMinimal
noncomputable section

variable {S : OMinStructure}


/-! ## 2. The graph of a sum of two definable functions -/

theorem snocPt_two_zero (y : Space 2) (t : ℝ) : snocPt y t 0 = y 0 := by
  simp only [snocPt]
  rw [dite_eq_left (show ((0 : Fin 3) : ℕ) < 2 by norm_num)]
  exact congrArg y (Fin.ext rfl)

theorem snocPt_two_one (y : Space 2) (t : ℝ) : snocPt y t 1 = y 1 := by
  simp only [snocPt]
  rw [dite_eq_left (show ((1 : Fin 3) : ℕ) < 2 by norm_num)]
  exact congrArg y (Fin.ext rfl)

theorem snocPt_two_two (y : Space 2) (t : ℝ) : snocPt y t 2 = t := by
  simp only [snocPt]
  rw [dite_eq_right (show ¬ (((2 : Fin 3) : ℕ) < 2) by norm_num)]

theorem pair_one_zero (a b : ℝ) :
    (pair (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) : Space 2) 0 = a := by
  rw [show (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) from Fin.ext rfl]
  exact Fin.append_left _ _ 0

theorem pair_one_one (a b : ℝ) :
    (pair (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) : Space 2) 1 = b := by
  rw [show (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) from Fin.ext rfl]
  exact Fin.append_right _ _ 0

/-- `graphOn` is the `graphOf` of the `Space 1`-valued map. -/
theorem graphOn_eq_graphOf_one {n : ℕ} (f : Space n → ℝ) :
    graphOn f = graphOf (fun x : Space n => (fun _ : Fin 1 => f x)) := by
  rw [graphOf_space_one_eq]
  ext p
  exact eq_comm

/-- **The graph of a constant function is definable.** -/
theorem definable_graphOn_const {m : ℕ} (c : ℝ) :
    S.Definable (m + 1) (graphOn (fun _ : Space m => c)) := by
  have h1 : S.Definable (m + 1) {p : Space (m + 1) | lastCoord p = c} := by
    have h := definable_preimage_coordEmb S (fun _ : Fin 1 => Fin.last m) (S.definable_point c)
    convert h using 2
    ext p
    rfl
  have h2 : graphOn (fun _ : Space m => c) = {p : Space (m + 1) | lastCoord p = c} := by
    ext p
    exact eq_comm
  rw [h2]
  exact h1

/-- The embedding `Fin (m+1) → Fin (m+2)` keeping the first `m+1` coordinates. -/
def idxKeepFst (m : ℕ) : Fin (m + 1) → Fin (m + 2) := fun i => Fin.castAdd 1 i

/-- The embedding `Fin (m+1) → Fin (m+2)` keeping the first `m` coordinates and the last one. -/
def idxKeepLast (m : ℕ) : Fin (m + 1) → Fin (m + 2) :=
  fun i => if (i : ℕ) < m then Fin.castSucc i else Fin.natAdd m 1

theorem init_coordMap_idxKeepFst {m : ℕ} (y : Space m) (z : Space 2) :
    init (coordMap (idxKeepFst m) (pair y z)) = y := by
  funext i
  show Fin.append y z (Fin.castAdd 1 (Fin.castSucc i)) = y i
  rw [show (Fin.castAdd 1 (Fin.castSucc i) : Fin (m + 2)) = Fin.castAdd 2 i from Fin.ext rfl]
  exact Fin.append_left _ _ i

theorem lastCoord_coordMap_idxKeepFst {m : ℕ} (y : Space m) (z : Space 2) :
    lastCoord (coordMap (idxKeepFst m) (pair y z)) = z 0 := by
  show Fin.append y z (Fin.castAdd 1 (Fin.last m)) = z 0
  rw [show (Fin.castAdd 1 (Fin.last m) : Fin (m + 2)) = (Fin.natAdd m 0 : Fin (m + 2)) from
    Fin.ext rfl]
  exact Fin.append_right _ _ 0

theorem init_coordMap_idxKeepLast {m : ℕ} (y : Space m) (z : Space 2) :
    init (coordMap (idxKeepLast m) (pair y z)) = y := by
  funext i
  show Fin.append y z (idxKeepLast m (Fin.castSucc i)) = y i
  have hi : ((Fin.castSucc i : Fin (m + 1)) : ℕ) < m := i.isLt
  rw [idxKeepLast, ite_eq_left hi]
  rw [← show (Fin.castAdd 2 i : Fin (m + 2)) = Fin.castSucc (Fin.castSucc i) from Fin.ext rfl]
  exact Fin.append_left _ _ i

theorem lastCoord_coordMap_idxKeepLast {m : ℕ} (y : Space m) (z : Space 2) :
    lastCoord (coordMap (idxKeepLast m) (pair y z)) = z 1 := by
  show Fin.append y z (idxKeepLast m (Fin.last m)) = z 1
  have hi : ¬ (((Fin.last m : Fin (m + 1)) : ℕ) < m) := by simp
  rw [idxKeepLast, ite_eq_right hi]
  exact Fin.append_right y z 1

/-- Two points of `Space 2` are equal as soon as their two coordinates are. -/
theorem space_two_ext_of_coord {u v : Space 2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  funext j
  fin_cases j
  · exact h0
  · exact h1

/-- **The graph of the pairing of two functions with definable graphs is definable.** -/
theorem definable_graphOf_pair {m : ℕ} {f g : Space m → ℝ}
    (hf : S.Definable (m + 1) (graphOn f)) (hg : S.Definable (m + 1) (graphOn g)) :
    S.Definable (m + 2)
      (graphOf (fun y : Space m => pair (fun _ : Fin 1 => f y) (fun _ : Fin 1 => g y))) := by
  have h1 : S.Definable (m + 2) {p : Space (m + 2) | snd p 0 = f (fst p)} := by
    have h := definable_preimage_coordEmb S (idxKeepFst m) hf
    convert h using 2
    ext p
    rw [show p = pair (fst p) (snd p) from (pair_fst_snd p).symm]
    simp only [mem_ofPred_eq, graphOn, init_coordMap_idxKeepFst, lastCoord_coordMap_idxKeepFst,
      snd_pair, fst_pair]
    exact eq_comm
  have h2 : S.Definable (m + 2) {p : Space (m + 2) | snd p 1 = g (fst p)} := by
    have h := definable_preimage_coordEmb S (idxKeepLast m) hg
    convert h using 2
    ext p
    rw [show p = pair (fst p) (snd p) from (pair_fst_snd p).symm]
    simp only [mem_ofPred_eq, graphOn, init_coordMap_idxKeepLast, lastCoord_coordMap_idxKeepLast,
      snd_pair, fst_pair]
    exact eq_comm
  have h12 := lemma_3_1_i_proof S h1 h2
  convert h12 using 2
  ext p
  simp only [mem_ofPred_eq, mem_inter_iff, graphOf]
  constructor
  · intro h
    exact ⟨by rw [← congrFun h 0, pair_one_zero], by rw [← congrFun h 1, pair_one_one]⟩
  · rintro ⟨h1', h2'⟩
    exact space_two_ext_of_coord (by rw [pair_one_zero]; exact h1'.symm)
      (by rw [pair_one_one]; exact h2'.symm)

theorem definable_setOf_add_eq {N : ℕ} (i j k : Fin N) :
    S.Definable N {q : Space N | q i + q j = q k} := by
  have h := S.semialgebraic N (IsSemialgebraic.zero
    (MvPolynomial.X i + MvPolynomial.X j - MvPolynomial.X k : MvPolynomial (Fin N) ℝ))
  convert h using 2
  ext p
  simp only [MvPolynomial.eval_sub, MvPolynomial.eval_add, MvPolynomial.eval_X]
  constructor <;> intro hp <;> linarith

theorem definable_setOf_mul_const_eq {N : ℕ} (c : ℝ) (i k : Fin N) :
    S.Definable N {q : Space N | c * q i = q k} := by
  have h := S.semialgebraic N (IsSemialgebraic.zero
    (MvPolynomial.C c * MvPolynomial.X i - MvPolynomial.X k : MvPolynomial (Fin N) ℝ))
  convert h using 2
  ext p
  simp only [MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_X,
    MvPolynomial.eval_C]
  constructor <;> intro hp <;> linarith

/-- **The graph of a sum of two functions with definable graphs is definable.** -/
theorem definable_graphOn_add {m : ℕ} {f g : Space m → ℝ}
    (hf : S.Definable (m + 1) (graphOn f)) (hg : S.Definable (m + 1) (graphOn g)) :
    S.Definable (m + 1) (graphOn (fun x => f x + g x)) := by
  have hG : S.Definable 3 {q : Space 3 | q 0 + q 1 = q 2} := definable_setOf_add_eq (S := S) (N := 3) 0 1 2
  have hφ := definable_graphOf_pair hf hg
  have h := definable_substitution (S := S) (d := m) (n := 2) hG hφ
  convert h using 2
  ext p
  simp only [mem_ofPred_eq, graphOn]
  rw [snocPt_two_two, snocPt_two_zero, snocPt_two_one, pair_one_zero, pair_one_one,
    fst_eq_init']

/-- **The graph of a constant multiple of a function with definable graph is definable.** -/
theorem definable_graphOn_const_mul {m : ℕ} (c : ℝ) {f : Space m → ℝ}
    (hf : S.Definable (m + 1) (graphOn f)) :
    S.Definable (m + 1) (graphOn (fun x => c * f x)) := by
  have hG : S.Definable 2 {q : Space 2 | c * q 0 = q 1} := definable_setOf_mul_const_eq (S := S) (N := 2) c 0 1
  have hφ : S.Definable (m + 1) (graphOf (fun x : Space m => (fun _ : Fin 1 => f x))) := by
    rw [← graphOn_eq_graphOf_one]
    exact hf
  have h := definable_substitution (S := S) (d := m) (n := 1) hG hφ
  convert h using 2
  ext p
  simp only [mem_ofPred_eq, graphOn]
  rw [snocPt_one_one, snocPt_one_zero, fst_eq_init']

/-- **The graph of a finite sum of functions with definable graphs is definable.** -/
theorem definable_graphOn_finset_sum {ι : Type*} {m : ℕ} (s : Finset ι) (g : ι → Space m → ℝ)
    (hg : ∀ i ∈ s, S.Definable (m + 1) (graphOn (g i))) :
    S.Definable (m + 1) (graphOn (fun x => ∑ i ∈ s, g i x)) := by
  classical
  induction s using Finset.induction with
  | empty =>
      have hone : (fun x : Space m => ∑ i ∈ (∅ : Finset ι), g i x) = fun _ => 0 := by
        funext x
        simp
      rw [hone]
      exact definable_graphOn_const (S := S) (m := m) 0
  | insert a s ha ih =>
      have hins : (fun x : Space m => ∑ i ∈ insert a s, g i x)
          = fun x => g a x + (fun x => ∑ i ∈ s, g i x) x := by
        funext x
        rw [Finset.sum_insert ha]
      rw [hins]
      exact definable_graphOn_add (hg a (Finset.mem_insert_self a s))
        (ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)))




lemma two_mul_add_eq {A B a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : a + 2 * A = b + 2 * B) : a = b ∧ A = B := by
  have ha' : a = 0 ∨ a = 1 := by omega
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> omega

lemma digits_inj : ∀ (k : ℕ) (d e : Fin k → ℕ), (∀ i, d i ≤ 1) → (∀ i, e i ≤ 1) →
    (∑ i : Fin k, 2 ^ (i : ℕ) * d i) = (∑ i : Fin k, 2 ^ (i : ℕ) * e i) → d = e := by
  intro k
  induction k with
  | zero =>
      intro d e _ _ _
      funext i
      exact i.elim0
  | succ k ih =>
      intro d e hd he h
      have hfac : ∀ (h : Fin (k + 1) → ℕ),
          (∑ i : Fin k, 2 ^ ((i.succ : Fin (k + 1)) : ℕ) * h i.succ)
            = 2 * (∑ i : Fin k, 2 ^ ((i : ℕ)) * h i.succ) := by
        intro hh
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hi : ((i.succ : Fin (k + 1)) : ℕ) = (i : ℕ) + 1 := rfl
        rw [hi, pow_succ]
        ring
      rw [Fin.sum_univ_succ (f := fun i => 2 ^ (i : ℕ) * d i),
        Fin.sum_univ_succ (f := fun i => 2 ^ (i : ℕ) * e i), hfac d, hfac e] at h
      simp only [Fin.val_zero, pow_zero, one_mul] at h
      obtain ⟨h0, hrest⟩ : d 0 = e 0 ∧
          (∑ i : Fin k, 2 ^ ((i : ℕ)) * d i.succ)
            = ∑ i : Fin k, 2 ^ ((i : ℕ)) * e i.succ := by
        have := two_mul_add_eq (A := ∑ i : Fin k, 2 ^ ((i : ℕ)) * d i.succ)
          (B := ∑ i : Fin k, 2 ^ ((i : ℕ)) * e i.succ) (a := d 0) (b := e 0) (hd 0) (he 0) h
        exact ⟨this.1, this.2⟩
      have hsucc := ih (fun i => d i.succ) (fun i => e i.succ) (fun i => hd _) (fun i => he _) hrest
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact h0
      · exact congrFun hsucc j

/-- The binary weight of an index of a finite family: `2 ^ (position of `i`)`. -/
def bitWeight {ι : Type*} [Fintype ι] (i : ι) : ℕ := 2 ^ (Fintype.equivFin ι i : ℕ)

lemma bits_inj_fintype {ι : Type*} [Fintype ι] {d e : ι → ℕ}
    (hd : ∀ i, d i ≤ 1) (he : ∀ i, e i ≤ 1)
    (h : ∑ i, bitWeight i * d i = ∑ i, bitWeight i * e i) : d = e := by
  classical
  simp only [bitWeight] at h
  set σ := Fintype.equivFin ι with hσ
  have key : ∀ r : ι → ℕ, (∑ j : Fin (Fintype.card ι), 2 ^ (j : ℕ) * r (σ.symm j))
      = ∑ i, 2 ^ (σ i : ℕ) * r i := by
    intro r
    rw [← Equiv.sum_comp σ (fun j : Fin (Fintype.card ι) => 2 ^ (j : ℕ) * r (σ.symm j))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Equiv.symm_apply_apply]
  have h' : (∑ j : Fin (Fintype.card ι), 2 ^ (j : ℕ) * d (σ.symm j))
      = ∑ j : Fin (Fintype.card ι), 2 ^ (j : ℕ) * e (σ.symm j) := by
    rw [key d, key e]
    exact h
  have hres := digits_inj (Fintype.card ι) (fun j => d (σ.symm j)) (fun j => e (σ.symm j))
    (fun j => hd _) (fun j => he _) h'
  funext i
  have := congrFun hres (σ i)
  simpa using this



/-! ## 3. A continuous `ℕ`-valued function on a preconnected set is constant -/

/-- A preconnected subset of `ℝ` all of whose points are natural numbers is a subsingleton. -/
theorem subsingleton_of_preconnected_of_natValued {s : Set ℝ} (hpre : IsPreconnected s)
    (h : ∀ z ∈ s, ∃ n : ℕ, z = n) : Set.Subsingleton s := by
  intro a ha b hb
  obtain ⟨ma, rfl⟩ := h a ha
  obtain ⟨mb, rfl⟩ := h b hb
  by_contra hne
  have hne' : ma ≠ mb := fun hh => hne (by rw [hh])
  rcases lt_or_gt_of_ne hne' with hlt | hlt
  · have hgap : (ma : ℝ) + 1 / 2 < (mb : ℝ) := by
      have h1 : (ma : ℝ) + 1 ≤ (mb : ℝ) := by exact_mod_cast hlt
      linarith
    have hmem1 : ((ma : ℝ)) ∈ s := ha
    have hmem2 : ((mb : ℝ)) ∈ s := hb
    have hmid : (ma : ℝ) + 1 / 2 ∈ s :=
      hpre.ordConnected.out' hmem1 hmem2 ⟨by linarith, le_of_lt hgap⟩
    obtain ⟨n, hn⟩ := h _ hmid
    have h2 : (2 : ℝ) * n = 2 * ma + 1 := by rw [← hn]; ring
    have h3 : ((2 * n : ℕ) : ℝ) = ((2 * ma + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h4 : 2 * n = 2 * ma + 1 := Nat.cast_injective h3
    omega
  · have hgap : (mb : ℝ) + 1 / 2 < (ma : ℝ) := by
      have h1 : (mb : ℝ) + 1 ≤ (ma : ℝ) := by exact_mod_cast hlt
      linarith
    have hmem1 : ((mb : ℝ)) ∈ s := hb
    have hmem2 : ((ma : ℝ)) ∈ s := ha
    have hmid : (mb : ℝ) + 1 / 2 ∈ s :=
      hpre.ordConnected.out' hmem1 hmem2 ⟨by linarith, le_of_lt hgap⟩
    obtain ⟨n, hn⟩ := h _ hmid
    have h2 : (2 : ℝ) * n = 2 * mb + 1 := by rw [← hn]; ring
    have h3 : ((2 * n : ℕ) : ℝ) = ((2 * mb + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h4 : 2 * n = 2 * mb + 1 := Nat.cast_injective h3
    omega

/-- **A continuous `ℕ`-valued function on a preconnected set is constant.** -/
theorem eq_of_natValued_of_preconnected {m : ℕ} {f : Space m → ℝ} {C : Set (Space m)}
    (hpre : IsPreconnected C) (hcont : ContinuousOn f C)
    (hnat : ∀ x ∈ C, ∃ n : ℕ, f x = n) {x y : Space m} (hx : x ∈ C) (hy : y ∈ C) :
    f x = f y := by
  have himg : IsPreconnected (f '' C) := hpre.image f hcont
  have hss := subsingleton_of_preconnected_of_natValued himg
    (by rintro z ⟨w, hw, rfl⟩; exact hnat w hw)
  exact hss ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

/-! ## 5. Binary weights and the indicator of a definable set -/

/-- **The indicator of a definable set is a definable function** (graph form). -/
theorem definable_graphOn_ind {m : ℕ} {D : Set (Space m)} (hD : S.Definable m D) :
    S.Definable (m + 1) (graphOn (ind D)) := by
  rw [graphOn_eq_graphOf_one]
  exact definable_indicator S hD

/-- The `0/1` code of the membership of a point in a set. -/
noncomputable def memCode {m : ℕ} (F : Set (Space m)) (x : Space m) : ℕ := by
  classical exact if x ∈ F then 1 else 0

theorem memCode_of_mem {m : ℕ} {F : Set (Space m)} {x : Space m} (h : x ∈ F) :
    memCode F x = 1 := by
  classical
  simp only [memCode]
  rw [ite_eq_left h]

theorem memCode_of_notMem {m : ℕ} {F : Set (Space m)} {x : Space m} (h : x ∉ F) :
    memCode F x = 0 := by
  classical
  simp only [memCode]
  rw [ite_eq_right h]

theorem ind_eq_memCode {m : ℕ} (F : Set (Space m)) (x : Space m) :
    ind F x = ((memCode F x : ℕ) : ℝ) := by
  classical
  by_cases h : x ∈ F
  · rw [memCode_of_mem h, ind_of_mem h]
    norm_num
  · rw [memCode_of_notMem h, ind_of_notMem h]
    norm_num

/-! ## 6. Family-adapted cell decomposition from piecewise continuity -/

/-- **`PC_m` gives a cell decomposition adapted to any finite family of definable sets.**

The family `A : ι → Set (Space m)` (finite index type `ι`) is coded into the single definable
function `f x = ∑ i, 2 ^ (idx i) * χ_{A i} x`; a cell is preconnected, so `f` is constant on each
cell of the piecewise-continuity partition of `f`, and the binary weights make the membership
pattern a function of the value of `f` (`bits_inj_fintype`). -/
theorem exists_family_partition_of_piecewiseContinuity {m : ℕ} (hpc : PiecewiseContinuity S m)
    {ι : Type*} [Fintype ι] (A : ι → Set (Space m)) (hA : ∀ i, S.Definable m (A i)) :
    ∃ D : Finset (Set (Space m)),
      (∀ C ∈ D, ∃ d : ℕ, IsCell S m C d) ∧
        (∀ C ∈ D, ∀ C' ∈ D, C ≠ C' → Disjoint C C') ∧
          (∀ p : Space m, ∃ C ∈ D, p ∈ C) ∧ ∀ i, Partitions D (A i) := by
  classical
  have hterm : ∀ i : ι, S.Definable (m + 1) (graphOn (fun x => (bitWeight i : ℝ) * ind (A i) x)) :=
    fun i => definable_graphOn_const_mul (S := S) (m := m) _
      (definable_graphOn_ind (S := S) (hA i))
  have hfdef : S.Definable (m + 1)
      (graphOn (fun x : Space m => ∑ i, (bitWeight i : ℝ) * ind (A i) x)) :=
    definable_graphOn_finset_sum (S := S) (m := m) Finset.univ
      (fun i x => (bitWeight i : ℝ) * ind (A i) x) (fun i _ => hterm i)
  obtain ⟨D, hcell, hdisj, hcov, hcont⟩ := hpc _ hfdef
  -- `f z` is the cast of the binary code of the membership pattern of `z`
  have hcode : ∀ z : Space m,
      (∑ i, (bitWeight i : ℝ) * ind (A i) z)
        = ((∑ i, bitWeight i * memCode (A i) z : ℕ) : ℝ) := by
    intro z
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Nat.cast_mul, ind_eq_memCode]
  refine ⟨D, hcell, hdisj, hcov, fun i => ?_⟩
  intro C hC
  obtain ⟨d, hd⟩ := hcell C hC
  have hnat : ∀ z ∈ C, ∃ n : ℕ, (∑ i, (bitWeight i : ℝ) * ind (A i) z) = n := by
    intro z _
    exact ⟨_, hcode z⟩
  have hconst : ∀ z ∈ C, ∀ w ∈ C,
      (∑ i, (bitWeight i : ℝ) * ind (A i) z) = ∑ i, (bitWeight i : ℝ) * ind (A i) w :=
    fun z hz w hw =>
      eq_of_natValued_of_preconnected (IsCell.isPreconnected hd) (hcont C hC) hnat hz hw
  by_cases hne : (C ∩ A i).Nonempty
  · left
    obtain ⟨x, hxC, hxA⟩ := hne
    intro y hy
    have hfx := hconst y hy x hxC
    have hdig : (fun j => memCode (A j) y) = fun j => memCode (A j) x := by
      refine bits_inj_fintype (d := fun j => memCode (A j) y) (e := fun j => memCode (A j) x)
        (fun j => ?_) (fun j => ?_) ?_
      · rw [memCode]; split <;> omega
      · rw [memCode]; split <;> omega
      · have h1 := hfx
        rw [hcode y, hcode x] at h1
        exact Nat.cast_injective h1
    have hiy : ind (A i) y = ind (A i) x := by
      rw [ind_eq_memCode, ind_eq_memCode, congrFun hdig i]
    rw [ind_of_mem hxA] at hiy
    exact ind_eq_one_iff.mp hiy
  · right
    rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hzC, hzA⟩
    exact hne ⟨z, hzC, hzA⟩

/-- **`PC_m ⟹ CellDecompositionFam m`** — piecewise continuity gives a common cell partition for
every finite family of definable sets. -/
theorem cellDecompositionFam_of_piecewiseContinuity {m : ℕ} (hpc : PiecewiseContinuity S m) :
    CellDecompositionFam S m := by
  classical
  intro As hAs
  obtain ⟨D, h1, h2, h3, h4⟩ := exists_family_partition_of_piecewiseContinuity (S := S) hpc
    (A := fun A : {A : Set (Space m) // A ∈ As} => (A : Set (Space m)))
    (fun A => hAs A.1 A.2)
  exact ⟨D, h1, h2, h3, fun A hA => h4 ⟨A, hA⟩⟩

/-- **`PC_m ⟹ RefinedBase m`**: the refined base decomposition of the `m → m+1` step. -/
theorem refinedBase_of_piecewiseContinuity {m : ℕ} (hpc : PiecewiseContinuity S m) :
    RefinedBase S m :=
  refinedBase_of_cdFam_pc (cellDecompositionFam_of_piecewiseContinuity hpc) hpc

/-! ## 7. Corollaries: the tree's interfaces fed by `PC_m` alone

`PC_m` now supplies every form of the refined base decomposition that the tree consumes, and
hence `RefinedCD`, open-subset continuity, Theorem 3.6 and Lemma 4.1. -/

/-- `PC_m` gives the single-set cell decomposition `CD_m`. -/
theorem cellDecomposition_of_piecewiseContinuity {m : ℕ} (hpc : PiecewiseContinuity S m) :
    CellDecomposition S m :=
  cd_of_cdFam (cellDecompositionFam_of_piecewiseContinuity hpc)

/-- `PC_m` gives `RefinedCD m`, the form the fibre-count consumer chain uses. -/
theorem refinedCD_of_piecewiseContinuity {m : ℕ} (hpc : PiecewiseContinuity S m) :
    RefinedCD S m :=
  refinedCD_of_refinedBase (refinedBase_of_piecewiseContinuity hpc)

/-- `PC_m` gives open-subset continuity at `m`. -/
theorem openSubsetContinuityOC_of_piecewiseContinuity {m : ℕ} (hpc : PiecewiseContinuity S m) :
    OpenSubsetContinuityOC S m :=
  openSubsetContinuityOC_of_refinedCD (refinedCD_of_piecewiseContinuity hpc)

/-- **The `m → m+1` step of Theorem 3.6 from `PC_m` and `UF_m` alone.** -/
theorem cellDecomposition_succ_of_pc_uniformFiniteness {m : ℕ} (hpc : PiecewiseContinuity S m)
    (hUF : HasUniformFiniteness S m) {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A) :
    ∃ D : Finset (Set (Space (m + 1))), IsCellPartitionAdapted S (m + 1) D A :=
  cellDecomposition_succ_of_uniformFiniteness_all (refinedBase_of_piecewiseContinuity hpc) hUF hA

/-- **Theorem 3.6 in every dimension** from `UF` at every base dimension and `PC` at every
dimension.  Compared with `theorem36Hypothesis_of_uniformFiniteness_cdFam_pc`, the
family-adapted cell decomposition hypothesis is no longer needed. -/
theorem theorem36Hypothesis_of_uniformFiniteness_pc (hUF : ∀ m : ℕ, HasUniformFiniteness S m)
    (hpc : ∀ m : ℕ, PiecewiseContinuity S (m + 1)) : Theorem36Hypothesis S :=
  theorem36Hypothesis_of_uniformFiniteness_cdFam_pc (S := S) hUF
    (fun m => cellDecompositionFam_of_piecewiseContinuity (hpc m)) hpc

/-- **Lemma 4.1** (Barroero--Widmer, §4) from `UF` and `PC` at every base dimension. -/
theorem lemma_4_1_of_uniformFiniteness_pc {m n : ℕ} (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (hUF : ∀ k : ℕ, HasUniformFiniteness S k)
    (hpc : ∀ k : ℕ, PiecewiseContinuity S (k + 1)) :
    ∃ M : ℕ, ∀ (T : Space m) (Ψ : Space n →ₗ[ℝ] Space n),
      IsDavenportConstant M (Ψ '' fiber Z T) :=
  lemma_4_1_of_uniformFiniteness Z hZ hUF
    (fun k => refinedBase_of_piecewiseContinuity (hpc k))


/-! ## 8. Regression: the new route reproduces the known `m = 1` case

`piecewiseContinuity_one` is the tree's unconditional `PC_1`, and `cellDecompositionFam_one` its
unconditional family-adapted `CD_1`.  The new theorem must reproduce the latter from the former;
this is the interface check at the only level the tree already knows both answers. -/

example : CellDecompositionFam S 1 :=
  cellDecompositionFam_of_piecewiseContinuity (S := S) piecewiseContinuity_one

example : RefinedBase S 1 :=
  refinedBase_of_piecewiseContinuity (S := S) piecewiseContinuity_one


end
end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.definable_graphOn_add
#print axioms CountingOMinimal.definable_graphOn_const_mul
#print axioms CountingOMinimal.definable_graphOn_finset_sum
#print axioms CountingOMinimal.bits_inj_fintype
#print axioms CountingOMinimal.subsingleton_of_preconnected_of_natValued
#print axioms CountingOMinimal.eq_of_natValued_of_preconnected
#print axioms CountingOMinimal.exists_family_partition_of_piecewiseContinuity
#print axioms CountingOMinimal.cellDecompositionFam_of_piecewiseContinuity
#print axioms CountingOMinimal.refinedBase_of_piecewiseContinuity
#print axioms CountingOMinimal.cellDecomposition_of_piecewiseContinuity
#print axioms CountingOMinimal.refinedCD_of_piecewiseContinuity
#print axioms CountingOMinimal.openSubsetContinuityOC_of_piecewiseContinuity
#print axioms CountingOMinimal.cellDecomposition_succ_of_pc_uniformFiniteness
#print axioms CountingOMinimal.theorem36Hypothesis_of_uniformFiniteness_pc
#print axioms CountingOMinimal.lemma_4_1_of_uniformFiniteness_pc
