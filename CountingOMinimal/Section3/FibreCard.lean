/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Fibre cardinalities of definable families of finite subsets of `ℝ`

For a family `Z ⊆ ℝ × ℝ` (parameter, value) and a parameter `t : ℝ`, `fibSet Z t` is the fibre
`Z_t ⊆ ℝ`, `fibCard Z t` its cardinality.

This file isolates, for the `n = 1` case of §3 of Barroero--Widmer, exactly the gap between what
one-dimensional o-minimality gives and the uniform bound on fibre cardinalities.

* `fibSet_definable`, `fibSet_atMost_definable` — for **fixed** `N` the set of parameters whose
  fibre has at most `N` points is definable (from `definable_coordMap_preimage`, `definable_eq`,
  `definable_projLast`).  This is the only form of fibre-cardinality statement that is
  first-order at all: `fibCard Z x ≤ fibCard Z y` and `sup fibCard = ∞` are *not* definable.
* `exists_interval_ncard_bound` — a definable family of *finite* fibres has uniformly bounded
  fibre cardinality on some nondegenerate interval of parameters (o-minimality, through
  `exists_interval_of_cover`).
* `exists_peak_of_unbounded` — if the fibre cardinality is unbounded on `[u,v]`, some point of
  `[u,v]` is a *peak*: the cardinality is unbounded in every neighbourhood of it.  (Compactness.)
* `exists_ncard_bound_of_isCompact` — conversely, if no point of a compact set of parameters is a
  peak, the cardinality is bounded on it.  (Compactness.)

Together: **uniform finiteness for families over `ℝ` is equivalent to the absence of peak
points**, and the remaining content of step (2) of the §3 skeleton is that a definable family of
finite sets has no peak point — the finiteness-of-pieces (weak cell decomposition) content of
o-minimality, which is not a first-order statement about the family and so is not reachable from
the one-variable lemmas of `Ominimal1D.lean` alone.
-/
import CountingOMinimal.Section3.Ominimal1D

open Set Function MeasureTheory
open scoped ENNReal

namespace CountingOMinimal
noncomputable section

variable (S : OMinStructure)

/-! ## 1. The fibre of a family over `ℝ` -/

/-- `pair a (fun _ => t) = snocPt a t`: the two encodings of `ℝᵐ × ℝ¹` agree. -/
theorem pair_one_snocPt {m : ℕ} (a : Space m) (t : ℝ) :
    pair a (fun _ : Fin 1 => t) = snocPt a t := by
  funext i
  refine Fin.addCases (motive := fun i => pair a (fun _ : Fin 1 => t) i = snocPt a t i) ?_ ?_ i
  · intro j
    simp [pair, snocPt, Fin.append_left]
  · intro j
    simp [pair, snocPt, Fin.append_right]

/-- The fibre of `Z ⊆ ℝ × ℝ` over the parameter `t`, as a subset of `ℝ`. -/
def fibSet {Z : Set (Space 2)} (t : ℝ) : Set ℝ :=
  {y | snocPt (fun _ : Fin 1 => t) y ∈ Z}

/-- The number of points of the fibre of `Z ⊆ ℝ × ℝ` over the parameter `t`. -/
def fibCard {Z : Set (Space 2)} (t : ℝ) : ℕ := (fibSet (Z := Z) t).ncard

theorem fibSet_eq_image {Z : Set (Space 2)} (t : ℝ) :
    fibSet (Z := Z) t =
      (fun x : Space 1 => x 0) '' fiber (m := 1) (n := 1) Z (fun _ : Fin 1 => t) := by
  ext y
  constructor
  · intro hy
    refine ⟨fun _ => y, ?_, rfl⟩
    show pair (fun _ : Fin 1 => t) (fun _ : Fin 1 => y) ∈ Z
    rw [pair_one_snocPt]
    exact hy
  · rintro ⟨x, hx, rfl⟩
    have hx' : x = fun _ : Fin 1 => x 0 := by
      funext i
      rw [Subsingleton.elim i 0]
    show snocPt (fun _ : Fin 1 => t) (x 0) ∈ Z
    rw [← pair_one_snocPt, ← hx']
    exact hx

/-- **The fibre over a fixed parameter is definable** (Lemma 3.1 (vi), on `ℝ`). -/
theorem fibSet_definable {Z : Set (Space 2)} (hZ : S.Definable 2 Z) (t : ℝ) :
    S.Definable 1 {x : Space 1 | x 0 ∈ fibSet (Z := Z) t} := by
  have h := lemma_3_1_vi_proof S (m := 1) (n := 1) hZ (fun _ : Fin 1 => t)
  have hset : {x : Space 1 | x 0 ∈ fibSet (Z := Z) t} =
      fiber (m := 1) (n := 1) Z (fun _ : Fin 1 => t) := by
    ext x
    have hx : x = fun _ : Fin 1 => x 0 := by
      funext i
      rw [Subsingleton.elim i 0]
    rw [hx]
    simp only [fibSet, fiber, Set.mem_ofPred_eq, pair_one_snocPt]
  rw [hset]
  exact h

/-! ## 2. "At most `N` points in the fibre" is definable -/

/-- The index map that reads off, from a point of `ℝ^k × ℝ^N`, the parameter coordinates and the
`i`-th point of the `N`-tuple. -/
def bigIdx (k N : ℕ) (i : Fin N) : Fin (k + 1) → Fin (k + N) :=
  fun j => if h : (j : ℕ) < k then ⟨j.val, by omega⟩
    else ⟨k + i.val, by have h1 := j.isLt; have h2 := i.isLt; omega⟩

theorem bigIdx_apply_castAdd {k N : ℕ} (i : Fin N) (j : Fin k) :
    bigIdx k N i (Fin.castAdd 1 j) = Fin.castAdd N j := by
  rw [bigIdx]
  rw [dite_eq_left (show ((Fin.castAdd 1 j : Fin (k + 1)) : ℕ) < k from j.isLt)]
  exact Fin.ext (by simp)

theorem bigIdx_apply_last {k N : ℕ} (i : Fin N) :
    bigIdx k N i (Fin.last k) = Fin.natAdd k i := by
  rw [bigIdx]
  rw [dite_eq_right (by simp)]
  exact Fin.ext (by simp)

theorem coordMap_bigIdx {k N : ℕ} (i : Fin N) (p : Space (k + N)) :
    coordMap (bigIdx k N i) p = snocPt (fst p) (snd p i) := by
  funext j
  simp only [coordMap_apply, bigIdx, snocPt, fst, snd]
  by_cases h : (j : ℕ) < k
  · rw [dite_eq_left h, dite_eq_left h]
    exact congrArg p (Fin.ext rfl)
  · rw [dite_eq_right h, dite_eq_right h]
    exact congrArg p (Fin.ext rfl)

/-- **The set of parameters whose fibre contains at least `N` distinct points is definable.** -/
theorem fiberBig_definable {k N : ℕ} {Z : Set (Space (k + 1))} (hZ : S.Definable (k + 1) Z) :
    S.Definable (k + N)
      {p : Space (k + N) |
        (∀ i : Fin N, snocPt (fst p) (snd p i) ∈ Z) ∧
          (∀ i j : Fin N, i ≠ j → snd p i ≠ snd p j)} := by
  classical
  have hmem : S.Definable (k + N)
      {p : Space (k + N) | ∀ i : Fin N, snocPt (fst p) (snd p i) ∈ Z} := by
    have h := definable_biInter S (Finset.univ : Finset (Fin N))
      (fun i => {p : Space (k + N) | snocPt (fst p) (snd p i) ∈ Z}) ?_
    · convert h using 2
      ext p
      simp
    · intro i _
      have hpre := definable_coordMap_preimage S (bigIdx k N i) hZ
      convert hpre using 2
      ext p
      rw [coordMap_bigIdx]
  have hne : S.Definable (k + N)
      {p : Space (k + N) | ∀ i j : Fin N, i ≠ j → snd p i ≠ snd p j} := by
    have hmain : S.Definable (k + N)
        {p : Space (k + N) | ∀ ij : Fin N × Fin N, ij.1 = ij.2 ∨ snd p ij.1 ≠ snd p ij.2} := by
      have h := definable_biInter S (Finset.univ : Finset (Fin N × Fin N))
        (fun ij => {p : Space (k + N) | ij.1 = ij.2 ∨ snd p ij.1 ≠ snd p ij.2}) ?_
      · have hset : {p : Space (k + N) |
            ∀ ij : Fin N × Fin N, ij.1 = ij.2 ∨ snd p ij.1 ≠ snd p ij.2}
            = ⋂ ij ∈ (Finset.univ : Finset (Fin N × Fin N)),
              {p : Space (k + N) | ij.1 = ij.2 ∨ snd p ij.1 ≠ snd p ij.2} := by
          ext p
          simp
        rw [hset]
        exact h
      · intro ij _
        by_cases hij : ij.1 = ij.2
        · have huniv : {p : Space (k + N) | ij.1 = ij.2 ∨ snd p ij.1 ≠ snd p ij.2} = univ := by
            ext p
            simp [hij]
          rw [huniv]
          exact definable_univ S (k + N)
        · have hcompl : {p : Space (k + N) | ij.1 = ij.2 ∨ snd p ij.1 ≠ snd p ij.2}
              = {p : Space (k + N) | ¬ (p (Fin.natAdd k ij.1) = p (Fin.natAdd k ij.2))} := by
            ext p
            simp [hij, snd]
          rw [hcompl]
          exact S.definable_compl (k + N)
            (S.definable_eq (k + N) (Fin.natAdd k ij.1) (Fin.natAdd k ij.2))
    have hset : {p : Space (k + N) | ∀ i j : Fin N, i ≠ j → snd p i ≠ snd p j}
        = {p : Space (k + N) | ∀ ij : Fin N × Fin N, ij.1 = ij.2 ∨ snd p ij.1 ≠ snd p ij.2} := by
      ext p
      constructor
      · intro hp ij
        by_cases h : ij.1 = ij.2
        · exact Or.inl h
        · exact Or.inr (hp ij.1 ij.2 h)
      · intro hp i j hij
        rcases hp (i, j) with h | h
        · exact absurd h hij
        · exact h
    rw [hset]
    exact hmain
  have h := lemma_3_1_i_proof S hmem hne
  convert h using 2
  ext p
  exact ⟨fun hp => hp, fun hp => hp⟩

/-- The open interval `(u,v)` of parameters, as a definable subset of `ℝ`. -/
theorem definable_Ioo (u v : ℝ) : S.Definable 1 {x : Space 1 | (x 0 : ℝ) ∈ Set.Ioo u v} := by
  have hlt : ∀ c : ℝ, S.Definable 1 {x : Space 1 | c < x 0} := by
    intro c
    have h := S.semialgebraic 1
      (IsSemialgebraic.lt (MvPolynomial.C c - MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ))
    convert h using 2
    ext x
    rw [MvPolynomial.eval_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
    constructor <;> intro hx <;> linarith
  have h1 : S.Definable 1 {x : Space 1 | u < x 0} := hlt u
  have h2 : S.Definable 1 {x : Space 1 | x 0 < v} := by
    have h := S.semialgebraic 1
      (IsSemialgebraic.lt (MvPolynomial.X 0 - MvPolynomial.C v : MvPolynomial (Fin 1) ℝ))
    convert h using 2
    ext x
    rw [MvPolynomial.eval_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
    constructor <;> intro hx <;> linarith
  have h := lemma_3_1_i_proof S h1 h2
  convert h using 2
  ext x
  simp only [Set.mem_Ioo]
  exact Iff.rfl

/-- **The set of parameters over `ℝ` whose fibre has at most `N` points is definable.** -/
theorem fibSet_atMost_definable {Z : Set (Space 2)} (hZ : S.Definable 2 Z) (N : ℕ) :
    S.Definable 1 {x : Space 1 |
      ¬ ∃ z : Fin N → ℝ,
        (∀ i, z i ∈ fibSet (Z := Z) (x 0)) ∧ (∀ i j, i ≠ j → z i ≠ z j)} := by
  classical
  have hbig := fiberBig_definable (S := S) (k := 1) (N := N) (Z := Z) hZ
  have hproj := definable_projLast S N hbig
  have hcompl : S.Definable 1 {x : Space 1 | ¬ ∃ z : Space N, pair x z ∈
      {p : Space (1 + N) |
        (∀ i : Fin N, snocPt (fst p) (snd p i) ∈ Z) ∧
          (∀ i j : Fin N, i ≠ j → snd p i ≠ snd p j)}} := by
    simpa only [Set.compl_ofPred] using S.definable_compl 1 hproj
  have hkey : ∀ (x : Space 1) (z : Space N),
      (pair x z ∈ {p : Space (1 + N) |
        (∀ i : Fin N, snocPt (fst p) (snd p i) ∈ Z) ∧
          (∀ i j : Fin N, i ≠ j → snd p i ≠ snd p j)})
        ↔ ((∀ i, z i ∈ fibSet (Z := Z) (x 0)) ∧ (∀ i j, i ≠ j → z i ≠ z j)) := by
    intro x z
    have hx' : x = fun _ : Fin 1 => x 0 := by
      funext k
      rw [Subsingleton.elim k 0]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · have h := h1 i
        simp only [fst_pair, snd_pair] at h
        simp only [fibSet, Set.mem_ofPred_eq]
        rw [← hx']
        exact h
      · simpa only [snd_pair] using h2 i j hij
    · rintro ⟨h1, h2⟩
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · have h : snocPt (fun _ : Fin 1 => x 0) (z i) ∈ Z := h1 i
        simp only [fst_pair, snd_pair]
        rw [hx']
        exact h
      · simpa only [snd_pair] using h2 i j hij
  have hset : {x : Space 1 | ¬ ∃ z : Space N, pair x z ∈
        {p : Space (1 + N) |
          (∀ i : Fin N, snocPt (fst p) (snd p i) ∈ Z) ∧
            (∀ i j : Fin N, i ≠ j → snd p i ≠ snd p j)}}
      = {x : Space 1 | ¬ ∃ z : Fin N → ℝ,
          (∀ i, z i ∈ fibSet (Z := Z) (x 0)) ∧ (∀ i j, i ≠ j → z i ≠ z j)} := by
    ext x
    exact not_congr ⟨fun ⟨z, hz⟩ => ⟨z, (hkey x z).mp hz⟩,
      fun ⟨z, hz⟩ => ⟨z, (hkey x z).mpr hz⟩⟩
  rw [hset] at hcompl
  exact hcompl

/-! ## 2'. A machine-checked counterexample to the natural induction for step (2)

The natural induction on the number of parameters for uniform finiteness peels off one parameter
`b` and looks at the sets `E N = {a : ∃ b, #(fibre over (a,b)) ≥ N}` of the remaining parameter
space.  These are definable, decreasing in `N`, and nonempty as long as the fibre sizes are
unbounded; closing the induction requires the (false) principle *"a decreasing sequence of
nonempty definable subsets of `ℝ` has nonempty intersection"*.  Below is the counterexample:
`E N = {x : |x| > N}` is definable (semialgebraic), decreasing, all terms nonempty, and the
intersection is empty.  So o-minimality alone does not make the naive induction go through, and
any proof of step (2) must use more than the definability of the `E N`. -/

/-- **A decreasing sequence of nonempty definable subsets of `ℝ` with empty intersection.** -/
theorem exists_decreasing_definable_empty_iInter :
    ∃ E : ℕ → Set ℝ, (∀ n, S.Definable 1 {x : Space 1 | x 0 ∈ E n}) ∧
      (∀ n, (E n).Nonempty) ∧ (∀ n, E (n + 1) ⊆ E n) ∧ (⋂ n, E n) = ∅ := by
  classical
  have hlt : ∀ c : ℝ, S.Definable 1 {x : Space 1 | c < x 0} := by
    intro c
    have h := S.semialgebraic 1
      (IsSemialgebraic.lt (MvPolynomial.C c - MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ))
    convert h using 2
    ext x
    rw [MvPolynomial.eval_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
    constructor <;> intro hx <;> linarith
  refine ⟨fun n => {x : ℝ | (n : ℝ) < |x|}, ?_, ?_, ?_, ?_⟩
  · intro n
    have h1 : S.Definable 1 {x : Space 1 | (n : ℝ) < x 0} := hlt n
    have h2 : S.Definable 1 {x : Space 1 | x 0 < -(n : ℝ)} := by
      have h := S.semialgebraic 1
        (IsSemialgebraic.lt (MvPolynomial.X 0 - MvPolynomial.C (-(n : ℝ)) :
          MvPolynomial (Fin 1) ℝ))
      convert h using 2
      ext x
      rw [MvPolynomial.eval_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
      constructor <;> intro hx <;> linarith
    have h := S.definable_union 1 h1 h2
    convert h using 2
    ext x
    show (n : ℝ) < |x 0| ↔ ((n : ℝ) < x 0 ∨ x 0 < -(n : ℝ))
    rw [lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
  · intro n
    refine ⟨(n : ℝ) + 1, ?_⟩
    show (n : ℝ) < |(n : ℝ) + 1|
    rw [abs_of_nonneg (by positivity)]
    linarith
  · intro n x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    push_cast at hx ⊢
    linarith
  · ext x
    constructor
    · intro hx
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hx
      have h1 : |x| ≤ (Nat.ceil |x| : ℝ) := Nat.le_ceil |x|
      have h2 := hx (Nat.ceil |x|)
      linarith
    · intro hx
      exact absurd hx (by simp)

/-! ## 3. Peak points: compactness -/

/-- **A peak point exists wherever the fibre cardinality is unbounded.** -/
theorem exists_peak_of_unbounded {Z : Set (Space 2)} {u v : ℝ}
    (hunb : ∀ N, ∃ t ∈ Set.Icc u v, N < fibCard (Z := Z) t) :
    ∃ x ∈ Set.Icc u v, ∀ ε > 0, ∀ N, ∃ t ∈ Set.Icc u v,
      |t - x| < ε ∧ N < fibCard (Z := Z) t := by
  classical
  set K : ℕ → Set ℝ :=
    fun N => closure {t ∈ Set.Icc u v | N < fibCard (Z := Z) t} ∩ Set.Icc u v with hK
  have hcl : ∀ N, IsClosed (K N) := fun N => isClosed_closure.inter isClosed_Icc
  have hcp : IsCompact (K 0) :=
    isCompact_Icc.of_isClosed_subset (hcl 0) Set.inter_subset_right
  have hne : ∀ N, (K N).Nonempty := by
    intro N
    obtain ⟨t, ht, hlt⟩ := hunb N
    exact ⟨t, subset_closure ⟨ht, hlt⟩, ht⟩
  have hnest : ∀ N, K (N + 1) ⊆ K N := by
    intro N
    refine Set.inter_subset_inter (closure_mono ?_) Subset.rfl
    intro t ht
    exact ⟨ht.1, lt_trans (Nat.lt_succ_self N) ht.2⟩
  obtain ⟨x, hx⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hnest hne hcp hcl
  refine ⟨x, (Set.mem_iInter.mp hx 0).2, ?_⟩
  intro ε hε N
  have hxN : x ∈ closure {t ∈ Set.Icc u v | N < fibCard (Z := Z) t} := (Set.mem_iInter.mp hx N).1
  rw [Metric.mem_closure_iff] at hxN
  obtain ⟨t, ht, htx⟩ := hxN ε hε
  exact ⟨t, ht.1, by rw [abs_sub_comm]; simpa [Real.dist_eq] using htx, ht.2⟩

/-- **If no point of a compact set of parameters is a peak, the fibre cardinality is bounded
on it.** -/
theorem exists_ncard_bound_of_isCompact {Z : Set (Space 2)} {K : Set ℝ} (hK : IsCompact K)
    (hloc : ∀ x ∈ K, ∃ ε > 0, ∃ N : ℕ, ∀ t ∈ K, |t - x| < ε → fibCard (Z := Z) t ≤ N) :
    ∃ N : ℕ, ∀ t ∈ K, fibCard (Z := Z) t ≤ N := by
  classical
  choose ε hε N hN using fun x : K => hloc x.1 x.2
  have hopen : ∀ x ∈ (Set.univ : Set K), IsOpen (Set.Ioo (x.1 - ε x) (x.1 + ε x)) :=
    fun x _ => isOpen_Ioo
  have hcover : K ⊆ ⋃ x ∈ (Set.univ : Set K), Set.Ioo (x.1 - ε x) (x.1 + ε x) := by
    intro t ht
    refine Set.mem_iUnion₂.mpr ⟨⟨t, ht⟩, Set.mem_univ _, ?_⟩
    have h := hε ⟨t, ht⟩
    simp only [Set.mem_Ioo]
    constructor <;> linarith
  obtain ⟨b, -, hbfin, hbsub⟩ := hK.elim_finite_subcover_image
    (b := (Set.univ : Set K)) (c := fun x : K => Set.Ioo (x.1 - ε x) (x.1 + ε x)) hopen hcover
  refine ⟨hbfin.toFinset.sup N, ?_⟩
  intro t ht
  obtain ⟨x, hxb, htx⟩ := Set.mem_iUnion₂.mp (hbsub ht)
  have hlt : |t - x.1| < ε x := by
    obtain ⟨h1, h2⟩ := Set.mem_Ioo.mp htx
    rw [abs_lt]
    constructor <;> linarith
  exact le_trans (hN x t ht hlt)
    (Finset.le_sup (hbfin.mem_toFinset.mpr hxb))

/-- **Dichotomy: on a compact interval the fibre cardinality is either bounded, or there is a
peak point in it.**  This is the exact form in which the missing input of step (2) appears: the
uniform bound is guaranteed as soon as peak points are excluded. -/
theorem ncard_bounded_or_peak {Z : Set (Space 2)} {u v : ℝ} :
    (∃ N : ℕ, ∀ t ∈ Set.Icc u v, fibCard (Z := Z) t ≤ N) ∨
      ∃ x ∈ Set.Icc u v, ∀ ε > 0, ∀ N, ∃ t ∈ Set.Icc u v,
        |t - x| < ε ∧ N < fibCard (Z := Z) t := by
  by_cases h : ∃ N : ℕ, ∀ t ∈ Set.Icc u v, fibCard (Z := Z) t ≤ N
  · exact Or.inl h
  · refine Or.inr (exists_peak_of_unbounded ?_)
    intro N
    by_contra hcon
    push Not at hcon
    exact h ⟨N, hcon⟩

/-! ## 4. The bridge from the tuple formulation to `ncard` -/

/-- For a **finite** set `s`, "there is no injective `N+1`-tuple from `s`" is the cardinality
bound `s.ncard ≤ N`. -/
theorem ncard_le_of_no_inj {s : Set ℝ} (hfin : s.Finite) (N : ℕ)
    (h : ¬ ∃ z : Fin (N + 1) → ℝ, (∀ i, z i ∈ s) ∧ (∀ i j, i ≠ j → z i ≠ z j)) :
    s.ncard ≤ N := by
  classical
  by_contra hle
  push Not at hle
  obtain ⟨t, ht⟩ := hfin.exists_finset_coe
  have hcard : N + 1 ≤ t.card := by
    have h2 : N < t.card := by
      rw [← ht] at hle
      simpa using hle
    omega
  obtain ⟨t', ht'sub, ht'card⟩ := Finset.exists_subset_card_eq hcard
  have ht'c : t'.card = N + 1 := ht'card
  refine h ⟨fun i => ((t'.equivFin.symm (Fin.cast ht'c.symm i) : t') : ℝ), fun i => ?_,
    fun i j hij hcon => ?_⟩
  · rw [← ht]
    exact Finset.mem_coe.mpr (ht'sub (t'.equivFin.symm (Fin.cast ht'c.symm i)).2)
  · have h1 : (t'.equivFin.symm (Fin.cast ht'c.symm i) : t') =
        (t'.equivFin.symm (Fin.cast ht'c.symm j) : t') := Subtype.ext hcon
    have h2 := t'.equivFin.symm.injective h1
    exact hij (Fin.cast_injective ht'c.symm h2)

/-! ## 5. Uniform boundedness on some interval (o-minimality) -/

/-- **One-dimensional Baire category for definable sets, with the interval located.**  If
definable `A n` cover `(u,v)`, then some `A n` contains a nondegenerate interval inside `[u,v]`. -/
theorem exists_interval_of_cover' (A : ℕ → Set ℝ)
    (hA : ∀ n, S.Definable 1 {x : Space 1 | x 0 ∈ A n})
    {u v : ℝ} (huv : u < v) (hcover : Set.Ioo u v ⊆ ⋃ n, A n) :
    ∃ n, ∃ a b : ℝ, u ≤ a ∧ a < b ∧ b ≤ v ∧ Set.Ioo a b ⊆ A n := by
  classical
  by_contra hall
  push Not at hall
  have hthin : ∀ n, ∀ a b : ℝ, a < b → ¬ (Set.Ioo a b ⊆ A n ∩ Set.Ioo u v) := by
    intro n a b hab hsub
    have hsubA : Set.Ioo a b ⊆ A n := fun t ht => (hsub ht).1
    have hsubI : Set.Ioo a b ⊆ Set.Ioo u v := fun t ht => (hsub ht).2
    have hua : u ≤ a := by
      by_contra hlt
      push Not at hlt
      have hmin : a < min b u := lt_min hab hlt
      have hmem : a + (min b u - a) / 2 ∈ Set.Ioo a b := by
        rw [Set.mem_Ioo]
        refine ⟨by linarith, ?_⟩
        have hle : min b u ≤ b := min_le_left b u
        linarith
      obtain ⟨hu1, -⟩ := Set.mem_Ioo.mp (hsubI hmem)
      have hle : min b u ≤ u := min_le_right b u
      linarith
    have hbv : b ≤ v := by
      by_contra hlt
      push Not at hlt
      have hmax : max a v < b := max_lt hab hlt
      have hmem : b - (b - max a v) / 2 ∈ Set.Ioo a b := by
        rw [Set.mem_Ioo]
        refine ⟨?_, by linarith⟩
        have hle : a ≤ max a v := le_max_left a v
        linarith
      obtain ⟨-, hv2⟩ := Set.mem_Ioo.mp (hsubI hmem)
      have hle : v ≤ max a v := le_max_right a v
      linarith
    exact hall n a b hua hab hbv hsubA
  have hdef : ∀ n, S.Definable 1
      {x : Space 1 | x 0 ∈ A n ∩ Set.Ioo u v} := by
    intro n
    have h := lemma_3_1_i_proof S (hA n) (definable_Ioo S u v)
    convert h using 2
    ext x
    simp [Set.mem_inter_iff]
  have hfin : ∀ n, (A n ∩ Set.Ioo u v).Finite := fun n =>
    definable_finite_of_no_interval S (hdef n) (hthin n)
  have hsub : Set.Ioo u v ⊆ ⋃ n, (A n ∩ Set.Ioo u v) := by
    intro t ht
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hcover ht)
    exact mem_iUnion.mpr ⟨n, hn, ht⟩
  have hzero : volume (⋃ n, (A n ∩ Set.Ioo u v)) = 0 :=
    measure_iUnion_null fun n => (hfin n).measure_zero volume
  have hle : volume (Set.Ioo u v) ≤ volume (⋃ n, (A n ∩ Set.Ioo u v)) := measure_mono hsub
  rw [hzero, Real.volume_Ioo] at hle
  exact absurd hle (not_le.mpr (ENNReal.ofReal_pos.mpr (by linarith)))


/-- **Fibre cardinalities of a definable family of finite sets are uniformly bounded on some
nondegenerate subinterval of every nondegenerate interval of parameters.** -/
theorem exists_interval_ncard_bound {Z : Set (Space 2)} (hZ : S.Definable 2 Z)
    (hfin : ∀ t : ℝ, (fibSet (Z := Z) t).Finite) {u v : ℝ} (huv : u < v) :
    ∃ N : ℕ, ∃ u' v' : ℝ, u ≤ u' ∧ u' < v' ∧ v' ≤ v ∧
      ∀ t : ℝ, t ∈ Set.Ioo u' v' → fibCard (Z := Z) t ≤ N := by
  classical
  set A : ℕ → Set ℝ := fun N => {t : ℝ |
    ¬ ∃ z : Fin (N + 1) → ℝ,
      (∀ i, z i ∈ fibSet (Z := Z) t) ∧ (∀ i j, i ≠ j → z i ≠ z j)} with hA
  have hAdef : ∀ N, S.Definable 1 {x : Space 1 | x 0 ∈ A N} := by
    intro N
    rw [hA]
    exact fibSet_atMost_definable S hZ (N + 1)
  have hcover : Set.Ioo u v ⊆ ⋃ N, A N := by
    intro t ht
    refine mem_iUnion.mpr ⟨fibCard (Z := Z) t, ?_⟩
    rintro ⟨z, hz1, hz2⟩
    have himage : Set.range z ⊆ fibSet (Z := Z) t := by
      rintro _ ⟨i, rfl⟩
      exact hz1 i
    have hinj : Function.Injective z := by
      intro i j hij
      by_contra hne
      exact hz2 i j hne hij
    have hrange : Set.range z = ((Finset.univ.image z : Finset ℝ) : Set ℝ) := by
      ext y
      simp
    have hcard : (Set.range z).ncard = fibCard (Z := Z) t + 1 := by
      rw [hrange, Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj]
      simp
    have hle := Set.ncard_le_ncard himage (hfin t)
    rw [hcard, fibCard] at hle
    omega
  obtain ⟨N, u', v', hu', huv', hv', hsub⟩ := exists_interval_of_cover' S A hAdef huv hcover
  exact ⟨N, u', v', hu', huv', hv', fun t ht => ncard_le_of_no_inj (hfin t) N (hsub ht)⟩

end
end CountingOMinimal

#print axioms CountingOMinimal.pair_one_snocPt
#print axioms CountingOMinimal.fibSet_definable
#print axioms CountingOMinimal.fiberBig_definable
#print axioms CountingOMinimal.fibSet_atMost_definable
#print axioms CountingOMinimal.exists_peak_of_unbounded
#print axioms CountingOMinimal.exists_ncard_bound_of_isCompact
#print axioms CountingOMinimal.ncard_bounded_or_peak
#print axioms CountingOMinimal.exists_decreasing_definable_empty_iInter
#print axioms CountingOMinimal.exists_interval_of_cover'
#print axioms CountingOMinimal.definable_Ioo
#print axioms CountingOMinimal.ncard_le_of_no_inj
#print axioms CountingOMinimal.exists_interval_ncard_bound
