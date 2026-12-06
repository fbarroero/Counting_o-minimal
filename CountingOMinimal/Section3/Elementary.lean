/-
Copyright: TBD (the repository has no licence or copyright holder yet).

# The elementary definability lemmas of §3 of Barroero--Widmer

Machine-checked proofs of Lemma 3.1 (i)--(vi), the unnumbered display (3.1) and
Lemma 3.8 (i)--(iii) of

  F. Barroero, M. Widmer, *Counting Lattice Points and O-Minimal Structures*,
  Int. Math. Res. Notices 2014 (18), 4932--4957,

against the abstract interface `CountingOMinimal.OMinStructure` of
`CountingOMinimal/Statement/Basic.lean`.  The statements are those of
`CountingOMinimal/Statement/Section3.lean`, and the closing `example` block re-derives
them verbatim, so nothing below is weakened.

## What is here

* `lemma_3_1_i_proof` ... `lemma_3_1_vi_proof`: Lemma 3.1 (i)--(vi).
* `endGraph_isDefinable_proof`: display (3.1), the graph of the action of endomorphisms.
* `lemma_3_8_i_proof`, `lemma_3_8_ii_proof`, `lemma_3_8_iii_invFunOn`: Lemma 3.8 (i)--(iii).

## Lemma 3.8 (iii)

The paper's `f⁻¹` is the *canonical* inverse of a bijection `f : A → B`, selecting its
preimage inside `A`.  Written with `Function.invFun f` the statement is not derivable:
`invFun` chooses from the whole fibre `{a | f a = y}`, and `BijOn f A B` gives injectivity
only on `A`, so the chosen preimage may lie outside `A` and its graph is not determined by
the hypotheses.  The faithful form is `Function.invFunOn f A`
(`lemma_3_8_iii_invFunOn`, proved here unconditionally); `lemma_3_8_iii_of_mem` records the
hypothesis under which `invFun` itself works, and `lemma_3_8_iii_of_injective` the case
`A = univ`.

## Reusable toolkit

The interface adds free coordinates only on the right and removes them only on the right.
The file supplies the missing moves, which any later §3 argument will want:
`definable_coordMap_preimage` (preimage under an arbitrary index map `Fin N → Fin N'`),
`definable_projFirst` (eliminate the *first* block of coordinates), `definable_projLast`,
`definable_cylFst`, `definable_cylSnd`, `definable_singleton`, `definable_of_bijOn`.
-/
import CountingOMinimal.Statement.Section3

open Set Function
namespace CountingOMinimal
noncomputable section

variable (S : OMinStructure)

/-! ## 1. The boolean algebra of definable sets -/

/-- **Lemma 3.1 (i).** `A, B ∈ Sₙ ⇒ A ∩ B ∈ Sₙ`. -/
theorem lemma_3_1_i_proof {n : ℕ} {A B : Set (Space n)} (hA : S.Definable n A)
    (hB : S.Definable n B) : S.Definable n (A ∩ B) := by
  have h : A ∩ B = (Aᶜ ∪ Bᶜ)ᶜ := by
    ext x
    simp
  rw [h]
  exact S.definable_compl n (S.definable_union n (S.definable_compl n hA) (S.definable_compl n hB))

/-- The whole space is definable. -/
theorem definable_univ (n : ℕ) : S.Definable n univ := by
  have h : (univ : Set (Space n)) = ∅ᶜ := by
    ext x
    simp
  rw [h]
  exact S.definable_compl n (S.definable_empty n)

/-- Finite intersections of definable sets are definable. -/
theorem definable_biInter {ι : Type*} {n : ℕ} (s : Finset ι) (A : ι → Set (Space n))
    (h : ∀ i ∈ s, S.Definable n (A i)) : S.Definable n (⋂ i ∈ s, A i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have h' : (⋂ i ∈ (∅ : Finset ι), A i) = univ := by
      ext x
      simp
    rw [h']
    exact definable_univ S n
  | insert a s ha ih =>
    rw [Finset.set_biInter_insert]
    exact lemma_3_1_i_proof S (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A set defined by finitely many coordinate equalities is definable. -/
theorem definable_coordEqs {n : ℕ} {ι : Type*} (s : Finset ι) (f g : ι → Fin n) :
    S.Definable n (⋂ i ∈ s, {x : Space n | x (f i) = x (g i)}) :=
  definable_biInter S s _ fun i _ => S.definable_eq n (f i) (g i)

/-! ## 2. Reindexing along an equality of dimensions -/

/-- Transport of a definable set along an equality of dimensions. -/
theorem definable_reindex {N N' : ℕ} (h : N = N') {A : Set (Space N)} (hA : S.Definable N A) :
    S.Definable N' {p : Space N' | (fun i : Fin N => p (Fin.cast h i)) ∈ A} := by
  cases h
  have hset : {p : Space N | (fun i : Fin N => p (Fin.cast rfl i)) ∈ A} = A := by
    ext p
    show ((fun i : Fin N => p (Fin.cast rfl i)) ∈ A) ↔ (p ∈ A)
    have hfun : (fun i : Fin N => p (Fin.cast rfl i)) = p := by
      funext i
      rfl
    rw [hfun]
  rw [hset]
  exact hA

/-! ## 3. Cylinders: free coordinates on the left -/

/-- `cylIdx j N i` is the index, inside a point of `ℝ^{N+j}`, of the `i`-th coordinate of its
last `N` coordinates. -/
def cylIdx (j N : ℕ) (i : Fin N) : Fin (N + j) := ⟨j + i.val, by omega⟩

@[simp]
theorem cylIdx_val (j N : ℕ) (i : Fin N) : (cylIdx j N i : ℕ) = j + i.val := rfl

/-- Iterated `definable_snoc`: adjoining `j` free coordinates on the left. -/
theorem definable_cyl (j : ℕ) {N : ℕ} {A : Set (Space N)} (hA : S.Definable N A) :
    S.Definable (N + j) {p : Space (N + j) | (fun i : Fin N => p (cylIdx j N i)) ∈ A} := by
  induction j with
  | zero =>
    have hset : {p : Space (N + 0) | (fun i : Fin N => p (cylIdx 0 N i)) ∈ A} = A := by
      ext p
      show ((fun i : Fin N => p (cylIdx 0 N i)) ∈ A) ↔ (p ∈ A)
      have hfun : (fun i : Fin N => p (cylIdx 0 N i)) = p := by
        funext i
        exact congrArg p (Fin.ext (by simp))
      rw [hfun]
    rw [hset]
    exact hA
  | succ j ih =>
    have hcon := S.definable_snoc (N + j) ih
    have hset : {p : Space (N + (j + 1)) | (fun i : Fin N => p (cylIdx (j+1) N i)) ∈ A}
        = {p : Space ((N + j) + 1) |
            (fun i : Fin (N + j) => p (Fin.succ i)) ∈
              {q : Space (N + j) | (fun i : Fin N => q (cylIdx j N i)) ∈ A}} := by
      ext p
      show ((fun i : Fin N => p (cylIdx (j+1) N i)) ∈ A) ↔
        ((fun i : Fin N => p (Fin.succ (cylIdx j N i))) ∈ A)
      have hfun : (fun i : Fin N => p (Fin.succ (cylIdx j N i)))
          = (fun i : Fin N => p (cylIdx (j+1) N i)) := by
        funext i
        exact congrArg p (Fin.ext (by simp; omega))
      rw [hfun]
    rw [hset]
    exact hcon

/-- Adjoining free coordinates on the left: `ℝ^{j} × A` as a subset of `ℝ^{j+N}`. -/
theorem definable_cylSnd (j : ℕ) {N : ℕ} {A : Set (Space N)} (hA : S.Definable N A) :
    S.Definable (j + N) {p : Space (j + N) | snd (m := j) (n := N) p ∈ A} := by
  have h := definable_reindex S (Nat.add_comm N j) (definable_cyl S j hA)
  have hset : {p : Space (j + N) | snd (m := j) (n := N) p ∈ A}
      = {p : Space (j + N) |
          (fun i : Fin (N + j) => p (Fin.cast (Nat.add_comm N j) i)) ∈
            {q : Space (N + j) | (fun i : Fin N => q (cylIdx j N i)) ∈ A}} := by
    ext p
    show ((fun i : Fin N => p (Fin.cast (Nat.add_comm N j) (cylIdx j N i))) ∈ A) ↔
      (snd (m := j) (n := N) p ∈ A)
    have hfun : (fun i : Fin N => p (Fin.cast (Nat.add_comm N j) (cylIdx j N i)))
        = snd (m := j) (n := N) p := by
      funext i
      exact congrArg p (Fin.ext (by simp [cylIdx]))
    rw [hfun]
  rw [hset]
  exact h

/-- Adjoining free coordinates on the right: `A × ℝ^j` as a subset of `ℝ^{N+j}`. -/
theorem definable_cylFst (j : ℕ) {N : ℕ} {A : Set (Space N)} (hA : S.Definable N A) :
    S.Definable (N + j) {p : Space (N + j) | fst (m := N) (n := j) p ∈ A} := by
  induction j with
  | zero =>
    have hset : {p : Space (N + 0) | fst (m := N) (n := 0) p ∈ A} = A := by
      ext p
      show (fst (m := N) (n := 0) p ∈ A) ↔ (p ∈ A)
      have hfun : fst (m := N) (n := 0) p = p := by
        funext i
        exact congrArg p (Fin.ext (by simp))
      rw [hfun]
    rw [hset]
    exact hA
  | succ j ih =>
    have hcon := S.definable_cons (N + j) ih
    have hset : {p : Space (N + (j + 1)) | fst (m := N) (n := j + 1) p ∈ A}
        = {p : Space ((N + j) + 1) |
            init p ∈ {q : Space (N + j) | fst (m := N) (n := j) q ∈ A}} := by
      ext p
      show (fst (m := N) (n := j+1) p ∈ A) ↔
        ((fun i : Fin N => init p (Fin.castAdd j i)) ∈ A)
      have hfun : (fun i : Fin N => init p (Fin.castAdd j i))
          = fst (m := N) (n := j+1) p := by
        funext i
        exact congrArg p (Fin.ext (by simp))
      rw [hfun]
    rw [hset]
    exact hcon

/-! ## 4. `pair` versus `snocPt` -/

/-- `snocPt x t` is `Fin.snoc x t`. -/
theorem snocPt_eq_snoc {n : ℕ} (x : Space n) (t : ℝ) : snocPt x t = Fin.snoc x t := by
  funext i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | hlast
  · rw [snocPt]
    rw [dite_eq_left (by simp)]
    exact (Fin.snoc_castSucc (α := fun _ => ℝ) t x k).symm
  · subst hlast
    rw [snocPt]
    rw [dite_eq_right (by simp)]
    exact (Fin.snoc_last (α := fun _ => ℝ) t x).symm

/-- A point of `ℝ^{m+0}` is its first `m` coordinates. -/
theorem pair_zero {m : ℕ} (x : Space m) (z : Space 0) : pair x z = x := by
  have hz : z = Fin.elim0 := funext fun i => i.elim0
  rw [pair, hz, Fin.append_elim0]
  rfl

/-- Appending a point and then extending by a coordinate agrees with extending and then
appending. -/
theorem pair_snocPt {m j : ℕ} (x : Space m) (z : Space j) (t : ℝ) :
    pair x (snocPt z t) = snocPt (pair x z) t := by
  show Fin.append x (snocPt z t) = snocPt (Fin.append x z) t
  rw [snocPt_eq_snoc, snocPt_eq_snoc]
  exact Fin.append_snoc x z t

/-- Recovering a point of `ℝ^{j+1}` from its init and its last coordinate. -/
theorem snocPt_init_last {j : ℕ} (z : Space (j + 1)) : snocPt (init z) (lastCoord z) = z := by
  funext i
  rw [snocPt]
  by_cases h : (i : ℕ) < j
  · rw [dite_eq_left h]
    exact congrArg z (Fin.ext (by simp))
  · rw [dite_eq_right h]
    exact congrArg z (Fin.ext (by simp; omega))

/-- Every point of `ℝ^{j+1}` is the `snocPt` of a point of `ℝ^j` and a real number. -/
theorem exists_snocPt_eq {j : ℕ} (z : Space (j + 1)) : ∃ (y : Space j) (t : ℝ), z = snocPt y t :=
  ⟨init z, lastCoord z, (snocPt_init_last z).symm⟩

/-! ## 5. Eliminating the last `j` coordinates -/

/-- `definable_proj`, iterated: eliminating the last `j` coordinates. -/
theorem definable_projLast (j : ℕ) {m : ℕ} {A : Set (Space (m + j))}
    (hA : S.Definable (m + j) A) :
    S.Definable m {x : Space m | ∃ z : Space j, pair x z ∈ A} := by
  induction j with
  | zero =>
    have hset : {x : Space m | ∃ z : Space 0, pair x z ∈ A} = A := by
      ext x
      constructor
      · rintro ⟨z, hz⟩
        rwa [pair_zero x z] at hz
      · intro hx
        exact ⟨fun i => i.elim0, by rwa [pair_zero x _]⟩
    rw [hset]
    exact hA
  | succ j ih =>
    have hp := S.definable_proj (m + j) hA
    have hih := ih hp
    have hset : {x : Space m | ∃ z : Space (j + 1), pair x z ∈ A}
        = {x : Space m | ∃ z : Space j,
            pair x z ∈ {q : Space (m + j) | ∃ t : ℝ, snocPt q t ∈ A}} := by
      ext x
      constructor
      · rintro ⟨z, hz⟩
        obtain ⟨y, t, rfl⟩ := exists_snocPt_eq z
        exact ⟨y, t, by rw [← pair_snocPt]; exact hz⟩
      · rintro ⟨z, t, hzt⟩
        exact ⟨snocPt z t, by rw [pair_snocPt]; exact hzt⟩
    rw [hset]
    exact hih


/-! ## 6. Preimage under an index map

The interface lets one add free coordinates only on the right (`definable_cons`, `definable_snoc`)
and remove them only on the right (`definable_proj`).  The graph trick below makes the class of
definable sets closed under *arbitrary* coordinate relabelling: for any index map
`e : Fin N → Fin N'`, the set `{x : ℝ^{N'} : (x_{e i})_i ∈ A}` is definable. -/

/-- `coordMap e x` is the tuple `(x_{e 0}, x_{e 1}, …, x_{e (N-1)})`. -/
def coordMap {N N' : ℕ} (e : Fin N → Fin N') (x : Space N') : Space N := fun i => x (e i)

@[simp]
theorem coordMap_apply {N N' : ℕ} (e : Fin N → Fin N') (x : Space N') (i : Fin N) :
    coordMap e x i = x (e i) := rfl

/-- **Transport of definable sets along an index map.**  If `A ⊆ ℝ^N` is definable and
`e : Fin N → Fin N'`, then `{x ∈ ℝ^{N'} | (x_{e i})_i ∈ A}` is definable.  No bijectivity of `e`
is needed. -/
theorem definable_coordMap_preimage {N N' : ℕ} (e : Fin N → Fin N') {A : Set (Space N)}
    (hA : S.Definable N A) : S.Definable N' {x : Space N' | coordMap e x ∈ A} := by
  classical
  -- the graph of `coordMap e`, as a subset of `ℝ^{N'} × ℝ^N`
  have hH : S.Definable (N' + N)
      {p : Space (N' + N) | snd (m := N') (n := N) p = coordMap e (fst (m := N') (n := N) p)} := by
    have hset : {p : Space (N' + N) |
          snd (m := N') (n := N) p = coordMap e (fst (m := N') (n := N) p)}
        = ⋂ i ∈ (Finset.univ : Finset (Fin N)),
            {p : Space (N' + N) | p (Fin.natAdd N' i) = p (Fin.castAdd N (e i))} := by
      ext p
      simp only [mem_ofPred_eq, mem_iInter, Finset.mem_univ, true_implies]
      constructor
      · intro hp i
        exact congr_fun hp i
      · intro hp
        funext i
        exact hp i
    rw [hset]
    exact definable_coordEqs S Finset.univ _ _
  have hC : S.Definable (N' + N)
      ({p : Space (N' + N) | snd (m := N') (n := N) p = coordMap e (fst (m := N') (n := N) p)}
        ∩ {p : Space (N' + N) | snd (m := N') (n := N) p ∈ A}) :=
    lemma_3_1_i_proof S hH (definable_cylSnd S N' hA)
  have hproj := definable_projLast S N hC
  have hset : {x : Space N' | ∃ z : Space N,
        pair x z ∈ ({p : Space (N' + N) |
            snd (m := N') (n := N) p = coordMap e (fst (m := N') (n := N) p)}
          ∩ {p : Space (N' + N) | snd (m := N') (n := N) p ∈ A})}
      = {x : Space N' | coordMap e x ∈ A} := by
    ext x
    constructor
    · rintro ⟨z, hzH, hzA⟩
      simp only [mem_ofPred_eq, fst_pair, snd_pair] at hzH hzA
      rw [hzH] at hzA
      exact hzA
    · intro hx
      refine ⟨coordMap e x, ?_, ?_⟩
      · simp only [mem_ofPred_eq, fst_pair, snd_pair]
      · simpa using hx
  rw [hset] at hproj
  exact hproj

/-! ## 7. The block swap -/

/-- The index map that swaps the two blocks of `Fin (m+n)`: the first `m` indices go to the last
`m` positions, the last `n` indices go to the front. -/
def swapIdx (m n : ℕ) (i : Fin (m + n)) : Fin (n + m) :=
  if h : (i : ℕ) < m then ⟨n + i.val, by omega⟩ else ⟨i.val - m, by omega⟩

theorem swapIdx_of_lt {m n : ℕ} {i : Fin (m + n)} (h : (i : ℕ) < m) :
    swapIdx m n i = (⟨n + i.val, by omega⟩ : Fin (n + m)) := dite_eq_left h

theorem swapIdx_of_ge {m n : ℕ} {i : Fin (m + n)} (h : ¬ (i : ℕ) < m) :
    swapIdx m n i = (⟨i.val - m, by omega⟩ : Fin (n + m)) := dite_eq_right h

theorem swapIdx_castAdd {m n : ℕ} (j : Fin m) :
    swapIdx m n (Fin.castAdd n j) = Fin.natAdd n j := by
  rw [swapIdx_of_lt j.isLt]
  exact Fin.ext rfl

theorem swapIdx_natAdd {m n : ℕ} (j : Fin n) :
    swapIdx m n (Fin.natAdd m j) = Fin.castAdd m j := by
  rw [swapIdx_of_ge (by simp)]
  exact Fin.ext (by simp)

/-- The block swap, read on points: `(x, z) ↦ (z, x)`, with the two halves exchanged. -/
theorem coordMap_swapIdx {m n : ℕ} (p : Space (n + m)) :
    coordMap (swapIdx m n) p =
      pair (snd (m := n) (n := m) p) (fst (m := n) (n := m) p) := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [coordMap_apply, swapIdx_castAdd, pair, Fin.append_left]
    rfl
  · intro j
    rw [coordMap_apply, swapIdx_natAdd, pair, Fin.append_right]
    rfl

/-- **Eliminating the first `m` coordinates.** -/
theorem definable_projFirst {m n : ℕ} {A : Set (Space (m + n))} (hA : S.Definable (m + n) A) :
    S.Definable n {x : Space n | ∃ z : Space m, pair z x ∈ A} := by
  have hpre := definable_coordMap_preimage S (swapIdx m n) hA
  have hproj := definable_projLast S m hpre
  have hset : {x : Space n | ∃ z : Space m,
        pair x z ∈ {p : Space (n + m) | coordMap (swapIdx m n) p ∈ A}}
      = {x : Space n | ∃ z : Space m, pair z x ∈ A} := by
    ext x
    constructor
    · rintro ⟨z, hz⟩
      simp only [mem_ofPred_eq, coordMap_swapIdx, fst_pair, snd_pair] at hz
      exact ⟨z, hz⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, by simpa only [mem_ofPred_eq, coordMap_swapIdx, fst_pair, snd_pair] using hz⟩
  rw [hset] at hproj
  exact hproj

/-! ## 8. Points are definable -/

/-- A single point of `ℝⁿ` is definable (it is semialgebraic, cut out by the `n` equations
`x_i = a_i`). -/
theorem definable_singleton {n : ℕ} (a : Space n) : S.Definable n ({a} : Set (Space n)) := by
  have hcoord : ∀ i : Fin n, S.Definable n {x : Space n | x i = a i} := by
    intro i
    have h := S.semialgebraic n
      (IsSemialgebraic.zero (MvPolynomial.X i - MvPolynomial.C (a i) : MvPolynomial (Fin n) ℝ))
    convert h using 2
    ext x
    rw [MvPolynomial.eval_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero]
  have h := definable_biInter S (Finset.univ : Finset (Fin n)) (fun i => {x : Space n | x i = a i})
    (fun i _ => hcoord i)
  convert h using 2
  ext x
  simp [funext_iff]


/-! ## 9. Lemma 3.1 (vi): fibres of a definable family -/

/-- **Lemma 3.1 (vi).** `Z ∈ S_{m+n}, a ∈ ℝ^m ⇒ Z_a = {x ∈ ℝⁿ : (a, x) ∈ Z} ∈ Sₙ`. -/
theorem lemma_3_1_vi_proof {m n : ℕ} {Z : Set (Space (m + n))} (hZ : S.Definable (m + n) Z)
    (a : Space m) : S.Definable n (fiber Z a) := by
  have h1 : S.Definable (m + n) {p : Space (m + n) | fst (m := m) (n := n) p = a} := by
    have h := definable_cylFst S (N := m) n (definable_singleton S a)
    simpa using h
  have hWZ := lemma_3_1_i_proof S h1 hZ
  have hp := definable_projFirst S hWZ
  have hset : {x : Space n | ∃ z : Space m,
        pair z x ∈ ({p : Space (m + n) | fst (m := m) (n := n) p = a} ∩ Z)}
      = fiber Z a := by
    ext x
    constructor
    · rintro ⟨z, hz1, hz2⟩
      simp only [mem_ofPred_eq, fst_pair] at hz1
      rwa [hz1] at hz2
    · intro hx
      exact ⟨a, by simp, hx⟩
  rwa [hset] at hp

/-! ## 10. Lemma 3.8 (i) and (ii) -/

/-- **Lemma 3.8 (i).** `A` and `f(A)` are definable. -/
theorem lemma_3_8_i_proof {n k : ℕ} {A : Set (Space n)} {f : Space n → Space k}
    (hf : S.IsDefinableOn A f) : S.Definable n A ∧ S.Definable k (f '' A) := by
  have hproj := definable_projLast S k hf
  have hA : S.Definable n A := by
    have hset : {x : Space n | ∃ z : Space k, pair x z ∈ graphOnSet f A} = A := by
      ext x
      constructor
      · rintro ⟨z, hz⟩
        simp only [mem_ofPred_eq, graphOnSet, fst_pair, snd_pair] at hz
        exact hz.1
      · intro hx
        exact ⟨f x, by simp [graphOnSet, hx]⟩
    rwa [hset] at hproj
  have himg := definable_projFirst S hf
  have hfA : S.Definable k (f '' A) := by
    have hset : {y : Space k | ∃ z : Space n, pair z y ∈ graphOnSet f A} = f '' A := by
      ext y
      constructor
      · rintro ⟨z, hz⟩
        simp only [mem_ofPred_eq, graphOnSet, fst_pair, snd_pair] at hz
        exact ⟨z, hz.1, hz.2.symm⟩
      · rintro ⟨x, hx, hfx⟩
        exact ⟨x, by simp [graphOnSet, hx, hfx]⟩
    rwa [hset] at himg
  exact ⟨hA, hfA⟩

/-- **Lemma 3.8 (ii).** If `C` is a nonempty definable subset of `A`, the restriction
`f|_C : C → B` is definable. -/
theorem lemma_3_8_ii_proof {n k : ℕ} {A C : Set (Space n)} {f : Space n → Space k}
    (hf : S.IsDefinableOn A f) (_hCne : C.Nonempty) (hC : S.Definable n C) (hCA : C ⊆ A) :
    S.IsDefinableOn C f := by
  have hcyl : S.Definable (n + k) {p : Space (n + k) | fst (m := n) (n := k) p ∈ C} :=
    definable_cylFst S (N := n) k hC
  have h := lemma_3_1_i_proof S hf hcyl
  have hset : graphOnSet f A ∩ {p : Space (n + k) | fst (m := n) (n := k) p ∈ C}
      = graphOnSet f C := by
    ext p
    constructor
    · rintro ⟨hp1, hp2⟩
      simp only [mem_ofPred_eq, graphOnSet] at hp1 hp2 ⊢
      exact ⟨hp2, hp1.2⟩
    · intro hp
      simp only [mem_ofPred_eq, graphOnSet] at hp ⊢
      exact ⟨⟨hCA hp.1, hp.2⟩, hp.1⟩
  rwa [hset] at h

/-! ## 11. Lemma 3.8 (iii) and the gap in its formal statement

The paper's argument is: for `y ∈ B` there is `x ∈ A` with `f x = y`; then `f⁻¹(y) = x`, because
`f` is injective on `A`.  Formally `f⁻¹` is `Function.invFun f`, whose value at `y` is
`(h : ∃ a, f a = y).choose` — a preimage chosen from the *whole* fibre `{a | f a = y}`, which may
contain points outside `A`.  So the paper's step `invFun f y ∈ A` is not available: `BijOn` gives
injectivity on `A` only, and `invFun` may select a preimage outside `A`.  The graph of `invFun`
over `B` is then one arbitrary transversal of the relation `{(y,x) | y ∈ B, f x = y}`, whose
definability is not a consequence of `hf`.

Below: the graph computation, the corrected statement with the missing hypothesis made explicit
(it is exactly what the paper uses), and the special case of a globally injective `f`. -/

/-- For `BijOn f A B` with `f` definable on the definable set `A`, the target `B = f '' A` is
definable — Lemma 3.8 (i), in the form used twice below. -/
theorem definable_of_bijOn {n k : ℕ} {A : Set (Space n)} {B : Set (Space k)}
    {f : Space n → Space k} (hf : S.IsDefinableOn A f) (hbij : BijOn f A B) :
    S.Definable k B := by
  have h := (lemma_3_8_i_proof S hf).2
  have hEq : f '' A = B := by
    refine Subset.antisymm ?_ ?_
    · rintro y ⟨x, hx, rfl⟩
      exact hbij.mapsTo hx
    · intro y hy
      obtain ⟨x, hx, hfx⟩ := hbij.surjOn hy
      exact ⟨x, hx, hfx⟩
  rwa [hEq] at h

/-- The graph of `f⁻¹` over `B` is the transpose of the graph of `f`, provided the chosen
preimages of points of `B` lie in `A` — the hypothesis that the paper's proof of Lemma 3.8 (iii)
actually uses. -/
theorem lemma_3_8_iii_of_mem {n k : ℕ} {A : Set (Space n)} {B : Set (Space k)}
    {f : Space n → Space k} (hf : S.IsDefinableOn A f) (hbij : BijOn f A B)
    (hland : ∀ y ∈ B, Function.invFun f y ∈ A) :
    S.IsDefinableOn B (Function.invFun f) := by
  -- the transposed graph is definable
  have htrans : S.Definable (k + n) {p : Space (k + n) |
      coordMap (swapIdx n k) p ∈ graphOnSet f A} :=
    definable_coordMap_preimage S (swapIdx n k) hf
  have hB : S.Definable k B := definable_of_bijOn S hf hbij
  have hcyl : S.Definable (k + n) {p : Space (k + n) | fst (m := k) (n := n) p ∈ B} :=
    definable_cylFst S (N := k) n hB
  have hG := lemma_3_1_i_proof S htrans hcyl
  have hset : {p : Space (k + n) | coordMap (swapIdx n k) p ∈ graphOnSet f A}
      ∩ {p : Space (k + n) | fst (m := k) (n := n) p ∈ B}
      = graphOnSet (Function.invFun f) B := by
    ext p
    constructor
    · rintro ⟨hp1, hp2⟩
      simp only [mem_ofPred_eq] at hp1 hp2
      rw [coordMap_swapIdx] at hp1
      simp only [graphOnSet, mem_ofPred_eq, fst_pair, snd_pair] at hp1
      refine ⟨hp2, ?_⟩
      have hy : f (snd p) = fst p := hp1.2.symm
      have h1 : Function.invFun f (fst p) ∈ A := hland (fst p) hp2
      have h2 : f (Function.invFun f (fst p)) = fst p :=
        Function.invFun_eq ⟨snd p, hy⟩
      exact (hbij.injOn h1 hp1.1 (h2.trans hy.symm)).symm
    · rintro hp
      simp only [graphOnSet, mem_ofPred_eq] at hp
      obtain ⟨h1, h2⟩ := hp
      refine ⟨?_, h1⟩
      simp only [mem_ofPred_eq, coordMap_swapIdx, graphOnSet, fst_pair, snd_pair]
      obtain ⟨x, hx, hfx⟩ := hbij.surjOn h1
      refine ⟨?_, ?_⟩
      · rw [h2]
        exact hland (fst p) h1
      · rw [h2]
        exact (Function.invFun_eq ⟨x, hfx⟩).symm
  rwa [hset] at hG

/-- **Lemma 3.8 (iii)** for a globally injective `f`: the hypothesis of `lemma_3_8_iii_of_mem` is
then automatic, because `invFun f (f x) = x` for all `x`. -/
theorem lemma_3_8_iii_of_injective {n k : ℕ} {A : Set (Space n)} {B : Set (Space k)}
    {f : Space n → Space k} (hf : S.IsDefinableOn A f) (hbij : BijOn f A B)
    (hinj : Function.Injective f) : S.IsDefinableOn B (Function.invFun f) := by
  refine lemma_3_8_iii_of_mem S hf hbij ?_
  intro y hy
  obtain ⟨x, hx, hfx⟩ := hbij.surjOn hy
  rw [← hfx, (Function.leftInverse_invFun hinj) x]
  exact hx

/-- **Lemma 3.8 (iii)**, faithful form: the paper's `f⁻¹` is the canonical inverse, which selects
its preimage *inside* `A` — `Function.invFunOn f A`.  For that function the conclusion holds with no
extra hypothesis (and `invFunOn f A = invFun f` on `B` as soon as the latter lands in `A`). -/
theorem lemma_3_8_iii_invFunOn {n k : ℕ} {A : Set (Space n)} {B : Set (Space k)}
    {f : Space n → Space k} (hf : S.IsDefinableOn A f) (hbij : BijOn f A B) :
    S.Definable (k + n) (graphOnSet (fun y => Function.invFunOn f A y) B) := by
  have htrans : S.Definable (k + n) {p : Space (k + n) |
      coordMap (swapIdx n k) p ∈ graphOnSet f A} :=
    definable_coordMap_preimage S (swapIdx n k) hf
  have hB : S.Definable k B := definable_of_bijOn S hf hbij
  have hcyl : S.Definable (k + n) {p : Space (k + n) | fst (m := k) (n := n) p ∈ B} :=
    definable_cylFst S (N := k) n hB
  have hG := lemma_3_1_i_proof S htrans hcyl
  have hset : {p : Space (k + n) | coordMap (swapIdx n k) p ∈ graphOnSet f A}
      ∩ {p : Space (k + n) | fst (m := k) (n := n) p ∈ B}
      = graphOnSet (fun y => Function.invFunOn f A y) B := by
    ext p
    constructor
    · rintro ⟨hp1, hp2⟩
      simp only [mem_ofPred_eq] at hp1 hp2
      rw [coordMap_swapIdx] at hp1
      simp only [graphOnSet, mem_ofPred_eq, fst_pair, snd_pair] at hp1
      refine ⟨hp2, ?_⟩
      have hy : f (snd p) = fst p := hp1.2.symm
      have hspec : ∃ a ∈ A, f a = fst p := ⟨snd p, hp1.1, hy⟩
      have hmem : Function.invFunOn f A (fst p) ∈ A := Function.invFunOn_mem hspec
      have heq : f (Function.invFunOn f A (fst p)) = fst p := Function.invFunOn_eq hspec
      exact (hbij.injOn hmem hp1.1 (heq.trans hy.symm)).symm
    · rintro hp
      simp only [graphOnSet, mem_ofPred_eq] at hp
      obtain ⟨h1, h2⟩ := hp
      refine ⟨?_, h1⟩
      simp only [mem_ofPred_eq, coordMap_swapIdx, graphOnSet, fst_pair, snd_pair]
      obtain ⟨x, hx, hfx⟩ := hbij.surjOn h1
      have hspec : ∃ a ∈ A, f a = fst p := ⟨x, hx, hfx⟩
      refine ⟨?_, ?_⟩
      · rw [h2]
        exact Function.invFunOn_mem hspec
      · rw [h2]
        exact (Function.invFunOn_eq hspec).symm
  rwa [hset] at hG




/-! ## 12. Lemma 3.1 (ii): products -/

/-- A point of `ℝ^{m+n}` is the pair of its two halves. -/
theorem pair_fst_snd {m n : ℕ} (p : Space (m + n)) :
    pair (fst (m := m) (n := n) p) (snd (m := m) (n := n) p) = p := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [pair, Fin.append_left, fst]
  · intro j
    rw [pair, Fin.append_right, snd]

/-- **Lemma 3.1 (ii).** `A ∈ Sₙ, B ∈ Sₘ ⇒ A × B ∈ S_{n+m}`. -/
theorem lemma_3_1_ii_proof {n m : ℕ} {A : Set (Space n)} {B : Set (Space m)}
    (hA : S.Definable n A) (hB : S.Definable m B) :
    S.Definable (n + m) (image2 pair A B) := by
  have h1 : S.Definable (n + m) {p : Space (n + m) | fst (m := n) (n := m) p ∈ A} :=
    definable_cylFst S (N := n) m hA
  have h2 : S.Definable (n + m) {p : Space (n + m) | snd (m := n) (n := m) p ∈ B} :=
    definable_cylSnd S (N := m) n hB
  have h := lemma_3_1_i_proof S h1 h2
  have hset : {p : Space (n + m) | fst (m := n) (n := m) p ∈ A}
      ∩ {p : Space (n + m) | snd (m := n) (n := m) p ∈ B} = image2 pair A B := by
    ext p
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hp1, hp2⟩
      exact ⟨fst p, hp1, snd p, hp2, pair_fst_snd p⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      simp only [fst_pair, snd_pair]
      exact ⟨ha, hb⟩
  rwa [hset] at h

/-! ## 13. Lemma 3.1 (iii): repeating a block of coordinates -/

/-- **Lemma 3.1 (iii).** `A ∈ Sₙ, 1 ≤ k ≤ n ⇒ {(x₁,…,x_k, x₁,…,x_n) : (x₁,…,x_n) ∈ A} ∈
S_{k+n}`. -/
theorem lemma_3_1_iii_proof {n k : ℕ} (_hk0 : 1 ≤ k) (hk : k ≤ n) {A : Set (Space n)}
    (hA : S.Definable n A) :
    S.Definable (k + n)
      {p : Space (k + n) | ∃ x ∈ A, p = pair (fun i : Fin k => x (Fin.castLE hk i)) x} := by
  have h1 : S.Definable (k + n) {p : Space (k + n) | snd (m := k) (n := n) p ∈ A} :=
    definable_cylSnd S (N := n) k hA
  have h2 : S.Definable (k + n)
      (⋂ i ∈ (Finset.univ : Finset (Fin k)),
        {p : Space (k + n) | p (Fin.castAdd n i) = p (Fin.natAdd k (Fin.castLE hk i))}) :=
    definable_coordEqs S Finset.univ (fun i => Fin.castAdd n i)
      (fun i => Fin.natAdd k (Fin.castLE hk i))
  have h := lemma_3_1_i_proof S h1 h2
  have hset : ({p : Space (k + n) | snd (m := k) (n := n) p ∈ A}
      ∩ ⋂ i ∈ (Finset.univ : Finset (Fin k)),
        {p : Space (k + n) | p (Fin.castAdd n i) = p (Fin.natAdd k (Fin.castLE hk i))})
      = {p : Space (k + n) | ∃ x ∈ A, p = pair (fun i : Fin k => x (Fin.castLE hk i)) x} := by
    ext p
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter, Finset.mem_univ, true_implies]
    constructor
    · rintro ⟨hp1, hp2⟩
      refine ⟨snd p, hp1, ?_⟩
      have hfun : fst (m := k) (n := n) p = fun i : Fin k => snd (m := k) (n := n) p (Fin.castLE hk i) := by
        funext i
        exact hp2 i
      calc p = pair (fst (m := k) (n := n) p) (snd (m := k) (n := n) p) := (pair_fst_snd p).symm
        _ = pair (fun i : Fin k => snd (m := k) (n := n) p (Fin.castLE hk i))
              (snd (m := k) (n := n) p) := by rw [hfun]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, ?_⟩
      · simpa using hx
      · intro i
        simp only [pair, Fin.append_left, Fin.append_right]
  rw [hset] at h
  exact h

/-! ## 14. Lemma 3.1 (iv): permuting the coordinates -/

/-- **Lemma 3.1 (iv).** `A ∈ Sₙ`, `σ` a permutation of the `n` coordinates ⇒ `σA ∈ Sₙ`. -/
theorem lemma_3_1_iv_proof {n : ℕ} {A : Set (Space n)} (hA : S.Definable n A)
    (σ : Equiv.Perm (Fin n)) : S.Definable n (permSpace σ '' A) := by
  have hpre := definable_coordMap_preimage S (⇑σ.symm) hA
  have hset : {x : Space n | coordMap (⇑σ.symm) x ∈ A} = permSpace σ '' A := by
    ext y
    constructor
    · intro hy
      refine ⟨coordMap (⇑σ.symm) y, hy, ?_⟩
      funext i
      simp [permSpace, coordMap]
    · rintro ⟨x, hx, rfl⟩
      have hcomp : coordMap (⇑σ.symm) (permSpace σ x) = x := by
        funext i
        simp [permSpace, coordMap]
      simp only [mem_ofPred_eq]
      rw [hcomp]
      exact hx
  rwa [hset] at hpre

/-! ## 15. Lemma 3.1 (v): orthogonal projection onto a coordinate subspace -/

/-- The projection of a point onto the coordinate subspace spanned by `s`. -/
def coordProj {n : ℕ} (s : Finset (Fin n)) (x : Space n) : Space n :=
  fun i => if i ∈ s then x i else 0

/-- **Lemma 3.1 (v).** `A ∈ Sₙ ⇒ π_C(A) ∈ Sₙ` for the coordinate subspace `C` spanned by the
coordinates in `s`. -/
theorem lemma_3_1_v_proof {n : ℕ} {A : Set (Space n)} (hA : S.Definable n A)
    (s : Finset (Fin n)) :
    S.Definable n {y : Space n | ∃ x ∈ A, ∀ i : Fin n, y i = if i ∈ s then x i else 0} := by
  classical
  -- the graph of `coordProj s`, as a subset of `ℝⁿ × ℝⁿ`
  have hgraph : S.Definable (n + n)
      {p : Space (n + n) | fst (m := n) (n := n) p = coordProj s (snd (m := n) (n := n) p)} := by
    have hcoord : S.Definable (n + n)
        (⋂ i ∈ (Finset.univ : Finset (Fin n)),
          {p : Space (n + n) |
            fst (m := n) (n := n) p i = if i ∈ s then snd (m := n) (n := n) p i else 0}) := by
      refine definable_biInter S _ _ ?_
      intro i _
      by_cases hi : i ∈ s
      · have hset : {p : Space (n + n) |
            fst (m := n) (n := n) p i = if i ∈ s then snd (m := n) (n := n) p i else 0}
            = {p : Space (n + n) | p (Fin.castAdd n i) = p (Fin.natAdd n i)} := by
          ext p
          simp only [mem_ofPred_eq, fst, snd, hi, ite_true]
        rw [hset]
        exact S.definable_eq (n + n) (Fin.castAdd n i) (Fin.natAdd n i)
      · have hset : {p : Space (n + n) |
            fst (m := n) (n := n) p i = if i ∈ s then snd (m := n) (n := n) p i else 0}
            = {p : Space (n + n) | p (Fin.castAdd n i) = 0} := by
          ext p
          simp only [mem_ofPred_eq, fst, snd, hi, ite_false]
        rw [hset]
        have hz := S.semialgebraic (n + n)
          (IsSemialgebraic.zero (MvPolynomial.X (Fin.castAdd n i) : MvPolynomial (Fin (n + n)) ℝ))
        have hzeq : {p : Space (n + n) |
            (MvPolynomial.eval p) (MvPolynomial.X (Fin.castAdd n i)) = 0}
            = {p : Space (n + n) | p (Fin.castAdd n i) = 0} := by
          ext p
          simp only [mem_ofPred_eq, MvPolynomial.eval_X]
        rwa [hzeq] at hz
    have hset : {p : Space (n + n) |
          fst (m := n) (n := n) p = coordProj s (snd (m := n) (n := n) p)}
        = ⋂ i ∈ (Finset.univ : Finset (Fin n)),
          {p : Space (n + n) |
            fst (m := n) (n := n) p i = if i ∈ s then snd (m := n) (n := n) p i else 0} := by
      ext p
      simp only [mem_ofPred_eq, mem_iInter, Finset.mem_univ, true_implies]
      constructor
      · intro hp i
        rw [hp]
        rfl
      · intro hp
        funext i
        exact hp i
    rw [hset]
    exact hcoord
  have hW : S.Definable (n + n) {p : Space (n + n) |
      snd (m := n) (n := n) p ∈ A ∧
        fst (m := n) (n := n) p = coordProj s (snd (m := n) (n := n) p)} := by
    have hc : S.Definable (n + n) {p : Space (n + n) | snd (m := n) (n := n) p ∈ A} :=
      definable_cylSnd S (N := n) n hA
    have h := lemma_3_1_i_proof S hc hgraph
    convert h using 2
    ext p
    simp [and_comm]
  have hproj := definable_projLast S n hW
  have hset : {y : Space n | ∃ z : Space n,
        pair y z ∈ {p : Space (n + n) | snd (m := n) (n := n) p ∈ A ∧
          fst (m := n) (n := n) p = coordProj s (snd (m := n) (n := n) p)}}
      = {y : Space n | ∃ x ∈ A, ∀ i : Fin n, y i = if i ∈ s then x i else 0} := by
    ext y
    constructor
    · rintro ⟨z, hz1, hz2⟩
      simp only [fst_pair, snd_pair] at hz1 hz2
      refine ⟨z, hz1, ?_⟩
      rw [hz2]
      intro i
      rfl
    · rintro ⟨x, hx, hxy⟩
      refine ⟨x, by simp [hx], ?_⟩
      simp only [fst_pair, snd_pair]
      funext i
      exact hxy i
  rwa [hset] at hproj

/-! ## 16. §3 (3.1): the graph of the action of endomorphisms -/

/-- The `j`-th defining equation of `endGraph n`: `y_j - ∑_i φ_{ji} x_i = 0`. -/
def endPoly (n : ℕ) (j : Fin n) : MvPolynomial (Fin (n * n + (n + n))) ℝ :=
  (∑ i : Fin n, MvPolynomial.X (Fin.castAdd (n + n) (finProdFinEquiv (j, i))) *
      MvPolynomial.X (Fin.natAdd (n * n) (Fin.castAdd n i))) -
    MvPolynomial.X (Fin.natAdd (n * n) (Fin.natAdd n j))

/-- §3, display (3.1): **`endGraph n` is definable.** -/
theorem endGraph_isDefinable_proof (n : ℕ) :
    S.Definable (n * n + (n + n)) (endGraph n) := by
  have heq : ∀ j : Fin n, S.Definable (n * n + (n + n))
      {p : Space (n * n + (n + n)) | (MvPolynomial.eval p) (endPoly n j) = 0} := by
    intro j
    exact S.semialgebraic _ (IsSemialgebraic.zero (endPoly n j))
  have h := definable_biInter S (Finset.univ : Finset (Fin n))
    (fun j => {p : Space (n * n + (n + n)) | (MvPolynomial.eval p) (endPoly n j) = 0})
    (fun j _ => heq j)
  have hset : endGraph n = ⋂ j ∈ (Finset.univ : Finset (Fin n)),
      {p : Space (n * n + (n + n)) | (MvPolynomial.eval p) (endPoly n j) = 0} := by
    ext p
    simp only [endGraph, mem_ofPred_eq, mem_iInter, Finset.mem_univ, true_implies]
    have hkey : ∀ j : Fin n, (MvPolynomial.eval p) (endPoly n j) =
        endApply (fst (m := n * n) (n := n + n) p)
            (fst (m := n) (n := n) (snd (m := n * n) (n := n + n) p)) j -
          snd (m := n) (n := n) (snd (m := n * n) (n := n + n) p) j := by
      intro j
      simp [endPoly, endApply, toMatrix, Matrix.mulVec, dotProduct, fst, snd]
    constructor
    · intro hp j
      have hk := hkey j
      rw [hk, congrFun hp j, sub_self]
    · intro hp
      funext j
      have hk := hkey j
      rw [hp j] at hk
      exact sub_eq_zero.mp hk.symm
  rw [hset]
  exact h

/-! ## 17. Statement check

The types below are word for word the statements of `CountingOMinimal/Statement/Section3.lean`
(Lemma 3.1 (i)--(vi), display (3.1), Lemma 3.8 (i), (ii)); each is proved here from the
corresponding `_proof` theorem above, which shows that the latter is neither weakened nor
strengthened.  The last one records that `lemma_3_1_iv_proof` is exactly the hypothesis `hiv`
that `CountingOMinimal.Section4` takes (so that `hiv` can be eliminated from it). -/

example (S : OMinStructure) {n : ℕ} {A B : Set (Space n)} (hA : S.Definable n A)
    (hB : S.Definable n B) : S.Definable n (A ∩ B) :=
  lemma_3_1_i_proof S hA hB

example (S : OMinStructure) {n m : ℕ} {A : Set (Space n)} {B : Set (Space m)}
    (hA : S.Definable n A) (hB : S.Definable m B) : S.Definable (n + m) (image2 pair A B) :=
  lemma_3_1_ii_proof S hA hB

example (S : OMinStructure) {n k : ℕ} (hk0 : 1 ≤ k) (hk : k ≤ n) {A : Set (Space n)}
    (hA : S.Definable n A) :
    S.Definable (k + n) {p : Space (k + n) | ∃ x ∈ A, p = pair (fun i : Fin k => x (Fin.castLE hk i)) x} :=
  lemma_3_1_iii_proof S hk0 hk hA

example (S : OMinStructure) {n : ℕ} {A : Set (Space n)} (hA : S.Definable n A)
    (σ : Equiv.Perm (Fin n)) : S.Definable n (permSpace σ '' A) :=
  lemma_3_1_iv_proof S hA σ

example (S : OMinStructure) {n : ℕ} {A : Set (Space n)} (hA : S.Definable n A)
    (s : Finset (Fin n)) :
    S.Definable n {y : Space n | ∃ x ∈ A, ∀ i : Fin n, y i = if i ∈ s then x i else 0} :=
  lemma_3_1_v_proof S hA s

example (S : OMinStructure) {m n : ℕ} {Z : Set (Space (m + n))} (hZ : S.Definable (m + n) Z)
    (a : Space m) : S.Definable n (fiber Z a) :=
  lemma_3_1_vi_proof S hZ a

example (S : OMinStructure) (n : ℕ) : S.Definable (n * n + (n + n)) (endGraph n) :=
  endGraph_isDefinable_proof S n

example (S : OMinStructure) {n k : ℕ} {A : Set (Space n)} {f : Space n → Space k}
    (hf : S.IsDefinableOn A f) : S.Definable n A ∧ S.Definable k (f '' A) :=
  lemma_3_8_i_proof S hf

example (S : OMinStructure) {n k : ℕ} {A C : Set (Space n)} {f : Space n → Space k}
    (hf : S.IsDefinableOn A f) (hCne : C.Nonempty) (hC : S.Definable n C) (hCA : C ⊆ A) :
    S.IsDefinableOn C f :=
  lemma_3_8_ii_proof S hf hCne hC hCA

/-- Lemma 3.1 (iv) in the shape of the hypothesis `hiv` of
`CountingOMinimal.Section4.lemma_4_1_proof`. -/
example (S : OMinStructure) : ∀ {N : ℕ} {A : Set (Space N)}, S.Definable N A →
    ∀ σ : Equiv.Perm (Fin N), S.Definable N (permSpace σ '' A) :=
  fun hA σ => lemma_3_1_iv_proof S hA σ

/-- Lemma 3.8 (iii) *with the hypothesis that the paper's proof uses*: the chosen preimage of a
point of `B` lies in `A`.  Without it the statement is not derivable (see §11). -/
example (S : OMinStructure) {n k : ℕ} {A : Set (Space n)} {B : Set (Space k)}
    {f : Space n → Space k} (hf : S.IsDefinableOn A f) (hbij : BijOn f A B)
    (hland : ∀ y ∈ B, Function.invFun f y ∈ A) :
    S.IsDefinableOn B (Function.invFun f) :=
  lemma_3_8_iii_of_mem S hf hbij hland

end
end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.definable_coordMap_preimage
#print axioms CountingOMinimal.definable_projFirst
#print axioms CountingOMinimal.definable_projLast
#print axioms CountingOMinimal.definable_singleton
#print axioms CountingOMinimal.endGraph_isDefinable_proof
#print axioms CountingOMinimal.lemma_3_1_i_proof
#print axioms CountingOMinimal.lemma_3_1_ii_proof
#print axioms CountingOMinimal.lemma_3_1_iii_proof
#print axioms CountingOMinimal.lemma_3_1_iv_proof
#print axioms CountingOMinimal.lemma_3_1_v_proof
#print axioms CountingOMinimal.lemma_3_1_vi_proof
#print axioms CountingOMinimal.lemma_3_8_i_proof
#print axioms CountingOMinimal.lemma_3_8_ii_proof
#print axioms CountingOMinimal.lemma_3_8_iii_of_mem
#print axioms CountingOMinimal.lemma_3_8_iii_of_injective
#print axioms CountingOMinimal.lemma_3_8_iii_invFunOn
#print axioms CountingOMinimal.definable_of_bijOn
