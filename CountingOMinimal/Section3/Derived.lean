/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section3.Elementary

/-!
# Isolated points and accumulation points of the fibres of a definable family in the line

For a family `W ⊆ ℝ^{k+1}` (base `ℝ^k`, fibres `W_a ⊆ ℝ`) this file defines, and proves
definable, the fibrewise Cantor–Bendixson decomposition

  `W = IsoSet W ∪ AccSet W`   (disjoint),

where `IsoSet W = {(a,t) : t is an isolated point of W_a}` and `AccSet W` is the set of pairs
`(a,t)` with `t ∈ W_a` a limit point of `W_a` inside the line.

Isolation is expressed through the order only: `t` is isolated in the fibre `W_a` iff there are
`u < t < v` such that no point of the fibre other than `t` lies in `(u,v)`.

Reference: Cantor–Bendixson analysis of definable subsets of the line, as in
L. van den Dries, *Tame Topology and O-minimal Structures*, §3.1.
-/

open Set Function

namespace CountingOMinimal

noncomputable section

variable (S : OMinStructure)

/-! ## Polynomial and coordinate conditions are definable -/

/-- A set cut out by a polynomial inequality is definable. -/
theorem definable_poly_lt {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    S.Definable n {x : Space n | MvPolynomial.eval x p < 0} :=
  S.semialgebraic n (IsSemialgebraic.lt p)

/-- `{x : Space N | x i < x j}` is definable. -/
theorem definable_coordLt {N : ℕ} (i j : Fin N) :
    S.Definable N {x : Space N | x i < x j} := by
  have h := definable_coordMap_preimage S (fun r : Fin 2 => if r = 0 then i else j)
    (S.definable_lt)
  convert h using 2
  ext x
  simp [coordMap, show (1 : Fin 2) ≠ 0 by decide]

/-! ## The one-sided "no fibre point in between" conditions

A point `x = (p, v, q)` of `Space ((k+2)+(k+1))` records a point `p` of the fibre direction, a
real number `v` and a candidate `q ∈ ℝ^{k+1}`.  `RightBad W` is the set of such `x` for which
`q` is a point of `W`, in the same fibre as `p`, strictly between `p` and `v` in the last
coordinate. -/

/-- The index of the `i`-th coordinate of the fibre point `init (fst x)`. -/
def baseF {k : ℕ} (i : Fin k) : Fin ((k + 2) + (k + 1)) := ⟨i.val, by omega⟩

/-- The index of the `i`-th coordinate of the fibre point `snd x`. -/
def baseG {k : ℕ} (i : Fin k) : Fin ((k + 2) + (k + 1)) := ⟨k + 2 + i.val, by omega⟩

/-- `SameBase` is the condition that the two fibre points of `x` have equal initial coordinates. -/
def SameBase (k : ℕ) : Set (Space ((k + 2) + (k + 1))) :=
  ⋂ i ∈ (Finset.univ : Finset (Fin k)), {x | x (baseF i) = x (baseG i)}

theorem definable_sameBase {k : ℕ} : S.Definable ((k + 2) + (k + 1)) (SameBase k) :=
  definable_coordEqs S Finset.univ (baseF (k := k)) (baseG (k := k))

/-- The set of triples `(p, v, q)` with `q` a fibre-mate of `p` lying strictly between `p` and
`v` in the last coordinate. -/
def RightBad {k : ℕ} (W : Set (Space (k + 1))) : Set (Space ((k + 2) + (k + 1))) :=
  {x | init (fst (m := k + 2) (n := k + 1) x) ∈ W ∧
       snd (m := k + 2) (n := k + 1) x ∈ W ∧
       x ∈ SameBase k ∧
       lastCoord (init (fst (m := k + 2) (n := k + 1) x)) <
         lastCoord (snd (m := k + 2) (n := k + 1) x) ∧
       lastCoord (snd (m := k + 2) (n := k + 1) x) < lastCoord (fst (m := k + 2) (n := k + 1) x)}

/-- The set of triples `(p, u, q)` with `q` a fibre-mate of `p` lying strictly between `u` and
`p` in the last coordinate. -/
def LeftBad {k : ℕ} (W : Set (Space (k + 1))) : Set (Space ((k + 2) + (k + 1))) :=
  {x | init (fst (m := k + 2) (n := k + 1) x) ∈ W ∧
       snd (m := k + 2) (n := k + 1) x ∈ W ∧
       x ∈ SameBase k ∧
       lastCoord (snd (m := k + 2) (n := k + 1) x) <
         lastCoord (init (fst (m := k + 2) (n := k + 1) x)) ∧
       lastCoord (fst (m := k + 2) (n := k + 1) x) <
         lastCoord (snd (m := k + 2) (n := k + 1) x)}

/-! ## Definability of the two bad sets -/

theorem definable_rightBad {k : ℕ} {W : Set (Space (k + 1))} (hW : S.Definable (k + 1) W) :
    S.Definable ((k + 2) + (k + 1)) (RightBad W) := by
  have h1 : S.Definable ((k + 2) + (k + 1))
      {x : Space ((k + 2) + (k + 1)) | init (fst (m := k + 2) (n := k + 1) x) ∈ W} := by
    have h := definable_coordMap_preimage S
      (fun i : Fin (k + 1) => (⟨i.val, by omega⟩ : Fin ((k + 2) + (k + 1)))) hW
    convert h using 2
    ext x
    show init (fst (m := k + 2) (n := k + 1) x) ∈ W ↔
      coordMap (fun i : Fin (k + 1) => (⟨i.val, by omega⟩ : Fin ((k + 2) + (k + 1)))) x ∈ W
    have hxx : init (fst (m := k + 2) (n := k + 1) x)
        = coordMap (fun i : Fin (k + 1) => (⟨i.val, by omega⟩ : Fin ((k + 2) + (k + 1)))) x := by
      funext i
      exact congrArg x (Fin.ext rfl)
    rw [hxx]
  have h2 : S.Definable ((k + 2) + (k + 1))
      {x : Space ((k + 2) + (k + 1)) | snd (m := k + 2) (n := k + 1) x ∈ W} := by
    have h := definable_coordMap_preimage S
      (fun j : Fin (k + 1) => (⟨k + 2 + j.val, by omega⟩ : Fin ((k + 2) + (k + 1)))) hW
    convert h using 2
    ext x
    show snd (m := k + 2) (n := k + 1) x ∈ W ↔
      coordMap (fun j : Fin (k + 1) => (⟨k + 2 + j.val, by omega⟩ : Fin ((k + 2) + (k + 1)))) x ∈ W
    have hxx : snd (m := k + 2) (n := k + 1) x
        = coordMap (fun j : Fin (k + 1) => (⟨k + 2 + j.val, by omega⟩ : Fin ((k + 2) + (k + 1)))) x := by
      funext j
      exact congrArg x (Fin.ext rfl)
    rw [hxx]
  have h4 : S.Definable ((k + 2) + (k + 1))
      {x : Space ((k + 2) + (k + 1)) | lastCoord (init (fst (m := k + 2) (n := k + 1) x))
        < lastCoord (snd (m := k + 2) (n := k + 1) x)} := by
    have h := definable_coordLt S (i := (⟨k, by omega⟩ : Fin ((k + 2) + (k + 1))))
      (j := (⟨k + 2 + k, by omega⟩ : Fin ((k + 2) + (k + 1))))
    convert h using 2
    funext x
    rfl
  have h5 : S.Definable ((k + 2) + (k + 1))
      {x : Space ((k + 2) + (k + 1)) | lastCoord (snd (m := k + 2) (n := k + 1) x)
        < lastCoord (fst (m := k + 2) (n := k + 1) x)} := by
    have h := definable_coordLt S (i := (⟨k + 2 + k, by omega⟩ : Fin ((k + 2) + (k + 1))))
      (j := (⟨k + 1, by omega⟩ : Fin ((k + 2) + (k + 1))))
    convert h using 2
    funext x
    rfl
  have hAll : S.Definable ((k + 2) + (k + 1))
      ({x : Space ((k + 2) + (k + 1)) | init (fst (m := k + 2) (n := k + 1) x) ∈ W} ∩
       {x : Space ((k + 2) + (k + 1)) | snd (m := k + 2) (n := k + 1) x ∈ W} ∩
       SameBase k ∩
       {x : Space ((k + 2) + (k + 1)) | lastCoord (init (fst (m := k + 2) (n := k + 1) x))
          < lastCoord (snd (m := k + 2) (n := k + 1) x)} ∩
       {x : Space ((k + 2) + (k + 1)) | lastCoord (snd (m := k + 2) (n := k + 1) x)
          < lastCoord (fst (m := k + 2) (n := k + 1) x)}) :=
    lemma_3_1_i_proof S
      (lemma_3_1_i_proof S (lemma_3_1_i_proof S (lemma_3_1_i_proof S h1 h2) (definable_sameBase S)) h4) h5
  have hEq : ({x : Space ((k + 2) + (k + 1)) | init (fst (m := k + 2) (n := k + 1) x) ∈ W} ∩
       {x : Space ((k + 2) + (k + 1)) | snd (m := k + 2) (n := k + 1) x ∈ W} ∩
       SameBase k ∩
       {x : Space ((k + 2) + (k + 1)) | lastCoord (init (fst (m := k + 2) (n := k + 1) x))
          < lastCoord (snd (m := k + 2) (n := k + 1) x)} ∩
       {x : Space ((k + 2) + (k + 1)) | lastCoord (snd (m := k + 2) (n := k + 1) x)
          < lastCoord (fst (m := k + 2) (n := k + 1) x)}) = RightBad W := by
    ext x
    simp only [RightBad, mem_ofPred_eq, mem_inter_iff]
    tauto
  rw [hEq] at hAll
  exact hAll

/-- `{w : Space (k+2) | lastCoord (init w) < lastCoord w}`: the second component is larger. -/
theorem definable_lastInit_lt_last {k : ℕ} :
    S.Definable (k + 2) {w : Space (k + 2) | lastCoord (init w) < lastCoord w} := by
  have h := definable_coordLt S (i := (⟨k, by omega⟩ : Fin (k + 2)))
    (j := (⟨k + 1, by omega⟩ : Fin (k + 2)))
  convert h using 2
  funext x
  rfl

/-- `{w : Space (k+2) | lastCoord w < lastCoord (init w)}`: the second component is smaller. -/
theorem definable_last_lt_lastInit {k : ℕ} :
    S.Definable (k + 2) {w : Space (k + 2) | lastCoord w < lastCoord (init w)} := by
  have h := definable_coordLt S (i := (⟨k + 1, by omega⟩ : Fin (k + 2)))
    (j := (⟨k, by omega⟩ : Fin (k + 2)))
  convert h using 2
  funext x
  rfl

theorem definable_leftBad {k : ℕ} {W : Set (Space (k + 1))} (hW : S.Definable (k + 1) W) :
    S.Definable ((k + 2) + (k + 1)) (LeftBad W) := by
  have h1 : S.Definable ((k + 2) + (k + 1))
      {x : Space ((k + 2) + (k + 1)) | init (fst (m := k + 2) (n := k + 1) x) ∈ W} := by
    have h := definable_coordMap_preimage S
      (fun i : Fin (k + 1) => (⟨i.val, by omega⟩ : Fin ((k + 2) + (k + 1)))) hW
    convert h using 2
    ext x
    show init (fst (m := k + 2) (n := k + 1) x) ∈ W ↔
      coordMap (fun i : Fin (k + 1) => (⟨i.val, by omega⟩ : Fin ((k + 2) + (k + 1)))) x ∈ W
    have hxx : init (fst (m := k + 2) (n := k + 1) x)
        = coordMap (fun i : Fin (k + 1) => (⟨i.val, by omega⟩ : Fin ((k + 2) + (k + 1)))) x := by
      funext i
      exact congrArg x (Fin.ext rfl)
    rw [hxx]
  have h2 : S.Definable ((k + 2) + (k + 1))
      {x : Space ((k + 2) + (k + 1)) | snd (m := k + 2) (n := k + 1) x ∈ W} := by
    have h := definable_coordMap_preimage S
      (fun j : Fin (k + 1) => (⟨k + 2 + j.val, by omega⟩ : Fin ((k + 2) + (k + 1)))) hW
    convert h using 2
    ext x
    show snd (m := k + 2) (n := k + 1) x ∈ W ↔
      coordMap (fun j : Fin (k + 1) => (⟨k + 2 + j.val, by omega⟩ : Fin ((k + 2) + (k + 1)))) x ∈ W
    have hxx : snd (m := k + 2) (n := k + 1) x
        = coordMap (fun j : Fin (k + 1) => (⟨k + 2 + j.val, by omega⟩ : Fin ((k + 2) + (k + 1)))) x := by
      funext j
      exact congrArg x (Fin.ext rfl)
    rw [hxx]
  have h4 : S.Definable ((k + 2) + (k + 1))
      {x : Space ((k + 2) + (k + 1)) | lastCoord (snd (m := k + 2) (n := k + 1) x)
        < lastCoord (init (fst (m := k + 2) (n := k + 1) x))} := by
    have h := definable_coordLt S (i := (⟨k + 2 + k, by omega⟩ : Fin ((k + 2) + (k + 1))))
      (j := (⟨k, by omega⟩ : Fin ((k + 2) + (k + 1))))
    convert h using 2
    funext x
    rfl
  have h5 : S.Definable ((k + 2) + (k + 1))
      {x : Space ((k + 2) + (k + 1)) | lastCoord (fst (m := k + 2) (n := k + 1) x)
        < lastCoord (snd (m := k + 2) (n := k + 1) x)} := by
    have h := definable_coordLt S (i := (⟨k + 1, by omega⟩ : Fin ((k + 2) + (k + 1))))
      (j := (⟨k + 2 + k, by omega⟩ : Fin ((k + 2) + (k + 1))))
    convert h using 2
    funext x
    rfl
  have hAll : S.Definable ((k + 2) + (k + 1))
      ({x : Space ((k + 2) + (k + 1)) | init (fst (m := k + 2) (n := k + 1) x) ∈ W} ∩
       {x : Space ((k + 2) + (k + 1)) | snd (m := k + 2) (n := k + 1) x ∈ W} ∩
       SameBase k ∩
       {x : Space ((k + 2) + (k + 1)) | lastCoord (snd (m := k + 2) (n := k + 1) x)
          < lastCoord (init (fst (m := k + 2) (n := k + 1) x))} ∩
       {x : Space ((k + 2) + (k + 1)) | lastCoord (fst (m := k + 2) (n := k + 1) x)
          < lastCoord (snd (m := k + 2) (n := k + 1) x)}) :=
    lemma_3_1_i_proof S
      (lemma_3_1_i_proof S (lemma_3_1_i_proof S (lemma_3_1_i_proof S h1 h2) (definable_sameBase S)) h4) h5
  have hEq : ({x : Space ((k + 2) + (k + 1)) | init (fst (m := k + 2) (n := k + 1) x) ∈ W} ∩
       {x : Space ((k + 2) + (k + 1)) | snd (m := k + 2) (n := k + 1) x ∈ W} ∩
       SameBase k ∩
       {x : Space ((k + 2) + (k + 1)) | lastCoord (snd (m := k + 2) (n := k + 1) x)
          < lastCoord (init (fst (m := k + 2) (n := k + 1) x))} ∩
       {x : Space ((k + 2) + (k + 1)) | lastCoord (fst (m := k + 2) (n := k + 1) x)
          < lastCoord (snd (m := k + 2) (n := k + 1) x)}) = LeftBad W := by
    ext x
    simp only [LeftBad, mem_ofPred_eq, mem_inter_iff]
    tauto
  rw [hEq] at hAll
  exact hAll

/-! ## The gap sets -/

/-- The projection of `RightBad W` to `(p, v)`: there is a fibre-mate of `p` strictly between
`p` and `v`. -/
def RightProj {k : ℕ} (W : Set (Space (k + 1))) : Set (Space (k + 2)) :=
  {w | ∃ q : Space (k + 1), pair w q ∈ RightBad W}

/-- The projection of `LeftBad W` to `(p, u)`. -/
def LeftProj {k : ℕ} (W : Set (Space (k + 1))) : Set (Space (k + 2)) :=
  {w | ∃ q : Space (k + 1), pair w q ∈ LeftBad W}

/-- `(p, v)` is a *right gap* for `p`: `v` lies above `p` and no point of the fibre of `p` lies
strictly between `p` and `v`. -/
def RightGood {k : ℕ} (W : Set (Space (k + 1))) : Set (Space (k + 2)) :=
  {w | lastCoord (init w) < lastCoord w ∧ w ∉ RightProj W}

/-- `(p, u)` is a *left gap* for `p`. -/
def LeftGood {k : ℕ} (W : Set (Space (k + 1))) : Set (Space (k + 2)) :=
  {w | lastCoord w < lastCoord (init w) ∧ w ∉ LeftProj W}

/-- `p` has a right gap: `p` is not approached from the right inside its fibre. -/
def RightGap {k : ℕ} (W : Set (Space (k + 1))) : Set (Space (k + 1)) :=
  {p | ∃ v : ℝ, snocPt p v ∈ RightGood W}

/-- `p` has a left gap: `p` is not approached from the left inside its fibre. -/
def LeftGap {k : ℕ} (W : Set (Space (k + 1))) : Set (Space (k + 1)) :=
  {p | ∃ u : ℝ, snocPt p u ∈ LeftGood W}

theorem definable_rightGap {k : ℕ} {W : Set (Space (k + 1))} (hW : S.Definable (k + 1) W) :
    S.Definable (k + 1) (RightGap W) := by
  have hp : S.Definable (k + 2) (RightProj W) := definable_projLast S (k + 1) (definable_rightBad S hW)
  have hc : S.Definable (k + 2) (RightProj W)ᶜ := S.definable_compl (k + 2) hp
  have hg : S.Definable (k + 2) (RightGood W) :=
    lemma_3_1_i_proof S (definable_lastInit_lt_last S) (by simpa [RightGood] using hc)
  exact S.definable_proj (k + 1) (by simpa [RightGap] using hg)

theorem definable_leftGap {k : ℕ} {W : Set (Space (k + 1))} (hW : S.Definable (k + 1) W) :
    S.Definable (k + 1) (LeftGap W) := by
  have hp : S.Definable (k + 2) (LeftProj W) := definable_projLast S (k + 1) (definable_leftBad S hW)
  have hc : S.Definable (k + 2) (LeftProj W)ᶜ := S.definable_compl (k + 2) hp
  have hg : S.Definable (k + 2) (LeftGood W) :=
    lemma_3_1_i_proof S (definable_last_lt_lastInit S) (by simpa [LeftGood] using hc)
  exact S.definable_proj (k + 1) (by simpa [LeftGap] using hg)

/-! ## The isolated-point and accumulation-point sets -/

/-- The set of isolated points of the fibres. -/
def IsoSet {k : ℕ} (W : Set (Space (k + 1))) : Set (Space (k + 1)) :=
  W ∩ RightGap W ∩ LeftGap W

/-- The set of points of `W` that are limit points of their own fibre. -/
def AccSet {k : ℕ} (W : Set (Space (k + 1))) : Set (Space (k + 1)) :=
  W ∩ (RightGap W ∩ LeftGap W)ᶜ

theorem definable_isoSet {k : ℕ} {W : Set (Space (k + 1))} (hW : S.Definable (k + 1) W) :
    S.Definable (k + 1) (IsoSet W) :=
  lemma_3_1_i_proof S (lemma_3_1_i_proof S hW (definable_rightGap S hW)) (definable_leftGap S hW)

theorem definable_accSet {k : ℕ} {W : Set (Space (k + 1))} (hW : S.Definable (k + 1) W) :
    S.Definable (k + 1) (AccSet W) :=
  lemma_3_1_i_proof S hW (S.definable_compl (k + 1)
    (lemma_3_1_i_proof S (definable_rightGap S hW) (definable_leftGap S hW)))

/-! ## Semantic characterisation of the three conditions -/

/-- `SameBase` is equality of the initial coordinates of the two fibre points. -/
theorem mem_sameBase {k : ℕ} {x : Space ((k + 2) + (k + 1))} :
    x ∈ SameBase k ↔
      init (init (fst (m := k + 2) (n := k + 1) x)) = init (snd (m := k + 2) (n := k + 1) x) := by
  have key : ∀ i : Fin k,
      (init (init (fst (m := k + 2) (n := k + 1) x))) i = x (baseF i) ∧
      (init (snd (m := k + 2) (n := k + 1) x)) i = x (baseG i) := by
    intro i
    constructor
    · simp only [init, fst, baseF]
      exact congrArg x (Fin.ext rfl)
    · simp only [init, snd, baseG]
      exact congrArg x (Fin.ext rfl)
  simp only [SameBase, mem_iInter, Finset.mem_univ, true_implies, mem_ofPred_eq, funext_iff]
  constructor
  · intro h i
    rw [(key i).1, (key i).2]
    exact h i
  · intro h i
    rw [← (key i).1, ← (key i).2]
    exact h i

/-- Membership in `RightBad`, read semantically. -/
theorem mem_rightBad {k : ℕ} {W : Set (Space (k + 1))} {p : Space (k + 1)} {v : ℝ}
    {q : Space (k + 1)} :
    pair (snocPt p v) q ∈ RightBad W ↔
      (p ∈ W ∧ q ∈ W ∧ init q = init p ∧ lastCoord p < lastCoord q ∧ lastCoord q < v) := by
  constructor
  · intro h
    have h' := h
    simp only [RightBad, mem_ofPred_eq, fst_pair, snd_pair, init_snocPt,
      lastCoord_snocPt] at h'
    obtain ⟨h1, h2, h3, h4, h5⟩ := h'
    have h3' := (mem_sameBase (k := k) (x := pair (snocPt p v) q)).mp h3
    simp only [fst_pair, snd_pair, init_snocPt] at h3'
    exact ⟨h1, h2, h3'.symm, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have h3' : init (init (fst (m := k + 2) (n := k + 1) (pair (snocPt p v) q)))
        = init (snd (m := k + 2) (n := k + 1) (pair (snocPt p v) q)) := by
      simp only [fst_pair, snd_pair, init_snocPt]
      exact h3.symm
    simp only [RightBad, mem_ofPred_eq, fst_pair, snd_pair, init_snocPt, lastCoord_snocPt]
    exact ⟨h1, h2, mem_sameBase.mpr h3', h4, h5⟩

/-- Membership in `LeftBad`, read semantically. -/
theorem mem_leftBad {k : ℕ} {W : Set (Space (k + 1))} {p : Space (k + 1)} {u : ℝ}
    {q : Space (k + 1)} :
    pair (snocPt p u) q ∈ LeftBad W ↔
      (p ∈ W ∧ q ∈ W ∧ init q = init p ∧ u < lastCoord q ∧ lastCoord q < lastCoord p) := by
  constructor
  · intro h
    have h' := h
    simp only [LeftBad, mem_ofPred_eq, fst_pair, snd_pair, init_snocPt,
      lastCoord_snocPt] at h'
    obtain ⟨h1, h2, h3, h4, h5⟩ := h'
    have h3' := (mem_sameBase (k := k) (x := pair (snocPt p u) q)).mp h3
    simp only [fst_pair, snd_pair, init_snocPt] at h3'
    exact ⟨h1, h2, h3'.symm, h5, h4⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have h3' : init (init (fst (m := k + 2) (n := k + 1) (pair (snocPt p u) q)))
        = init (snd (m := k + 2) (n := k + 1) (pair (snocPt p u) q)) := by
      simp only [fst_pair, snd_pair, init_snocPt]
      exact h3.symm
    simp only [LeftBad, mem_ofPred_eq, fst_pair, snd_pair, init_snocPt, lastCoord_snocPt]
    exact ⟨h1, h2, mem_sameBase.mpr h3', h5, h4⟩

/-- A point of `W` has a right gap in its fibre iff above it, and below some level `v`, there is
no other point of the fibre. -/
theorem mem_rightGap {k : ℕ} {W : Set (Space (k + 1))} {p : Space (k + 1)} (hp : p ∈ W) :
    p ∈ RightGap W ↔ ∃ v : ℝ, lastCoord p < v ∧
      ∀ q : Space (k + 1), q ∈ W → init q = init p →
        ¬ (lastCoord p < lastCoord q ∧ lastCoord q < v) := by
  have key : ∀ (v : ℝ) (q : Space (k + 1)), pair (snocPt p v) q ∈ RightBad W ↔
      (p ∈ W ∧ q ∈ W ∧ init q = init p ∧ lastCoord p < lastCoord q ∧ lastCoord q < v) :=
    fun v q => mem_rightBad
  rw [RightGap, RightGood, RightProj]
  simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, not_exists, init_snocPt,
    lastCoord_snocPt]
  constructor
  · rintro ⟨v, hv, hno⟩
    exact ⟨v, hv, fun q hq hb hlt => hno q ((key v q).mpr ⟨hp, hq, hb, hlt.1, hlt.2⟩)⟩
  · rintro ⟨v, hv, hno⟩
    refine ⟨v, hv, fun q hq => ?_⟩
    obtain ⟨-, hqW, hb, h1, h2⟩ := (key v q).mp hq
    exact hno q hqW hb ⟨h1, h2⟩

/-- A point of `W` has a left gap in its fibre iff below it, and above some level `u`, there is
no other point of the fibre. -/
theorem mem_leftGap {k : ℕ} {W : Set (Space (k + 1))} {p : Space (k + 1)} (hp : p ∈ W) :
    p ∈ LeftGap W ↔ ∃ u : ℝ, u < lastCoord p ∧
      ∀ q : Space (k + 1), q ∈ W → init q = init p →
        ¬ (u < lastCoord q ∧ lastCoord q < lastCoord p) := by
  have key : ∀ (u : ℝ) (q : Space (k + 1)), pair (snocPt p u) q ∈ LeftBad W ↔
      (p ∈ W ∧ q ∈ W ∧ init q = init p ∧ u < lastCoord q ∧ lastCoord q < lastCoord p) :=
    fun u q => mem_leftBad
  rw [LeftGap, LeftGood, LeftProj]
  simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, not_exists, init_snocPt,
    lastCoord_snocPt]
  constructor
  · rintro ⟨u, hu, hno⟩
    exact ⟨u, hu, fun q hq hb hlt => hno q ((key u q).mpr ⟨hp, hq, hb, hlt.1, hlt.2⟩)⟩
  · rintro ⟨u, hu, hno⟩
    refine ⟨u, hu, fun q hq => ?_⟩
    obtain ⟨-, hqW, hb, h1, h2⟩ := (key u q).mp hq
    exact hno q hqW hb ⟨h1, h2⟩

/-! ## The decomposition `W = IsoSet W ∪ AccSet W` -/

/-- A point is isolated in its fibre iff it lies in the fibre and has a left and a right gap. -/
theorem mem_isoSet {k : ℕ} {W : Set (Space (k + 1))} {p : Space (k + 1)} :
    p ∈ IsoSet W ↔ p ∈ W ∧ (∃ v : ℝ, lastCoord p < v ∧
        ∀ q : Space (k + 1), q ∈ W → init q = init p →
          ¬ (lastCoord p < lastCoord q ∧ lastCoord q < v)) ∧
      (∃ u : ℝ, u < lastCoord p ∧
        ∀ q : Space (k + 1), q ∈ W → init q = init p →
          ¬ (u < lastCoord q ∧ lastCoord q < lastCoord p)) := by
  constructor
  · rintro ⟨⟨hp, hr⟩, hl⟩
    exact ⟨hp, (mem_rightGap hp).mp hr, (mem_leftGap hp).mp hl⟩
  · rintro ⟨hp, hr, hl⟩
    exact ⟨⟨hp, (mem_rightGap hp).mpr hr⟩, (mem_leftGap hp).mpr hl⟩

/-- A point of the fibre is a limit point of its fibre iff it lies in the fibre and fails to be
isolated. -/
theorem mem_accSet {k : ℕ} {W : Set (Space (k + 1))} {p : Space (k + 1)} :
    p ∈ AccSet W ↔ p ∈ W ∧ ¬ (p ∈ RightGap W ∧ p ∈ LeftGap W) := by
  simp only [AccSet, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, not_and]

/-- The isolated and the accumulation points partition the family. -/
theorem isoSet_union_accSet {k : ℕ} (W : Set (Space (k + 1))) :
    IsoSet W ∪ AccSet W = W := by
  ext p
  simp only [IsoSet, AccSet, mem_union, mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
  tauto

/-- The isolated and the accumulation points are disjoint. -/
theorem isoSet_disjoint_accSet {k : ℕ} (W : Set (Space (k + 1))) :
    Disjoint (IsoSet W) (AccSet W) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  ext p
  simp only [IsoSet, AccSet, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false,
    not_and, not_not]
  tauto


/-! ## Transport between `Space 1` and `ℝ` -/

/-- Points of `Space 1` are determined by their only coordinate. -/
theorem space1_ext {x : Space 1} : x = (fun _ : Fin 1 => x 0) := by
  funext i
  congr 1
  exact Fin.ext (by omega)

/-- `snocPt a t` is the pair of `a` with the one-point tuple `t`. -/
theorem snocPt_eq_pair_one {k : ℕ} (a : Space k) (t : ℝ) :
    snocPt a t = pair a (fun _ : Fin 1 => t) := by
  funext i
  refine Fin.addCases (m := k) (fun l => ?_) (fun r => ?_) i
  · rw [pair, Fin.append_left]
    simp only [snocPt, Fin.val_castAdd]
    rw [dite_eq_left l.isLt]
  · rw [pair, Fin.append_right]
    have hr : r = 0 := Fin.ext (by omega)
    subst hr
    show snocPt a t (Fin.natAdd k 0) = t
    simp only [snocPt, Fin.val_natAdd, Fin.val_zero, Nat.add_zero]
    split_ifs with h
    · exact absurd h (lt_irrefl k)
    · rfl

/-- `pair a x` for `x : Space 1` is `snocPt a (x 0)`. -/
theorem pair_space1 {k : ℕ} (a : Space k) (x : Space 1) :
    pair a x = snocPt a (x 0) := by
  rw [space1_ext (x := x)]
  exact (snocPt_eq_pair_one a (x 0)).symm

/-- The set of isolated points of the fibre of `W` at `a`, as a subset of `Space 1`. -/
theorem fiber_isoSet_eq {k : ℕ} {W : Set (Space (k + 1))} (a : Space k) :
    fiber (IsoSet W) a = {x : Space 1 | x 0 ∈ {t : ℝ | snocPt a t ∈ IsoSet W}} := by
  ext x
  simp only [mem_fiber, mem_ofPred_eq, pair_space1]

/-- **In every fibre of a definable family the isolated points are finite.** -/
theorem finite_isoReal {k : ℕ} {W : Set (Space (k + 1))} (hW : S.Definable (k + 1) W)
    (a : Space k) : {t : ℝ | snocPt a t ∈ IsoSet W}.Finite := by
  set A : Set ℝ := {t | snocPt a t ∈ IsoSet W} with hA
  have hdef : S.Definable 1 {x : Space 1 | x 0 ∈ A} := by
    have h := lemma_3_1_vi_proof S (definable_isoSet S hW) a
    rw [fiber_isoSet_eq] at h
    exact h
  obtain ⟨h, I, hI, hEq⟩ := S.ominimal _ hdef
  have hmemA : ∀ t : ℝ, t ∈ A ↔ t ∈ ⋃ k, I k := by
    intro t
    rw [← hEq]
    rfl
  have hsub : ∀ k, (I k).Subsingleton := by
    intro k x hx y hy
    by_contra hne
    have hxA : x ∈ A := (hmemA x).mpr (mem_iUnion.mpr ⟨k, hx⟩)
    have hyA : y ∈ A := (hmemA y).mpr (mem_iUnion.mpr ⟨k, hy⟩)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hiso : snocPt a x ∈ IsoSet W := hxA
      obtain ⟨-, hr, -⟩ := (mem_isoSet (W := W) (p := snocPt a x)).mp hiso
      obtain ⟨v, hv, hno⟩ := hr
      have hxv : x < v := by simpa only [lastCoord_snocPt] using hv
      have hxmin : x < min y v := lt_min hlt hxv
      set z : ℝ := (x + min y v) / 2 with hzdef
      have hxz : x < z := by simp only [hzdef]; linarith
      have hzmin : z < min y v := by simp only [hzdef]; linarith
      have hzy : z < y := lt_of_lt_of_le hzmin (min_le_left y v)
      have hzv : z < v := lt_of_lt_of_le hzmin (min_le_right y v)
      have hzI : z ∈ I k := (hI k).out hx hy ⟨le_of_lt hxz, le_of_lt hzy⟩
      have hzA : z ∈ A := (hmemA z).mpr (mem_iUnion.mpr ⟨k, hzI⟩)
      have hzW : snocPt a z ∈ W := ((mem_isoSet (W := W) (p := snocPt a z)).mp hzA).1
      exact hno (snocPt a z) hzW (by simp only [init_snocPt])
        ⟨by simpa only [lastCoord_snocPt] using hxz,
         by simpa only [lastCoord_snocPt] using hzv⟩
    · have hiso : snocPt a y ∈ IsoSet W := hyA
      obtain ⟨-, hr, -⟩ := (mem_isoSet (W := W) (p := snocPt a y)).mp hiso
      obtain ⟨v, hv, hno⟩ := hr
      have hyv : y < v := by simpa only [lastCoord_snocPt] using hv
      have hymin : y < min x v := lt_min hlt hyv
      set z : ℝ := (y + min x v) / 2 with hzdef
      have hyz : y < z := by simp only [hzdef]; linarith
      have hzmin : z < min x v := by simp only [hzdef]; linarith
      have hzx : z < x := lt_of_lt_of_le hzmin (min_le_left x v)
      have hzv : z < v := lt_of_lt_of_le hzmin (min_le_right x v)
      have hzI : z ∈ I k := (hI k).out hy hx ⟨le_of_lt hyz, le_of_lt hzx⟩
      have hzA : z ∈ A := (hmemA z).mpr (mem_iUnion.mpr ⟨k, hzI⟩)
      have hzW : snocPt a z ∈ W := ((mem_isoSet (W := W) (p := snocPt a z)).mp hzA).1
      exact hno (snocPt a z) hzW (by simp only [init_snocPt])
        ⟨by simpa only [lastCoord_snocPt] using hyz,
         by simpa only [lastCoord_snocPt] using hzv⟩
  have hcover : A = ⋃ k, I k := by
    rw [hA]
    exact hEq
  rw [hcover]
  exact Set.finite_iUnion fun k => (hsub k).finite


/-! ## Isolated points of a subset of the line, and the component count -/

/-- `t` is an isolated point of `S ⊆ ℝ`. -/
def IsolPt (S : Set ℝ) (t : ℝ) : Prop :=
  t ∈ S ∧ ∃ u v : ℝ, u < t ∧ t < v ∧ ∀ y ∈ S, u < y → y < v → y = t

/-- The set of isolated points of `S ⊆ ℝ`. -/
def IsoS (S : Set ℝ) : Set ℝ := {t | IsolPt S t}

/-- The derived part of `S ⊆ ℝ`: its non-isolated points. -/
def AccS (S : Set ℝ) : Set ℝ := S \ IsoS S

theorem isoS_subset {S : Set ℝ} : IsoS S ⊆ S := fun t ht => ht.1

theorem accS_subset {S : Set ℝ} : AccS S ⊆ S := fun t ht => ht.1

theorem mem_accS {S : Set ℝ} {t : ℝ} : t ∈ AccS S ↔ t ∈ S ∧ ¬ IsolPt S t := by
  simp only [AccS, IsoS, mem_diff, mem_setOf_eq]

/-- The underlying subset of `ℝ` of a connected component of `↥S`. -/
def compVal (S : Set ℝ) (C : ConnectedComponents ↥S) : Set ℝ :=
  (fun q : ↥S => (q : ℝ)) '' ((↑) ⁻¹' ({C} : Set (ConnectedComponents ↥S)))

theorem mem_compVal {S : Set ℝ} {C : ConnectedComponents ↥S} {t : ℝ} :
    t ∈ compVal S C ↔ ∃ q : ↥S, (q : ℝ) = t ∧ (↑q : ConnectedComponents ↥S) = C := by
  simp only [compVal, mem_image, mem_preimage, mem_singleton_iff]
  constructor
  · rintro ⟨q, hq, rfl⟩; exact ⟨q, rfl, hq⟩
  · rintro ⟨q, rfl, hq⟩; exact ⟨q, hq, rfl⟩

theorem compVal_nonempty (S : Set ℝ) (C : ConnectedComponents ↥S) : (compVal S C).Nonempty := by
  obtain ⟨q, hq⟩ := ConnectedComponents.surjective_coe C
  exact ⟨(q : ℝ), q, by simpa using hq, rfl⟩

theorem compVal_subset (S : Set ℝ) (C : ConnectedComponents ↥S) : compVal S C ⊆ S := by
  rintro t ⟨q, -, rfl⟩
  exact q.2

theorem compVal_preconnected (S : Set ℝ) (C : ConnectedComponents ↥S) :
    IsPreconnected (compVal S C) := by
  obtain ⟨q, hq⟩ := ConnectedComponents.surjective_coe C
  have hpre : ((↑) ⁻¹' ({C} : Set (ConnectedComponents ↥S))) = connectedComponent q := by
    rw [← hq]; exact connectedComponents_preimage_singleton
  rw [compVal, hpre]
  exact isPreconnected_connectedComponent.image (fun q : ↥S => (q : ℝ))
    continuous_subtype_val.continuousOn

theorem compVal_ordConnected (S : Set ℝ) (C : ConnectedComponents ↥S) :
    (compVal S C).OrdConnected :=
  (compVal_preconnected S C).ordConnected

/-- A component whose points are all isolated in `S` is a single isolated point. -/
theorem compVal_iso_of_mem_iso {S : Set ℝ} {C : ConnectedComponents ↥S} {t : ℝ}
    (htC : t ∈ compVal S C) (ht : t ∈ IsoS S) : compVal S C = {t} := by
  obtain ⟨-, u, v, hut, htv, hgap⟩ := ht
  have hval := compVal_ordConnected S C
  ext y
  constructor
  · intro hy
    rw [mem_singleton_iff]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · -- `y < t`
      have hmax : max u y < t := max_lt hut hlt
      set z : ℝ := (max u y + t) / 2 with hzdef
      have hyz : y < z := by
        have h1 : y ≤ max u y := le_max_right u y
        simp only [hzdef]; linarith
      have hzt : z < t := by simp only [hzdef]; linarith
      have hzI : z ∈ compVal S C := hval.out hy htC ⟨le_of_lt hyz, le_of_lt hzt⟩
      have hzu : u < z := by
        have h1 : u ≤ max u y := le_max_left u y
        simp only [hzdef]; linarith
      have hzS : z ∈ S := compVal_subset S C hzI
      have hzeq : z = t := hgap z hzS hzu (by linarith)
      linarith
    · -- `t < y`
      have hmin : t < min v y := lt_min htv hlt
      set z : ℝ := (t + min v y) / 2 with hzdef
      have htz : t < z := by simp only [hzdef]; linarith
      have hzy : z < y := by
        have h1 : min v y ≤ y := min_le_right v y
        simp only [hzdef]; linarith
      have hzI : z ∈ compVal S C := hval.out htC hy ⟨le_of_lt htz, le_of_lt hzy⟩
      have hzv : z < v := by
        have h1 : min v y ≤ v := min_le_left v y
        simp only [hzdef]; linarith
      have hzu : u < z := by linarith
      have hzS : z ∈ S := compVal_subset S C hzI
      have hzeq : z = t := hgap z hzS hzu hzv
      linarith
  · intro hy
    rw [mem_singleton_iff] at hy
    subst hy
    exact htC

/-- If a component contains no isolated point of `S`, then its points are all non-isolated. -/
theorem compVal_subset_accS {S : Set ℝ} {C : ConnectedComponents ↥S}
    (h : ∀ t : ℝ, t ∈ compVal S C → t ∉ IsoS S) : compVal S C ⊆ AccS S := by
  intro t ht
  rw [mem_accS]
  exact ⟨compVal_subset S C ht, fun hiso => h t ht hiso⟩


/-! ## The clopen partition of `↥S` by isolated and non-isolated points -/

theorem isoS_union_accS (S : Set ℝ) : IsoS S ∪ AccS S = S := by
  ext t
  constructor
  · rintro (h | h)
    · exact h.1
    · exact h.1
  · intro h
    by_cases h' : IsolPt S t
    · exact Or.inl h'
    · exact Or.inr ⟨h, h'⟩

theorem disjoint_isoS_accS (S : Set ℝ) : Disjoint (IsoS S) (AccS S) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  ext t
  simp only [IsoS, AccS, mem_inter_iff, mem_diff, mem_setOf_eq, mem_empty_iff_false, iff_false,
    not_and]
  tauto

/-- The isolated points of `S`, viewed inside the space `↥S`. -/
def UIso (S : Set ℝ) : Set ↥S := {q | (q : ℝ) ∈ IsoS S}

/-- The non-isolated points of `S`, viewed inside the space `↥S`. -/
def UAcc (S : Set ℝ) : Set ↥S := {q | (q : ℝ) ∈ AccS S}

theorem uiso_union_uacc (S : Set ℝ) : UIso S ∪ UAcc S = univ := by
  ext q
  simp only [UIso, UAcc, mem_union, mem_setOf_eq, mem_univ, iff_true]
  have h : (q : ℝ) ∈ IsoS S ∪ AccS S := by
    rw [isoS_union_accS]; exact q.2
  simpa only [mem_union] using h

theorem disjoint_uiso_uacc (S : Set ℝ) : Disjoint (UIso S) (UAcc S) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  ext q
  simp only [UIso, UAcc, mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
  intro h1 h2
  exact (Set.disjoint_left.mp (disjoint_isoS_accS S) h1) h2

/-- The isolated part of `↥S` is open in `↥S`. -/
theorem isOpen_uiso (S : Set ℝ) : IsOpen (UIso S) := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  obtain ⟨-, u, v, huq, hqv, hgap⟩ := hq
  have hopen : IsOpen (Subtype.val ⁻¹' (Set.Ioo u v) : Set ↥S) :=
    isOpen_Ioo.preimage (continuous_subtype_val : Continuous (fun q : ↥S => (q : ℝ)))
  refine Filter.mem_of_superset (hopen.mem_nhds (show (q : ℝ) ∈ Set.Ioo u v from ⟨huq, hqv⟩)) ?_
  intro r hr
  refine ⟨r.2, u, v, hr.1, hr.2, fun y hy h1 h2 => ?_⟩
  have hyq : y = (q : ℝ) := hgap y hy h1 h2
  have hrq : (r : ℝ) = (q : ℝ) := hgap r r.2 hr.1 hr.2
  rw [hyq, hrq]

/-- The isolated part of `↥S` is closed in `↥S`, since it is finite. -/
theorem isClosed_uiso (S : Set ℝ) (hfin : (IsoS S).Finite) : IsClosed (UIso S) := by
  have hf : (UIso S).Finite := by
    have hinj : InjOn (fun q : ↥S => (q : ℝ)) ((fun q : ↥S => (q : ℝ)) ⁻¹' IsoS S) :=
      fun a _ b _ h => Subtype.ext h
    exact hfin.preimage hinj
  exact hf.isClosed

theorem isClopen_uiso (S : Set ℝ) (hfin : (IsoS S).Finite) : IsClopen (UIso S) :=
  ⟨isClosed_uiso S hfin, isOpen_uiso S⟩

theorem isClopen_uacc (S : Set ℝ) (hfin : (IsoS S).Finite) : IsClopen (UAcc S) := by
  have h := isClopen_uiso S hfin
  rw [show UAcc S = (UIso S)ᶜ from by
    ext q
    simp only [UAcc, UIso, mem_setOf_eq, mem_compl_iff]
    constructor
    · intro h; exact fun h' => (Set.disjoint_left.mp (disjoint_isoS_accS S) h') h
    · intro h
      have hq : (q : ℝ) ∈ IsoS S ∪ AccS S := by
        rw [isoS_union_accS]; exact q.2
      rcases hq with h1 | h2
      · exact absurd h1 h
      · exact h2]
  exact h.compl

/-- The two-element clopen partition of `↥S`. -/
def Ufun (S : Set ℝ) : Bool → Set ↥S := fun b => if b then UIso S else UAcc S

theorem ufun_clopen (S : Set ℝ) (hfin : (IsoS S).Finite) : ∀ b, IsClopen (Ufun S b) := by
  intro b
  cases b
  · simpa [Ufun] using isClopen_uacc S hfin
  · simpa [Ufun] using isClopen_uiso S hfin

theorem ufun_disjoint (S : Set ℝ) : Pairwise (Function.onFun Disjoint (Ufun S)) := by
  intro b1 b2 hne
  cases b1 <;> cases b2
  · exact absurd rfl hne
  · simpa [Ufun, Function.onFun] using (disjoint_uiso_uacc S).symm
  · simpa [Ufun, Function.onFun] using disjoint_uiso_uacc S
  · exact absurd rfl hne

theorem ufun_union (S : Set ℝ) : ⋃ b, Ufun S b = univ := by
  ext q
  simp only [mem_iUnion, mem_univ, iff_true]
  by_cases h : q ∈ UIso S
  · exact ⟨true, by simpa [Ufun] using h⟩
  · have hq : (q : ℝ) ∈ IsoS S ∪ AccS S := by
      rw [isoS_union_accS]; exact q.2
    have h' : q ∈ UAcc S := by
      rcases hq with h1 | h2
      · exact absurd h1 h
      · exact h2
    exact ⟨false, by simpa [Ufun] using h'⟩

/-- `Σ b : Bool, f b` is the sum `f true ⊕ f false`. -/
def sigmaBoolEquiv (f : Bool → Type*) : (Σ b, f b) ≃ f true ⊕ f false where
  toFun x := match x with
    | ⟨true, y⟩ => Sum.inl y
    | ⟨false, y⟩ => Sum.inr y
  invFun x := match x with
    | Sum.inl y => ⟨true, y⟩
    | Sum.inr y => ⟨false, y⟩
  left_inv x := by rcases x with ⟨b, y⟩; cases b <;> rfl
  right_inv x := by rcases x with y | y <;> rfl

/-- The components of `↥S` split into the components of the isolated part and those of the
derived part. -/
noncomputable def connectedComponents_equiv_sum (S : Set ℝ) (hfin : (IsoS S).Finite) :
    ConnectedComponents ↥S ≃ ConnectedComponents ↥(UIso S) ⊕ ConnectedComponents ↥(UAcc S) :=
  (ConnectedComponents.equivOfIsClopen (U := Ufun S) (ufun_clopen S hfin) (ufun_disjoint S)
    (ufun_union S)).trans (sigmaBoolEquiv _)


theorem continuous_toAccS (S : Set ℝ) :
    Continuous (fun q : ↥(UAcc S) => (⟨q.1.1, q.2⟩ : ↥(AccS S))) :=
  Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) (fun q => q.2)

theorem continuous_ofAccS (S : Set ℝ) :
    Continuous (fun t : ↥(AccS S) => (⟨⟨t.1, accS_subset t.2⟩, t.2⟩ : ↥(UAcc S))) :=
  Continuous.subtype_mk
    (Continuous.subtype_mk continuous_subtype_val (fun t => accS_subset t.2)) (fun t => t.2)

/-- The components of the derived part do not depend on whether it is presented inside `↥S` or
inside `ℝ`. -/
noncomputable def uaccCompEquiv (S : Set ℝ) :
    ConnectedComponents ↥(UAcc S) ≃ ConnectedComponents ↥(AccS S) where
  toFun := Quotient.map (fun q : ↥(UAcc S) => (⟨q.1.1, q.2⟩ : ↥(AccS S))) (by
    intro a b hab
    show connectedComponent (⟨a.1.1, a.2⟩ : ↥(AccS S)) = connectedComponent ⟨b.1.1, b.2⟩
    have hab' : connectedComponent a = connectedComponent b := hab
    have hb : b ∈ connectedComponent a := by
      rw [hab']; exact mem_connectedComponent
    have himg : IsPreconnected ((fun q : ↥(UAcc S) =>
        (⟨q.1.1, q.2⟩ : ↥(AccS S))) '' connectedComponent a) :=
      isPreconnected_connectedComponent.image _ (continuous_toAccS S).continuousOn
    have ha' : (⟨a.1.1, a.2⟩ : ↥(AccS S)) ∈ (fun q : ↥(UAcc S) =>
        (⟨q.1.1, q.2⟩ : ↥(AccS S))) '' connectedComponent a :=
      ⟨a, mem_connectedComponent, rfl⟩
    have hb' : (⟨b.1.1, b.2⟩ : ↥(AccS S)) ∈ (fun q : ↥(UAcc S) =>
        (⟨q.1.1, q.2⟩ : ↥(AccS S))) '' connectedComponent a :=
      ⟨b, hb, rfl⟩
    have h1 : (↑(⟨b.1.1, b.2⟩ : ↥(AccS S)) : ConnectedComponents ↥(AccS S)) =
        ↑(⟨a.1.1, a.2⟩ : ↥(AccS S)) :=
      (ConnectedComponents.coe_eq_coe').mpr (himg.subset_connectedComponent ha' hb')
    exact ((ConnectedComponents.coe_eq_coe).mp h1).symm)
  invFun := Quotient.map (fun t : ↥(AccS S) => (⟨⟨t.1, accS_subset t.2⟩, t.2⟩ : ↥(UAcc S))) (by
    intro a b hab
    show connectedComponent (⟨⟨a.1, accS_subset a.2⟩, a.2⟩ : ↥(UAcc S)) =
      connectedComponent ⟨⟨b.1, accS_subset b.2⟩, b.2⟩
    have hab' : connectedComponent a = connectedComponent b := hab
    have hb : b ∈ connectedComponent a := by
      rw [hab']; exact mem_connectedComponent
    have himg : IsPreconnected ((fun t : ↥(AccS S) =>
        (⟨⟨t.1, accS_subset t.2⟩, t.2⟩ : ↥(UAcc S))) '' connectedComponent a) :=
      isPreconnected_connectedComponent.image _ (continuous_ofAccS S).continuousOn
    have ha' : (⟨⟨a.1, accS_subset a.2⟩, a.2⟩ : ↥(UAcc S)) ∈ (fun t : ↥(AccS S) =>
        (⟨⟨t.1, accS_subset t.2⟩, t.2⟩ : ↥(UAcc S))) '' connectedComponent a :=
      ⟨a, mem_connectedComponent, rfl⟩
    have hb' : (⟨⟨b.1, accS_subset b.2⟩, b.2⟩ : ↥(UAcc S)) ∈ (fun t : ↥(AccS S) =>
        (⟨⟨t.1, accS_subset t.2⟩, t.2⟩ : ↥(UAcc S))) '' connectedComponent a :=
      ⟨b, hb, rfl⟩
    have h1 : (↑(⟨⟨b.1, accS_subset b.2⟩, b.2⟩ : ↥(UAcc S)) : ConnectedComponents ↥(UAcc S)) =
        ↑(⟨⟨a.1, accS_subset a.2⟩, a.2⟩ : ↥(UAcc S)) :=
      (ConnectedComponents.coe_eq_coe').mpr (himg.subset_connectedComponent ha' hb')
    exact ((ConnectedComponents.coe_eq_coe).mp h1).symm)
  left_inv := by
    intro C
    induction C using Quotient.ind with
    | _ q => rfl
  right_inv := by
    intro D
    induction D using Quotient.ind with
    | _ t => rfl

/-- An equivalence between `↥(UIso S)` and `↥(IsoS S)`. -/
def uisoEquiv (S : Set ℝ) : ↥(UIso S) ≃ ↥(IsoS S) where
  toFun q := ⟨q.1.1, q.2⟩
  invFun t := ⟨⟨t.1, isoS_subset t.2⟩, t.2⟩
  left_inv q := by rfl
  right_inv t := by rfl

/-- Each component of the isolated part is a single point. -/
theorem connectedComponent_uiso_singleton {S : Set ℝ} (q : ↥(UIso S)) :
    connectedComponent q = {q} := by
  obtain ⟨-, u, v, hu, hv, hgap⟩ := q.2
  have hcont : Continuous (fun q : ↥(UIso S) => ((q : ↥S) : ℝ)) :=
    (continuous_subtype_val : Continuous (fun q : ↥S => (q : ℝ))).comp
      (continuous_subtype_val : Continuous (fun q : ↥(UIso S) => (q : ↥S)))
  have hopen : IsOpen ((fun q : ↥(UIso S) => ((q : ↥S) : ℝ)) ⁻¹' (Set.Ioo u v) :
      Set ↥(UIso S)) := isOpen_Ioo.preimage hcont
  have hq : ((q : ↥S) : ℝ) ∈ Set.Ioo u v := ⟨hu, hv⟩
  have hsingle : ({q} : Set ↥(UIso S)) = (fun q : ↥(UIso S) => ((q : ↥S) : ℝ)) ⁻¹' (Set.Ioo u v) := by
    ext r
    constructor
    · intro h
      rw [mem_singleton_iff] at h
      subst h
      exact hq
    · intro hr
      rw [mem_singleton_iff]
      have hrq : ((r : ↥S) : ℝ) = ((q : ↥S) : ℝ) := by
        have h1 := hgap r.1.1 r.1.2 hr.1 hr.2
        have h2 := hgap q.1.1 q.1.2 hq.1 hq.2
        rw [h1, h2]
      exact Subtype.ext (Subtype.ext hrq)
  have hcl : IsClopen ({q} : Set ↥(UIso S)) := by
    refine ⟨?_, ?_⟩
    · exact isClosed_singleton
    · rw [hsingle]; exact hopen
  exact le_antisymm (hcl.connectedComponent_subset (mem_singleton_iff.mpr rfl)) (singleton_subset_iff.mpr mem_connectedComponent)

/-- The components of the isolated part are its points. -/
noncomputable def uisoCompEquiv (S : Set ℝ) :
    ConnectedComponents ↥(UIso S) ≃ ↥(UIso S) where
  toFun C := Classical.choose (ConnectedComponents.surjective_coe C)
  invFun q := (↑q : ConnectedComponents ↥(UIso S))
  left_inv C := by
    show (↑(Classical.choose (ConnectedComponents.surjective_coe C)) :
      ConnectedComponents ↥(UIso S)) = C
    exact Classical.choose_spec (ConnectedComponents.surjective_coe C)
  right_inv q := by
    show Classical.choose (ConnectedComponents.surjective_coe (↑q : ConnectedComponents ↥(UIso S))) = q
    have h := Classical.choose_spec (ConnectedComponents.surjective_coe (↑q : ConnectedComponents ↥(UIso S)))
    have hmem : Classical.choose (ConnectedComponents.surjective_coe (↑q : ConnectedComponents ↥(UIso S)))
        ∈ connectedComponent q := (ConnectedComponents.coe_eq_coe').mp h
    rw [connectedComponent_uiso_singleton q, mem_singleton_iff] at hmem
    exact hmem

theorem card_subtype_of_finite {s : Set ℝ} (h : s.Finite) : ENat.card ↥s = (s.ncard : ℕ∞) := by
  haveI hf : Fintype ↥s := h.fintype
  rw [ENat.card_eq_coe_fintype_card, Set.fintypeCard_eq_ncard]

/-- **The component count splits.** For a set `S ⊆ ℝ` with finitely many isolated points, the
number of connected components of `S` is the number of isolated points plus the number of
connected components of the derived part. -/
theorem card_components_eq_add (S : Set ℝ) (hfin : (IsoS S).Finite) :
    ENat.card (ConnectedComponents ↥S) =
      (IsoS S).ncard + ENat.card (ConnectedComponents ↥(AccS S)) := by
  have hsum := connectedComponents_equiv_sum S hfin
  rw [ENat.card_congr hsum, ENat.card_sum]
  congr 1
  · rw [ENat.card_congr (uisoCompEquiv S), ENat.card_congr (uisoEquiv S),
      card_subtype_of_finite hfin]
  · exact ENat.card_congr (uaccCompEquiv S)


/-! ## The fibrewise form at a fixed parameter -/

/-- At a fixed parameter, being an isolated point of the fibre coincides with belonging to the
fibrewise isolated set. -/
theorem isolPt_iff {k : ℕ} {W : Set (Space (k + 1))} {a : Space k} {t : ℝ} :
    IsolPt {t : ℝ | snocPt a t ∈ W} t ↔ snocPt a t ∈ IsoSet W := by
  constructor
  · rintro ⟨htS, u, v, hut, htv, hgap⟩
    rw [mem_isoSet]
    refine ⟨htS, ⟨v, by simpa only [lastCoord_snocPt] using htv, ?_⟩,
      ⟨u, by simpa only [lastCoord_snocPt] using hut, ?_⟩⟩

    · intro q hqW hbase hlt
      have hq : q = snocPt a (lastCoord q) := by
        have h1 : init q = a := by
          rw [hbase]; simp only [init_snocPt]
        rw [← h1, snocPt_init_last]
      have hmem : lastCoord q ∈ {t : ℝ | snocPt a t ∈ W} := by
        rw [mem_setOf_eq, ← hq]; exact hqW
      have htq : t < lastCoord q := by simpa only [lastCoord_snocPt] using hlt.1
      have h1 : u < lastCoord q := lt_trans hut htq
      have h2 : lastCoord q < v := hlt.2
      have heq := hgap (lastCoord q) hmem h1 h2
      rw [heq] at htq
      exact absurd htq (lt_irrefl t)
    · intro q hqW hbase hlt
      have hq : q = snocPt a (lastCoord q) := by
        have h1 : init q = a := by
          rw [hbase]; simp only [init_snocPt]
        rw [← h1, snocPt_init_last]
      have hmem : lastCoord q ∈ {t : ℝ | snocPt a t ∈ W} := by
        rw [mem_setOf_eq, ← hq]; exact hqW
      have hqt : lastCoord q < t := by simpa only [lastCoord_snocPt] using hlt.2
      have h2 : lastCoord q < v := lt_trans hqt htv
      have heq := hgap (lastCoord q) hmem hlt.1 h2
      rw [heq] at hqt
      exact absurd hqt (lt_irrefl t)
  · intro h
    rw [mem_isoSet] at h
    obtain ⟨hW, ⟨v, hv, hnoR⟩, ⟨u, hu, hnoL⟩⟩ := h
    refine ⟨hW, u, v, by simpa only [lastCoord_snocPt] using hu,
      by simpa only [lastCoord_snocPt] using hv, ?_⟩
    intro y hyS huy hyv
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hnoL (snocPt a y) hyS (by simp only [init_snocPt])
        ⟨by simpa only [lastCoord_snocPt] using huy,
         by simpa only [lastCoord_snocPt] using hlt⟩
    · exact hnoR (snocPt a y) hyS (by simp only [init_snocPt])
        ⟨by simpa only [lastCoord_snocPt] using hlt,
         by simpa only [lastCoord_snocPt] using hyv⟩

theorem isoS_fiber {k : ℕ} {W : Set (Space (k + 1))} (a : Space k) :
    IsoS {t : ℝ | snocPt a t ∈ W} = {t : ℝ | snocPt a t ∈ IsoSet W} := by
  ext t
  simp only [IsoS, mem_ofPred_eq]
  exact isolPt_iff

/-- **The component identity for the fibres of a definable family.**  For a definable family
`W ⊆ ℝ^{k+1}` and every parameter `a`, the number of connected components of the fibre is the
number of its isolated points plus the number of components of its derived part. -/
theorem card_components_fiber {k : ℕ} {W : Set (Space (k + 1))} (hW : S.Definable (k + 1) W)
    (a : Space k) :
    ENat.card (ConnectedComponents ↥{t : ℝ | snocPt a t ∈ W}) =
      ({t : ℝ | snocPt a t ∈ IsoSet W}).ncard +
        ENat.card (ConnectedComponents ↥(AccS {t : ℝ | snocPt a t ∈ W})) := by
  have hfin : (IsoS {t : ℝ | snocPt a t ∈ W}).Finite := by
    rw [isoS_fiber]
    exact finite_isoReal S hW a
  have h := card_components_eq_add {t : ℝ | snocPt a t ∈ W} hfin
  rwa [isoS_fiber] at h


/-! ## Why the isolated family is not a weaker problem

A finite subset of the line has no limit points: every one of its points is isolated.  Hence for a
family all of whose fibres are finite `IsoSet W = W`, and the "finite-fibre bound for the isolated
family" is exactly the general finite-fibre bound (step (2) of the reduction). -/

/-- A finite nonempty set of reals all of whose elements exceed `t` has a positive distance
above `t`. -/
theorem exists_pos_le_sub_of_finite {T : Set ℝ} {t : ℝ} (hfin : T.Finite) (hne : T.Nonempty)
    (h : ∀ s ∈ T, t < s) : ∃ d : ℝ, 0 < d ∧ ∀ s ∈ T, d ≤ s - t := by
  haveI hTfin' : Fintype T := hfin.fintype
  have hne' : T.toFinset.Nonempty := by
    obtain ⟨s, hs⟩ := hne
    exact ⟨s, by simpa using hs⟩
  have hmem : T.toFinset.min' hne' ∈ T := by
    have h1 := Finset.min'_mem T.toFinset hne'
    simpa using h1
  refine ⟨T.toFinset.min' hne' - t, by linarith [h _ hmem], ?_⟩
  intro s hs
  have h1 := Finset.min'_le T.toFinset s (by simpa using hs)
  linarith

/-- Every point of a finite subset of the line is isolated in it. -/
theorem isoS_eq_self_of_finite {S : Set ℝ} (h : S.Finite) : IsoS S = S := by
  have keyR : ∀ t ∈ S, ∃ v : ℝ, t < v ∧ ∀ y ∈ S, t < y → y < v → y = t := by
    intro t htS
    set T : Set ℝ := {s : ℝ | s ∈ S ∧ t < s} with hT
    have hTfin : T.Finite := h.subset (fun s hs => hs.1)
    rcases T.eq_empty_or_nonempty with hT0 | hTne
    · refine ⟨t + 1, by linarith, fun y hy h1 h2 => ?_⟩
      have hyT : y ∈ T := ⟨hy, h1⟩
      rw [hT0] at hyT
      exact absurd hyT (notMem_empty y)
    · obtain ⟨d, hdpos, hdle⟩ := exists_pos_le_sub_of_finite hTfin hTne (fun s hs => hs.2)
      refine ⟨t + d / 2, by linarith, fun y hy h1 h2 => ?_⟩
      have hyT : y ∈ T := ⟨hy, h1⟩
      have := hdle y hyT
      linarith
  have keyL : ∀ t ∈ S, ∃ u : ℝ, u < t ∧ ∀ y ∈ S, u < y → y < t → y = t := by
    intro t htS
    set T : Set ℝ := {s : ℝ | s ∈ S ∧ s < t} with hT
    have hTfin : T.Finite := h.subset (fun s hs => hs.1)
    rcases T.eq_empty_or_nonempty with hT0 | hTne
    · refine ⟨t - 1, by linarith, fun y hy h1 h2 => ?_⟩
      have hyT : y ∈ T := ⟨hy, h2⟩
      rw [hT0] at hyT
      exact absurd hyT (notMem_empty y)
    · haveI hTfin' : Fintype T := hTfin.fintype
      have hne' : T.toFinset.Nonempty := by
        obtain ⟨s, hs⟩ := hTne
        exact ⟨s, by simpa using hs⟩
      have hmem : T.toFinset.max' hne' ∈ T := by
        have h1 := Finset.max'_mem T.toFinset hne'
        simpa using h1
      have hmax : ∀ s ∈ T, s ≤ T.toFinset.max' hne' := by
        intro s hs
        exact Finset.le_max' T.toFinset s (by simpa using hs)
      refine ⟨(t + T.toFinset.max' hne') / 2, by linarith [hmem.2],
        fun y hy h1 h2 => ?_⟩
      have hyT : y ∈ T := ⟨hy, h2⟩
      have := hmax y hyT
      linarith
  ext t
  constructor
  · exact fun ht => ht.1
  · intro htS
    obtain ⟨v, hv, hgapR⟩ := keyR t htS
    obtain ⟨u, hu, hgapL⟩ := keyL t htS
    exact ⟨htS, u, v, hu, hv, fun y hy h1 h2 => by
      rcases lt_trichotomy y t with hlt | heq | hgt
      · exact hgapL y hy h1 hlt
      · exact heq
      · exact hgapR y hy hgt h2⟩

theorem accS_eq_empty_of_finite {S : Set ℝ} (h : S.Finite) : AccS S = ∅ := by
  rw [show AccS S = S \ IsoS S from rfl, isoS_eq_self_of_finite h, sdiff_self]

/-- The reals occurring in a fibre form a finite set as soon as the fibre is finite. -/
theorem finite_realFiber {k : ℕ} {W : Set (Space (k + 1))} {a : Space k}
    (h : (fiber W a).Finite) : {t : ℝ | snocPt a t ∈ W}.Finite := by
  have himg : {t : ℝ | snocPt a t ∈ W} = (fun x : Space 1 => x 0) '' (fiber W a) := by
    ext s
    constructor
    · intro hs
      exact ⟨fun _ => s, by simpa only [mem_ofPred_eq, mem_fiber, pair_space1] using hs, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      simpa only [mem_ofPred_eq, mem_fiber, pair_space1] using hx
  rw [himg]
  exact h.image _

/-- If every fibre of `W` is finite, then every point of `W` is isolated in its fibre: the
isolated family is the whole family. -/
theorem isoSet_eq_self_of_fiber_finite {k : ℕ} {W : Set (Space (k + 1))}
    (hfin : ∀ a : Space k, (fiber W a).Finite) : IsoSet W = W := by
  ext p
  constructor
  · exact fun hp => hp.1.1
  · intro hp
    have hS : ({t : ℝ | snocPt (init p) t ∈ W}).Finite := finite_realFiber (hfin (init p))
    have hiso : IsoS {t : ℝ | snocPt (init p) t ∈ W} = {t : ℝ | snocPt (init p) t ∈ W} :=
      isoS_eq_self_of_finite hS
    have hp' : lastCoord p ∈ IsoS {t : ℝ | snocPt (init p) t ∈ W} := by
      rw [hiso]
      show snocPt (init p) (lastCoord p) ∈ W
      rw [snocPt_init_last]
      exact hp
    rw [isoS_fiber] at hp'
    simp only [mem_ofPred_eq] at hp'
    rwa [snocPt_init_last] at hp'

/-! ## Axiom audit -/

#print axioms CountingOMinimal.definable_poly_lt
#print axioms CountingOMinimal.definable_coordLt
#print axioms CountingOMinimal.definable_sameBase
#print axioms CountingOMinimal.definable_rightBad
#print axioms CountingOMinimal.definable_leftBad
#print axioms CountingOMinimal.definable_rightGap
#print axioms CountingOMinimal.definable_leftGap
#print axioms CountingOMinimal.definable_isoSet
#print axioms CountingOMinimal.definable_accSet
#print axioms CountingOMinimal.mem_sameBase
#print axioms CountingOMinimal.mem_rightBad
#print axioms CountingOMinimal.mem_leftBad
#print axioms CountingOMinimal.mem_rightGap
#print axioms CountingOMinimal.mem_leftGap
#print axioms CountingOMinimal.mem_isoSet
#print axioms CountingOMinimal.mem_accSet
#print axioms CountingOMinimal.isoSet_union_accSet
#print axioms CountingOMinimal.isoSet_disjoint_accSet
#print axioms CountingOMinimal.space1_ext
#print axioms CountingOMinimal.snocPt_eq_pair_one
#print axioms CountingOMinimal.pair_space1
#print axioms CountingOMinimal.fiber_isoSet_eq
#print axioms CountingOMinimal.finite_isoReal
#print axioms CountingOMinimal.card_components_eq_add
#print axioms CountingOMinimal.isolPt_iff
#print axioms CountingOMinimal.isoS_fiber
#print axioms CountingOMinimal.card_components_fiber
#print axioms CountingOMinimal.isoS_eq_self_of_finite
#print axioms CountingOMinimal.isoSet_eq_self_of_fiber_finite
#print axioms CountingOMinimal.uaccCompEquiv
#print axioms CountingOMinimal.uisoCompEquiv
#print axioms CountingOMinimal.connectedComponents_equiv_sum
#print axioms CountingOMinimal.accS_eq_empty_of_finite
#print axioms CountingOMinimal.finite_realFiber
#print axioms CountingOMinimal.exists_pos_le_sub_of_finite
#print axioms CountingOMinimal.card_subtype_of_finite
