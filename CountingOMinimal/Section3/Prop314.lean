/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Proposition 3.14: definable choice (Skolem functions)

Let `Z ⊆ ℝ^{m+n}` be definable in an o-minimal structure `S`.  Then there is a definable
`f : ℝ^m → ℝⁿ` whose graph over `π(Z)` lies in `Z`.

The proof here is the fibre-by-fibre one:

* the one-step lemma (`exists_section_one`) produces a definable section of a definable family
  of nonempty subsets of `ℝ`, using the fibre-wise leftmost component (`LeftComp.lean`) and its
  fibre-wise minimum and maximum (which exist because its fibres are intervals): the canonical
  point of a nonempty interval is the midpoint when both ends are finite, and `inf + 1` when it
  is unbounded above;
* the induction on the fibre dimension `n` splits off the last coordinate with the one-step
  lemma and applies the induction hypothesis to the set of `(a,x)` with `(a,x,g(a,x)) ∈ Z`.
-/
import CountingOMinimal.Section3.LeftComp
import CountingOMinimal.Section3.Lemma315
import CountingOMinimal.Section3.Derived

open Set Function
namespace CountingOMinimal
noncomputable section

variable (S : OMinStructure)

/-! ## 1. Coordinate bookkeeping -/

/-- `init (pair p y) = p` for `y` a single coordinate. -/
theorem init_pair_one {k : ℕ} (p : Space k) (y : Space 1) : init (pair p y) = p := by
  funext i
  exact Fin.append_left p y i

/-- The last coordinate of `pair p y` is the single coordinate of `y`. -/
theorem lastCoord_pair_one {k : ℕ} (p : Space k) (y : Space 1) :
    lastCoord (pair p y) = y 0 := by
  have h : (Fin.last k : Fin (k + 1)) = Fin.natAdd k (0 : Fin 1) := Fin.ext (by simp)
  simp only [lastCoord, pair, h, Fin.append_right]

/-- `{x : Space N | x i ≤ x j}` is definable. -/
theorem definable_coordLe {N : ℕ} (i j : Fin N) : S.Definable N {x : Space N | x i ≤ x j} := by
  have h := S.definable_compl N (definable_coordLt S j i)
  have hset : {x : Space N | x j < x i}ᶜ = {x : Space N | x i ≤ x j} := by
    ext x
    simp [not_lt]
  rwa [hset] at h

/-! ## 2. The fibre-wise minimum and maximum of the closure

For `K ⊆ ℝ^{k+1}` definable, `infSet K` is the set of `(b,y)` such that `y` is the least point
of `closure K_b`; when `K_b ≠ ∅` this is the infimum of `K_b` and it always exists (a nonempty
closed subset of `ℝ` has a least point). -/

/-- The body of the formula "`y` is a lower bound of `closure K_b`", with `q = (b, y, u)`. -/
def infBody {k : ℕ} (K : Set (Space (k + 1))) : Set (Space ((k + 1) + 1)) :=
  {q | pair (init (init q)) (fun _ : Fin 1 => lastCoord q) ∈ clFamily K →
        lastCoord (init q) ≤ lastCoord q}

/-- The body of the formula "`y` is an upper bound of `closure K_b`". -/
def supBody {k : ℕ} (K : Set (Space (k + 1))) : Set (Space ((k + 1) + 1)) :=
  {q | pair (init (init q)) (fun _ : Fin 1 => lastCoord q) ∈ clFamily K →
        lastCoord q ≤ lastCoord (init q)}

/-- The index map selecting the `(b, y)` block of a point `(b, y, u)`. -/
def bIdx (k : ℕ) : Fin (k + 1) → Fin ((k + 1) + 1) :=
  Fin.append (fun i : Fin k => Fin.castSucc (Fin.castSucc i)) (fun _ : Fin 1 => Fin.last (k + 1))

theorem coordMap_bIdx {k : ℕ} (q : Space ((k + 1) + 1)) :
    coordMap (bIdx k) q = pair (init (init q)) (fun _ : Fin 1 => lastCoord q) := by
  rw [bIdx, coordMap_finAppend]
  rfl

/-- `{q : (b,y,u) | y` is a lower bound of `closure K_b`}` is definable. -/
theorem definable_infBody {k : ℕ} {K : Set (Space (k + 1))} (hK : S.Definable (k + 1) K) :
    S.Definable ((k + 1) + 1) (infBody K) := by
  have hcl : S.Definable ((k + 1) + 1)
      {q : Space ((k + 1) + 1) |
        pair (init (init q)) (fun _ : Fin 1 => lastCoord q) ∈ clFamily K} := by
    have h := definable_coordMap_preimage S (bIdx k) (definable_clFamily S hK)
    have hset : {q : Space ((k + 1) + 1) | coordMap (bIdx k) q ∈ clFamily K}
        = {q : Space ((k + 1) + 1) |
            pair (init (init q)) (fun _ : Fin 1 => lastCoord q) ∈ clFamily K} := by
      ext q
      simp only [mem_ofPred_eq, coordMap_bIdx]
    rw [hset] at h
    exact h
  have hb : S.Definable ((k + 1) + 1)
      {q : Space ((k + 1) + 1) | lastCoord (init q) ≤ lastCoord q} := by
    have h := definable_coordLe S (Fin.castSucc (Fin.last k)) (Fin.last (k + 1))
    have hset : {x : Space ((k + 1) + 1) |
          x (Fin.castSucc (Fin.last k)) ≤ x (Fin.last (k + 1))}
        = {q : Space ((k + 1) + 1) | lastCoord (init q) ≤ lastCoord q} := by
      ext q
      simp only [mem_ofPred_eq, lastCoord, init]
    rw [hset] at h
    exact h
  have hu := S.definable_union ((k + 1) + 1) (S.definable_compl _ hcl) hb
  have hset : infBody K
      = ({q : Space ((k + 1) + 1) |
            pair (init (init q)) (fun _ : Fin 1 => lastCoord q) ∈ clFamily K})ᶜ ∪
          {q : Space ((k + 1) + 1) | lastCoord (init q) ≤ lastCoord q} := by
    ext q
    simp only [infBody, mem_ofPred_eq, mem_union, mem_compl_iff]
    tauto
  rw [hset]
  exact hu

/-- `{q : (b,y,u) | y` is an upper bound of `closure K_b`}` is definable. -/
theorem definable_supBody {k : ℕ} {K : Set (Space (k + 1))} (hK : S.Definable (k + 1) K) :
    S.Definable ((k + 1) + 1) (supBody K) := by
  have hcl : S.Definable ((k + 1) + 1)
      {q : Space ((k + 1) + 1) |
        pair (init (init q)) (fun _ : Fin 1 => lastCoord q) ∈ clFamily K} := by
    have h := definable_coordMap_preimage S (bIdx k) (definable_clFamily S hK)
    have hset : {q : Space ((k + 1) + 1) | coordMap (bIdx k) q ∈ clFamily K}
        = {q : Space ((k + 1) + 1) |
            pair (init (init q)) (fun _ : Fin 1 => lastCoord q) ∈ clFamily K} := by
      ext q
      simp only [mem_ofPred_eq, coordMap_bIdx]
    rw [hset] at h
    exact h
  have hb : S.Definable ((k + 1) + 1)
      {q : Space ((k + 1) + 1) | lastCoord q ≤ lastCoord (init q)} := by
    have h := definable_coordLe S (Fin.last (k + 1)) (Fin.castSucc (Fin.last k))
    have hset : {x : Space ((k + 1) + 1) |
          x (Fin.last (k + 1)) ≤ x (Fin.castSucc (Fin.last k))}
        = {q : Space ((k + 1) + 1) | lastCoord q ≤ lastCoord (init q)} := by
      ext q
      simp only [mem_ofPred_eq, lastCoord, init]
    rw [hset] at h
    exact h
  have hu := S.definable_union ((k + 1) + 1) (S.definable_compl _ hcl) hb
  have hset : supBody K
      = ({q : Space ((k + 1) + 1) |
            pair (init (init q)) (fun _ : Fin 1 => lastCoord q) ∈ clFamily K})ᶜ ∪
          {q : Space ((k + 1) + 1) | lastCoord q ≤ lastCoord (init q)} := by
    ext q
    simp only [supBody, mem_ofPred_eq, mem_union, mem_compl_iff]
    tauto
  rw [hset]
  exact hu

/-- `(b,y) ∈ infSet K` iff `y` is the least point of `closure K_b`. -/
def infSet {k : ℕ} (K : Set (Space (k + 1))) : Set (Space (k + 1)) :=
  clFamily K ∩ {p | ∀ u : Space 1, pair p u ∈ infBody K}

/-- `(b,y) ∈ supSet K` iff `y` is the greatest point of `closure K_b`. -/
def supSet {k : ℕ} (K : Set (Space (k + 1))) : Set (Space (k + 1)) :=
  clFamily K ∩ {p | ∀ u : Space 1, pair p u ∈ supBody K}

/-- Membership in `infBody` in the coordinates `(b,y,u)`. -/
theorem mem_infBody_iff {k : ℕ} {K : Set (Space (k + 1))} {b : Space k} {y u : ℝ} :
    pair (pair b (fun _ : Fin 1 => y)) (fun _ : Fin 1 => u) ∈ infBody K ↔
      ((fun _ : Fin 1 => u) ∈ closure (fiber K b) → y ≤ u) := by
  have h1 : init (init (pair (pair b (fun _ : Fin 1 => y)) (fun _ : Fin 1 => u)))
      = b := by
    rw [init_pair_one, init_pair_one]
  have h2 : lastCoord (pair (pair b (fun _ : Fin 1 => y)) (fun _ : Fin 1 => u)) = u := by
    rw [lastCoord_pair_one]
  have h3 : lastCoord (init (pair (pair b (fun _ : Fin 1 => y)) (fun _ : Fin 1 => u))) = y := by
    rw [init_pair_one, lastCoord_pair_one]
  have h4 : clFamily K = {p : Space (k + 1) | snd p ∈ closure (fiber K (fst p))} := rfl
  simp only [infBody, mem_ofPred_eq, h1, h2, h3, h4, fst_pair, snd_pair]

/-- Membership in `supBody` in the coordinates `(b,y,u)`. -/
theorem mem_supBody_iff {k : ℕ} {K : Set (Space (k + 1))} {b : Space k} {y u : ℝ} :
    pair (pair b (fun _ : Fin 1 => y)) (fun _ : Fin 1 => u) ∈ supBody K ↔
      ((fun _ : Fin 1 => u) ∈ closure (fiber K b) → u ≤ y) := by
  have h1 : init (init (pair (pair b (fun _ : Fin 1 => y)) (fun _ : Fin 1 => u)))
      = b := by
    rw [init_pair_one, init_pair_one]
  have h2 : lastCoord (pair (pair b (fun _ : Fin 1 => y)) (fun _ : Fin 1 => u)) = u := by
    rw [lastCoord_pair_one]
  have h3 : lastCoord (init (pair (pair b (fun _ : Fin 1 => y)) (fun _ : Fin 1 => u))) = y := by
    rw [init_pair_one, lastCoord_pair_one]
  have h4 : clFamily K = {p : Space (k + 1) | snd p ∈ closure (fiber K (fst p))} := rfl
  simp only [supBody, mem_ofPred_eq, h1, h2, h3, h4, fst_pair, snd_pair]

/-- Membership in `infSet`. -/
theorem mem_infSet_iff {k : ℕ} {K : Set (Space (k + 1))} {b : Space k} {y : ℝ} :
    pair b (fun _ : Fin 1 => y) ∈ infSet K ↔
      (fun _ : Fin 1 => y) ∈ closure (fiber K b) ∧
        ∀ u : ℝ, (fun _ : Fin 1 => u) ∈ closure (fiber K b) → y ≤ u := by
  have h1 : (fun _ : Fin 1 => y) ∈ closure (fiber K b) ↔
      pair b (fun _ : Fin 1 => y) ∈ clFamily K := by
    have h4 : clFamily K = {p : Space (k + 1) | snd p ∈ closure (fiber K (fst p))} := rfl
    rw [h4]
    simp
  have h2 : (∀ u : Space 1, pair (pair b (fun _ : Fin 1 => y)) u ∈ infBody K) ↔
      (∀ u : ℝ, (fun _ : Fin 1 => u) ∈ closure (fiber K b) → y ≤ u) := by
    constructor
    · intro h u hu
      have := h (fun _ : Fin 1 => u)
      rw [mem_infBody_iff] at this
      exact this hu
    · intro h u
      have hu : u = fun _ : Fin 1 => u 0 := space1_ext
      rw [hu, mem_infBody_iff]
      exact h (u 0)
  simp only [infSet, mem_inter_iff, mem_ofPred_eq]
  rw [h1, h2]

/-- Membership in `supSet`. -/
theorem mem_supSet_iff {k : ℕ} {K : Set (Space (k + 1))} {b : Space k} {y : ℝ} :
    pair b (fun _ : Fin 1 => y) ∈ supSet K ↔
      (fun _ : Fin 1 => y) ∈ closure (fiber K b) ∧
        ∀ u : ℝ, (fun _ : Fin 1 => u) ∈ closure (fiber K b) → u ≤ y := by
  have h1 : (fun _ : Fin 1 => y) ∈ closure (fiber K b) ↔
      pair b (fun _ : Fin 1 => y) ∈ clFamily K := by
    have h4 : clFamily K = {p : Space (k + 1) | snd p ∈ closure (fiber K (fst p))} := rfl
    rw [h4]
    simp
  have h2 : (∀ u : Space 1, pair (pair b (fun _ : Fin 1 => y)) u ∈ supBody K) ↔
      (∀ u : ℝ, (fun _ : Fin 1 => u) ∈ closure (fiber K b) → u ≤ y) := by
    constructor
    · intro h u hu
      have := h (fun _ : Fin 1 => u)
      rw [mem_supBody_iff] at this
      exact this hu
    · intro h u
      have hu : u = fun _ : Fin 1 => u 0 := space1_ext
      rw [hu, mem_supBody_iff]
      exact h (u 0)
  simp only [supSet, mem_inter_iff, mem_ofPred_eq]
  rw [h1, h2]

/-- `infSet K` is definable. -/
theorem definable_infSet {k : ℕ} {K : Set (Space (k + 1))} (hK : S.Definable (k + 1) K) :
    S.Definable (k + 1) (infSet K) := by
  have h := definable_forallBlock S 1 (definable_infBody S hK)
  have hcl := definable_clFamily S hK
  have hset : infSet K = clFamily K ∩ {p : Space (k + 1) | ∀ u : Space 1, pair p u ∈ infBody K} :=
    rfl
  rw [hset]
  exact lemma_3_1_i_proof S hcl h

/-- `supSet K` is definable. -/
theorem definable_supSet {k : ℕ} {K : Set (Space (k + 1))} (hK : S.Definable (k + 1) K) :
    S.Definable (k + 1) (supSet K) := by
  have h := definable_forallBlock S 1 (definable_supBody S hK)
  have hcl := definable_clFamily S hK
  have hset : supSet K = clFamily K ∩ {p : Space (k + 1) | ∀ u : Space 1, pair p u ∈ supBody K} :=
    rfl
  rw [hset]
  exact lemma_3_1_i_proof S hcl h

/-! ## 3. The canonical point of a fibre

`selSet K` is the graph of the selection: `(b,y) ∈ selSet K` means that `y` is the canonical
point of `K_b`, namely

* the midpoint of `[inf K_b, sup K_b]` if `K_b` is bounded,
* `inf K_b + 1` if `K_b` is bounded below and unbounded above,
* `sup K_b - 1` if `K_b` is unbounded below and bounded above,
* `0` if `K_b` is unbounded below and above.

For an interval `K_b` every one of these points lies in `K_b`, and the point is unique. -/

namespace Prop314

/-- A set cut out by a polynomial equation is definable. -/
theorem definable_poly_zero {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    S.Definable n {x : Space n | MvPolynomial.eval x p = 0} :=
  S.semialgebraic n (IsSemialgebraic.zero p)

/-- The linear form `y + y - c - d` of the midpoint condition, in `ℝ^{(k+1)+2} = (b,y,c,d)`. -/
def midPoly (k : ℕ) : MvPolynomial (Fin ((k + 1) + 2)) ℝ :=
  (MvPolynomial.X (Fin.castAdd 2 (Fin.last k)) : MvPolynomial (Fin ((k + 1) + 2)) ℝ) +
    MvPolynomial.X (Fin.castAdd 2 (Fin.last k)) -
      MvPolynomial.X (Fin.natAdd (k + 1) (0 : Fin 2)) -
        MvPolynomial.X (Fin.natAdd (k + 1) (1 : Fin 2))

/-- The linear form `y - c - 1` of the "`inf + 1`" condition, in `ℝ^{(k+1)+1} = (b,y,c)`. -/
def upPoly (k : ℕ) : MvPolynomial (Fin ((k + 1) + 1)) ℝ :=
  (MvPolynomial.X (Fin.castSucc (Fin.last k)) : MvPolynomial (Fin ((k + 1) + 1)) ℝ) -
    MvPolynomial.X (Fin.last (k + 1)) - MvPolynomial.C 1

/-- The linear form `y - d + 1` of the "`sup - 1`" condition, in `ℝ^{(k+1)+1} = (b,y,d)`. -/
def downPoly (k : ℕ) : MvPolynomial (Fin ((k + 1) + 1)) ℝ :=
  (MvPolynomial.X (Fin.castSucc (Fin.last k)) : MvPolynomial (Fin ((k + 1) + 1)) ℝ) -
    MvPolynomial.X (Fin.last (k + 1)) + MvPolynomial.C 1

/-- The linear form `y` of the "`0`" condition, in `ℝ^{k+1} = (b,y)`. -/
def zeroPoly (k : ℕ) : MvPolynomial (Fin (k + 1)) ℝ :=
  (MvPolynomial.X (Fin.last k) : MvPolynomial (Fin (k + 1)) ℝ)

/-- The index map selecting the `(b,c)` block of `(b,c,d)`. -/
def bcIdx (k : ℕ) : Fin (k + 1) → Fin ((k + 1) + 2) :=
  Fin.append (fun i : Fin k => Fin.castSucc (Fin.castSucc (Fin.castSucc i)))
    (fun _ : Fin 1 => Fin.natAdd (k + 1) 0)

/-- The index map selecting the `(b,d)` block of `(b,c,d)`. -/
def bdIdx (k : ℕ) : Fin (k + 1) → Fin ((k + 1) + 2) :=
  Fin.append (fun i : Fin k => Fin.castSucc (Fin.castSucc (Fin.castSucc i)))
    (fun _ : Fin 1 => Fin.natAdd (k + 1) 1)

theorem coordMap_bcIdx {k : ℕ} (q : Space ((k + 1) + 2)) :
    coordMap (bcIdx k) q
      = pair (init (init (init q))) (fun _ : Fin 1 => q (Fin.natAdd (k + 1) 0)) := by
  rw [bcIdx, coordMap_finAppend]
  rfl

theorem coordMap_bdIdx {k : ℕ} (q : Space ((k + 1) + 2)) :
    coordMap (bdIdx k) q
      = pair (init (init (init q))) (fun _ : Fin 1 => q (Fin.natAdd (k + 1) 1)) := by
  rw [bdIdx, coordMap_finAppend]
  rfl

/-- The body of the midpoint case: `q = (b,c,d)` with `c` the least and `d` the greatest point of
`closure K_b`, and `2y = c + d` where `y` is the second coordinate of `b`. -/
def midBody {k : ℕ} (K : Set (Space (k + 1))) : Set (Space ((k + 1) + 2)) :=
  {q | coordMap (bcIdx k) q ∈ infSet K ∧ coordMap (bdIdx k) q ∈ supSet K ∧
        q (Fin.castAdd 2 (Fin.last k)) + q (Fin.castAdd 2 (Fin.last k))
          = q (Fin.natAdd (k + 1) 0) + q (Fin.natAdd (k + 1) 1)}

/-- The body of the "`inf + 1`" case: `q = (b,u)`, `u` is the least point of `closure K_b`, and
`y = u + 1`. -/
def upBody {k : ℕ} (K : Set (Space (k + 1))) : Set (Space ((k + 1) + 1)) :=
  {q | coordMap (bIdx k) q ∈ infSet K ∧ lastCoord (init q) = lastCoord q + 1}

/-- The body of the "`sup - 1`" case. -/
def downBody {k : ℕ} (K : Set (Space (k + 1))) : Set (Space ((k + 1) + 1)) :=
  {q | coordMap (bIdx k) q ∈ supSet K ∧ lastCoord (init q) = lastCoord q - 1}

/-- The body of "`u` is the least point of `closure K_b`", with `q = (b,u)`. -/
def infBody' {k : ℕ} (K : Set (Space (k + 1))) : Set (Space ((k + 1) + 1)) :=
  {q | coordMap (bIdx k) q ∈ infSet K}

/-- The body of "`u` is the greatest point of `closure K_b`", with `q = (b,u)`. -/
def supBody' {k : ℕ} (K : Set (Space (k + 1))) : Set (Space ((k + 1) + 1)) :=
  {q | coordMap (bIdx k) q ∈ supSet K}

theorem definable_midBody {k : ℕ} {K : Set (Space (k + 1))} (hK : S.Definable (k + 1) K) :
    S.Definable ((k + 1) + 2) (midBody K) := by
  have h1 : S.Definable ((k + 1) + 2)
      {q : Space ((k + 1) + 2) | coordMap (bcIdx k) q ∈ infSet K} :=
    definable_coordMap_preimage S (bcIdx k) (definable_infSet S hK)
  have h2 : S.Definable ((k + 1) + 2)
      {q : Space ((k + 1) + 2) | coordMap (bdIdx k) q ∈ supSet K} :=
    definable_coordMap_preimage S (bdIdx k) (definable_supSet S hK)
  have h3 : S.Definable ((k + 1) + 2)
      {q : Space ((k + 1) + 2) |
        q (Fin.castAdd 2 (Fin.last k)) + q (Fin.castAdd 2 (Fin.last k))
          = q (Fin.natAdd (k + 1) 0) + q (Fin.natAdd (k + 1) 1)} := by
    have h := definable_poly_zero S (midPoly k)
    have hset : {x : Space ((k + 1) + 2) | MvPolynomial.eval x (midPoly k) = 0}
        = {q : Space ((k + 1) + 2) |
            q (Fin.castAdd 2 (Fin.last k)) + q (Fin.castAdd 2 (Fin.last k))
              = q (Fin.natAdd (k + 1) 0) + q (Fin.natAdd (k + 1) 1)} := by
      ext q
      simp only [mem_ofPred_eq, midPoly, MvPolynomial.eval_add, MvPolynomial.eval_sub,
        MvPolynomial.eval_X, MvPolynomial.eval_C]
      constructor <;> intro h <;> linarith
    rw [hset] at h
    exact h
  have h12 := lemma_3_1_i_proof S h1 h2
  have h123 := lemma_3_1_i_proof S h12 h3
  have hset : midBody K
      = ({q : Space ((k + 1) + 2) | coordMap (bcIdx k) q ∈ infSet K} ∩
          {q : Space ((k + 1) + 2) | coordMap (bdIdx k) q ∈ supSet K}) ∩
          {q : Space ((k + 1) + 2) |
            q (Fin.castAdd 2 (Fin.last k)) + q (Fin.castAdd 2 (Fin.last k))
              = q (Fin.natAdd (k + 1) 0) + q (Fin.natAdd (k + 1) 1)} := by
    ext q
    simp only [mem_ofPred_eq, mem_inter_iff, midBody]
    tauto
  rw [hset]
  exact h123

theorem definable_upBody {k : ℕ} {K : Set (Space (k + 1))} (hK : S.Definable (k + 1) K) :
    S.Definable ((k + 1) + 1) (upBody K) := by
  have h1 : S.Definable ((k + 1) + 1)
      {q : Space ((k + 1) + 1) | coordMap (bIdx k) q ∈ infSet K} :=
    definable_coordMap_preimage S (bIdx k) (definable_infSet S hK)
  have h2 : S.Definable ((k + 1) + 1)
      {q : Space ((k + 1) + 1) | lastCoord (init q) = lastCoord q + 1} := by
    have h := definable_poly_zero S (upPoly k)
    have hset : {x : Space ((k + 1) + 1) | MvPolynomial.eval x (upPoly k) = 0}
        = {q : Space ((k + 1) + 1) | lastCoord (init q) = lastCoord q + 1} := by
      ext q
      simp only [mem_ofPred_eq, upPoly, MvPolynomial.eval_sub, MvPolynomial.eval_X,
        MvPolynomial.eval_C, lastCoord, init]
      constructor <;> intro h <;> linarith
    rw [hset] at h
    exact h
  have h12 := lemma_3_1_i_proof S h1 h2
  have hset : upBody K
      = ({q : Space ((k + 1) + 1) | coordMap (bIdx k) q ∈ infSet K} ∩
          {q : Space ((k + 1) + 1) | lastCoord (init q) = lastCoord q + 1}) := rfl
  rw [hset]
  exact h12

theorem definable_downBody {k : ℕ} {K : Set (Space (k + 1))} (hK : S.Definable (k + 1) K) :
    S.Definable ((k + 1) + 1) (downBody K) := by
  have h1 : S.Definable ((k + 1) + 1)
      {q : Space ((k + 1) + 1) | coordMap (bIdx k) q ∈ supSet K} :=
    definable_coordMap_preimage S (bIdx k) (definable_supSet S hK)
  have h2 : S.Definable ((k + 1) + 1)
      {q : Space ((k + 1) + 1) | lastCoord (init q) = lastCoord q - 1} := by
    have h := definable_poly_zero S (downPoly k)
    have hset : {x : Space ((k + 1) + 1) | MvPolynomial.eval x (downPoly k) = 0}
        = {q : Space ((k + 1) + 1) | lastCoord (init q) = lastCoord q - 1} := by
      ext q
      simp only [mem_ofPred_eq, downPoly, MvPolynomial.eval_add, MvPolynomial.eval_sub,
        MvPolynomial.eval_X, MvPolynomial.eval_C, lastCoord, init]
      constructor <;> intro h <;> linarith
    rw [hset] at h
    exact h
  have h12 := lemma_3_1_i_proof S h1 h2
  have hset : downBody K
      = ({q : Space ((k + 1) + 1) | coordMap (bIdx k) q ∈ supSet K} ∩
          {q : Space ((k + 1) + 1) | lastCoord (init q) = lastCoord q - 1}) := rfl
  rw [hset]
  exact h12

theorem definable_infBody' {k : ℕ} {K : Set (Space (k + 1))} (hK : S.Definable (k + 1) K) :
    S.Definable ((k + 1) + 1) (infBody' K) :=
  definable_coordMap_preimage S (bIdx k) (definable_infSet S hK)

theorem definable_supBody' {k : ℕ} {K : Set (Space (k + 1))} (hK : S.Definable (k + 1) K) :
    S.Definable ((k + 1) + 1) (supBody' K) :=
  definable_coordMap_preimage S (bIdx k) (definable_supSet S hK)

/-- The midpoint case: `K_b` is bounded below and above. -/
def caseMid {k : ℕ} (K : Set (Space (k + 1))) : Set (Space (k + 1)) :=
  {p | ∃ v : Space 2, pair p v ∈ midBody K}

/-- The `inf + 1` case: `K_b` is bounded below but not above. -/
def caseUp {k : ℕ} (K : Set (Space (k + 1))) : Set (Space (k + 1)) :=
  {p | (∃ u : Space 1, pair p u ∈ upBody K) ∧
        (∀ u : Space 1, pair p u ∉ supBody' K)}

/-- The `sup - 1` case: `K_b` is unbounded below but bounded above. -/
def caseDown {k : ℕ} (K : Set (Space (k + 1))) : Set (Space (k + 1)) :=
  {p | (∃ u : Space 1, pair p u ∈ downBody K) ∧
        (∀ u : Space 1, pair p u ∉ infBody' K)}

/-- The `0` case: `K_b` is unbounded below and above. -/
def caseZero {k : ℕ} (K : Set (Space (k + 1))) : Set (Space (k + 1)) :=
  {p | (∀ u : Space 1, pair p u ∉ infBody' K) ∧
        (∀ u : Space 1, pair p u ∉ supBody' K) ∧ lastCoord p = 0}

/-- The four cases together. -/
def secSet {k : ℕ} (K : Set (Space (k + 1))) : Set (Space (k + 1)) :=
  caseMid K ∪ caseUp K ∪ caseDown K ∪ caseZero K

/-- The graph of the canonical selection. -/
def selSet {k : ℕ} (K : Set (Space (k + 1))) : Set (Space (k + 1)) :=
  K ∩ secSet K

theorem definable_caseMid {k : ℕ} {K : Set (Space (k + 1))} (hK : S.Definable (k + 1) K) :
    S.Definable (k + 1) (caseMid K) :=
  definable_projLast S 2 (definable_midBody S hK)

theorem definable_caseUp {k : ℕ} {K : Set (Space (k + 1))} (hK : S.Definable (k + 1) K) :
    S.Definable (k + 1) (caseUp K) := by
  have h1 := definable_projLast S 1 (definable_upBody S hK)
  have h2 : S.Definable (k + 1)
      {p : Space (k + 1) | ∀ u : Space 1, pair p u ∉ supBody' K} :=
    definable_forallBlock S 1 (S.definable_compl _ (definable_supBody' S hK))
  have hset : caseUp K
      = {p : Space (k + 1) | ∃ u : Space 1, pair p u ∈ upBody K} ∩
        {p : Space (k + 1) | ∀ u : Space 1, pair p u ∉ supBody' K} := rfl
  rw [hset]
  exact lemma_3_1_i_proof S h1 h2

theorem definable_caseDown {k : ℕ} {K : Set (Space (k + 1))} (hK : S.Definable (k + 1) K) :
    S.Definable (k + 1) (caseDown K) := by
  have h1 := definable_projLast S 1 (definable_downBody S hK)
  have h2 : S.Definable (k + 1)
      {p : Space (k + 1) | ∀ u : Space 1, pair p u ∉ infBody' K} :=
    definable_forallBlock S 1 (S.definable_compl _ (definable_infBody' S hK))
  have hset : caseDown K
      = {p : Space (k + 1) | ∃ u : Space 1, pair p u ∈ downBody K} ∩
        {p : Space (k + 1) | ∀ u : Space 1, pair p u ∉ infBody' K} := rfl
  rw [hset]
  exact lemma_3_1_i_proof S h1 h2

theorem definable_caseZero {k : ℕ} {K : Set (Space (k + 1))} (hK : S.Definable (k + 1) K) :
    S.Definable (k + 1) (caseZero K) := by
  have h1 : S.Definable (k + 1)
      {p : Space (k + 1) | ∀ u : Space 1, pair p u ∉ infBody' K} :=
    definable_forallBlock S 1 (S.definable_compl _ (definable_infBody' S hK))
  have h2 : S.Definable (k + 1)
      {p : Space (k + 1) | ∀ u : Space 1, pair p u ∉ supBody' K} :=
    definable_forallBlock S 1 (S.definable_compl _ (definable_supBody' S hK))
  have h3 : S.Definable (k + 1) {p : Space (k + 1) | lastCoord p = 0} := by
    have h := definable_poly_zero S (zeroPoly k)
    have hset : {x : Space (k + 1) | MvPolynomial.eval x (zeroPoly k) = 0}
        = {p : Space (k + 1) | lastCoord p = 0} := by
      ext q
      simp [zeroPoly, lastCoord]
    rw [hset] at h
    exact h
  have h12 := lemma_3_1_i_proof S h1 h2
  have h123 := lemma_3_1_i_proof S h12 h3
  have hset : caseZero K
      = ({p : Space (k + 1) | ∀ u : Space 1, pair p u ∉ infBody' K} ∩
          {p : Space (k + 1) | ∀ u : Space 1, pair p u ∉ supBody' K}) ∩
          {p : Space (k + 1) | lastCoord p = 0} := by
    ext q
    simp only [mem_ofPred_eq, mem_inter_iff, caseZero]
    tauto
  rw [hset]
  exact h123

theorem definable_secSet {k : ℕ} {K : Set (Space (k + 1))} (hK : S.Definable (k + 1) K) :
    S.Definable (k + 1) (secSet K) := by
  have h1 := definable_caseMid S hK
  have h2 := definable_caseUp S hK
  have h3 := definable_caseDown S hK
  have h4 := definable_caseZero S hK
  have h12 := S.definable_union (k + 1) h1 h2
  have h123 := S.definable_union (k + 1) h12 h3
  have h1234 := S.definable_union (k + 1) h123 h4
  have hset : secSet K = caseMid K ∪ caseUp K ∪ caseDown K ∪ caseZero K := rfl
  rw [hset]
  exact h1234

theorem definable_selSet {k : ℕ} {K : Set (Space (k + 1))} (hK : S.Definable (k + 1) K) :
    S.Definable (k + 1) (selSet K) :=
  lemma_3_1_i_proof S hK (definable_secSet S hK)

/-! ## 4. The fibre at a point of the parameter space, as a subset of `ℝ` -/

/-- The identification of `ℝ` with `Space 1`. -/
def oneHomeo : ℝ ≃ₜ Space 1 where
  toFun t := fun _ => t
  invFun x := x 0
  left_inv _ := rfl
  right_inv x := (space1_ext (x := x)).symm
  continuous_toFun := continuous_pi (fun _ => continuous_id)
  continuous_invFun := continuous_apply 0

/-- The fibre of `K` over `b`, as a subset of `ℝ`. -/
def reFiber {k : ℕ} (K : Set (Space (k + 1))) (b : Space k) : Set ℝ :=
  {t | (fun _ : Fin 1 => t) ∈ fiber K b}

theorem mem_reFiber {k : ℕ} {K : Set (Space (k + 1))} {b : Space k} {t : ℝ} :
    t ∈ reFiber K b ↔ pair b (fun _ : Fin 1 => t) ∈ K := Iff.rfl

/-- The closure of the fibre, in `ℝ`. -/
theorem reFiber_closure {k : ℕ} (K : Set (Space (k + 1))) (b : Space k) :
    {t : ℝ | (fun _ : Fin 1 => t) ∈ closure (fiber K b)} = closure (reFiber K b) :=
  oneHomeo.preimage_closure (fiber K b)

/-- Membership in `infSet`, in terms of the real fibre. -/
theorem mem_infSet_iff' {k : ℕ} {K : Set (Space (k + 1))} {b : Space k} {y : ℝ} :
    pair b (fun _ : Fin 1 => y) ∈ infSet K ↔
      y ∈ closure (reFiber K b) ∧ ∀ u ∈ closure (reFiber K b), y ≤ u := by
  have hk : ∀ y : ℝ, (fun _ : Fin 1 => y) ∈ closure (fiber K b) ↔ y ∈ closure (reFiber K b) := by
    intro y
    rw [← reFiber_closure]
    exact Iff.rfl
  rw [mem_infSet_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(hk y).1 h1, fun u hu => h2 u ((hk u).2 hu)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(hk y).2 h1, fun u hu => h2 u ((hk u).1 hu)⟩

/-- Membership in `supSet`, in terms of the real fibre. -/
theorem mem_supSet_iff' {k : ℕ} {K : Set (Space (k + 1))} {b : Space k} {y : ℝ} :
    pair b (fun _ : Fin 1 => y) ∈ supSet K ↔
      y ∈ closure (reFiber K b) ∧ ∀ u ∈ closure (reFiber K b), u ≤ y := by
  have hk : ∀ y : ℝ, (fun _ : Fin 1 => y) ∈ closure (fiber K b) ↔ y ∈ closure (reFiber K b) := by
    intro y
    rw [← reFiber_closure]
    exact Iff.rfl
  rw [mem_supSet_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(hk y).1 h1, fun u hu => h2 u ((hk u).2 hu)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(hk y).2 h1, fun u hu => h2 u ((hk u).1 hu)⟩

/-- The fibre of `infSet` is a subsingleton. -/
theorem infSet_unique {k : ℕ} {K : Set (Space (k + 1))} {b : Space k} {y₁ y₂ : ℝ}
    (h₁ : pair b (fun _ : Fin 1 => y₁) ∈ infSet K)
    (h₂ : pair b (fun _ : Fin 1 => y₂) ∈ infSet K) : y₁ = y₂ := by
  rw [mem_infSet_iff'] at h₁ h₂
  exact le_antisymm (h₁.2 y₂ h₂.1) (h₂.2 y₁ h₁.1)

/-- The fibre of `supSet` is a subsingleton. -/
theorem supSet_unique {k : ℕ} {K : Set (Space (k + 1))} {b : Space k} {y₁ y₂ : ℝ}
    (h₁ : pair b (fun _ : Fin 1 => y₁) ∈ supSet K)
    (h₂ : pair b (fun _ : Fin 1 => y₂) ∈ supSet K) : y₁ = y₂ := by
  rw [mem_supSet_iff'] at h₁ h₂
  exact le_antisymm (h₂.2 y₁ h₁.1) (h₁.2 y₂ h₂.1)

/-- If the fibre of `infSet` is nonempty then the real fibre is bounded below. -/
theorem bddBelow_of_mem_infSet {k : ℕ} {K : Set (Space (k + 1))} {b : Space k} {c : ℝ}
    (h : pair b (fun _ : Fin 1 => c) ∈ infSet K) : BddBelow (reFiber K b) := by
  rw [mem_infSet_iff'] at h
  exact ⟨c, fun u hu => h.2 u (subset_closure hu)⟩

/-- If the fibre of `supSet` is nonempty then the real fibre is bounded above. -/
theorem bddAbove_of_mem_supSet {k : ℕ} {K : Set (Space (k + 1))} {b : Space k} {d : ℝ}
    (h : pair b (fun _ : Fin 1 => d) ∈ supSet K) : BddAbove (reFiber K b) := by
  rw [mem_supSet_iff'] at h
  exact ⟨d, fun u hu => h.2 u (subset_closure hu)⟩

/-- If the real fibre is nonempty and bounded below, the fibre of `infSet` is nonempty. -/
theorem exists_mem_infSet {k : ℕ} {K : Set (Space (k + 1))} {b : Space k}
    (hne : (reFiber K b).Nonempty) (hb : BddBelow (reFiber K b)) :
    ∃ c : ℝ, pair b (fun _ : Fin 1 => c) ∈ infSet K := by
  have hne' : (closure (reFiber K b)).Nonempty := hne.mono subset_closure
  have hb' : BddBelow (closure (reFiber K b)) := bddBelow_closure.mpr hb
  refine ⟨sInf (closure (reFiber K b)), ?_⟩
  rw [mem_infSet_iff']
  exact ⟨isClosed_closure.csInf_mem hne' hb', fun u hu => csInf_le hb' hu⟩

/-- If the real fibre is nonempty and bounded above, the fibre of `supSet` is nonempty. -/
theorem exists_mem_supSet {k : ℕ} {K : Set (Space (k + 1))} {b : Space k}
    (hne : (reFiber K b).Nonempty) (hb : BddAbove (reFiber K b)) :
    ∃ d : ℝ, pair b (fun _ : Fin 1 => d) ∈ supSet K := by
  have hne' : (closure (reFiber K b)).Nonempty := hne.mono subset_closure
  have hb' : BddAbove (closure (reFiber K b)) := bddAbove_closure.mpr hb
  refine ⟨sSup (closure (reFiber K b)), ?_⟩
  rw [mem_supSet_iff']
  exact ⟨isClosed_closure.csSup_mem hne' hb', fun u hu => le_csSup hb' hu⟩

/-- The real fibre is order-convex whenever the fibre of `K` is. -/
theorem ordConnected_reFiber {k : ℕ} {K : Set (Space (k + 1))} {b : Space k}
    (h : (fiber K b).OrdConnected) : (reFiber K b).OrdConnected := by
  refine ⟨fun x hx y hy t ht => ?_⟩
  have hmem : (fun _ : Fin 1 => t) ∈ Icc (fun _ : Fin 1 => x) (fun _ : Fin 1 => y) := by
    refine ⟨fun _ => ht.1, fun _ => ht.2⟩
  exact h.out' hx hy hmem

/-! ## 5. The canonical point of a nonempty interval of `ℝ` -/

/-- A point of the closure of `A` below `y` yields a point of `A` below `y`. -/
theorem exists_mem_lt_of_mem_closure {A : Set ℝ} {c y : ℝ} (hc : c ∈ closure A) (hy : c < y) :
    ∃ a ∈ A, a < y := by
  obtain ⟨a, haA, ha⟩ := Metric.mem_closure_iff.1 hc (y - c) (by linarith)
  rw [Real.dist_eq, abs_lt] at ha
  exact ⟨a, haA, by linarith [ha.2]⟩

/-- A point of the closure of `A` above `y` yields a point of `A` above `y`. -/
theorem exists_mem_gt_of_mem_closure {A : Set ℝ} {d y : ℝ} (hd : d ∈ closure A) (hy : y < d) :
    ∃ a ∈ A, y < a := by
  obtain ⟨a, haA, ha⟩ := Metric.mem_closure_iff.1 hd (d - y) (by linarith)
  rw [Real.dist_eq, abs_lt] at ha
  exact ⟨a, haA, by linarith [ha.1]⟩

/-- An order-convex set containing two points contains the points between them. -/
theorem ordConnected_Ioo_subset {A : Set ℝ} (hoc : A.OrdConnected) {a b : ℝ}
    (ha : a ∈ A) (hb : b ∈ A) {y : ℝ} (h1 : a < y) (h2 : y < b) : y ∈ A :=
  hoc.out' ha hb ⟨le_of_lt h1, le_of_lt h2⟩

/-- The midpoint of the least and greatest points of the closure of a nonempty order-convex set
lies in the set. -/
theorem mem_mid_of_inf_sup {A : Set ℝ} (hoc : A.OrdConnected) (hne : A.Nonempty)
    {c d : ℝ} (hc : c ∈ closure A) (hcle : ∀ u ∈ closure A, c ≤ u)
    (hd : d ∈ closure A) (hdle : ∀ u ∈ closure A, u ≤ d) : (c + d) / 2 ∈ A := by
  obtain ⟨u, hu⟩ := hne
  have hcd : c ≤ d := le_trans (hcle u (subset_closure hu)) (hdle u (subset_closure hu))
  rcases lt_or_eq_of_le hcd with hlt | heq
  · have h1 : c < (c + d) / 2 := by linarith
    have h2 : (c + d) / 2 < d := by linarith
    obtain ⟨a, haA, hay⟩ := exists_mem_lt_of_mem_closure hc h1
    obtain ⟨b, hbA, hby⟩ := exists_mem_gt_of_mem_closure hd h2
    exact ordConnected_Ioo_subset hoc haA hbA hay hby
  · have hA : A ⊆ {c} := by
      intro a ha
      refine mem_singleton_iff.mpr (le_antisymm ?_ (hcle a (subset_closure ha)))
      calc a ≤ d := hdle a (subset_closure ha)
        _ = c := heq.symm
    have huc : u = c := mem_singleton_iff.mp (hA hu)
    have hcA : c ∈ A := huc ▸ hu
    have hceq : (c + d) / 2 = c := by
      rw [← heq]
      ring
    rw [hceq]
    exact hcA

/-- If the closure of an order-convex set has a least point and the set is unbounded above, then
`c + 1` is in the set. -/
theorem mem_add_one_of_inf {A : Set ℝ} (hoc : A.OrdConnected)
    {c : ℝ} (hc : c ∈ closure A) (hcle : ∀ u ∈ closure A, c ≤ u)
    (hub : ∀ M : ℝ, ∃ a ∈ A, M < a) : c + 1 ∈ A := by
  obtain ⟨a, haA, hay⟩ := exists_mem_lt_of_mem_closure hc (by linarith : c < c + 1)
  obtain ⟨b, hbA, hby⟩ := hub (c + 1)
  exact ordConnected_Ioo_subset hoc haA hbA hay hby

/-- If the closure of an order-convex set has a greatest point and the set is unbounded below,
then `d - 1` is in the set. -/
theorem mem_sub_one_of_sup {A : Set ℝ} (hoc : A.OrdConnected)
    {d : ℝ} (hd : d ∈ closure A) (hdle : ∀ u ∈ closure A, u ≤ d)
    (hlb : ∀ M : ℝ, ∃ a ∈ A, a < M) : d - 1 ∈ A := by
  obtain ⟨a, haA, hay⟩ := exists_mem_gt_of_mem_closure hd (by linarith : d - 1 < d)
  obtain ⟨b, hbA, hby⟩ := hlb (d - 1)
  exact ordConnected_Ioo_subset hoc hbA haA hby hay

/-- An order-convex set that is unbounded below and above is `ℝ`, so it contains `0`. -/
theorem mem_zero_of_unbounded {A : Set ℝ} (hoc : A.OrdConnected)
    (hlb : ∀ M : ℝ, ∃ a ∈ A, a < M) (hub : ∀ M : ℝ, ∃ a ∈ A, M < a) : (0 : ℝ) ∈ A := by
  obtain ⟨a, haA, ha⟩ := hlb 0
  obtain ⟨b, hbA, hb⟩ := hub 0
  exact ordConnected_Ioo_subset hoc haA hbA ha hb

/-- Non-boundedness above, read as an unboundedness statement. -/
theorem unboundedAbove_of_no_sup {A : Set ℝ} (hne : A.Nonempty)
    (h : ¬ ∃ d, d ∈ closure A ∧ ∀ u ∈ closure A, u ≤ d) : ∀ M : ℝ, ∃ a ∈ A, M < a := by
  intro M
  by_contra hcon
  push_neg at hcon
  have hbdd : BddAbove A := ⟨M, fun a ha => hcon a ha⟩
  have hbdd' : BddAbove (closure A) := bddAbove_closure.mpr hbdd
  exact h ⟨sSup (closure A), isClosed_closure.csSup_mem (hne.mono subset_closure) hbdd',
    fun u hu => le_csSup hbdd' hu⟩

/-- Non-boundedness below, read as an unboundedness statement. -/
theorem unboundedBelow_of_no_inf {A : Set ℝ} (hne : A.Nonempty)
    (h : ¬ ∃ c, c ∈ closure A ∧ ∀ u ∈ closure A, c ≤ u) : ∀ M : ℝ, ∃ a ∈ A, a < M := by
  intro M
  by_contra hcon
  push_neg at hcon
  have hbdd : BddBelow A := ⟨M, fun a ha => hcon a ha⟩
  have hbdd' : BddBelow (closure A) := bddBelow_closure.mpr hbdd
  exact h ⟨sInf (closure A), isClosed_closure.csInf_mem (hne.mono subset_closure) hbdd',
    fun u hu => csInf_le hbdd' hu⟩

end Prop314

/-! ## 6. Membership in the case bodies, in coordinates -/

namespace Prop314

theorem init3_pair_two {k : ℕ} (b : Space k) (y c d : ℝ) :
    init (init (init (pair (m := k + 1) (n := 2)
      (pair (m := k) (n := 1) b (fun _ : Fin 1 => y)) (![c, d] : Space 2)))) = b := by
  funext i
  show Fin.append (Fin.append b (fun _ : Fin 1 => y)) (![c, d] : Space 2)
      (Fin.castSucc (Fin.castSucc (Fin.castSucc i))) = b i
  rw [show (Fin.castSucc (Fin.castSucc (Fin.castSucc i)) : Fin ((k+1)+2))
      = Fin.castAdd 2 (Fin.castSucc i) from Fin.ext rfl]
  rw [Fin.append_left]
  rw [show (Fin.castSucc i : Fin (k+1)) = Fin.castAdd 1 i from Fin.ext rfl]
  rw [Fin.append_left]

theorem init2_pair_two {k : ℕ} (b : Space k) (y c d : ℝ) :
    init (init (pair (m := k + 1) (n := 2)
      (pair (m := k) (n := 1) b (fun _ : Fin 1 => y)) (![c, d] : Space 2)))
      = pair b (fun _ : Fin 1 => y) := by
  funext i
  show Fin.append (Fin.append b (fun _ : Fin 1 => y)) (![c, d] : Space 2)
      (Fin.castSucc (Fin.castSucc i)) = Fin.append b (fun _ : Fin 1 => y) i
  rw [show (Fin.castSucc (Fin.castSucc i) : Fin ((k+1)+2))
      = Fin.castAdd 2 i from Fin.ext rfl]
  rw [Fin.append_left]

theorem pair_two_zero {k : ℕ} (b : Space k) (y c d : ℝ) :
    pair (m := k + 1) (n := 2) (pair (m := k) (n := 1) b (fun _ : Fin 1 => y))
      (![c, d] : Space 2) (Fin.natAdd (k + 1) (0 : Fin 2)) = c := by
  rw [pair, Fin.append_right]
  simp

theorem pair_two_one {k : ℕ} (b : Space k) (y c d : ℝ) :
    pair (m := k + 1) (n := 2) (pair (m := k) (n := 1) b (fun _ : Fin 1 => y))
      (![c, d] : Space 2) (Fin.natAdd (k + 1) (1 : Fin 2)) = d := by
  rw [pair, Fin.append_right]
  simp

theorem pair_two_y {k : ℕ} (b : Space k) (y c d : ℝ) :
    pair (m := k + 1) (n := 2) (pair (m := k) (n := 1) b (fun _ : Fin 1 => y))
      (![c, d] : Space 2) (Fin.castAdd 2 (Fin.last k)) = y := by
  rw [pair, Fin.append_left]
  have h : (Fin.last k : Fin (k+1)) = Fin.natAdd k (0 : Fin 1) := Fin.ext (by simp)
  rw [h, pair, Fin.append_right]

/-- Membership in `midBody`, with the two witnesses read off the appended block. -/
theorem mem_midBody_iff {k : ℕ} {K : Set (Space (k + 1))} {b : Space k} {y c d : ℝ} :
    pair (pair b (fun _ : Fin 1 => y)) (![c, d] : Space 2) ∈ midBody K ↔
      (pair b (fun _ : Fin 1 => c) ∈ infSet K ∧ pair b (fun _ : Fin 1 => d) ∈ supSet K ∧
        y + y = c + d) := by
  have e1 : init (init (init (pair (m := k + 1) (n := 2)
      (pair (m := k) (n := 1) b (fun _ : Fin 1 => y)) (![c, d] : Space 2)))) = b :=
    init3_pair_two b y c d
  have e2 : pair (m := k + 1) (n := 2) (pair (m := k) (n := 1) b (fun _ : Fin 1 => y))
      (![c, d] : Space 2) (Fin.natAdd (k + 1) (0 : Fin 2)) = c := pair_two_zero b y c d
  have e3 : pair (m := k + 1) (n := 2) (pair (m := k) (n := 1) b (fun _ : Fin 1 => y))
      (![c, d] : Space 2) (Fin.natAdd (k + 1) (1 : Fin 2)) = d := pair_two_one b y c d
  have e4 : pair (m := k + 1) (n := 2) (pair (m := k) (n := 1) b (fun _ : Fin 1 => y))
      (![c, d] : Space 2) (Fin.castAdd 2 (Fin.last k)) = y := pair_two_y b y c d
  simp only [midBody, mem_ofPred_eq, coordMap_bcIdx, coordMap_bdIdx, e1, e2, e3, e4]

/-- Membership in `midBody`, for an arbitrary pair of witnesses. -/
theorem mem_midBody_iff' {k : ℕ} {K : Set (Space (k + 1))} {b : Space k} {y : ℝ}
    {v : Space 2} :
    pair (pair b (fun _ : Fin 1 => y)) v ∈ midBody K ↔
      (pair b (fun _ : Fin 1 => v 0) ∈ infSet K ∧
        pair b (fun _ : Fin 1 => v 1) ∈ supSet K ∧ y + y = v 0 + v 1) := by
  have hv : (![v 0, v 1] : Space 2) = v := by
    funext i
    fin_cases i <;> simp
  rw [← hv, mem_midBody_iff]
  simp

/-- The last coordinate of `pair p u`, with `u : Space 1`. -/
theorem pair_lastCoord {k : ℕ} (p : Space k) (u : Space 1) : pair p u (Fin.last k) = u 0 := by
  have h : (Fin.last k : Fin (k + 1)) = Fin.natAdd k (0 : Fin 1) := Fin.ext (by simp)
  rw [h, pair, Fin.append_right]

/-- The last coordinate of `pair b (fun _ => y)`. -/
theorem pair_lastCoord_one {k : ℕ} (b : Space k) (y : ℝ) :
    pair b (fun _ : Fin 1 => y) (Fin.last k) = y := by
  have h : (Fin.last k : Fin (k + 1)) = Fin.natAdd k (0 : Fin 1) := Fin.ext (by simp)
  rw [h, pair, Fin.append_right]

/-- Membership in `upBody`. -/
theorem mem_upBody_iff {k : ℕ} {K : Set (Space (k + 1))} {b : Space k} {y : ℝ} {u : Space 1} :
    pair (pair b (fun _ : Fin 1 => y)) u ∈ upBody K ↔
      (pair b (fun _ : Fin 1 => u 0) ∈ infSet K ∧ y = u 0 + 1) := by
  have e1 : init (init (pair (pair b (fun _ : Fin 1 => y)) u)) = b := by
    rw [init_pair_one, init_pair_one]
  have e2 : pair (pair b (fun _ : Fin 1 => y)) u (Fin.last (k + 1)) = u 0 :=
    pair_lastCoord _ _
  have e3 : init (pair (pair b (fun _ : Fin 1 => y)) u) (Fin.last k) = y := by
    rw [init_pair_one]
    exact pair_lastCoord_one _ _
  simp only [upBody, mem_ofPred_eq, coordMap_bIdx, e1, e2, e3, lastCoord]

/-- Membership in `downBody`. -/
theorem mem_downBody_iff {k : ℕ} {K : Set (Space (k + 1))} {b : Space k} {y : ℝ} {u : Space 1} :
    pair (pair b (fun _ : Fin 1 => y)) u ∈ downBody K ↔
      (pair b (fun _ : Fin 1 => u 0) ∈ supSet K ∧ y = u 0 - 1) := by
  have e1 : init (init (pair (pair b (fun _ : Fin 1 => y)) u)) = b := by
    rw [init_pair_one, init_pair_one]
  have e2 : pair (pair b (fun _ : Fin 1 => y)) u (Fin.last (k + 1)) = u 0 :=
    pair_lastCoord _ _
  have e3 : init (pair (pair b (fun _ : Fin 1 => y)) u) (Fin.last k) = y := by
    rw [init_pair_one]
    exact pair_lastCoord_one _ _
  simp only [downBody, mem_ofPred_eq, coordMap_bIdx, e1, e2, e3, lastCoord]

/-- Membership in `infBody'`. -/
theorem mem_infBody'_iff {k : ℕ} {K : Set (Space (k + 1))} {b : Space k} {y : ℝ}
    {u : Space 1} :
    pair (pair b (fun _ : Fin 1 => y)) u ∈ infBody' K ↔
      pair b (fun _ : Fin 1 => u 0) ∈ infSet K := by
  have e1 : init (init (pair (pair b (fun _ : Fin 1 => y)) u)) = b := by
    rw [init_pair_one, init_pair_one]
  have e2 : pair (pair b (fun _ : Fin 1 => y)) u (Fin.last (k + 1)) = u 0 :=
    pair_lastCoord _ _
  simp only [infBody', mem_ofPred_eq, coordMap_bIdx, e1, e2, lastCoord]

/-- Membership in `supBody'`. -/
theorem mem_supBody'_iff {k : ℕ} {K : Set (Space (k + 1))} {b : Space k} {y : ℝ}
    {u : Space 1} :
    pair (pair b (fun _ : Fin 1 => y)) u ∈ supBody' K ↔
      pair b (fun _ : Fin 1 => u 0) ∈ supSet K := by
  have e1 : init (init (pair (pair b (fun _ : Fin 1 => y)) u)) = b := by
    rw [init_pair_one, init_pair_one]
  have e2 : pair (pair b (fun _ : Fin 1 => y)) u (Fin.last (k + 1)) = u 0 :=
    pair_lastCoord _ _
  simp only [supBody', mem_ofPred_eq, coordMap_bIdx, e1, e2, lastCoord]

end Prop314

/-! ## 7. The canonical point of an interval fibre exists and is unique -/

namespace Prop314

/-- The case that a point of `selSet` falls into. -/
theorem selSet_cases {k : ℕ} {K : Set (Space (k + 1))} {b : Space k} {y : ℝ}
    (h : pair b (fun _ : Fin 1 => y) ∈ selSet K) :
    (∃ c d, pair b (fun _ : Fin 1 => c) ∈ infSet K ∧ pair b (fun _ : Fin 1 => d) ∈ supSet K ∧
        y + y = c + d) ∨
      (∃ c, pair b (fun _ : Fin 1 => c) ∈ infSet K ∧ y = c + 1 ∧
        ∀ d, pair b (fun _ : Fin 1 => d) ∉ supSet K) ∨
      (∃ d, pair b (fun _ : Fin 1 => d) ∈ supSet K ∧ y = d - 1 ∧
        ∀ c, pair b (fun _ : Fin 1 => c) ∉ infSet K) ∨
      ((∀ c, pair b (fun _ : Fin 1 => c) ∉ infSet K) ∧
        (∀ d, pair b (fun _ : Fin 1 => d) ∉ supSet K) ∧ y = 0) := by
  obtain ⟨-, hsec⟩ := h
  rcases hsec with ((hm | hu) | hd) | hz
  · obtain ⟨v, hv⟩ := hm
    rw [mem_midBody_iff'] at hv
    exact Or.inl ⟨v 0, v 1, hv.1, hv.2.1, hv.2.2⟩
  · obtain ⟨⟨u, hu1⟩, hu2⟩ := hu
    rw [mem_upBody_iff] at hu1
    exact Or.inr (Or.inl ⟨u 0, hu1.1, hu1.2, fun d hd =>
      hu2 (fun _ => d) (by rw [mem_supBody'_iff]; exact hd)⟩)
  · obtain ⟨⟨u, hd1⟩, hd2⟩ := hd
    rw [mem_downBody_iff] at hd1
    exact Or.inr (Or.inr (Or.inl ⟨u 0, hd1.1, hd1.2, fun c hc =>
      hd2 (fun _ => c) (by rw [mem_infBody'_iff]; exact hc)⟩))
  · obtain ⟨h1, h2, h3⟩ := hz
    have h3' : y = 0 := by
      rw [← pair_lastCoord_one b y]
      exact h3
    exact Or.inr (Or.inr (Or.inr ⟨fun c hc => h1 (fun _ => c) (by rw [mem_infBody'_iff]; exact hc),
      fun d hd => h2 (fun _ => d) (by rw [mem_supBody'_iff]; exact hd), h3'⟩))

/-- The canonical point of a fibre is unique. -/
theorem selSet_unique {k : ℕ} {K : Set (Space (k + 1))} {b : Space k} {y₁ y₂ : ℝ}
    (h₁ : pair b (fun _ : Fin 1 => y₁) ∈ selSet K)
    (h₂ : pair b (fun _ : Fin 1 => y₂) ∈ selSet K) : y₁ = y₂ := by
  rcases selSet_cases h₁ with ⟨c₁, d₁, hc₁, hd₁, he₁⟩ | ⟨c₁, hc₁, he₁, hs₁⟩ |
    ⟨d₁, hd₁, he₁, hi₁⟩ | ⟨hi₁, hs₁, he₁⟩
  · rcases selSet_cases h₂ with ⟨c₂, d₂, hc₂, hd₂, he₂⟩ | ⟨c₂, hc₂, he₂, hs₂⟩ |
      ⟨d₂, hd₂, he₂, hi₂⟩ | ⟨hi₂, hs₂, he₂⟩
    · have hcc : c₁ = c₂ := infSet_unique hc₁ hc₂
      have hdd : d₁ = d₂ := supSet_unique hd₁ hd₂
      have key : y₁ + y₁ = y₂ + y₂ := by rw [he₁, he₂, hcc, hdd]
      linarith
    · exact absurd hd₁ (hs₂ d₁)
    · exact absurd hc₁ (hi₂ c₁)
    · exact absurd hc₁ (hi₂ c₁)
  · rcases selSet_cases h₂ with ⟨c₂, d₂, hc₂, hd₂, he₂⟩ | ⟨c₂, hc₂, he₂, hs₂⟩ |
      ⟨d₂, hd₂, he₂, hi₂⟩ | ⟨hi₂, hs₂, he₂⟩
    · exact absurd hd₂ (hs₁ d₂)
    · have hcc : c₁ = c₂ := infSet_unique hc₁ hc₂
      rw [he₁, he₂, hcc]
    · exact absurd hd₂ (hs₁ d₂)
    · exact absurd hc₁ (hi₂ c₁)
  · rcases selSet_cases h₂ with ⟨c₂, d₂, hc₂, hd₂, he₂⟩ | ⟨c₂, hc₂, he₂, hs₂⟩ |
      ⟨d₂, hd₂, he₂, hi₂⟩ | ⟨hi₂, hs₂, he₂⟩
    · exact absurd hc₂ (hi₁ c₂)
    · exact absurd hc₂ (hi₁ c₂)
    · have hdd : d₁ = d₂ := supSet_unique hd₁ hd₂
      rw [he₁, he₂, hdd]
    · exact absurd hd₁ (hs₂ d₁)
  · rcases selSet_cases h₂ with ⟨c₂, d₂, hc₂, hd₂, he₂⟩ | ⟨c₂, hc₂, he₂, hs₂⟩ |
      ⟨d₂, hd₂, he₂, hi₂⟩ | ⟨hi₂, hs₂, he₂⟩
    · exact absurd hc₂ (hi₁ c₂)
    · exact absurd hc₂ (hi₁ c₂)
    · exact absurd hd₂ (hs₁ d₂)
    · rw [he₁, he₂]

/-- **The canonical point exists** in an order-convex nonempty fibre. -/
theorem exists_selSet {k : ℕ} {K : Set (Space (k + 1))} {b : Space k}
    (hoc : (reFiber K b).OrdConnected) (hne : (reFiber K b).Nonempty) :
    ∃ y : ℝ, pair b (fun _ : Fin 1 => y) ∈ selSet K := by
  by_cases hb : BddBelow (reFiber K b)
  · by_cases ha : BddAbove (reFiber K b)
    · -- `K_b` is bounded: the midpoint of the extremes of the closure
      obtain ⟨c, hcinf⟩ := exists_mem_infSet (K := K) hne hb
      obtain ⟨d, hdsup⟩ := exists_mem_supSet (K := K) hne ha
      have hc := (mem_infSet_iff').1 hcinf
      have hd := (mem_supSet_iff').1 hdsup
      have hy := mem_mid_of_inf_sup hoc hne hc.1 hc.2 hd.1 hd.2
      refine ⟨(c + d) / 2, mem_reFiber.2 hy, ?_⟩
      exact Or.inl (Or.inl (Or.inl ⟨![c, d], by
        rw [mem_midBody_iff]
        exact ⟨hcinf, hdsup, by ring⟩⟩))
    · -- bounded below, unbounded above: `inf + 1`
      obtain ⟨c, hcinf⟩ := exists_mem_infSet (K := K) hne hb
      have hc := (mem_infSet_iff').1 hcinf
      have hn : ¬ ∃ d, d ∈ closure (reFiber K b) ∧ ∀ u ∈ closure (reFiber K b), u ≤ d := by
        rintro ⟨d, -, hd2⟩
        exact ha ⟨d, fun u hu => hd2 u (subset_closure hu)⟩
      have hub := unboundedAbove_of_no_sup hne hn
      have hy := mem_add_one_of_inf hoc hc.1 hc.2 hub
      refine ⟨c + 1, mem_reFiber.2 hy, ?_⟩
      refine Or.inl (Or.inl (Or.inr ⟨⟨fun _ => c, ?_⟩, ?_⟩))
      · rw [mem_upBody_iff]
        exact ⟨hcinf, rfl⟩
      · intro u hu
        rw [mem_supBody'_iff] at hu
        exact ha (bddAbove_of_mem_supSet hu)
  · by_cases ha : BddAbove (reFiber K b)
    · -- unbounded below, bounded above: `sup - 1`
      obtain ⟨d, hdsup⟩ := exists_mem_supSet (K := K) hne ha
      have hd := (mem_supSet_iff').1 hdsup
      have hn : ¬ ∃ c, c ∈ closure (reFiber K b) ∧ ∀ u ∈ closure (reFiber K b), c ≤ u := by
        rintro ⟨c, -, hc2⟩
        exact hb ⟨c, fun u hu => hc2 u (subset_closure hu)⟩
      have hlb := unboundedBelow_of_no_inf hne hn
      have hy := mem_sub_one_of_sup hoc hd.1 hd.2 hlb
      refine ⟨d - 1, mem_reFiber.2 hy, ?_⟩
      refine Or.inl (Or.inr ⟨⟨fun _ => d, ?_⟩, ?_⟩)
      · rw [mem_downBody_iff]
        exact ⟨hdsup, rfl⟩
      · intro u hu
        rw [mem_infBody'_iff] at hu
        exact hb (bddBelow_of_mem_infSet hu)
    · -- unbounded below and above: `0`
      have hninf : ¬ ∃ c, c ∈ closure (reFiber K b) ∧ ∀ u ∈ closure (reFiber K b), c ≤ u := by
        rintro ⟨c, -, hc2⟩
        exact hb ⟨c, fun u hu => hc2 u (subset_closure hu)⟩
      have hnsup : ¬ ∃ d, d ∈ closure (reFiber K b) ∧ ∀ u ∈ closure (reFiber K b), u ≤ d := by
        rintro ⟨d, -, hd2⟩
        exact ha ⟨d, fun u hu => hd2 u (subset_closure hu)⟩
      have hlb := unboundedBelow_of_no_inf hne hninf
      have hub := unboundedAbove_of_no_sup hne hnsup
      have hy := mem_zero_of_unbounded hoc hlb hub
      refine ⟨0, mem_reFiber.2 hy, ?_⟩
      exact Or.inr ⟨fun c hc => hb (bddBelow_of_mem_infSet (mem_infBody'_iff.1 hc)),
        fun d hd => ha (bddAbove_of_mem_supSet (mem_supBody'_iff.1 hd)), by
          rw [lastCoord]
          exact pair_lastCoord_one b 0⟩

end Prop314

/-! ## 8. Definable Skolem functions -/

namespace Prop314

/-- `fst` of a point of `Space (k+1)` is its `init`. -/
theorem fst_eq_init {k : ℕ} (p : Space (k + 1)) : fst p = init p := rfl

/-- `snd` of a point of `Space (k+1)` is the constant tuple of its last coordinate. -/
theorem snd_eq_lastCoord {k : ℕ} (p : Space (k + 1)) :
    snd p = fun _ : Fin 1 => lastCoord p := by
  funext i
  have hi : i = (0 : Fin 1) := Subsingleton.elim i 0
  subst hi
  show p (Fin.natAdd k (0 : Fin 1)) = p (Fin.last k)
  rw [show Fin.natAdd k (0 : Fin 1) = Fin.last k from Fin.ext (by simp)]

/-- `p` is its `(init p, snd p)` pair. -/
theorem eq_pair_init_snd {k : ℕ} (p : Space (k + 1)) : pair (init p) (snd p) = p := by
  rw [snd_eq_lastCoord, pair_space1, snocPt_init_last]

/-- The first `m` coordinates of `init p` are those of `p`. -/
theorem fst_init {m n : ℕ} (p : Space (m + (n + 1))) : fst (init p) = fst p := by
  funext i
  show p (Fin.castSucc (Fin.castAdd n i)) = p (Fin.castAdd (n + 1) i)
  rw [show (Fin.castSucc (Fin.castAdd n i) : Fin ((m + n) + 1)) = Fin.castAdd (n + 1) i
    from Fin.ext (by simp)]

/-- The last `n` coordinates of `init p` are the first `n` coordinates of `snd p`. -/
theorem snd_init {m n : ℕ} (p : Space (m + (n + 1))) : snd (init p) = init (snd p) := by
  funext j
  show p (Fin.castSucc (Fin.natAdd m j)) = p (Fin.natAdd m (Fin.castSucc j))
  rw [show (Fin.castSucc (Fin.natAdd m j) : Fin ((m + n) + 1)) = Fin.natAdd m (Fin.castSucc j)
    from Fin.ext (by simp)]

/-- `init p` for `p : Space (m+(n+1))` is `(fst p, init (snd p))`. -/
theorem init_eq_pair_fst_init_snd {m n : ℕ} (p : Space (m + (n + 1))) :
    init p = pair (fst p) (init (snd p)) := by
  funext i
  refine Fin.addCases (m := m) (fun l => ?_) (fun r => ?_) i
  · show p (Fin.castSucc (Fin.castAdd n l))
      = pair (fst p) (init (snd p)) (Fin.castAdd n l)
    rw [pair, Fin.append_left, fst]
    exact congrArg p (Fin.ext (by simp))
  · show p (Fin.castSucc (Fin.natAdd m r))
      = pair (fst p) (init (snd p)) (Fin.natAdd m r)
    rw [pair, Fin.append_right]
    show p (Fin.castSucc (Fin.natAdd m r)) = snd p (Fin.castSucc r)
    rw [snd]
    exact congrArg p (Fin.ext (by simp))

/-- **One-step definable choice.**  A definable family of nonempty subsets of `ℝ` has a definable
section: there is a definable `g` whose graph over `π(Z)` lies in `Z`. -/
theorem exists_section_one {k : ℕ} {Z : Set (Space (k + 1))} (hZ : S.Definable (k + 1) Z) :
    ∃ g : Space k → Space 1, S.IsDefinableMap g ∧
      ∀ b : Space k, b ∈ projSpace Z → pair b (g b) ∈ Z := by
  classical
  set K : Set (Space (k + 1)) := leftComp Z with hKdef
  have hKd : S.Definable (k + 1) K := definable_leftComp S hZ
  set G : Set (Space (k + 1)) := selSet K with hGdef
  have hGd : S.Definable (k + 1) G := definable_selSet S hKd
  set P : Set (Space k) := {b : Space k | ∃ y : Space 1, pair b y ∈ G} with hPdef
  have hPd : S.Definable k P := definable_projLast S 1 hGd
  have hPmem : ∀ b : Space k, (b ∈ P) ↔ ∃ y : Space 1, pair b y ∈ G := fun b => Iff.rfl
  -- the point of `G` above `b` is unique
  have huniq : ∀ (b : Space k) (y₁ y₂ : Space 1), pair b y₁ ∈ G → pair b y₂ ∈ G → y₁ = y₂ := by
    intro b y₁ y₂ h₁ h₂
    have h₁' : pair b (fun _ : Fin 1 => y₁ 0) ∈ selSet K := by
      rw [show (fun _ : Fin 1 => y₁ 0) = y₁ from (space1_ext (x := y₁)).symm]
      exact h₁
    have h₂' : pair b (fun _ : Fin 1 => y₂ 0) ∈ selSet K := by
      rw [show (fun _ : Fin 1 => y₂ 0) = y₂ from (space1_ext (x := y₂)).symm]
      exact h₂
    have hy : y₁ 0 = y₂ 0 := selSet_unique h₁' h₂'
    rw [space1_ext (x := y₁), space1_ext (x := y₂), hy]
  -- the section
  set g : Space k → Space 1 :=
    fun b => if h : b ∈ P then Classical.choose ((hPmem b).1 h) else 0 with hgdef
  have hgP : ∀ (b : Space k) (h : b ∈ P), pair b (g b) ∈ G := by
    intro b h
    have hgb : g b = Classical.choose ((hPmem b).1 h) := by
      rw [hgdef]
      exact dif_pos h
    rw [hgb]
    exact Classical.choose_spec ((hPmem b).1 h)
  have hgN : ∀ (b : Space k), b ∉ P → g b = 0 := by
    intro b h
    rw [hgdef]
    exact dif_neg h
  refine ⟨g, ?_, ?_⟩
  · -- the graph of `g` is definable
    have hgraph : graphOf g = G ∪
        ({p : Space (k + 1) | init p ∉ P} ∩ {p : Space (k + 1) | lastCoord p = 0}) := by
      ext p
      constructor
      · intro hp
        simp only [graphOf, mem_ofPred_eq] at hp
        rw [fst_eq_init] at hp
        by_cases hb : init p ∈ P
        · left
          have hsp : snd p = g (init p) := hp.symm
          have hp' : p = pair (init p) (snd p) := (eq_pair_init_snd p).symm
          rw [hp', hsp]
          exact hgP (init p) hb
        · refine Or.inr ⟨hb, ?_⟩
          have hsp : snd p = 0 := by
            rw [← hp, hgN (init p) hb]
          have h0 : snd p (0 : Fin 1) = 0 := by rw [hsp]; rfl
          rwa [snd_eq_lastCoord] at h0
      · rintro (hp | ⟨hb, hz⟩)
        · -- `p ∈ G`
          have hpP : init p ∈ P := by
            refine ⟨snd p, ?_⟩
            rwa [← eq_pair_init_snd p] at hp
          have hg : pair (init p) (g (init p)) ∈ G := hgP (init p) hpP
          have hp2 : pair (init p) (snd p) ∈ G := by
            rwa [← eq_pair_init_snd p] at hp
          have hsp : snd p = g (init p) := huniq (init p) (snd p) (g (init p)) hp2 hg
          rw [graphOf, mem_ofPred_eq, fst_eq_init, snd_eq_lastCoord, ← hsp, snd_eq_lastCoord]
        · -- the default value
          rw [graphOf, mem_ofPred_eq, fst_eq_init, snd_eq_lastCoord]
          rw [hgN (init p) hb, hz]
          rfl
    show S.Definable (k + 1) (graphOf g)
    rw [hgraph]
    have h2 : S.Definable (k + 1) {p : Space (k + 1) | init p ∉ P} := by
      have h := S.definable_cons k (S.definable_compl k hPd)
      have hset : {p : Space (k + 1) | init p ∈ Pᶜ} = {p : Space (k + 1) | init p ∉ P} := by
        ext p
        simp
      rwa [hset] at h
    have h3 : S.Definable (k + 1) {p : Space (k + 1) | lastCoord p = 0} := by
      have h := definable_poly_zero S (zeroPoly k)
      have hset : {x : Space (k + 1) | MvPolynomial.eval x (zeroPoly k) = 0}
          = {p : Space (k + 1) | lastCoord p = 0} := by
        ext q
        simp [zeroPoly, lastCoord]
      rwa [hset] at h
    exact S.definable_union (k + 1) hGd (lemma_3_1_i_proof S h2 h3)
  · -- `g` is a section of `Z`
    intro b hb
    have hZne : (fiber Z b).Nonempty := by
      obtain ⟨p, hpZ, hpb⟩ := hb
      refine ⟨snd (m := k) (n := 1) p, ?_⟩
      rw [mem_fiber, ← hpb, fst_eq_init, eq_pair_init_snd]
      exact hpZ
    have hKne : (reFiber K b).Nonempty := by
      obtain ⟨y, hy⟩ := (leftComp_fiber_nonempty_iff S hZ b).2 hZne
      refine ⟨y 0, ?_⟩
      show (fun _ : Fin 1 => y 0) ∈ fiber K b
      rw [show (fun _ : Fin 1 => y 0) = y from (space1_ext (x := y)).symm]
      exact hy
    have hoc : (reFiber K b).OrdConnected := ordConnected_reFiber (leftComp_fiber_ordConnected Z b)
    obtain ⟨y, hy⟩ := exists_selSet hoc hKne
    have hbP : b ∈ P := ⟨fun _ => y, hy⟩
    have hmem : pair b (g b) ∈ G := hgP b hbP
    exact leftComp_subset Z hmem.1

end Prop314

/-! ## 9. Definable choice in all fibre dimensions -/

namespace Prop314

/-- `snocPt y t = w` in terms of `init` and `lastCoord`. -/
theorem snocPt_eq_iff {n : ℕ} {y : Space n} {t : ℝ} {w : Space (n + 1)} :
    snocPt y t = w ↔ init w = y ∧ lastCoord w = t := by
  constructor
  · rintro rfl
    exact ⟨init_snocPt y t, lastCoord_snocPt y t⟩
  · rintro ⟨h1, h2⟩
    rw [← snocPt_init_last w, h1, h2]

/-- The last coordinate of `p : Space (m+(n+1))` is the last coordinate of `snd p`. -/
theorem lastCoord_eq_lastCoord_snd {m n : ℕ} (p : Space (m + (n + 1))) :
    lastCoord p = lastCoord (snd (m := m + n) (n := 1) p) := by
  have h : snd (m := m + n) (n := 1) p = fun _ : Fin 1 => lastCoord p := snd_eq_lastCoord p
  rw [h]
  show lastCoord p = (fun _ : Fin 1 => lastCoord p) (Fin.last 0)
  rfl

/-- The last coordinate of `snd p` (`p : Space (m+(n+1))`) is the last coordinate of `p`. -/
theorem lastCoord_snd_eq {m n : ℕ} (p : Space (m + (n + 1))) :
    lastCoord (snd (m := m) (n := n + 1) p) = lastCoord p := by
  show snd (m := m) (n := n + 1) p (Fin.last n) = p (Fin.last (m + n))
  show p (Fin.natAdd m (Fin.last n)) = p (Fin.last (m + n))
  rw [show Fin.natAdd m (Fin.last n) = (Fin.last (m + n)) from Fin.ext (by simp)]

/-- **Proposition 3.14** (definable choice), by induction on the fibre dimension. -/
theorem exists_section : ∀ (n : ℕ) (m : ℕ) (Z : Set (Space (m + n))),
    S.Definable (m + n) Z →
      ∃ f : Space m → Space n, S.IsDefinableMap f ∧
        ∀ a : Space m, a ∈ projSpace Z → pair a (f a) ∈ Z
  | 0, m, Z, hZ => by
    refine ⟨fun _ => 0, ?_, ?_⟩
    · show S.Definable (m + 0) (graphOf (fun _ : Space m => (0 : Space 0)))
      have hgraph : graphOf (fun _ : Space m => (0 : Space 0)) = univ := by
        ext p
        simp only [graphOf, mem_ofPred_eq, mem_univ, iff_true]
        funext i
        exact i.elim0
      rw [hgraph]
      exact definable_univ S (m + 0)
    · intro a ha
      obtain ⟨p, hpZ, hpb⟩ := ha
      have h0 : (0 : Space 0) = snd (m := m) (n := 0) p := Subsingleton.elim _ _
      have hp' : pair a (0 : Space 0) = p := by
        rw [h0, ← hpb]
        exact pair_fst_snd p
      rw [hp']
      exact hpZ
  | n + 1, m, Z, hZ => by
    classical
    obtain ⟨g, hgd, hgsec⟩ := exists_section_one S (k := m + n) (Z := Z) hZ
    set Y : Set (Space (m + n)) := {q : Space (m + n) | pair q (g q) ∈ Z} with hYdef
    have hYd : S.Definable (m + n) Y := by
      have h1 : S.Definable (m + n)
          {q : Space (m + n) | ∃ t : Space 1, pair q t ∈ graphOf g ∩ Z} :=
        definable_projLast S 1 (lemma_3_1_i_proof S hgd hZ)
      have hset : Y = {q : Space (m + n) | ∃ t : Space 1, pair q t ∈ graphOf g ∩ Z} := by
        ext q
        constructor
        · intro hq
          refine ⟨g q, ⟨?_, hq⟩⟩
          simp [graphOf]
        · rintro ⟨t, ⟨ht, hq⟩⟩
          simp only [graphOf, mem_ofPred_eq, fst_pair, snd_pair] at ht
          show pair q (g q) ∈ Z
          rwa [ht]
      rw [hset]
      exact h1
    obtain ⟨h, hhd, hhsec⟩ := exists_section n m Y hYd
    refine ⟨fun a => snocPt (h a) ((g (pair a (h a))) 0), ?_, ?_⟩
    · -- the graph is definable
      have h1def : S.Definable (m + (n + 1))
          {p : Space (m + (n + 1)) | init p ∈ graphOf h} :=
        definable_coordMap_preimage S
          (Fin.castSucc : Fin (m + n) → Fin ((m + n) + 1)) hhd
      have hgraph : graphOf (fun a : Space m => snocPt (h a) ((g (pair a (h a))) 0))
          = {p : Space (m + (n + 1)) | init p ∈ graphOf h} ∩
              (graphOf g : Set (Space ((m + n) + 1))) := by
        ext p
        simp only [graphOf, Set.mem_setOf_eq, mem_inter_iff]
        constructor
        · rintro hL
          obtain ⟨h1, h2⟩ := snocPt_eq_iff.1 hL
          refine ⟨?_, ?_⟩
          · show h (fst (m := m) (n := n) (init p)) = snd (m := m) (n := n) (init p)
            rw [fst_init p, snd_init p]
            exact h1.symm
          · show g (fst (m := m + n) (n := 1) p) = snd (m := m + n) (n := 1) p
            rw [fst_eq_init, snd_eq_lastCoord]
            have hlast : g (pair (fst (m := m) (n := n + 1) p)
                (h (fst (m := m) (n := n + 1) p))) 0 = lastCoord p := by
              rw [← h2]
              exact (lastCoord_snd_eq (m := m) (n := n) p).symm
            rw [init_eq_pair_fst_init_snd, h1,
              show g (pair (fst (m := m) (n := n + 1) p) (h (fst (m := m) (n := n + 1) p)))
                = fun _ : Fin 1 => (g (pair (fst (m := m) (n := n + 1) p)
                  (h (fst (m := m) (n := n + 1) p)))) 0 from space1_ext, hlast]
        · rintro ⟨h1, h2⟩
          have hinit : init (snd (m := m) (n := n + 1) p) = h (fst (m := m) (n := n + 1) p) := by
            have h0 : h (fst (m := m) (n := n) (init p)) = snd (m := m) (n := n) (init p) := h1
            rw [fst_init p, snd_init p] at h0
            exact h0.symm
          have hlast : g (init p) 0 = lastCoord p := by
            have h0 : g (fst (m := m + n) (n := 1) p) = snd (m := m + n) (n := 1) p := h2
            rw [fst_eq_init, snd_eq_lastCoord] at h0
            have hc := congrArg (fun v : Space 1 => v 0) h0
            simpa using hc
          rw [snocPt_eq_iff]
          refine ⟨hinit, ?_⟩
          rw [init_eq_pair_fst_init_snd, hinit] at hlast
          rw [hlast]
          exact lastCoord_snd_eq (m := m) (n := n) p
      show S.Definable (m + (n + 1)) (graphOf (fun a : Space m => snocPt (h a) ((g (pair a (h a))) 0)))
      rw [hgraph]
      exact lemma_3_1_i_proof S h1def hgd
    · -- the section property
      intro a ha
      have haY : a ∈ projSpace (m := m) (n := n) Y := by
        obtain ⟨q, hqZ, hqa⟩ := ha
        refine ⟨pair a (init (n := n) (snd (m := m) (n := n + 1) q)), ?_, ?_⟩
        · rw [hYdef]
          have hqinit : pair a (init (n := n) (snd (m := m) (n := n + 1) q)) = init q := by
            conv_rhs => rw [init_eq_pair_fst_init_snd (m := m) (n := n) q, hqa]
          have hqeq : pair (init q) (fun _ : Fin 1 => lastCoord q) = q := by
            rw [show (fun _ : Fin 1 => lastCoord q) = snd (m := m + n) (n := 1) q
                from (snd_eq_lastCoord q).symm, eq_pair_init_snd q]
          have hsub : pair a (init (n := n) (snd (m := m) (n := n + 1) q))
              ∈ projSpace (m := m + n) (n := 1) Z := by
            refine ⟨q, hqZ, ?_⟩
            rw [fst_eq_init]
            exact hqinit.symm
          exact hgsec _ hsub
        · show fst (m := m) (n := n) (pair a (init (n := n) (snd (m := m) (n := n + 1) q))) = a
          simp
      have hmem := hhsec a haY
      rw [hYdef] at hmem
      rw [pair_snocPt, snocPt_eq_pair_one]
      rw [show (fun _ : Fin 1 => (g (pair a (h a))) 0) = g (pair a (h a))
        from (space1_ext (x := g (pair a (h a)))).symm]
      exact hmem

end Prop314

/-! ## 10. Proposition 3.14 -/

namespace Prop314

/-- **Proposition 3.14** (Barroero--Widmer, definable choice): a definable family of nonempty
fibres has a definable section. -/
theorem proposition_3_14_proof {m n : ℕ} {Z : Set (Space (m + n))}
    (hZ : S.IsDefinableFamily Z) :
    ∃ f : Space m → Space n, S.IsDefinableMap f ∧
      ∀ a : Space m, a ∈ projSpace Z → pair a (f a) ∈ Z :=
  exists_section S n m Z hZ

/-- **Proposition 3.14**, with the paper's `Γ(f)` over `π(S)`: the graph of the section over the
projection is definable, and lies in `Z`. -/
theorem proposition_3_14_graph_proof {m n : ℕ} {Z : Set (Space (m + n))}
    (hZ : S.IsDefinableFamily Z) :
    ∃ f : Space m → Space n,
      S.Definable (m + n) (graphOnSet f (projSpace Z)) ∧
        ∀ a : Space m, a ∈ projSpace Z → pair a (f a) ∈ Z := by
  obtain ⟨f, hfd, hfsec⟩ := proposition_3_14_proof S hZ
  refine ⟨f, ?_, hfsec⟩
  have h1 : S.Definable m (projSpace Z) := by
    have h := definable_projLast S n hZ
    have hset : {x : Space m | ∃ z : Space n, pair x z ∈ Z} = projSpace Z := by
      ext a
      constructor
      · rintro ⟨z, hz⟩
        exact ⟨pair a z, hz, by simp⟩
      · rintro ⟨q, hq, rfl⟩
        refine ⟨snd (m := m) (n := n) q, ?_⟩
        rw [show pair (fst (m := m) (n := n) q) (snd (m := m) (n := n) q) = q from pair_fst_snd q]
        exact hq
    rwa [hset] at h
  have h2 : S.Definable (m + n) (graphOf f) := hfd
  have hset : graphOnSet f (projSpace Z) = graphOf f ∩ {p : Space (m + n) | fst p ∈ projSpace Z} := by
    ext p
    simp only [graphOnSet, graphOf, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2.symm, h1⟩
    · rintro ⟨h2, h1⟩
      exact ⟨h1, h2.symm⟩
  rw [hset]
  have h2' : S.Definable (m + n) {p : Space (m + n) | fst (m := m) (n := n) p ∈ projSpace Z} :=
    definable_cylFst S n h1
  exact lemma_3_1_i_proof S hfd h2'

end Prop314

/-! ## Axiom audit -/

#print axioms CountingOMinimal.definable_infSet
#print axioms CountingOMinimal.definable_supSet
#print axioms CountingOMinimal.Prop314.definable_selSet
#print axioms CountingOMinimal.Prop314.exists_selSet
#print axioms CountingOMinimal.Prop314.selSet_unique
#print axioms CountingOMinimal.Prop314.exists_section_one
#print axioms CountingOMinimal.Prop314.exists_section
#print axioms CountingOMinimal.Prop314.proposition_3_14_proof
#print axioms CountingOMinimal.Prop314.proposition_3_14_graph_proof

end
end CountingOMinimal
