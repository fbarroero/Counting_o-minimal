/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

The substitution lemma for definable families (§3 infrastructure).

For a definable `G ⊆ ℝ^{n+1}` and a definable map `φ : ℝ^d → ℝ^n`, the set
`{p : ℝ^{d+1} | snocPt (φ (fst p)) (lastCoord p) ∈ G}` is definable: the composition of a
definable family with a definable map.  `Section3/Elementary.lean` has no such closure, and
Propositions 3.12, 3.14 and Theorem 3.6 all need it.
-/
import CountingOMinimal.Section3.Elementary
import CountingOMinimal.Section3Defs

namespace CountingOMinimal

open Set Function

noncomputable section

variable {S : OMinStructure}

/-! ## Two index maps -/

/-- Drop coordinate `d` of `Space (d + 1 + n)`: the index map of `(p, y) ↦ (init p, y)`. -/
def dropIdx (d n : ℕ) (i : Fin (d + n)) : Fin (d + 1 + n) :=
  if h : (i : ℕ) < d then ⟨(i : ℕ), by have := i.isLt; omega⟩
  else ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩

/-- The last `n` coordinates followed by coordinate `d`: the index map of
`(p, y) ↦ (y, lastCoord p)`. -/
def lastThen (d n : ℕ) (i : Fin (n + 1)) : Fin (d + 1 + n) :=
  if h : (i : ℕ) < n then ⟨(d + 1) + (i : ℕ), by have := i.isLt; omega⟩
  else ⟨d, by omega⟩

theorem coordMap_dropIdx {d n : ℕ} (q : Space (d + 1 + n)) :
    coordMap (dropIdx d n) q = pair (fst (fst q)) (snd q) := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    have hidx : dropIdx d n (Fin.castAdd n j)
        = (Fin.castAdd n (Fin.castAdd 1 j) : Fin (d + 1 + n)) := by
      refine Fin.ext ?_
      rw [dropIdx]
      split
      · rfl
      · rename_i h
        exact absurd (show ((Fin.castAdd n j : Fin (d + n)) : ℕ) < d from j.isLt) h
    rw [coordMap_apply, hidx]
    simp only [pair, Fin.append_left, fst]
  · intro j
    have hidx : dropIdx d n (Fin.natAdd d j)
        = (Fin.natAdd (d + 1) j : Fin (d + 1 + n)) := by
      refine Fin.ext ?_
      rw [dropIdx]
      split
      · rename_i h
        exact absurd h (by simp only [Fin.val_natAdd]; omega)
      · simp only [Fin.val_natAdd]
        omega
    rw [coordMap_apply, hidx]
    simp only [pair, Fin.append_right, snd]

theorem coordMap_lastThen {d n : ℕ} (q : Space (d + 1 + n)) :
    coordMap (lastThen d n) q = snocPt (snd q) (lastCoord (fst q)) := by
  funext i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | hlast
  · have hidx : lastThen d n (Fin.castSucc j)
        = (Fin.natAdd (d + 1) j : Fin (d + 1 + n)) := by
      refine Fin.ext ?_
      simp only [lastThen, Fin.val_castSucc, Fin.val_mk, Fin.val_natAdd]
      rw [dif_pos (j.isLt : (j : ℕ) < n)]
    rw [coordMap_apply, hidx]
    show q (Fin.natAdd (d + 1) j) = snocPt (snd q) (lastCoord (fst q)) (Fin.castSucc j)
    rw [show snocPt (snd q) (lastCoord (fst q)) (Fin.castSucc j) = snd q j from
      congrFun (init_snocPt (snd q) (lastCoord (fst q))) j]
    rfl
  · subst hlast
    have hidx : lastThen d n (Fin.last n) = (⟨d, by omega⟩ : Fin (d + 1 + n)) := by
      refine Fin.ext ?_
      simp only [lastThen, Fin.val_last, Fin.val_mk]
      rw [dif_neg (by omega : ¬ n < n)]
    rw [coordMap_apply, hidx]
    show q ⟨d, by omega⟩ = snocPt (snd q) (lastCoord (fst q)) (Fin.last n)
    rw [show snocPt (snd q) (lastCoord (fst q)) (Fin.last n) = lastCoord (fst q) from
      lastCoord_snocPt (snd q) (lastCoord (fst q))]
    show q ⟨d, by omega⟩ = (fst q) (Fin.last d)
    rfl

/-- **Substitution lemma.**  A definable family composed with a definable map stays definable. -/
theorem definable_substitution {d n : ℕ} {G : Set (Space (n + 1))} (hG : S.Definable (n + 1) G)
    {φ : Space d → Space n} (hφ : S.Definable (d + n) (graphOf φ)) :
    S.Definable (d + 1) {p : Space (d + 1) | snocPt (φ (fst p)) (lastCoord p) ∈ G} := by
  have hE1 : S.Definable (d + 1 + n)
      {q : Space (d + 1 + n) | coordMap (dropIdx d n) q ∈ graphOf φ} :=
    definable_coordMap_preimage S (dropIdx d n) hφ
  have hE2 : S.Definable (d + 1 + n)
      {q : Space (d + 1 + n) | coordMap (lastThen d n) q ∈ G} :=
    definable_coordMap_preimage S (lastThen d n) hG
  have hE : S.Definable (d + 1 + n)
      ({q : Space (d + 1 + n) | coordMap (dropIdx d n) q ∈ graphOf φ} ∩
        {q : Space (d + 1 + n) | coordMap (lastThen d n) q ∈ G}) :=
    lemma_3_1_i_proof S hE1 hE2
  have hproj := definable_projLast S n hE
  have hset : {p : Space (d + 1) | ∃ y : Space n, pair p y ∈
      ({q : Space (d + 1 + n) | coordMap (dropIdx d n) q ∈ graphOf φ} ∩
        {q : Space (d + 1 + n) | coordMap (lastThen d n) q ∈ G})}
      = {p : Space (d + 1) | snocPt (φ (fst p)) (lastCoord p) ∈ G} := by
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff]
    constructor
    · rintro ⟨y, h1, h2⟩
      rw [coordMap_dropIdx] at h1
      rw [coordMap_lastThen] at h2
      have h1' : φ (fst p) = y := by simpa [graphOf, fst_pair, snd_pair] using h1
      have h2' : snocPt y (lastCoord p) ∈ G := by simpa [fst_pair, snd_pair] using h2
      rw [← h1'] at h2'
      exact h2'
    · intro hp
      refine ⟨φ (fst p), ?_, ?_⟩
      · rw [coordMap_dropIdx]
        simp [graphOf, fst_pair, snd_pair]
      · rw [coordMap_lastThen]
        simpa [fst_pair, snd_pair] using hp
  rwa [hset] at hproj

end

end CountingOMinimal

/-
Cells are definable (Barroero--Widmer Definition 3.3; the assumption every later §3 statement
makes silently).

`IsCell.definable`: a cell of the interface is definable in `S`.  The `point` and `interval`
constructors are reduced to the `EReal` half-lines, which are semialgebraic (or the whole line);
the `graph` constructor carries definability as a hypothesis; the `ivl` constructor needs the
region between the two `EReal`-valued graphs, built from the graph sets `hfd`, `hgd` by the
substitution/composition lemma `definable_substitution` (`Subst.lean`).
-/

namespace CountingOMinimal

open Set Function

noncomputable section

variable {S : OMinStructure}

/-! ## The swapped order relation -/

/-- The coordinate swap of `Space 2`. -/
def swapIdx2 (i : Fin 2) : Fin 2 := ⟨1 - (i : ℕ), by omega⟩

theorem coordMap_swapIdx2_zero (u : Space 2) : coordMap swapIdx2 u 0 = u 1 :=
  congrArg u (Fin.ext (by simp [swapIdx2]))

theorem coordMap_swapIdx2_one (u : Space 2) : coordMap swapIdx2 u 1 = u 0 :=
  congrArg u (Fin.ext (by simp [swapIdx2]))

/-- `{u : ℝ² | u 1 < u 0}` is definable. -/
theorem definable_lt_swap : S.Definable 2 {u : Space 2 | u 1 < u 0} := by
  have h := definable_coordMap_preimage S swapIdx2 (A := {u : Space 2 | u 0 < u 1}) S.definable_lt
  convert h using 2
  ext u
  constructor
  · intro hu
    simp only [mem_ofPred_eq] at hu ⊢
    simpa only [coordMap_swapIdx2_zero, coordMap_swapIdx2_one] using hu
  · intro hu
    simp only [mem_ofPred_eq] at hu ⊢
    simpa only [coordMap_swapIdx2_zero, coordMap_swapIdx2_one] using hu

/-- The graph of the constant map `ℝ^0 → ℝ` is the singleton. -/
theorem graphOf_const (r : ℝ) :
    graphOf (fun (_ : Space 0) (_ : Fin 1) => r) = {x : Space 1 | x 0 = r} := by
  ext p
  constructor
  · intro hp
    have h0 := congrFun hp 0
    have e : snd (m := 0) (n := 1) p 0 = p 0 := congrArg p (Fin.ext (by simp [Fin.natAdd]))
    rw [e] at h0
    exact h0.symm
  · intro hp
    funext i
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst hi
    have e : snd (m := 0) (n := 1) p 0 = p 0 := congrArg p (Fin.ext (by simp [Fin.natAdd]))
    rw [e]
    exact hp.symm

/-! ## `EReal` half-lines -/

/-- `{x : ℝ | a < x}` for an extended endpoint `a`. -/
theorem definable_ereal_half_gt (a : EReal) : S.Definable 1 {x : Space 1 | a < (x 0 : EReal)} := by
  match a with
  | ⊥ =>
      have h : {x : Space 1 | (⊥ : EReal) < (x 0 : EReal)} = univ := by
        ext x; simp
      rw [h]; exact definable_univ S 1
  | ⊤ =>
      have h : {x : Space 1 | (⊤ : EReal) < (x 0 : EReal)} = ∅ := by
        ext x; simp
      rw [h]; exact S.definable_empty 1
  | ((r : ℝ) : EReal) =>
      have hφ : S.Definable (0 + 1) (graphOf (fun (_ : Space 0) (_ : Fin 1) => r)) := by
        rw [graphOf_const r]
        exact S.definable_point r
      have hsub := definable_substitution (S := S) (d := 0) (n := 1)
        (G := {u : Space 2 | u 0 < u 1}) S.definable_lt hφ
      convert hsub using 2
      ext x
      have e0 : (snocPt (fun (_ : Fin 1) => r) (lastCoord x)) 0 = r := by
        show snocPt (fun (_ : Fin 1) => r) (lastCoord x) (Fin.castSucc 0) = r
        rw [show snocPt (fun (_ : Fin 1) => r) (lastCoord x) (Fin.castSucc (0 : Fin 1))
            = (fun (_ : Fin 1) => r) 0 from congrFun (init_snocPt _ _) 0]
      have e1 : (snocPt (fun (_ : Fin 1) => r) (lastCoord x)) 1 = x 0 := by
        show snocPt (fun (_ : Fin 1) => r) (lastCoord x) (Fin.last 1) = x 0
        rw [show snocPt (fun (_ : Fin 1) => r) (lastCoord x) (Fin.last 1)
            = lastCoord x from lastCoord_snocPt _ _]
        rfl
      show ((r : EReal) < (x 0 : EReal)) ↔ (snocPt (fun (_ : Fin 1) => r) (lastCoord x)) 0
        < (snocPt (fun (_ : Fin 1) => r) (lastCoord x)) 1
      rw [e0, e1]
      exact EReal.coe_lt_coe_iff

/-- `{x : ℝ | x < b}` for an extended endpoint `b`. -/
theorem definable_ereal_half_lt (b : EReal) : S.Definable 1 {x : Space 1 | (x 0 : EReal) < b} := by
  match b with
  | ⊥ =>
      have h : {x : Space 1 | (x 0 : EReal) < (⊥ : EReal)} = ∅ := by
        ext x; simp
      rw [h]; exact S.definable_empty 1
  | ⊤ =>
      have h : {x : Space 1 | (x 0 : EReal) < (⊤ : EReal)} = univ := by
        ext x; simp
      rw [h]; exact definable_univ S 1
  | ((r : ℝ) : EReal) =>
      have hφ : S.Definable (0 + 1) (graphOf (fun (_ : Space 0) (_ : Fin 1) => r)) := by
        rw [graphOf_const r]
        exact S.definable_point r
      have hsub := definable_substitution (S := S) (d := 0) (n := 1)
        (G := {u : Space 2 | u 1 < u 0}) definable_lt_swap hφ
      convert hsub using 2
      ext x
      have e0 : (snocPt (fun (_ : Fin 1) => r) (lastCoord x)) 0 = r := by
        show snocPt (fun (_ : Fin 1) => r) (lastCoord x) (Fin.castSucc 0) = r
        rw [show snocPt (fun (_ : Fin 1) => r) (lastCoord x) (Fin.castSucc (0 : Fin 1))
            = (fun (_ : Fin 1) => r) 0 from congrFun (init_snocPt _ _) 0]
      have e1 : (snocPt (fun (_ : Fin 1) => r) (lastCoord x)) 1 = x 0 := by
        show snocPt (fun (_ : Fin 1) => r) (lastCoord x) (Fin.last 1) = x 0
        rw [show snocPt (fun (_ : Fin 1) => r) (lastCoord x) (Fin.last 1)
            = lastCoord x from lastCoord_snocPt _ _]
        rfl
      show ((x 0 : EReal) < (r : EReal)) ↔ (snocPt (fun (_ : Fin 1) => r) (lastCoord x)) 1
        < (snocPt (fun (_ : Fin 1) => r) (lastCoord x)) 0
      rw [e0, e1]
      exact EReal.coe_lt_coe_iff

/-! ## `EReal`-valued graphs and the region between two graphs -/

/-- Every extended real is `⊥`, a real, or `⊤`. -/
theorem ereal_trichotomy (a : EReal) : a = ⊥ ∨ (∃ r : ℝ, a = (r : EReal)) ∨ a = ⊤ := by
  match a with
  | ⊥ => exact Or.inl rfl
  | ⊤ => exact Or.inr (Or.inr rfl)
  | ((r : ℝ) : EReal) => exact Or.inr (Or.inl ⟨r, rfl⟩)

/-- For `a ≠ ⊤`, `a` is below the real `t` iff it is `⊥` or a real below `t`. -/
theorem ereal_lt_coe_iff (a : EReal) (t : ℝ) (hne : a ≠ ⊤) :
    a < (t : EReal) ↔ a = ⊥ ∨ ∃ s : ℝ, a = (s : EReal) ∧ s < t := by
  rcases ereal_trichotomy a with rfl | ⟨s, rfl⟩ | rfl
  · simp
  · rw [EReal.coe_lt_coe_iff]
    constructor
    · intro h; exact Or.inr ⟨s, rfl, h⟩
    · rintro (h | ⟨s', hs', h⟩)
      · exact absurd h (by simp)
      · have hss : s = s' := EReal.coe_injective hs'
        subst hss
        exact h
  · exact absurd rfl hne

/-- For `b ≠ ⊥`, a real is below `b` iff `b = ⊤` or `b` is a real above it. -/
theorem ereal_coe_lt_iff (b : EReal) (t : ℝ) (hne : b ≠ ⊥) :
    (t : EReal) < b ↔ b = ⊤ ∨ ∃ s : ℝ, b = (s : EReal) ∧ t < s := by
  rcases ereal_trichotomy b with rfl | ⟨s, rfl⟩ | rfl
  · exact absurd rfl hne
  · rw [EReal.coe_lt_coe_iff]
    constructor
    · intro h; exact Or.inr ⟨s, rfl, h⟩
    · rintro (h | ⟨s', hs', h⟩)
      · exact absurd h (by simp)
      · have hss : s = s' := EReal.coe_injective hs'
        subst hss
        exact h
  · simp

/-- `init` of an appended single coordinate. -/
theorem init_pair_one_cell {n : ℕ} (x : Space n) (z : Space 1) : init (pair x z) = x := by
  funext i
  show pair x z (Fin.castSucc i) = x i
  rw [pair]
  exact Fin.append_left x z i

/-- The last coordinate of an appended single coordinate. -/
theorem lastCoord_pair_one_cell {n : ℕ} (x : Space n) (z : Space 1) : lastCoord (pair x z) = z 0 := by
  have h : lastCoord (pair x z) = (snd (m := n) (n := 1) (pair x z)) 0 := rfl
  rw [h, snd_pair]

/-- The locus where an `EReal`-valued definable function equals `⊥`, on the set where it is
finite or `⊥`. -/
theorem definable_ereal_bot {n : ℕ} {X : Set (Space n)} {f : Space n → EReal}
    (hX : S.Definable n X)
    (hf : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧ (lastCoord p : EReal) = f (init p)})
    (hne : ∀ x ∈ X, f x ≠ ⊤) :
    S.Definable n {x : Space n | x ∈ X ∧ f x = ⊥} := by
  -- the projection of the graph of `f` onto the parameter space
  have hproj : S.Definable n
      {x : Space n | ∃ z : Space 1, pair x z ∈
        {p : Space (n + 1) | init p ∈ X ∧ (lastCoord p : EReal) = f (init p)}} :=
    definable_projLast S 1 hf
  have hset : {x : Space n | ∃ z : Space 1, pair x z ∈
        {p : Space (n + 1) | init p ∈ X ∧ (lastCoord p : EReal) = f (init p)}}
      = {x : Space n | x ∈ X ∧ ∃ s : ℝ, f x = (s : EReal)} := by
    ext x
    constructor
    · rintro ⟨z, hz⟩
      simp only [mem_ofPred_eq] at hz
      rw [init_pair_one_cell, lastCoord_pair_one_cell] at hz
      exact ⟨hz.1, z 0, hz.2.symm⟩
    · rintro ⟨hx, s, hs⟩
      refine ⟨fun _ => s, ?_⟩
      simp only [mem_ofPred_eq]
      rw [init_pair_one_cell, lastCoord_pair_one_cell]
      exact ⟨hx, hs.symm⟩
  rw [hset] at hproj
  have hcompl : S.Definable n ({x : Space n | x ∈ X ∧ ∃ s : ℝ, f x = (s : EReal)})ᶜ :=
    S.definable_compl n hproj
  have h := lemma_3_1_i_proof S hX hcompl
  convert h using 2
  ext x
  constructor
  · rintro ⟨hx, hbot⟩
    refine ⟨hx, ?_⟩
    rintro ⟨-, ⟨s, hs⟩⟩
    rw [hbot] at hs
    exact absurd hs.symm (by simp)
  · rintro ⟨hx, hcon⟩
    refine ⟨hx, ?_⟩
    rcases ereal_trichotomy (f x) with hbot | ⟨s, hs⟩ | htop
    · exact hbot
    · exact absurd ⟨hx, s, hs⟩ hcon
    · exact absurd htop (hne x hx)

/-- The first block of `snocPt`. -/
theorem fst_snocPt {n : ℕ} (p : Space (n + 1)) (t : ℝ) :
    fst (m := n + 1) (n := 1) (snocPt p t) = p := by
  funext i
  show snocPt p t (Fin.castAdd 1 i) = p i
  rw [show snocPt p t (Fin.castAdd 1 i) = p i from congrFun (init_snocPt p t) i]

/-- The last coordinate of `snocPt`. -/
theorem snd_snocPt {n : ℕ} (p : Space (n + 1)) (t : ℝ) :
    (snd (m := n + 1) (n := 1) (snocPt p t)) 0 = t := by
  have h : (snd (m := n + 1) (n := 1) (snocPt p t)) 0 = lastCoord (snocPt p t) := rfl
  rw [h, lastCoord_snocPt]

/-- The last two coordinates of `Space (n+1+1)` are `lastCoord` of the first block and
`lastCoord` of the point. -/
theorem lastTwo_zero {n : ℕ} (q : Space (n + 1 + 1)) :
    (snd (m := n) (n := 2) q) 0 = lastCoord (fst (m := n + 1) (n := 1) q) := rfl

theorem lastTwo_one {n : ℕ} (q : Space (n + 1 + 1)) :
    (snd (m := n) (n := 2) q) 1 = lastCoord q := rfl

/-- `{q : ℝ^{n+2} | s < t}` where `t` is the last coordinate of the first block and `s` the
last coordinate of `q`. -/
theorem definable_lastTwo_lt_swap {n : ℕ} :
    S.Definable (n + 1 + 1)
      {q : Space (n + 1 + 1) | lastCoord q < lastCoord (fst (m := n + 1) (n := 1) q)} := by
  have h := definable_cylSnd S n (N := 2) (A := {u : Space 2 | u 1 < u 0}) definable_lt_swap
  convert h using 2
  ext q
  simp only [mem_ofPred_eq]
  constructor <;> intro hq <;> exact hq

/-- `{q : ℝ^{n+2} | t < s}`. -/
theorem definable_lastTwo_lt {n : ℕ} :
    S.Definable (n + 1 + 1)
      {q : Space (n + 1 + 1) | lastCoord (fst (m := n + 1) (n := 1) q) < lastCoord q} := by
  have h := definable_cylSnd S n (N := 2) (A := {u : Space 2 | u 0 < u 1}) S.definable_lt
  convert h using 2
  ext q
  simp only [mem_ofPred_eq]
  constructor <;> intro hq <;> exact hq

/-- The set `f (init p) < lastCoord p` on the locus where `f` is not `⊤`. -/
theorem definable_ereal_lt_coe {n : ℕ} {X : Set (Space n)} {f : Space n → EReal}
    (hX : S.Definable n X)
    (hf : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧ (lastCoord p : EReal) = f (init p)})
    (hne : ∀ x ∈ X, f x ≠ ⊤) :
    S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧ f (init p) < (lastCoord p : EReal)} := by
  -- the locus where `f = ⊥`
  have hbot := definable_ereal_bot hX hf hne
  have hbotcyl : S.Definable (n + 1)
      {p : Space (n + 1) | init p ∈ {x : Space n | x ∈ X ∧ f x = ⊥}} :=
    definable_cylFst S 1 (N := n) hbot
  -- the finite part: `∃ s, (init p, s) ∈ graph(f) ∧ s < lastCoord p`
  have hA : S.Definable (n + 1 + 1)
      {q : Space (n + 1 + 1) | coordMap (dropIdx n 1) q ∈
        {p : Space (n + 1) | init p ∈ X ∧ (lastCoord p : EReal) = f (init p)}} :=
    definable_coordMap_preimage S (dropIdx n 1) hf
  have hB : S.Definable (n + 1 + 1)
      {q : Space (n + 1 + 1) | lastCoord q < lastCoord (fst (m := n + 1) (n := 1) q)} :=
    definable_lastTwo_lt_swap
  have hfin : S.Definable (n + 1) {p : Space (n + 1) |
      ∃ t : ℝ, snocPt p t ∈ ({q : Space (n + 1 + 1) | coordMap (dropIdx n 1) q ∈
        {p : Space (n + 1) | init p ∈ X ∧ (lastCoord p : EReal) = f (init p)}} ∩
        {q : Space (n + 1 + 1) | lastCoord q < lastCoord (fst (m := n + 1) (n := 1) q)})} :=
    S.definable_proj (n + 1) (lemma_3_1_i_proof S hA hB)
  have hunion : S.Definable (n + 1) ({p : Space (n + 1) |
      init p ∈ {x : Space n | x ∈ X ∧ f x = ⊥}} ∪
      {p : Space (n + 1) | ∃ t : ℝ, snocPt p t ∈ ({q : Space (n + 1 + 1) |
        coordMap (dropIdx n 1) q ∈ {p : Space (n + 1) | init p ∈ X ∧ (lastCoord p : EReal) = f (init p)}} ∩
        {q : Space (n + 1 + 1) | lastCoord q < lastCoord (fst (m := n + 1) (n := 1) q)})}) :=
    S.definable_union (n + 1) hbotcyl hfin
  have hcylX : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X} :=
    definable_cylFst S 1 (N := n) hX
  have hmain := lemma_3_1_i_proof S hcylX hunion
  have hset : ({p : Space (n + 1) | init p ∈ X} ∩
      ({p : Space (n + 1) | init p ∈ {x : Space n | x ∈ X ∧ f x = ⊥}} ∪
        {p : Space (n + 1) | ∃ t : ℝ, snocPt p t ∈ ({q : Space (n + 1 + 1) |
          coordMap (dropIdx n 1) q ∈ {p : Space (n + 1) | init p ∈ X ∧ (lastCoord p : EReal) = f (init p)}} ∩
          {q : Space (n + 1 + 1) | lastCoord q < lastCoord (fst (m := n + 1) (n := 1) q)})}))
      = {p : Space (n + 1) | init p ∈ X ∧ f (init p) < (lastCoord p : EReal)} := by
    ext p
    constructor
    · rintro ⟨hx, hb | hf⟩
      · have hb' : init p ∈ X ∧ f (init p) = ⊥ := hb
        refine ⟨hx, ?_⟩
        calc f (init p) = ⊥ := hb'.2
          _ < (lastCoord p : EReal) := EReal.bot_lt_coe _
      · obtain ⟨t, ht⟩ := hf
        rw [mem_inter_iff] at ht
        obtain ⟨h1, h2⟩ := ht
        refine ⟨hx, ?_⟩
        have h1' : init (coordMap (dropIdx n 1) (snocPt p t)) ∈ X ∧
            (lastCoord (coordMap (dropIdx n 1) (snocPt p t)) : EReal) =
              f (init (coordMap (dropIdx n 1) (snocPt p t))) := h1
        rw [coordMap_dropIdx] at h1'
        rw [init_pair_one_cell, lastCoord_pair_one_cell, fst_snocPt, snd_snocPt] at h1'
        have h2' : lastCoord (snocPt p t) < lastCoord (fst (m := n + 1) (n := 1) (snocPt p t)) := h2
        rw [lastCoord_snocPt, fst_snocPt] at h2'
        calc f (init p) = (t : EReal) := h1'.2.symm
          _ < (lastCoord p : EReal) := EReal.coe_lt_coe_iff.mpr h2'
    · rintro ⟨hx, hlt⟩
      refine ⟨hx, ?_⟩
      have hx' : init p ∈ X := hx
      have hne' : f (init p) ≠ ⊤ := hne _ hx'
      rcases (ereal_lt_coe_iff (f (init p)) (lastCoord p) hne').mp hlt with hb | ⟨s, hs, hlt'⟩
      · exact Or.inl ⟨hx', hb⟩
      · refine Or.inr ⟨s, ?_⟩
        refine ⟨?_, ?_⟩
        · show init (coordMap (dropIdx n 1) (snocPt p s)) ∈ X ∧
            (lastCoord (coordMap (dropIdx n 1) (snocPt p s)) : EReal) =
              f (init (coordMap (dropIdx n 1) (snocPt p s)))
          rw [coordMap_dropIdx]
          rw [init_pair_one_cell, lastCoord_pair_one_cell, fst_snocPt, snd_snocPt]
          exact ⟨hx', hs.symm⟩
        · show lastCoord (snocPt p s) < lastCoord (fst (m := n + 1) (n := 1) (snocPt p s))
          rw [lastCoord_snocPt, fst_snocPt]
          exact hlt'
  rw [hset] at hmain
  exact hmain

/-- The locus where an `EReal`-valued definable function equals `⊤`, on the set where it is
finite or `⊤`. -/
theorem definable_ereal_top {n : ℕ} {X : Set (Space n)} {g : Space n → EReal}
    (hX : S.Definable n X)
    (hg : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧ (lastCoord p : EReal) = g (init p)})
    (hne : ∀ x ∈ X, g x ≠ ⊥) :
    S.Definable n {x : Space n | x ∈ X ∧ g x = ⊤} := by
  have hproj : S.Definable n
      {x : Space n | ∃ z : Space 1, pair x z ∈
        {p : Space (n + 1) | init p ∈ X ∧ (lastCoord p : EReal) = g (init p)}} :=
    definable_projLast S 1 hg
  have hset : {x : Space n | ∃ z : Space 1, pair x z ∈
        {p : Space (n + 1) | init p ∈ X ∧ (lastCoord p : EReal) = g (init p)}}
      = {x : Space n | x ∈ X ∧ ∃ s : ℝ, g x = (s : EReal)} := by
    ext x
    constructor
    · rintro ⟨z, hz⟩
      simp only [mem_ofPred_eq] at hz
      rw [init_pair_one_cell, lastCoord_pair_one_cell] at hz
      exact ⟨hz.1, z 0, hz.2.symm⟩
    · rintro ⟨hx, s, hs⟩
      refine ⟨fun _ => s, ?_⟩
      simp only [mem_ofPred_eq]
      rw [init_pair_one_cell, lastCoord_pair_one_cell]
      exact ⟨hx, hs.symm⟩
  rw [hset] at hproj
  have hcompl : S.Definable n ({x : Space n | x ∈ X ∧ ∃ s : ℝ, g x = (s : EReal)})ᶜ :=
    S.definable_compl n hproj
  have h := lemma_3_1_i_proof S hX hcompl
  convert h using 2
  ext x
  constructor
  · rintro ⟨hx, htop⟩
    refine ⟨hx, ?_⟩
    rintro ⟨-, ⟨s, hs⟩⟩
    rw [htop] at hs
    exact absurd hs.symm (by simp)
  · rintro ⟨hx, hcon⟩
    refine ⟨hx, ?_⟩
    rcases ereal_trichotomy (g x) with hbot | ⟨s, hs⟩ | htop
    · exact absurd hbot (hne x hx)
    · exact absurd ⟨hx, s, hs⟩ hcon
    · exact htop

/-- The set `lastCoord p < g (init p)` on the locus where `g` is not `⊥`. -/
theorem definable_ereal_coe_lt {n : ℕ} {X : Set (Space n)} {g : Space n → EReal}
    (hX : S.Definable n X)
    (hg : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧ (lastCoord p : EReal) = g (init p)})
    (hne : ∀ x ∈ X, g x ≠ ⊥) :
    S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧ (lastCoord p : EReal) < g (init p)} := by
  have htop := definable_ereal_top hX hg hne
  have htopcyl : S.Definable (n + 1)
      {p : Space (n + 1) | init p ∈ {x : Space n | x ∈ X ∧ g x = ⊤}} :=
    definable_cylFst S 1 (N := n) htop
  have hA : S.Definable (n + 1 + 1)
      {q : Space (n + 1 + 1) | coordMap (dropIdx n 1) q ∈
        {p : Space (n + 1) | init p ∈ X ∧ (lastCoord p : EReal) = g (init p)}} :=
    definable_coordMap_preimage S (dropIdx n 1) hg
  have hB : S.Definable (n + 1 + 1)
      {q : Space (n + 1 + 1) | lastCoord (fst (m := n + 1) (n := 1) q) < lastCoord q} :=
    definable_lastTwo_lt
  have hfin : S.Definable (n + 1) {p : Space (n + 1) |
      ∃ t : ℝ, snocPt p t ∈ ({q : Space (n + 1 + 1) | coordMap (dropIdx n 1) q ∈
        {p : Space (n + 1) | init p ∈ X ∧ (lastCoord p : EReal) = g (init p)}} ∩
        {q : Space (n + 1 + 1) | lastCoord (fst (m := n + 1) (n := 1) q) < lastCoord q})} :=
    S.definable_proj (n + 1) (lemma_3_1_i_proof S hA hB)
  have hunion : S.Definable (n + 1) ({p : Space (n + 1) |
      init p ∈ {x : Space n | x ∈ X ∧ g x = ⊤}} ∪
      {p : Space (n + 1) | ∃ t : ℝ, snocPt p t ∈ ({q : Space (n + 1 + 1) |
        coordMap (dropIdx n 1) q ∈ {p : Space (n + 1) | init p ∈ X ∧ (lastCoord p : EReal) = g (init p)}} ∩
        {q : Space (n + 1 + 1) | lastCoord (fst (m := n + 1) (n := 1) q) < lastCoord q})}) :=
    S.definable_union (n + 1) htopcyl hfin
  have hcylX : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X} :=
    definable_cylFst S 1 (N := n) hX
  have hmain := lemma_3_1_i_proof S hcylX hunion
  have hset : ({p : Space (n + 1) | init p ∈ X} ∩
      ({p : Space (n + 1) | init p ∈ {x : Space n | x ∈ X ∧ g x = ⊤}} ∪
        {p : Space (n + 1) | ∃ t : ℝ, snocPt p t ∈ ({q : Space (n + 1 + 1) |
          coordMap (dropIdx n 1) q ∈ {p : Space (n + 1) | init p ∈ X ∧ (lastCoord p : EReal) = g (init p)}} ∩
          {q : Space (n + 1 + 1) | lastCoord (fst (m := n + 1) (n := 1) q) < lastCoord q})}))
      = {p : Space (n + 1) | init p ∈ X ∧ (lastCoord p : EReal) < g (init p)} := by
    ext p
    constructor
    · rintro ⟨hx, hb | hf⟩
      · have hb' : init p ∈ X ∧ g (init p) = ⊤ := hb
        refine ⟨hx, ?_⟩
        calc (lastCoord p : EReal) < ⊤ := EReal.coe_lt_top _
          _ = g (init p) := hb'.2.symm
      · obtain ⟨t, ht⟩ := hf
        rw [mem_inter_iff] at ht
        obtain ⟨h1, h2⟩ := ht
        refine ⟨hx, ?_⟩
        have h2' : lastCoord (fst (m := n + 1) (n := 1) (snocPt p t)) < lastCoord (snocPt p t) := h2
        rw [fst_snocPt, lastCoord_snocPt] at h2'
        have h1' : init (coordMap (dropIdx n 1) (snocPt p t)) ∈ X ∧
            (lastCoord (coordMap (dropIdx n 1) (snocPt p t)) : EReal) =
              g (init (coordMap (dropIdx n 1) (snocPt p t))) := h1
        rw [coordMap_dropIdx] at h1'
        rw [init_pair_one_cell, lastCoord_pair_one_cell, fst_snocPt, snd_snocPt] at h1'
        calc (lastCoord p : EReal) < (t : EReal) := EReal.coe_lt_coe_iff.mpr h2'
          _ = g (init p) := h1'.2
    · rintro ⟨hx, hlt⟩
      refine ⟨hx, ?_⟩
      have hx' : init p ∈ X := hx
      have hne' : g (init p) ≠ ⊥ := hne _ hx'
      rcases (ereal_coe_lt_iff (g (init p)) (lastCoord p) hne').mp hlt with htop | ⟨s, hs, hlt'⟩
      · exact Or.inl ⟨hx', htop⟩
      · refine Or.inr ⟨s, ?_⟩
        refine ⟨?_, ?_⟩
        · show init (coordMap (dropIdx n 1) (snocPt p s)) ∈ X ∧
            (lastCoord (coordMap (dropIdx n 1) (snocPt p s)) : EReal) =
              g (init (coordMap (dropIdx n 1) (snocPt p s)))
          rw [coordMap_dropIdx]
          rw [init_pair_one_cell, lastCoord_pair_one_cell, fst_snocPt, snd_snocPt]
          exact ⟨hx', hs.symm⟩
        · show lastCoord (fst (m := n + 1) (n := 1) (snocPt p s)) < lastCoord (snocPt p s)
          rw [fst_snocPt, lastCoord_snocPt]
          exact hlt'
  rw [hset] at hmain
  exact hmain

/-- **Every cell of the interface is definable.** -/
theorem IsCell.definable (S : OMinStructure) :
    ∀ {n d : ℕ} {C : Set (Space n)}, IsCell S n C d → S.Definable n C
  | _, _, _, .point r => S.definable_point r
  | _, _, _, .interval a b _h =>
      lemma_3_1_i_proof S (definable_ereal_half_gt a) (definable_ereal_half_lt b)
  | _, _, _, .graph _hX _hf hd => hd
  | _, _, _, @IsCell.ivl _ n X _d f g _hX _hf _hg hfd hgd hfg => by
      have ih : S.Definable n X := IsCell.definable S (n := n) (C := X) (d := _d) _hX
      have hfd' : S.Definable (n + 1)
          {p : Space (n + 1) | init p ∈ X ∧ (lastCoord p : EReal) = f (init p)} := by
        convert hfd using 2
        ext p
        exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩
      have hgd' : S.Definable (n + 1)
          {p : Space (n + 1) | init p ∈ X ∧ (lastCoord p : EReal) = g (init p)} := by
        convert hgd using 2
        ext p
        exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩
      have hne_f : ∀ x ∈ X, f x ≠ ⊤ := by
        intro x hx hcon
        have h := hfg x hx
        rw [hcon] at h
        exact absurd h (by simp)
      have hne_g : ∀ x ∈ X, g x ≠ ⊥ := by
        intro x hx hcon
        have h := hfg x hx
        rw [hcon] at h
        exact absurd h (by simp)
      have h1 := definable_ereal_lt_coe (S := S) (X := X) (f := f) ih hfd' hne_f
      have h2 := definable_ereal_coe_lt (S := S) (X := X) (g := g) ih hgd' hne_g
      have hcyl : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X} :=
        definable_cylFst S 1 (N := n) ih
      have hmain := lemma_3_1_i_proof S hcyl (lemma_3_1_i_proof S h1 h2)
      have hset : ({p : Space (n + 1) | init p ∈ X} ∩
          ({p : Space (n + 1) | init p ∈ X ∧ f (init p) < (lastCoord p : EReal)} ∩
            {p : Space (n + 1) | init p ∈ X ∧ (lastCoord p : EReal) < g (init p)}))
          = {p : Space (n + 1) | init p ∈ X ∧ f (init p) < (lastCoord p : EReal) ∧
              (lastCoord p : EReal) < g (init p)} := by
        ext p
        constructor
        · rintro ⟨hx, ⟨-, h1'⟩, ⟨-, h2'⟩⟩
          exact ⟨hx, h1', h2'⟩
        · rintro ⟨hx, h1', h2'⟩
          exact ⟨hx, ⟨hx, h1'⟩, ⟨hx, h2'⟩⟩
      rw [hset] at hmain
      exact hmain

end

end CountingOMinimal
