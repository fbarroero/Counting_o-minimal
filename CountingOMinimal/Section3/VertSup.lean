/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# The supremum of a definable family of nonempty bounded-above real fibres is definable

Member m5 of swarm `smxd6bnni`, direction `d2`.

lean-OMIN proves this as `OMinStructure.definableFiberSup`
(`Chapter2/VerticalMonotonicity.lean`) and uses it to turn the definable *set* of "first
continuity+monotonicity heights" into a definable *function*.  Our interface has no
`RnEncoding`, so the proof here is written directly against `Space`, using the coordinate
toolkit of `Interface.lean`.

The graph of `x ↦ sSup (fibre at x)` is cut out by the first-order characterisation of a least
upper bound: `r` is an upper bound of its fibre and nothing smaller is one.  Because `sSup` of a
nonempty bounded-above set is its least upper bound, this pins `r` down, so the set is a graph.

No `sorry`, no `axiom`, no `native_decide`; nothing from the statement layer.
-/
import CountingOMinimal.Section3.OpenContinuity

open Set Function
namespace CountingOMinimal
noncomputable section

variable {S : OMinStructure}

/-- The real fibre of `A ⊆ Space (m+1)` over `x : Space m`. -/
def rfibVC {m : ℕ} (A : Set (Space (m + 1))) (x : Space m) : Set ℝ := {t : ℝ | snocPt x t ∈ A}

theorem mem_rfibVC {m : ℕ} {A : Set (Space (m + 1))} {x : Space m} {t : ℝ} :
    t ∈ rfibVC A x ↔ snocPt x t ∈ A := Iff.rfl

/-! ## 1. The index map `(q, u) ↦ (init q, u)` -/

/-- The coordinates of `q` except its last, read inside `Space ((m+1)+1)`. -/
def initIdxA (m : ℕ) : Fin m → Fin ((m + 1) + 1) := fun i => Fin.castAdd 2 i

/-- The coordinate of `u`, read inside `Space ((m+1)+1)`. -/
def initIdxB (m : ℕ) : Fin 1 → Fin ((m + 1) + 1) := fun _ => Fin.natAdd (m + 1) (0 : Fin 1)

/-- `(q, u) ↦ (init q, u)`, as an index map out of `Space ((m+1)+1)`. -/
def initIdx (m : ℕ) : Fin (m + 1) → Fin ((m + 1) + 1) := Fin.append (initIdxA m) (initIdxB m)

theorem coordMap_initIdx {m : ℕ} (q : Space (m + 1)) (u : Space 1) :
    coordMap (initIdx m) (pair q u : Space ((m + 1) + 1)) = snocPt (init q) (u 0) := by
  have e1 : coordMap (initIdxA m) (pair q u : Space ((m + 1) + 1)) =
      fun i : Fin m => q (Fin.castAdd 1 i) := by
    funext i; simp [coordMap, initIdxA]
  have e2 : coordMap (initIdxB m) (pair q u : Space ((m + 1) + 1)) = u := by
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp [coordMap, initIdxB]
  rw [initIdx, coordMap_append (q := pair q u), e1, e2]
  funext i
  refine Fin.addCases (m := m) (n := 1) (fun j => ?_) (fun j => ?_) i
  · simp [coordMap]
  · have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    simp [coordMap]

/-- The index of the last coordinate of `q` inside `Space ((m+1)+1)`. -/
def inIdx (m : ℕ) : Fin ((m + 1) + 1) := Fin.castAdd 1 (Fin.natAdd m (0 : Fin 1))

/-- The index of the extra coordinate inside `Space ((m+1)+1)`. -/
def outIdx (m : ℕ) : Fin ((m + 1) + 1) := Fin.natAdd (m + 1) (0 : Fin 1)

/-! ## 2. Nonemptiness of the fibre -/

/-- `{q : Space (m+1) | (rfibVC A (init q)).Nonempty}` is definable. -/
theorem definable_rfib_nonempty {m : ℕ} {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A) :
    S.Definable (m + 1) {q : Space (m + 1) | (rfibVC A (init q)).Nonempty} := by
  have hbody : S.Definable ((m + 1) + 1)
      {y : Space ((m + 1) + 1) | coordMap (initIdx m) y ∈ A} :=
    definable_coordMap_preimage S (initIdx m) hA
  have hp := definable_projLast S 1 hbody
  have hset : {q : Space (m + 1) | ∃ z : Space 1,
        pair q z ∈ {y : Space ((m + 1) + 1) | coordMap (initIdx m) y ∈ A}}
      = {q : Space (m + 1) | (rfibVC A (init q)).Nonempty} := by
    ext q
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz⟩
      rw [coordMap_initIdx] at hz
      exact ⟨z 0, hz⟩
    · rintro ⟨t, ht⟩
      exact ⟨fun _ => t, by rw [coordMap_initIdx]; exact ht⟩
  rwa [hset] at hp

/-! ## 3. Upper bounds of the fibre -/

/-- The points of `Space (m+1)` that are **not** upper bounds of their own fibre: some fibre
point lies strictly above the last coordinate. -/
def notUB {m : ℕ} (A : Set (Space (m + 1))) : Set (Space (m + 1)) :=
  {q | ∃ z : Space 1, coordMap (initIdx m) (pair q z : Space ((m + 1) + 1)) ∈ A ∧
    lastCoord q < z 0}

theorem mem_notUB_iff {m : ℕ} {A : Set (Space (m + 1))} {q : Space (m + 1)} :
    q ∈ notUB A ↔ ∃ t : ℝ, snocPt (init q) t ∈ A ∧ lastCoord q < t := by
  constructor
  · rintro ⟨z, h1, h2⟩
    rw [coordMap_initIdx] at h1
    exact ⟨z 0, h1, h2⟩
  · rintro ⟨t, ht, htr⟩
    exact ⟨fun _ => t, by rw [coordMap_initIdx]; exact ht, htr⟩

theorem definable_notUB {m : ℕ} {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A) :
    S.Definable (m + 1) (notUB A) := by
  have h1 : S.Definable ((m + 1) + 1)
      {y : Space ((m + 1) + 1) | coordMap (initIdx m) y ∈ A} :=
    definable_coordMap_preimage S (initIdx m) hA
  have h2 : S.Definable ((m + 1) + 1)
      {y : Space ((m + 1) + 1) | y (inIdx m) < y (outIdx m)} :=
    definable_coordLt S _ _
  have h := lemma_3_1_i_proof S h1 h2
  have hp := definable_projLast S 1 h
  have hset : {q : Space (m + 1) | ∃ z : Space 1, pair q z ∈
      ({y : Space ((m + 1) + 1) | coordMap (initIdx m) y ∈ A} ∩
        {y : Space ((m + 1) + 1) | y (inIdx m) < y (outIdx m)})}
      = notUB A := by
    ext q
    simp only [mem_ofPred_eq, mem_inter_iff, notUB, inIdx, outIdx, lastCoord_eq_apply,
      pair_apply_natAdd, pair_apply_castAdd]
  rwa [hset] at hp

/-- The points of `Space (m+1)` that are upper bounds of their own fibre. -/
def ubSet {m : ℕ} (A : Set (Space (m + 1))) : Set (Space (m + 1)) :=
  {q | lastCoord q ∈ upperBounds (rfibVC A (init q))}

theorem mem_ubSet_iff {m : ℕ} {A : Set (Space (m + 1))} {q : Space (m + 1)} :
    q ∈ ubSet A ↔ ∀ t : ℝ, snocPt (init q) t ∈ A → t ≤ lastCoord q :=
  Iff.rfl

theorem notMem_notUB_iff {m : ℕ} {A : Set (Space (m + 1))} {q : Space (m + 1)} :
    q ∉ notUB A ↔ lastCoord q ∈ upperBounds (rfibVC A (init q)) := by
  constructor
  · intro h
    rw [mem_upperBounds]
    intro t ht
    by_contra hlt
    rw [not_le] at hlt
    exact h (mem_notUB_iff.mpr ⟨t, ht, hlt⟩)
  · intro h hmem
    obtain ⟨t, ht, hlt⟩ := mem_notUB_iff.mp hmem
    exact absurd (mem_upperBounds.1 h t ht) (not_le.mpr hlt)

theorem definable_ubSet {m : ℕ} {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A) :
    S.Definable (m + 1) (ubSet A) := by
  have h := definable_notUB (S := S) hA
  have hc := S.definable_compl (m + 1) h
  have hset : (notUB A)ᶜ = ubSet A := by
    ext q
    rw [mem_compl_iff, notMem_notUB_iff]
    rfl
  rwa [hset] at hc

/-! ## 4. The supremal graph -/

/-- `lastCoord p` is the supremum of the fibre over `init p`. -/
def supGraph {m : ℕ} (A : Set (Space (m + 1))) : Set (Space (m + 1)) :=
  {p | lastCoord p = sSup (rfibVC A (init p))}

/-- "Some upper bound is strictly below the value". -/
def smallSet {m : ℕ} (A : Set (Space (m + 1))) : Set (Space (m + 1)) :=
  {q | ∃ z : Space 1, coordMap (initIdx m) (pair q z : Space ((m + 1) + 1)) ∈ ubSet A ∧
    z 0 < lastCoord q}

theorem mem_smallSet_iff {m : ℕ} {A : Set (Space (m + 1))} {q : Space (m + 1)} :
    q ∈ smallSet A ↔ ∃ t : ℝ, snocPt (init q) t ∈ ubSet A ∧ t < lastCoord q := by
  constructor
  · rintro ⟨z, h1, h2⟩
    rw [coordMap_initIdx] at h1
    exact ⟨z 0, h1, h2⟩
  · rintro ⟨t, ht, htr⟩
    exact ⟨fun _ => t, by rw [coordMap_initIdx]; exact ht, htr⟩

theorem definable_smallSet {m : ℕ} {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A) :
    S.Definable (m + 1) (smallSet A) := by
  have h1 : S.Definable ((m + 1) + 1)
      {y : Space ((m + 1) + 1) | coordMap (initIdx m) y ∈ ubSet A} :=
    definable_coordMap_preimage S (initIdx m) (definable_ubSet (S := S) hA)
  have h2 : S.Definable ((m + 1) + 1)
      {y : Space ((m + 1) + 1) | y (outIdx m) < y (inIdx m)} :=
    definable_coordLt S _ _
  have h := lemma_3_1_i_proof S h1 h2
  have hp := definable_projLast S 1 h
  have hset : {q : Space (m + 1) | ∃ z : Space 1, pair q z ∈
      ({y : Space ((m + 1) + 1) | coordMap (initIdx m) y ∈ ubSet A} ∩
        {y : Space ((m + 1) + 1) | y (outIdx m) < y (inIdx m)})}
      = smallSet A := by
    ext q
    simp only [mem_ofPred_eq, mem_inter_iff, smallSet, inIdx, outIdx, lastCoord_eq_apply,
      pair_apply_natAdd, pair_apply_castAdd]
  rwa [hset] at hp

theorem supGraph_eq {m : ℕ} {A : Set (Space (m + 1))}
    (hne : ∀ x : Space m, (rfibVC A x).Nonempty) (hbdd : ∀ x : Space m, BddAbove (rfibVC A x)) :
    supGraph A = ubSet A ∩ (smallSet A)ᶜ := by
  ext p
  simp only [mem_inter_iff, mem_compl_iff, mem_ofPred_eq, mem_smallSet_iff, supGraph]
  have hne' : (rfibVC A (init p)).Nonempty := hne (init p)
  have hlub : IsLUB (rfibVC A (init p)) (sSup (rfibVC A (init p))) :=
    isLUB_csSup hne' (hbdd (init p))
  constructor
  · intro h
    have hIsLub : IsLUB (rfibVC A (init p)) (lastCoord p) := by
      rw [h]; exact hlub
    refine ⟨?_, ?_⟩
    · simp only [mem_ubSet_iff]
      intro t ht
      exact mem_upperBounds.1 hIsLub.1 t ht
    · rintro ⟨t, ht, htl⟩
      simp only [mem_ubSet_iff, init_snocPt, lastCoord_snocPt] at ht
      have hle := hIsLub.2 (mem_upperBounds.2 fun s hs => ht s hs)
      linarith
  · intro h
    obtain ⟨hup, hmin⟩ := h
    simp only [mem_ubSet_iff] at hup
    have hIsLub : IsLUB (rfibVC A (init p)) (lastCoord p) := by
      refine ⟨?_, ?_⟩
      · rw [mem_upperBounds]
        intro t ht
        exact hup t ht
      · intro r hr
        by_contra hlt
        rw [not_le] at hlt
        apply hmin
        refine ⟨r, ?_, hlt⟩
        simp only [mem_ubSet_iff, init_snocPt, lastCoord_snocPt]
        intro t ht
        exact mem_upperBounds.1 hr t ht
    exact (hlub.unique hIsLub).symm

/-- **The supremum of a definable family of nonempty, bounded-above real fibres is definable.** -/
theorem definable_supGraph {m : ℕ} {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A)
    (hne : ∀ x : Space m, (rfibVC A x).Nonempty) (hbdd : ∀ x : Space m, BddAbove (rfibVC A x)) :
    S.Definable (m + 1) (supGraph A) := by
  have hub := definable_ubSet (S := S) hA
  have hsm := definable_smallSet (S := S) hA
  have h := lemma_3_1_i_proof S hub (S.definable_compl (m + 1) hsm)
  rw [supGraph_eq hne hbdd]
  exact h

/-! ## 5. The `DRealOn` form -/

/-- **The supremum of a definable family of nonempty, bounded-above real fibres is definable**,
as a definable function on the whole space. -/
theorem DRealOn.rfib_sSup {m : ℕ} {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A)
    (hne : ∀ x : Space m, (rfibVC A x).Nonempty) (hbdd : ∀ x : Space m, BddAbove (rfibVC A x)) :
    DRealOn S m univ (fun x => sSup (rfibVC A x)) := by
  have hg := definable_supGraph (S := S) hA hne hbdd
  have hset : supGraph A = {p : Space (m + 1) |
      init p ∈ (univ : Set (Space m)) ∧ sSup (rfibVC A (init p)) = lastCoord p} := by
    ext p; simp [supGraph, eq_comm]
  rwa [hset] at hg

end
end CountingOMinimal

/-! ## 6. Axiom audit -/

#print axioms CountingOMinimal.coordMap_initIdx
#print axioms CountingOMinimal.definable_rfib_nonempty
#print axioms CountingOMinimal.definable_notUB
#print axioms CountingOMinimal.definable_ubSet
#print axioms CountingOMinimal.definable_smallSet
#print axioms CountingOMinimal.definable_supGraph
#print axioms CountingOMinimal.DRealOn.rfib_sSup
