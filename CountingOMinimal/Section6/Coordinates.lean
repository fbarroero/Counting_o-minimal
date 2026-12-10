/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section3.Prop314

/-!
# Reindexing and coordinate bookkeeping for §6: the block split `n = j + (n - j)`, the projection `π` of Lemma 6.2 and its fibres, and the `Space`-transport lemmas (`castSpace`,

`transportSet`) that every other file in this directory uses.  `Section6Coord.dim_transportSet`
and `dim_graphRight_le` show that a change of the ambient split costs nothing in dimension.
-/

open MeasureTheory Set Function

namespace CountingOMinimal
namespace Section6Coord

noncomputable section

/-- Reindex a tuple along an equality of its number of coordinates. -/
def castSpace {m n : ℕ} (h : m = n) (x : Space m) : Space n :=
  fun i => x (Fin.cast h.symm i)

/-- Transport a definable set along an equality of ambient dimensions. -/
def transportSet {m n : ℕ} (h : m = n) (A : Set (Space m)) : Set (Space n) :=
  {x | castSpace h.symm x ∈ A}

@[simp] theorem castSpace_rfl {n : ℕ} (x : Space n) : castSpace rfl x = x := by
  funext i
  rfl

@[simp] theorem transportSet_rfl {n : ℕ} (A : Set (Space n)) : transportSet rfl A = A := by
  ext x
  rfl

@[simp] theorem mem_transportSet {m n : ℕ} (h : m = n) {A : Set (Space m)} {x : Space n} :
    x ∈ transportSet h A ↔ castSpace h.symm x ∈ A := Iff.rfl

@[simp] theorem castSpace_mem_transportSet {m n : ℕ} (h : m = n)
    {A : Set (Space m)} {x : Space m} : castSpace h x ∈ transportSet h A ↔ x ∈ A := by
  subst n
  rfl

@[simp] theorem castSpace_castSpace {a b c : ℕ} (hab : a = b) (hbc : b = c)
    (x : Space a) : castSpace hbc (castSpace hab x) = castSpace (hab.trans hbc) x := by
  subst b
  subst c
  rfl

@[simp] theorem castSpace_pair {a b c : ℕ} (h : a = b) (x : Space a) (z : Space c) :
    pair (castSpace h x) z = castSpace (congrArg (· + c) h) (pair x z) := by
  subst b
  rfl

@[simp] theorem castSpace_pair_right {a b c : ℕ} (h : b = c) (x : Space a) (z : Space b) :
    pair x (castSpace h z) = castSpace (congrArg (a + ·) h) (pair x z) := by
  subst c
  rfl

theorem definable_transportSet (S : OMinStructure) {m n : ℕ} (h : m = n)
    {A : Set (Space m)} (hA : S.Definable m A) : S.Definable n (transportSet h A) := by
  have h' := definable_coordMap_preimage S (Fin.cast h) hA
  exact h'

/-- A right-associated set, viewed with its last block separated. -/
def unassoc {a b c : ℕ} (Z : Set (Space (a + (b + c)))) : Set (Space ((a + b) + c)) :=
  transportSet (Nat.add_assoc a b c).symm Z

/-- The projection of a right-associated set which drops its final block. -/
def projLastRight {a b c : ℕ} (Z : Set (Space (a + (b + c)))) : Set (Space (a + b)) :=
  projSpace (unassoc Z)

theorem definable_unassoc (S : OMinStructure) {a b c : ℕ}
    {Z : Set (Space (a + (b + c)))} (hZ : S.Definable (a + (b + c)) Z) :
    S.Definable ((a + b) + c) (unassoc Z) :=
  definable_transportSet S _ hZ

@[simp] theorem castSpace_assoc {a b c : ℕ} (p : Space a) (q : Space b) (z : Space c) :
    castSpace (Nat.add_assoc a b c) (pair (pair p q) z) = pair p (pair q z) := by
  funext i
  have h := congrFun (Fin.append_assoc p q z) (Fin.cast (Nat.add_assoc a b c).symm i)
  simpa [castSpace, pair, Function.comp_apply] using h

theorem mem_unassoc {a b c : ℕ} {Z : Set (Space (a + (b + c)))}
    {p : Space a} {q : Space b} {z : Space c} :
    pair (pair p q) z ∈ unassoc Z ↔ pair p (pair q z) ∈ Z := by
  change castSpace (Nat.add_assoc a b c) (pair (pair p q) z) ∈ Z ↔ _
  rw [castSpace_assoc]

theorem definable_projLastRight (S : OMinStructure) {a b c : ℕ}
    {Z : Set (Space (a + (b + c)))} (hZ : S.Definable (a + (b + c)) Z) :
    S.Definable (a + b) (projLastRight Z) := by
  have h := definable_projLast S c (definable_unassoc S hZ)
  have hset : {x : Space (a + b) | ∃ z : Space c, pair x z ∈ unassoc Z} =
      projLastRight Z := by
    ext x
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨pair x z, hz, by simp⟩
    · rintro ⟨q, hq, rfl⟩
      refine ⟨snd (m := a + b) (n := c) q, ?_⟩
      rw [show pair (fst (m := a + b) (n := c) q) (snd (m := a + b) (n := c) q) = q
        from pair_fst_snd q]
      exact hq
  rw [← hset]
  exact h

@[simp] theorem mem_projLastRight {a b c : ℕ} {Z : Set (Space (a + (b + c)))}
    {p : Space a} {q : Space b} :
    pair p q ∈ projLastRight Z ↔ ∃ z : Space c, pair p (pair q z) ∈ Z := by
  constructor
  · rintro ⟨r, hr, heq⟩
    refine ⟨snd (m := a + b) (n := c) r, mem_unassoc.mp ?_⟩
    rw [← pair_fst_snd r, heq] at hr
    exact hr
  · rintro ⟨z, hz⟩
    refine ⟨pair (pair p q) z, mem_unassoc.mpr hz, by simp⟩

/-- Fibres commute with the projection which drops the last coordinate block. -/
theorem fiber_projLastRight {a b c : ℕ} (Z : Set (Space (a + (b + c)))) (p : Space a) :
    fiber (projLastRight Z) p = fst '' fiber Z p := by
  ext q
  constructor
  · intro hq
    obtain ⟨z, hz⟩ := mem_projLastRight.mp hq
    exact ⟨pair q z, hz, by simp⟩
  · rintro ⟨r, hr, rfl⟩
    exact mem_projLastRight.mpr ⟨snd (m := b) (n := c) r, by
      rw [show pair (fst (m := b) (n := c) r) (snd (m := b) (n := c) r) = r
        from pair_fst_snd r]
      exact hr⟩

/-- Split the last block using an arithmetic equality. -/
def splitLast {a n b c : ℕ} (h : n = b + c) (Z : Set (Space (a + n))) :
    Set (Space (a + (b + c))) :=
  transportSet (congrArg (a + ·) h) Z

theorem definable_splitLast (S : OMinStructure) {a n b c : ℕ} (h : n = b + c)
    {Z : Set (Space (a + n))} (hZ : S.Definable (a + n) Z) :
    S.Definable (a + (b + c)) (splitLast h Z) :=
  definable_transportSet S _ hZ

@[simp] theorem castSpace_pair_right_symm {a n b c : ℕ} (h : n = b + c)
    (p : Space a) (z : Space (b + c)) :
    castSpace (congrArg (a + ·) h).symm (pair p z) = pair p (castSpace h.symm z) := by
  subst n
  rfl

@[simp] theorem mem_splitLast {a n b c : ℕ} {h : n = b + c}
    {Z : Set (Space (a + n))} {p : Space a} {q : Space b} {z : Space c} :
    pair p (pair q z) ∈ splitLast h Z ↔ pair p (castSpace h.symm (pair q z)) ∈ Z := by
  change castSpace (congrArg (a + ·) h).symm (pair p (pair q z)) ∈ Z ↔ _
  rw [castSpace_pair_right_symm h p (pair q z)]

end
end Section6Coord
end CountingOMinimal

namespace CountingOMinimal
namespace Section6Coord

noncomputable section

/-- Membership in the split family, without decomposing its last block. -/
@[simp] theorem mem_splitLast_any {a n b c : ℕ} {h : n = b + c}
    {Z : Set (Space (a + n))} {p : Space a} {r : Space (b + c)} :
    pair p r ∈ splitLast h Z ↔ pair p (castSpace h.symm r) ∈ Z := by
  change castSpace (congrArg (a + ·) h).symm (pair p r) ∈ Z ↔ _
  rw [castSpace_pair_right_symm h p r]

/-- Fibres of the split family are the reindexed original fibres. -/
theorem fiber_splitLast {a n b c : ℕ} (h : n = b + c)
    (Z : Set (Space (a + n))) (p : Space a) :
    fiber (splitLast h Z) p = castSpace h '' fiber Z p := by
  ext r
  constructor
  · intro hr
    change pair p r ∈ splitLast h Z at hr
    refine ⟨castSpace h.symm r, (mem_splitLast_any (h := h)).mp hr, ?_⟩
    simp
  · rintro ⟨y, hy, rfl⟩
    change pair p (castSpace h y) ∈ splitLast h Z
    apply (mem_splitLast_any (h := h)).mpr
    simpa using hy

/-- The input to Proposition 3.14 after splitting `n` into `b` retained and
`c` discarded coordinates. -/
def skolemInput {a n b c : ℕ} (h : n = b + c) (Z : Set (Space (a + n))) :
    Set (Space ((a + b) + c)) :=
  unassoc (splitLast h Z)

/-- Its projection onto the first `a+b` coordinates. -/
def skolemProjection {a n b c : ℕ} (h : n = b + c) (Z : Set (Space (a + n))) :
    Set (Space (a + b)) :=
  projSpace (skolemInput h Z)

theorem definable_skolemInput (S : OMinStructure) {a n b c : ℕ} (h : n = b + c)
    {Z : Set (Space (a + n))} (hZ : S.Definable (a + n) Z) :
    S.Definable ((a + b) + c) (skolemInput h Z) :=
  definable_unassoc S (definable_splitLast S h hZ)

theorem definable_skolemProjection (S : OMinStructure) {a n b c : ℕ} (h : n = b + c)
    {Z : Set (Space (a + n))} (hZ : S.Definable (a + n) Z) :
    S.Definable (a + b) (skolemProjection h Z) := by
  exact definable_projLastRight S (definable_splitLast S h hZ)

@[simp] theorem mem_skolemInput {a n b c : ℕ} {h : n = b + c}
    {Z : Set (Space (a + n))} {p : Space a} {q : Space b} {z : Space c} :
    pair (pair p q) z ∈ skolemInput h Z ↔
      pair p (castSpace h.symm (pair q z)) ∈ Z := by
  exact mem_unassoc.trans mem_splitLast

@[simp] theorem mem_skolemProjection {a n b c : ℕ} {h : n = b + c}
    {Z : Set (Space (a + n))} {p : Space a} {q : Space b} :
    pair p q ∈ skolemProjection h Z ↔
      ∃ z : Space c, pair p (castSpace h.symm (pair q z)) ∈ Z := by
  change pair p q ∈ projLastRight (splitLast h Z) ↔ _
  rw [mem_projLastRight]
  simp only [mem_splitLast]

theorem fiber_skolemProjection {a n b c : ℕ} (h : n = b + c)
    (Z : Set (Space (a + n))) (p : Space a) :
    fiber (skolemProjection h Z) p = fst '' (castSpace h '' fiber Z p) := by
  change fiber (projLastRight (splitLast h Z)) p = _
  rw [fiber_projLastRight, fiber_splitLast]

/-- Proposition 3.14 in the right-associated coordinates used by §6. -/
theorem exists_skolem_section (S : OMinStructure) {a n b c : ℕ} (h : n = b + c)
    {Z : Set (Space (a + n))} (hZ : S.Definable (a + n) Z) :
    ∃ f : Space (a + b) → Space c,
      S.IsDefinableMap f ∧
      ∀ r : Space (a + b), r ∈ skolemProjection h Z → pair r (f r) ∈ skolemInput h Z := by
  exact Prop314.proposition_3_14_proof S (definable_skolemInput S h hZ)

/-- The arithmetic split needed in Lemma 6.2. -/
theorem lastBlockSplit {n j : ℕ} (hjn : j ≤ n) : n = j + (n - j) :=
  (Nat.add_sub_of_le hjn).symm

theorem j_le_n_of_le_pred {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n - 1) : j ≤ n := by
  omega

end
end Section6Coord

#print axioms CountingOMinimal.Section6Coord.definable_transportSet
#print axioms CountingOMinimal.Section6Coord.fiber_projLastRight
#print axioms CountingOMinimal.Section6Coord.fiber_skolemProjection
#print axioms CountingOMinimal.Section6Coord.exists_skolem_section

end CountingOMinimal

namespace CountingOMinimal
namespace Section6Coord

noncomputable section

@[simp] theorem castSpace_assoc_symm {a b c : ℕ}
    (p : Space a) (q : Space b) (z : Space c) :
    castSpace (Nat.add_assoc a b c).symm (pair p (pair q z)) = pair (pair p q) z := by
  funext i
  have h := congrFun (Fin.append_assoc p q z) i
  simpa [castSpace, pair, Function.comp_apply] using h.symm

@[simp] theorem transportSet_unassoc {a b c : ℕ} (Z : Set (Space (a + (b + c)))) :
    transportSet (Nat.add_assoc a b c) (unassoc Z) = Z := by
  ext x
  change castSpace (Nat.add_assoc a b c).symm x ∈ unassoc Z ↔ x ∈ Z
  change castSpace (Nat.add_assoc a b c)
    (castSpace (Nat.add_assoc a b c).symm x) ∈ Z ↔ x ∈ Z
  simp

/-- The restricted graph in right-associated coordinates, so that the first
block `a` can be used as the family parameters. -/
def graphRight {a b c : ℕ} (f : Space (a + b) → Space c)
    (P : Set (Space (a + b))) : Set (Space (a + (b + c))) :=
  transportSet (Nat.add_assoc a b c) (graphOnSet f P)

theorem definable_graphRight (S : OMinStructure) {a b c : ℕ}
    {f : Space (a + b) → Space c} {P : Set (Space (a + b))}
    (hG : S.Definable ((a + b) + c) (graphOnSet f P)) :
    S.Definable (a + (b + c)) (graphRight f P) :=
  definable_transportSet S _ hG

@[simp] theorem mem_graphRight {a b c : ℕ} {f : Space (a + b) → Space c}
    {P : Set (Space (a + b))} {p : Space a} {q : Space b} {z : Space c} :
    pair p (pair q z) ∈ graphRight f P ↔ pair p q ∈ P ∧ z = f (pair p q) := by
  change castSpace (Nat.add_assoc a b c).symm (pair p (pair q z)) ∈ graphOnSet f P ↔ _
  rw [castSpace_assoc_symm]
  simp [graphOnSet]

/-- A fibre of the right-associated graph is the image of the corresponding
fibre of its domain under the graph embedding. -/
theorem fiber_graphRight {a b c : ℕ} (f : Space (a + b) → Space c)
    (P : Set (Space (a + b))) (p : Space a) :
    fiber (graphRight f P) p =
      (fun q : Space b => pair q (f (pair p q))) '' fiber P p := by
  ext r
  constructor
  · intro hr
    change pair p r ∈ graphRight f P at hr
    rw [← pair_fst_snd r] at hr
    obtain ⟨hq, hz⟩ := mem_graphRight.mp hr
    refine ⟨fst (m := b) (n := c) r, hq, ?_⟩
    change pair (fst (m := b) (n := c) r) (f (pair p (fst (m := b) (n := c) r))) = r
    rw [← hz]
    exact pair_fst_snd r
  · rintro ⟨q, hq, rfl⟩
    exact mem_graphRight.mpr ⟨hq, rfl⟩

@[simp] theorem fst_image_graph_fiber {a b c : ℕ} (f : Space (a + b) → Space c)
    (P : Set (Space (a + b))) (p : Space a) :
    fst '' fiber (graphRight f P) p = fiber P p := by
  rw [fiber_graphRight, image_image]
  simp

/-- The graph embedding is a bijection from a domain fibre to a graph fibre. -/
theorem bijOn_graphFiber {a b c : ℕ} (f : Space (a + b) → Space c)
    (P : Set (Space (a + b))) (p : Space a) :
    Set.BijOn (fun q : Space b => pair q (f (pair p q)))
      (fiber P p) (fiber (graphRight f P) p) := by
  rw [fiber_graphRight]
  refine ⟨fun q hq => ⟨q, hq, rfl⟩, ?_, ?_⟩
  · intro q hq q' hq' heq
    have h := congrArg (fun r : Space (b + c) => fst (m := b) (n := c) r) heq
    simpa using h
  · intro r hr
    exact hr

/-- Transporting a graph inclusion into right-associated coordinates. -/
theorem graphRight_subset {a b c : ℕ} {f : Space (a + b) → Space c}
    {P : Set (Space (a + b))} {I : Set (Space ((a + b) + c))}
    (hsub : graphOnSet f P ⊆ I) :
    graphRight f P ⊆ transportSet (Nat.add_assoc a b c) I := by
  intro x hx
  exact hsub hx

end
end Section6Coord
end CountingOMinimal

#print axioms CountingOMinimal.Section6Coord.fiber_graphRight
#print axioms CountingOMinimal.Section6Coord.bijOn_graphFiber

namespace CountingOMinimal
namespace Section6Coord

noncomputable section

/-- The full coordinate-normalized output of Proposition 3.14 for §6. -/
theorem exists_skolem_graphRight (S : OMinStructure) {a n b c : ℕ}
    (h : n = b + c) {Z : Set (Space (a + n))} (hZ : S.Definable (a + n) Z) :
    ∃ f : Space (a + b) → Space c,
      S.Definable (a + (b + c)) (graphRight f (skolemProjection h Z)) ∧
      graphRight f (skolemProjection h Z) ⊆ splitLast h Z ∧
      ∀ r : Space (a + b), r ∈ skolemProjection h Z →
        pair r (f r) ∈ skolemInput h Z := by
  obtain ⟨f, hG, hsec⟩ :=
    Prop314.proposition_3_14_graph_proof S (definable_skolemInput S h hZ)
  have hsub : graphOnSet f (skolemProjection h Z) ⊆ skolemInput h Z := by
    intro x hx
    have hmem := hsec (fst (m := a + b) (n := c) x) hx.1
    rw [← hx.2, pair_fst_snd] at hmem
    exact hmem
  refine ⟨f, definable_graphRight S hG, ?_, hsec⟩
  have hsub' := graphRight_subset hsub
  change graphRight f (skolemProjection h Z) ⊆
    transportSet (Nat.add_assoc a b c) (unassoc (splitLast h Z)) at hsub'
  rw [transportSet_unassoc] at hsub'
  exact hsub'

/-- A point of the normalized Skolem graph corresponds to a point of the
original source set. -/
theorem mem_source_of_graphRight {a n b c : ℕ} {h : n = b + c}
    {Z : Set (Space (a + n))} {f : Space (a + b) → Space c}
    {P : Set (Space (a + b))}
    (hsub : graphRight f P ⊆ splitLast h Z)
    {p : Space a} {q : Space b} {z : Space c}
    (hg : pair p (pair q z) ∈ graphRight f P) :
    pair p (castSpace h.symm (pair q z)) ∈ Z := by
  exact mem_splitLast.mp (hsub hg)

end
end Section6Coord
end CountingOMinimal

#print axioms CountingOMinimal.Section6Coord.exists_skolem_graphRight
