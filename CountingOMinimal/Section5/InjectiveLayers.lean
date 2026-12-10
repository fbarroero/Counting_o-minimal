/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5/§3: finite fibres split into injective layers — definably, when the data is definable

Paper context: §5, Proposition 5.6 (the covering induction), and §3 (definability of finite-fibre
slicings).

If a map `g : Space d → Space k` has fibres of cardinality at most `N` on a set `B`, then `B` splits
into at most `N` **injective** layers, by peeling off the lexicographically least point of each fibre:

* `exists_injective_layers_of_slice_ncard_le` — the abstract finite-to-one decomposition (`slice`,
  `leastLayer`, `injOn_leastLayer`, `exists_leastLayer_same_value`);
* `definable_lex`, `definable_badPairs`, `definable_lexLeastLayer`,
  `exists_definable_injective_layers_of_slice_ncard_le` — when `g` is definable the lexicographic
  order, the "bad pair" relations and every layer are **definable**, so the injective layers are
  definable/measurable sets: the peeling is not merely a choice but a definable construction;
* plus the elementary companion that a discrete definable subset of `Space n` is finite.

This is the machinery a covering induction on the dimension needs: uniformly bounded fibre
cardinalities come free for definable families (`hasUniformFiniteness_all_unconditional`), and the
peeling converts them into injective pieces on which a Lipschitz or Jacobian argument can be applied.

Provenance: swarm `smxg1v05h`, member m8; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section3.CR.Main
import CountingOMinimal.Section5.DefinableMeasurable
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.PiLex
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

open Set Function
open MeasureTheory
open scoped ENNReal

namespace CountingOMinimal.CoveringInduction

/-- The fibre of `f` over `f x`, restricted to `B`. -/
def slice {α β : Type*} (B : Set α) (f : α → β) (x : α) : Set α :=
  {y | y ∈ B ∧ f y = f x}

/-- The points which are least in their `f`-fibre in `B`. -/
def leastLayer {α β : Type*} [LinearOrder α] (B : Set α) (f : α → β) : Set α :=
  {x | x ∈ B ∧ ∀ y ∈ B, f y = f x → x ≤ y}

lemma mem_slice {α β : Type*} {B : Set α} {f : α → β} {x y : α} :
    y ∈ slice B f x ↔ y ∈ B ∧ f y = f x := Iff.rfl

lemma slice_mono {α β : Type*} {B B' : Set α} {f : α → β} {x : α}
    (h : B' ⊆ B) : slice B' f x ⊆ slice B f x := by
  rintro y ⟨hy, hfy⟩
  exact ⟨h hy, hfy⟩

lemma leastLayer_subset {α β : Type*} [LinearOrder α]
    (B : Set α) (f : α → β) : leastLayer B f ⊆ B := fun _ hx => hx.1

lemma injOn_leastLayer {α β : Type*} [LinearOrder α]
    (B : Set α) (f : α → β) : InjOn f (leastLayer B f) := by
  intro x hx y hy hxy
  exact le_antisymm (hx.2 y hy.1 hxy.symm) (hy.2 x hx.1 hxy)

lemma exists_leastLayer_same_value {α β : Type*} [LinearOrder α]
    {B : Set α} {f : α → β} {x : α} (hx : x ∈ B)
    (hfin : (slice B f x).Finite) :
    ∃ m ∈ leastLayer B f, f m = f x := by
  have hxs : x ∈ slice B f x := ⟨hx, rfl⟩
  obtain ⟨m, hm, hmin⟩ := Set.exists_min_image (slice B f x) id hfin ⟨x, hxs⟩
  refine ⟨m, ⟨hm.1, ?_⟩, hm.2⟩
  intro y hy hfy
  exact hmin y ⟨hy, hfy.trans hm.2⟩

/-- If `B` has finite `f`-fibres of size at most `N`, it is covered by `N`
sets on each of which `f` is injective.  The layers are obtained by repeatedly
removing the least point of every remaining fibre. -/
theorem exists_injective_layers_of_slice_ncard_le {α β : Type*} [LinearOrder α]
    {B : Set α} {f : α → β} :
    ∀ (N : ℕ), (∀ x, (slice B f x).Finite) →
      (∀ x, (slice B f x).ncard ≤ N) →
      ∃ L : Fin N → Set α,
        (∀ i, L i ⊆ B) ∧ (∀ i, InjOn f (L i)) ∧ B ⊆ ⋃ i, L i := by
  intro N
  induction N generalizing B with
  | zero =>
      intro hfin hN
      have hB : B = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hxs : x ∈ slice B f x := ⟨hx, rfl⟩
        have hpos : 0 < (slice B f x).ncard :=
          (Set.ncard_pos (hfin x)).mpr ⟨x, hxs⟩
        exact (not_lt_of_ge (hN x)) hpos
      refine ⟨fun i => Fin.elim0 i, ?_, ?_, ?_⟩
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
      · simpa [hB]
  | succ N ih =>
      intro hfin hN
      let L₀ := leastLayer B f
      let B' := B \ L₀
      have hfin' : ∀ x, (slice B' f x).Finite := by
        intro x
        exact (hfin x).subset (slice_mono (show B' ⊆ B from diff_subset))
      have hN' : ∀ x, (slice B' f x).ncard ≤ N := by
        intro x
        by_cases hne : (slice B' f x).Nonempty
        · obtain ⟨y, hy, hfy⟩ := hne
          have hfibres : slice B' f x = slice B' f y := by
            ext z
            simp only [mem_slice]
            constructor
            · rintro ⟨hz, hfz⟩
              exact ⟨hz, hfz.trans hfy.symm⟩
            · rintro ⟨hz, hfz⟩
              exact ⟨hz, hfz.trans hfy⟩
          rw [hfibres]
          obtain ⟨m, hm, hfm⟩ := exists_leastLayer_same_value hy.1 (hfin y)
          have hmy : m ∈ slice B f y := ⟨hm.1, hfm⟩
          have hEq : slice B' f y = slice B f y \ {m} := by
            ext z
            constructor
            · rintro ⟨⟨hzB, hzL⟩, hfz⟩
              refine ⟨⟨hzB, hfz⟩, ?_⟩
              simp only [mem_singleton_iff]
              intro hzm
              subst z
              exact hzL hm
            · rintro ⟨⟨hzB, hfz⟩, hzm⟩
              have hzL : z ∉ L₀ := by
                intro hz
                have hzmeq : z = m := injOn_leastLayer B f hz hm (hfz.trans hfm.symm)
                exact hzm (by simpa [hzmeq])
              exact ⟨⟨hzB, hzL⟩, hfz⟩
          rw [hEq]
          have hlt := Set.ncard_sdiff_singleton_lt_of_mem hmy (hfin y)
          exact Nat.le_of_lt_succ (lt_of_lt_of_le hlt (hN y))
        · rw [not_nonempty_iff_eq_empty.mp hne]
          simp
      obtain ⟨L, hLsub, hLinj, hLcover⟩ := ih hfin' hN'
      let L' : Fin (N + 1) → Set α := Fin.cases L₀ L
      refine ⟨L', ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact leastLayer_subset B f
        · exact (hLsub j).trans diff_subset
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact injOn_leastLayer B f
        · exact hLinj j
      · intro x hx
        by_cases hx₀ : x ∈ L₀
        · exact mem_iUnion.mpr ⟨0, hx₀⟩
        · have hx' : x ∈ B' := ⟨hx, hx₀⟩
          obtain ⟨i, hi⟩ := mem_iUnion.mp (hLcover hx')
          exact mem_iUnion.mpr ⟨i.succ, hi⟩

#print axioms exists_injective_layers_of_slice_ncard_le

/-- One stage of the explicit finite formula for the lexicographic order. -/
def lexStage (d : ℕ) (i : Fin d) : Set (Space (d + d)) :=
  {p | p (Fin.castAdd d i) < p (Fin.natAdd d i)} ∩
    ⋂ j : {j : Fin d // j < i},
      {p | p (Fin.castAdd d j.1) = p (Fin.natAdd d j.1)}

/-- The lexicographic order on `Space d` is definable in every o-minimal
structure (indeed, using only coordinate order, equality, and finite Boolean
operations). -/
theorem definable_lex (S : OMinStructure) (d : ℕ) :
    S.Definable (d + d) {p | Pi.Lex (· < ·) (· < ·) (fst p) (snd p)} := by
  classical
  have hset : {p : Space (d + d) | Pi.Lex (· < ·) (· < ·) (fst p) (snd p)} =
      ⋃ i : Fin d, lexStage d i := by
    ext p
    simp only [Pi.Lex, mem_iUnion, lexStage, mem_inter_iff, mem_iInter, mem_ofPred_eq,
      fst, snd]
    constructor
    · rintro ⟨i, hi, hlt⟩
      exact ⟨i, hlt, fun j => hi j.1 j.2⟩
    · rintro ⟨i, hlt, hi⟩
      exact ⟨i, fun j hj => hi ⟨j, hj⟩, hlt⟩
  rw [hset]
  apply definable_iUnion_fintype
  intro i
  apply lemma_3_1_i_proof
  · exact def_coord_lt S (Fin.castAdd d i) (Fin.natAdd d i)
  · apply definable_setOf_forall
    intro j
    exact S.definable_eq (d + d) (Fin.castAdd d j.1) (Fin.natAdd d j.1)

#print axioms definable_lex

/-- `(x,y,z) ↦ (y,z)` on indices. -/
def secondLastIdx (d k : ℕ) : Fin (d + k) → Fin ((d + d) + k) :=
  Fin.addCases
    (fun j : Fin d => Fin.castAdd k (Fin.natAdd d j))
    (fun j : Fin k => Fin.natAdd (d + d) j)

/-- `secondLastIdx` selects the second two blocks as intended. -/
theorem coordMap_secondLastIdx {d k : ℕ} (q : Space ((d + d) + k)) :
    coordMap (secondLastIdx d k) q = pair (snd (fst q)) (snd q) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · show q (secondLastIdx d k (Fin.castAdd k j)) =
      pair (snd (fst q)) (snd q) (Fin.castAdd k j)
    have hidx : secondLastIdx d k (Fin.castAdd k j) =
        (Fin.castAdd k (Fin.natAdd d j) : Fin ((d + d) + k)) := by
      simp [secondLastIdx]
    rw [hidx]
    have hqa : q = pair (fst q) (snd q) := (pair_fst_snd q).symm
    conv_lhs => rw [hqa]
    show Fin.append (fst q) (snd q) (Fin.castAdd k (Fin.natAdd d j)) =
      Fin.append (snd (fst q)) (snd q) (Fin.castAdd k j)
    rw [Fin.append_left, Fin.append_left]
    rfl
  · show q (secondLastIdx d k (Fin.natAdd d j)) =
      pair (snd (fst q)) (snd q) (Fin.natAdd d j)
    have hidx : secondLastIdx d k (Fin.natAdd d j) =
        (Fin.natAdd (d + d) j : Fin ((d + d) + k)) := by
      simp [secondLastIdx]
    rw [hidx]
    have hqa : q = pair (fst q) (snd q) := (pair_fst_snd q).symm
    conv_lhs => rw [hqa]
    show Fin.append (fst q) (snd q) (Fin.natAdd (d + d) j) =
      Fin.append (snd (fst q)) (snd q) (Fin.natAdd d j)
    rw [Fin.append_right, Fin.append_right]

/-- Equality of two values of a definable map is a definable relation. -/
theorem definable_equal_values (S : OMinStructure) {d k : ℕ}
    {g : Space d → Space k} (hg : DMapOn S univ g) :
    S.Definable (d + d) {p | g (fst p) = g (snd p)} := by
  let G : Set (Space (d + k)) := {q | fst q ∈ (univ : Set (Space d)) ∧ snd q = g (fst q)}
  have h1 : S.Definable ((d + d) + k)
      {q | coordMap (idxFirstLast d d k) q ∈ G} :=
    definable_coordMap_preimage S (idxFirstLast d d k) hg
  have h2 : S.Definable ((d + d) + k)
      {q | coordMap (secondLastIdx d k) q ∈ G} :=
    definable_coordMap_preimage S (secondLastIdx d k) hg
  have hp := definable_projLast S k (lemma_3_1_i_proof S h1 h2)
  have hset : {p : Space (d + d) | ∃ z : Space k,
        pair p z ∈ ({q | coordMap (idxFirstLast d d k) q ∈ G} ∩
          {q | coordMap (secondLastIdx d k) q ∈ G})} =
      {p | g (fst p) = g (snd p)} := by
    ext p
    constructor
    · rintro ⟨z, hz1, hz2⟩
      change coordMap (idxFirstLast d d k) (pair p z) ∈ G at hz1
      change coordMap (secondLastIdx d k) (pair p z) ∈ G at hz2
      rw [coordMap_idxFirstLast] at hz1
      rw [coordMap_secondLastIdx] at hz2
      simp only [G, mem_ofPred_eq, fst_pair, snd_pair, mem_univ, true_and] at hz1 hz2
      change g (fst p) = g (snd p)
      rw [← hz1, ← hz2]
    · intro hp'
      change g (fst p) = g (snd p) at hp'
      refine ⟨g (fst p), ?_, ?_⟩
      · change coordMap (idxFirstLast d d k) (pair p (g (fst p))) ∈ G
        rw [coordMap_idxFirstLast]
        simp only [G, mem_ofPred_eq, fst_pair, snd_pair, mem_univ, true_and]
      · change coordMap (secondLastIdx d k) (pair p (g (fst p))) ∈ G
        rw [coordMap_secondLastIdx]
        simp only [G, mem_ofPred_eq, fst_pair, snd_pair, mem_univ, true_and, hp']
  exact hset ▸ hp

#print axioms coordMap_secondLastIdx
#print axioms definable_equal_values

/-- Pairs witnessing that the first coordinate is not least in its fibre. -/
def badPairs {d k : ℕ} (B : Set (Space d)) (g : Space d → Space k) :
    Set (Space (d + d)) :=
  {p | fst p ∈ B ∧ snd p ∈ B ∧ g (snd p) = g (fst p) ∧
    Pi.Lex (· < ·) (· < ·) (snd p) (fst p)}

/-- The definable lexicographic-least layer of every fibre. -/
def lexLeastLayer {d k : ℕ} (B : Set (Space d)) (g : Space d → Space k) :
    Set (Space d) :=
  B ∩ {x | ¬∃ y : Space d, pair x y ∈ badPairs B g}

lemma mem_lexLeastLayer {d k : ℕ} {B : Set (Space d)} {g : Space d → Space k}
    {x : Space d} : x ∈ lexLeastLayer B g ↔
      x ∈ B ∧ ∀ y ∈ B, g y = g x → ¬Pi.Lex (· < ·) (· < ·) y x := by
  constructor
  · intro hx
    refine ⟨hx.1, ?_⟩
    intro y hy hg hlex
    apply hx.2
    refine ⟨y, ?_⟩
    simp only [badPairs, mem_ofPred_eq, fst_pair, snd_pair]
    exact ⟨hx.1, hy, hg, hlex⟩
  · intro hx
    refine ⟨hx.1, ?_⟩
    rintro ⟨y, hy⟩
    have hyB : y ∈ B := by simpa using hy.2.1
    have heq : g y = g x := by simpa using hy.2.2.1
    have hlex : Pi.Lex (· < ·) (· < ·) y x := by simpa using hy.2.2.2
    exact (hx.2 y hyB heq) hlex

/-- The bad-pair relation is definable whenever its base and map are. -/
theorem definable_badPairs (S : OMinStructure) {d k : ℕ} {B : Set (Space d)}
    {g : Space d → Space k} (hB : S.Definable d B) (hg : DMapOn S univ g) :
    S.Definable (d + d) (badPairs B g) := by
  have hfst : S.Definable (d + d) {p | fst p ∈ B} := definable_cylFst S d hB
  have hsnd : S.Definable (d + d) {p | snd p ∈ B} := definable_cylSnd S d hB
  have heq : S.Definable (d + d) {p | g (snd p) = g (fst p)} := by
    have h := definable_equal_values S hg
    convert h using 2
    ext p
    exact eq_comm
  have hlex : S.Definable (d + d)
      {p | Pi.Lex (· < ·) (· < ·) (snd p) (fst p)} := by
    have h := definable_coordMap_preimage S (swapIdx d d) (definable_lex S d)
    have hset : {p : Space (d + d) | coordMap (swapIdx d d) p ∈
          {p | Pi.Lex (· < ·) (· < ·) (fst p) (snd p)}} =
        {p | Pi.Lex (· < ·) (· < ·) (snd p) (fst p)} := by
      ext p
      change Pi.Lex (· < ·) (· < ·) (fst (coordMap (swapIdx d d) p))
        (snd (coordMap (swapIdx d d) p)) ↔ Pi.Lex (· < ·) (· < ·) (snd p) (fst p)
      rw [coordMap_swapIdx]
      simp only [fst_pair, snd_pair]
    rwa [hset] at h
  have h := lemma_3_1_i_proof S (lemma_3_1_i_proof S (lemma_3_1_i_proof S hfst hsnd) heq) hlex
  convert h using 2
  ext p
  simp only [badPairs, mem_ofPred_eq, mem_inter_iff]
  tauto

/-- Every least fibre layer is definable. -/
theorem definable_lexLeastLayer (S : OMinStructure) {d k : ℕ} {B : Set (Space d)}
    {g : Space d → Space k} (hB : S.Definable d B) (hg : DMapOn S univ g) :
    S.Definable d (lexLeastLayer B g) := by
  have hp := definable_projLast S d (definable_badPairs S hB hg)
  have hcompl : S.Definable d {x | ¬∃ y : Space d, pair x y ∈ badPairs B g} := by
    simpa only [Set.compl_setOf] using S.definable_compl d hp
  exact lemma_3_1_i_proof S hB hcompl

lemma lexLeastLayer_subset {d k : ℕ} (B : Set (Space d)) (g : Space d → Space k) :
    lexLeastLayer B g ⊆ B := fun _ hx => hx.1

lemma injOn_lexLeastLayer {d k : ℕ} (B : Set (Space d)) (g : Space d → Space k) :
    InjOn g (lexLeastLayer B g) := by
  intro x hx y hy hxy
  rw [mem_lexLeastLayer] at hx hy
  apply toLex_inj.mp
  apply le_antisymm
  · apply not_lt.mp
    exact hx.2 y hy.1 hxy.symm
  · apply not_lt.mp
    exact hy.2 x hx.1 hxy

lemma exists_lexLeastLayer_same_value {d k : ℕ} {B : Set (Space d)}
    {g : Space d → Space k} {x : Space d} (hx : x ∈ B)
    (hfin : (slice B g x).Finite) :
    ∃ m ∈ lexLeastLayer B g, g m = g x := by
  have hxs : x ∈ slice B g x := ⟨hx, rfl⟩
  obtain ⟨m, hm, hmin⟩ := Set.exists_min_image (slice B g x) toLex hfin ⟨x, hxs⟩
  refine ⟨m, ?_, hm.2⟩
  rw [mem_lexLeastLayer]
  refine ⟨hm.1, ?_⟩
  intro y hy hfy hlex
  have hle : toLex m ≤ toLex y := hmin y ⟨hy, hfy.trans hm.2⟩
  exact (not_le_of_gt hlex) hle

#print axioms definable_badPairs
#print axioms definable_lexLeastLayer
#print axioms injOn_lexLeastLayer
#print axioms exists_lexLeastLayer_same_value

/-- A definable finite-to-one map splits into finitely many definable injective
layers.  The only fibre hypothesis is the uniform `ncard` bound; finiteness is
kept separately so the statement matches `HasUniformFiniteness` directly. -/
theorem exists_definable_injective_layers_of_slice_ncard_le (S : OMinStructure)
    {d k : ℕ} {g : Space d → Space k} (hg : DMapOn S univ g) {B : Set (Space d)} :
    ∀ (N : ℕ), S.Definable d B → (∀ x, (slice B g x).Finite) →
      (∀ x, (slice B g x).ncard ≤ N) →
      ∃ L : Fin N → Set (Space d),
        (∀ i, S.Definable d (L i)) ∧ (∀ i, L i ⊆ B) ∧
        (∀ i, InjOn g (L i)) ∧ B ⊆ ⋃ i, L i := by
  intro N
  induction N generalizing B with
  | zero =>
      intro hB hfin hN
      have hBe : B = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hxs : x ∈ slice B g x := ⟨hx, rfl⟩
        have hpos : 0 < (slice B g x).ncard :=
          (Set.ncard_pos (hfin x)).mpr ⟨x, hxs⟩
        exact (not_lt_of_ge (hN x)) hpos
      refine ⟨fun i => Fin.elim0 i, ?_, ?_, ?_, ?_⟩
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
      · simpa [hBe]
  | succ N ih =>
      intro hB hfin hN
      let L₀ := lexLeastLayer B g
      let B' := B \ L₀
      have hL₀def : S.Definable d L₀ := definable_lexLeastLayer S hB hg
      have hBdef' : S.Definable d B' := by
        exact lemma_3_1_i_proof S hB (S.definable_compl d hL₀def)
      have hfin' : ∀ x, (slice B' g x).Finite := by
        intro x
        exact (hfin x).subset (slice_mono (show B' ⊆ B from sdiff_subset))
      have hN' : ∀ x, (slice B' g x).ncard ≤ N := by
        intro x
        by_cases hne : (slice B' g x).Nonempty
        · obtain ⟨y, hy, hfy⟩ := hne
          have hfibres : slice B' g x = slice B' g y := by
            ext z
            simp only [mem_slice]
            constructor
            · rintro ⟨hz, hfz⟩
              exact ⟨hz, hfz.trans hfy.symm⟩
            · rintro ⟨hz, hfz⟩
              exact ⟨hz, hfz.trans hfy⟩
          rw [hfibres]
          obtain ⟨m, hm, hfm⟩ := exists_lexLeastLayer_same_value hy.1 (hfin y)
          have hmy : m ∈ slice B g y := ⟨hm.1, hfm⟩
          have hEq : slice B' g y = slice B g y \ {m} := by
            ext z
            constructor
            · rintro ⟨⟨hzB, hzL⟩, hfz⟩
              refine ⟨⟨hzB, hfz⟩, ?_⟩
              simp only [mem_singleton_iff]
              intro hzm
              subst z
              exact hzL hm
            · rintro ⟨⟨hzB, hfz⟩, hzm⟩
              have hzL : z ∉ L₀ := by
                intro hz
                have hzmeq : z = m :=
                  injOn_lexLeastLayer B g hz hm (hfz.trans hfm.symm)
                exact hzm (by simpa [hzmeq])
              exact ⟨⟨hzB, hzL⟩, hfz⟩
          rw [hEq]
          have hlt := Set.ncard_sdiff_singleton_lt_of_mem hmy (hfin y)
          exact Nat.le_of_lt_succ (lt_of_lt_of_le hlt (hN y))
        · rw [not_nonempty_iff_eq_empty.mp hne]
          simp
      obtain ⟨L, hLdef, hLsub, hLinj, hLcover⟩ := ih hBdef' hfin' hN'
      let L' : Fin (N + 1) → Set (Space d) := Fin.cases L₀ L
      refine ⟨L', ?_, ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact hL₀def
        · exact hLdef j
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact lexLeastLayer_subset B g
        · exact (hLsub j).trans sdiff_subset
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact injOn_lexLeastLayer B g
        · exact hLinj j
      · intro x hx
        by_cases hx₀ : x ∈ L₀
        · exact mem_iUnion.mpr ⟨0, hx₀⟩
        · have hx' : x ∈ B' := ⟨hx, hx₀⟩
          obtain ⟨i, hi⟩ := mem_iUnion.mp (hLcover hx')
          exact mem_iUnion.mpr ⟨i.succ, hi⟩

#print axioms exists_definable_injective_layers_of_slice_ncard_le

/-- The definable layers are measurable. -/
theorem exists_measurable_injective_layers_of_slice_ncard_le (S : OMinStructure)
    {d k : ℕ} {g : Space d → Space k} (hg : DMapOn S univ g) {B : Set (Space d)}
    (N : ℕ) (hB : S.Definable d B) (hfin : ∀ x, (slice B g x).Finite)
    (hN : ∀ x, (slice B g x).ncard ≤ N) :
    ∃ L : Fin N → Set (Space d),
      (∀ i, MeasurableSet (L i)) ∧ (∀ i, L i ⊆ B) ∧
      (∀ i, InjOn g (L i)) ∧ B ⊆ ⋃ i, L i := by
  obtain ⟨L, hLdef, hLsub, hLinj, hLcover⟩ :=
    exists_definable_injective_layers_of_slice_ncard_le S hg N hB hfin hN
  exact ⟨L, fun i => S.measurableSet_of_definable (hLdef i), hLsub, hLinj, hLcover⟩

#print axioms exists_measurable_injective_layers_of_slice_ncard_le

/-- Bounded definable differentiable finite-to-one square maps have finite
total Jacobian integral.  Uniform fibre finiteness replaces any global
injectivity or nonzero-Jacobian hypothesis. -/
theorem lintegral_abs_det_fderiv_ne_top_of_finite_definable (S : OMinStructure)
    {d : ℕ} {B : Set (Space d)} {g : Space d → Space d}
    (hg : DMapOn S univ g) (hB : S.Definable d B) (hBopen : IsOpen B)
    (hBimage : Bornology.IsBounded (g '' B))
    (hgdiff : DifferentiableOn ℝ g B)
    (N : ℕ) (hfin : ∀ x, (slice B g x).Finite)
    (hN : ∀ x, (slice B g x).ncard ≤ N) :
    (∫⁻ x in B, ENNReal.ofReal |(fderiv ℝ g x).det| ∂volume) ≠ ⊤ := by
  obtain ⟨L, hLmeas, hLsub, hLinj, hLcover⟩ :=
    exists_measurable_injective_layers_of_slice_ncard_le S hg N hB hfin hN
  let J : Space d → ℝ≥0∞ := fun x => ENNReal.ofReal |(fderiv ℝ g x).det|
  have hder : ∀ i, ∀ x ∈ L i,
      HasFDerivWithinAt g (fderiv ℝ g x) (L i) x := by
    intro i x hx
    have hxB : x ∈ B := hLsub i hx
    exact ((hgdiff x hxB).differentiableAt (hBopen.mem_nhds hxB)).hasFDerivAt.hasFDerivWithinAt
  have hLayer : ∀ i, (∫⁻ x in L i, J x ∂volume) ≠ ⊤ := by
    intro i
    rw [show (∫⁻ x in L i, J x ∂volume) =
        ∫⁻ x in L i, ENNReal.ofReal |(fderiv ℝ g x).det| ∂volume from rfl]
    rw [lintegral_abs_det_fderiv_eq_addHaar_image volume (hLmeas i) (hder i) (hLinj i)]
    have himg : g '' L i ⊆ g '' B := image_mono (hLsub i)
    exact (hBimage.subset himg).measure_lt_top.ne
  have hsum : (∑' i, ∫⁻ x in L i, J x ∂volume) ≠ ⊤ := by
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.mpr (fun i _ => hLayer i)
  apply ne_top_of_le_ne_top hsum
  calc
    (∫⁻ x in B, J x ∂volume) ≤ ∫⁻ x in ⋃ i, L i, J x ∂volume :=
      lintegral_mono_set hLcover
    _ ≤ ∑' i, ∫⁻ x in L i, J x ∂volume := lintegral_iUnion_le _ _

#print axioms lintegral_abs_det_fderiv_ne_top_of_finite_definable

/-- A discrete definable set is finite.  A cell decomposition has only
singleton cells inside such a set, because cells are preconnected. -/
theorem finite_definable_of_isDiscrete (S : OMinStructure) {n : ℕ} (hn : 0 < n)
    {A : Set (Space n)} (hA : S.Definable n A) (hdiscrete : IsDiscrete A) : A.Finite := by
  classical
  obtain ⟨D, hcell, hdisj, hcover, hpart⟩ :=
    (cellDecomposition_pos_unconditional (S := S) n hn) A hA
  let D' := D.filter (fun C => C ⊆ A)
  have hsub : ∀ C ∈ D', C.Subsingleton := by
    intro C hC
    have hCA : C ⊆ A := (Finset.mem_filter.mp hC).2
    obtain ⟨d, hd⟩ := hcell C (Finset.mem_filter.mp hC).1
    exact hd.isPreconnected.isDiscrete_iff_subsingleton.mp (hdiscrete.mono hCA)
  have hAeq : A = ⋃ C ∈ (D' : Set (Set (Space n))), C := by
    apply Subset.antisymm
    · intro x hxA
      obtain ⟨C, hCD, hxC⟩ := hcover x
      have hCA : C ⊆ A := by
        rcases hpart C hCD with h | h
        · exact h
        · exact absurd hxA (Set.disjoint_left.mp h hxC)
      exact mem_biUnion (show C ∈ (D' : Set (Set (Space n))) by
        simpa [D'] using And.intro hCD hCA) hxC
    · refine iUnion_subset (fun C => iUnion_subset (fun hC => ?_))
      exact (Finset.mem_filter.mp hC).2
  have hfin : (⋃ C ∈ (D' : Set (Set (Space n))), C).Finite :=
    D'.finite_toSet.biUnion (fun C hC => (hsub C hC).finite)
  rwa [← hAeq] at hfin

#print axioms finite_definable_of_isDiscrete

/-- Every slice of a definable map over a definable base is definable. -/
theorem definable_slice (S : OMinStructure) {d k : ℕ} {B : Set (Space d)}
    {g : Space d → Space k} (hB : S.Definable d B) (hg : DMapOn S univ g) (a : Space d) :
    S.Definable d (slice B g a) := by
  have h := definableMap_preimage S
    (definableMap_restrict S hB hg (subset_univ B)) (definable_singleton S (g a))
  convert h using 2
  ext x
  simp [slice]

#print axioms definable_slice

/-- Uniform finiteness for arbitrary fibre dimensions, from Corollary 3.13's
component bound. -/
theorem exists_ncard_bound_of_finite_fibres (S : OMinStructure) {m n : ℕ}
    (hn : 0 < n) {Z : Set (Space (m + n))} (hZ : S.IsDefinableFamily Z)
    (hfin : ∀ a : Space m, (fiber Z a).Finite) :
    ∃ N : ℕ, ∀ a : Space m, (fiber Z a).ncard ≤ N := by
  obtain ⟨N, hN⟩ := corollary_3_13_gen (S := S) theorem36Hypothesis_unconditional hn hZ
  refine ⟨N, fun a => ?_⟩
  have h := (hN a).2
  rw [encard_connectedComponents_of_finite (hfin a)] at h
  have h' : ((fiber Z a).ncard : ENat) ≤ (N : ENat) := by
    rw [(hfin a).cast_ncard_eq]
    exact h
  exact_mod_cast h'

#print axioms exists_ncard_bound_of_finite_fibres

/-- A square `C¹` map with everywhere nonsingular derivative has discrete
fibres on every subset of its domain, by the local inverse theorem. -/
theorem isDiscrete_slice_of_det_ne_zero {d : ℕ} {B U : Set (Space d)}
    {g : Space d → Space d} (hBU : B ⊆ U) (hU : IsOpen U)
    (hg : ContDiffOn ℝ 1 g U)
    (hdet : ∀ x ∈ U, (fderiv ℝ g x).det ≠ 0) (a : Space d) :
    IsDiscrete (slice B g a) := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  have hxU : x ∈ U := hBU hx.1
  have hxc : ContDiffAt ℝ 1 g x := hg.contDiffAt (hU.mem_nhds hxU)
  let e : Space d ≃L[ℝ] Space d :=
    (fderiv ℝ g x).toContinuousLinearEquivOfDetNeZero (hdet x hxU)
  have hs : HasStrictFDerivAt g (e : Space d →L[ℝ] Space d) x := by
    apply hxc.hasStrictFDerivAt _ one_ne_zero
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (hxc.differentiableAt one_ne_zero).hasFDerivAt
  let E := hs.toOpenPartialHomeomorph g
  have hxE : x ∈ E.source := hs.mem_toOpenPartialHomeomorph_source
  have hginj : InjOn g E.source := by
    intro y hy z hz hgyz
    exact E.injOn hy hz hgyz
  refine ⟨E.source, E.open_source, ?_⟩
  ext y
  simp only [mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hyE, hyB, hyg⟩
    exact hginj hyE hxE (hyg.trans hx.2.symm)
  · rintro rfl
    exact ⟨hxE, hx⟩

#print axioms isDiscrete_slice_of_det_ne_zero

/-- Every slice of a definable nonsingular square map is finite. -/
theorem finite_slice_of_det_ne_zero (S : OMinStructure) {d : ℕ} (hd : 0 < d)
    {B U : Set (Space d)} {g : Space d → Space d}
    (hB : S.Definable d B) (hgdef : DMapOn S univ g)
    (hBU : B ⊆ U) (hU : IsOpen U) (hg : ContDiffOn ℝ 1 g U)
    (hdet : ∀ x ∈ U, (fderiv ℝ g x).det ≠ 0) (a : Space d) :
    (slice B g a).Finite :=
  finite_definable_of_isDiscrete S hd (definable_slice S hB hgdef a)
    (isDiscrete_slice_of_det_ne_zero hBU hU hg hdet a)

#print axioms finite_slice_of_det_ne_zero

/-- The family whose fibre at `a` is `slice B g a`. -/
def sameValueFamily {d k : ℕ} (B : Set (Space d)) (g : Space d → Space k) :
    Set (Space (d + d)) :=
  {p | snd p ∈ B ∧ g (snd p) = g (fst p)}

lemma fiber_sameValueFamily {d k : ℕ} (B : Set (Space d)) (g : Space d → Space k)
    (a : Space d) : fiber (sameValueFamily B g) a = slice B g a := by
  ext x
  simp [fiber, sameValueFamily, slice]

/-- The common-value family is definable. -/
theorem definable_sameValueFamily (S : OMinStructure) {d k : ℕ} {B : Set (Space d)}
    {g : Space d → Space k} (hB : S.Definable d B) (hg : DMapOn S univ g) :
    S.Definable (d + d) (sameValueFamily B g) := by
  have hsnd : S.Definable (d + d) {p | snd p ∈ B} := definable_cylSnd S d hB
  have heq : S.Definable (d + d) {p | g (snd p) = g (fst p)} := by
    have h := definable_equal_values S hg
    convert h using 2
    ext p
    exact eq_comm
  have h := lemma_3_1_i_proof S hsnd heq
  convert h using 2
  ext p
  simp [sameValueFamily]

#print axioms definable_sameValueFamily

/-- A definable nonsingular square map splits over every definable subset of
its domain into finitely many definable injective layers. -/
theorem exists_definable_injective_layers_of_det_ne_zero (S : OMinStructure)
    {d : ℕ} (hd : 0 < d) {B U : Set (Space d)} {g : Space d → Space d}
    (hB : S.Definable d B) (hgdef : DMapOn S univ g)
    (hBU : B ⊆ U) (hU : IsOpen U) (hg : ContDiffOn ℝ 1 g U)
    (hdet : ∀ x ∈ U, (fderiv ℝ g x).det ≠ 0) :
    ∃ (N : ℕ) (L : Fin N → Set (Space d)),
      (∀ i, S.Definable d (L i)) ∧ (∀ i, L i ⊆ B) ∧
      (∀ i, InjOn g (L i)) ∧ B ⊆ ⋃ i, L i := by
  let hbound : ∃ N : ℕ, ∀ a : Space d, (fiber (sameValueFamily B g) a).ncard ≤ N := by
    apply exists_ncard_bound_of_finite_fibres S hd (definable_sameValueFamily S hB hgdef)
    intro a
    rw [fiber_sameValueFamily]
    exact finite_slice_of_det_ne_zero S hd hB hgdef hBU hU hg hdet a
  let N := Classical.choose hbound
  have hN : ∀ a : Space d, (fiber (sameValueFamily B g) a).ncard ≤ N := by
    exact Classical.choose_spec hbound
  have hfin : ∀ a : Space d, (slice B g a).Finite := by
    intro a
    exact finite_slice_of_det_ne_zero S hd hB hgdef hBU hU hg hdet a
  have hN' : ∀ a : Space d, (slice B g a).ncard ≤ N := by
    intro a
    rw [← fiber_sameValueFamily]
    exact hN a
  obtain ⟨L, hLdef, hLsub, hLinj, hLcover⟩ :=
    exists_definable_injective_layers_of_slice_ncard_le S hgdef N hB hfin hN'
  exact ⟨N, L, hLdef, hLsub, hLinj, hLcover⟩

#print axioms exists_definable_injective_layers_of_det_ne_zero

/-- Jacobian finiteness on an arbitrary definable subset of an open set on
which the map is differentiable. -/
theorem lintegral_abs_det_fderiv_ne_top_of_finite_definable_on_open (S : OMinStructure)
    {d : ℕ} {B U : Set (Space d)} {g : Space d → Space d}
    (hg : DMapOn S univ g) (hB : S.Definable d B)
    (hBU : B ⊆ U) (hU : IsOpen U) (hBimage : Bornology.IsBounded (g '' B))
    (hgdiff : DifferentiableOn ℝ g U)
    (N : ℕ) (hfin : ∀ x, (slice B g x).Finite)
    (hN : ∀ x, (slice B g x).ncard ≤ N) :
    (∫⁻ x in B, ENNReal.ofReal |(fderiv ℝ g x).det| ∂volume) ≠ ⊤ := by
  obtain ⟨L, hLmeas, hLsub, hLinj, hLcover⟩ :=
    exists_measurable_injective_layers_of_slice_ncard_le S hg N hB hfin hN
  let J : Space d → ℝ≥0∞ := fun x => ENNReal.ofReal |(fderiv ℝ g x).det|
  have hder : ∀ i, ∀ x ∈ L i,
      HasFDerivWithinAt g (fderiv ℝ g x) (L i) x := by
    intro i x hx
    have hxU : x ∈ U := hBU (hLsub i hx)
    exact ((hgdiff x hxU).differentiableAt (hU.mem_nhds hxU)).hasFDerivAt.hasFDerivWithinAt
  have hLayer : ∀ i, (∫⁻ x in L i, J x ∂volume) ≠ ⊤ := by
    intro i
    rw [show (∫⁻ x in L i, J x ∂volume) =
        ∫⁻ x in L i, ENNReal.ofReal |(fderiv ℝ g x).det| ∂volume from rfl]
    rw [lintegral_abs_det_fderiv_eq_addHaar_image volume (hLmeas i) (hder i) (hLinj i)]
    exact (hBimage.subset (image_mono (hLsub i))).measure_lt_top.ne
  have hsum : (∑' i, ∫⁻ x in L i, J x ∂volume) ≠ ⊤ := by
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.mpr (fun i _ => hLayer i)
  apply ne_top_of_le_ne_top hsum
  calc
    (∫⁻ x in B, J x ∂volume) ≤ ∫⁻ x in ⋃ i, L i, J x ∂volume :=
      lintegral_mono_set hLcover
    _ ≤ ∑' i, ∫⁻ x in L i, J x ∂volume := lintegral_iUnion_le _ _

#print axioms lintegral_abs_det_fderiv_ne_top_of_finite_definable_on_open

/-- Jacobian finiteness with nonsingularity supplying the finite-layer bound. -/
theorem lintegral_abs_det_fderiv_ne_top_of_det_ne_zero (S : OMinStructure)
    {d : ℕ} (hd : 0 < d) {B U : Set (Space d)} {g : Space d → Space d}
    (hB : S.Definable d B) (hgdef : DMapOn S univ g)
    (hBU : B ⊆ U) (hU : IsOpen U) (hg : ContDiffOn ℝ 1 g U)
    (hdet : ∀ x ∈ U, (fderiv ℝ g x).det ≠ 0)
    (hBimage : Bornology.IsBounded (g '' B)) :
    (∫⁻ x in B, ENNReal.ofReal |(fderiv ℝ g x).det| ∂volume) ≠ ⊤ := by
  let hbound : ∃ N : ℕ, ∀ a : Space d, (fiber (sameValueFamily B g) a).ncard ≤ N := by
    apply exists_ncard_bound_of_finite_fibres S hd (definable_sameValueFamily S hB hgdef)
    intro a
    rw [fiber_sameValueFamily]
    exact finite_slice_of_det_ne_zero S hd hB hgdef hBU hU hg hdet a
  let N := Classical.choose hbound
  have hN : ∀ a : Space d, (fiber (sameValueFamily B g) a).ncard ≤ N := by
    exact Classical.choose_spec hbound
  have hfin : ∀ a : Space d, (slice B g a).Finite := fun a =>
    finite_slice_of_det_ne_zero S hd hB hgdef hBU hU hg hdet a
  have hN' : ∀ a : Space d, (slice B g a).ncard ≤ N := by
    intro a
    rw [← fiber_sameValueFamily]
    exact hN a
  exact lintegral_abs_det_fderiv_ne_top_of_finite_definable_on_open S hgdef hB hBU hU
    hBimage hg.differentiableOn_one N hfin hN'

#print axioms lintegral_abs_det_fderiv_ne_top_of_det_ne_zero

end CountingOMinimal.CoveringInduction
