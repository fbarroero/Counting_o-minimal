/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section6.Twisted

/-!
# The Skolem graph in the original coordinates: `originalSkolemGraph`, its definability, its membership characterization, and the identity of its fibres with the split-coordinate graph.


-/

open MeasureTheory Set Function
namespace CountingOMinimal
namespace Section6Construction
open Section6Coord
noncomputable section

/-- The restricted Skolem graph transported from the split coordinates back to
the original left-associated `(φ,T,y)` coordinates. -/
def originalSkolemGraph {a n b c : ℕ} (h : n = b + c)
    (f : Space (a + b) → Space c) (P : Set (Space (a + b))) :
    Set (Space (a + n)) :=
  transportSet (congrArg (a + ·) h.symm) (graphRight f P)

/-- Membership in the transported graph, read in split coordinates. -/
@[simp] theorem mem_originalSkolemGraph {a n b c : ℕ} {h : n = b + c}
    {f : Space (a + b) → Space c} {P : Set (Space (a + b))}
    {p : Space a} {q : Space b} {z : Space c} :
    pair p (castSpace h.symm (pair q z)) ∈ originalSkolemGraph h f P ↔
      pair p q ∈ P ∧ z = f (pair p q) := by
  change castSpace (congrArg (a + ·) h)
    (pair p (castSpace h.symm (pair q z))) ∈ graphRight f P ↔ _
  rw [← castSpace_pair_right h]
  have hcancel : castSpace h (castSpace h.symm (pair q z)) = pair q z := by
    rw [castSpace_castSpace]
    rfl
  rw [hcancel]
  exact mem_graphRight

/-- Fibres of the transported graph are the transported graph fibres. -/
theorem fiber_originalSkolemGraph {a n b c : ℕ} (h : n = b + c)
    (f : Space (a + b) → Space c) (P : Set (Space (a + b))) (p : Space a) :
    fiber (originalSkolemGraph h f P) p =
      castSpace h.symm '' fiber (graphRight f P) p := by
  have hcancel : ∀ r : Space (b + c), castSpace h (castSpace h.symm r) = r := by
    intro r
    rw [castSpace_castSpace]
    rfl
  have hcancel' : ∀ y : Space n, castSpace h.symm (castSpace h y) = y := by
    intro y
    rw [castSpace_castSpace]
    rfl
  ext y
  constructor
  · intro hy
    have hy' : castSpace h y ∈ fiber (graphRight f P) p := by
      change pair p (castSpace h y) ∈ graphRight f P
      rw [castSpace_pair_right h]
      exact hy
    refine ⟨castSpace h y, hy', ?_⟩
    exact hcancel' y
  · rintro ⟨r, hr, rfl⟩
    change castSpace (congrArg (a + ·) h)
      (pair p (castSpace h.symm r)) ∈ graphRight f P
    rw [← castSpace_pair_right h, hcancel]
    exact hr

/-- Definability of the graph survives the transport to original coordinates. -/
theorem definable_originalSkolemGraph (S : OMinStructure) {a n b c : ℕ}
    (h : n = b + c) {f : Space (a + b) → Space c} {P : Set (Space (a + b))}
    (hG : S.Definable ((a + b) + c) (graphOnSet f P)) :
    S.Definable (a + n) (originalSkolemGraph h f P) := by
  exact definable_transportSet S _ (definable_graphRight S hG)

/-- The section property for a Skolem function puts its whole restricted graph
in the original family. -/
theorem originalSkolemGraph_subset {a n b c : ℕ} (h : n = b + c)
    (A : Set (Space (a + n))) (f : Space (a + b) → Space c)
    (hsec : ∀ r ∈ skolemProjection h A, pair r (f r) ∈ skolemInput h A) :
    originalSkolemGraph h f (skolemProjection h A) ⊆ A := by
  have hgraph : graphOnSet f (skolemProjection h A) ⊆ skolemInput h A := by
    intro q hq
    have hmem := hsec (fst q) hq.1
    have hqeq : pair (fst q) (f (fst q)) = q := by
      rw [← hq.2]
      exact pair_fst_snd q
    rwa [← hqeq]
  have hright := graphRight_subset (I := skolemInput h A) hgraph
  change graphRight f (skolemProjection h A) ⊆
    transportSet (Nat.add_assoc a b c) (unassoc (splitLast h A)) at hright
  rw [transportSet_unassoc] at hright
  intro x hx
  have hx' : castSpace (congrArg (a + ·) h) x ∈
      graphRight f (skolemProjection h A) := hx
  have hxs := hright hx'
  change castSpace (congrArg (a + ·) h).symm
    (castSpace (congrArg (a + ·) h) x) ∈ A at hxs
  simpa using hxs

/-- Proposition 3.14 produces a definable graph in the original coordinates,
contained in the given definable family. -/
theorem exists_originalSkolemGraph (S : OMinStructure) {a n b c : ℕ}
    (h : n = b + c) {A : Set (Space (a + n))} (hA : S.Definable (a + n) A) :
    ∃ f : Space (a + b) → Space c,
      S.Definable (a + n) (originalSkolemGraph h f (skolemProjection h A)) ∧
      originalSkolemGraph h f (skolemProjection h A) ⊆ A := by
  obtain ⟨f, hG, hsec⟩ :=
    Prop314.proposition_3_14_graph_proof S (definable_skolemInput S h hA)
  exact ⟨f, definable_originalSkolemGraph S h hG,
    originalSkolemGraph_subset h A f hsec⟩

/-- The definable set and inclusion (6.2) in Lemma 6.2, with `Z'` obtained
from the paper's actual Skolem graph. -/
theorem exists_section6_twisted (S : OMinStructure) {m n j : ℕ}
    (hjn : j ≤ n) {Z : Set (Space (m + n))} (hZ : S.IsDefinableFamily Z) :
    ∃ f : Space (n * n + m + j) → Space (n - j),
      let h : n = j + (n - j) := Section6Coord.lastBlockSplit hjn
      let G := originalSkolemGraph h f
        (skolemProjection h (section6Rotated Z))
      S.Definable (n * n + m + n) (section6Twisted G) ∧
      ∀ (φ : End n) (T : Space m),
        fiber (section6Twisted G) (pair φ T) ⊆ fiber Z T := by
  let h : n = j + (n - j) := Section6Coord.lastBlockSplit hjn
  obtain ⟨f, hGdef, hGsub⟩ :=
    exists_originalSkolemGraph S h (definable_section6Rotated S hZ)
  refine ⟨f, ?_⟩
  exact ⟨definable_section6Twisted S hGdef,
    fun φ T => fiber_section6Twisted_subset hGsub φ T⟩


end
end Section6Construction
end CountingOMinimal

#print axioms CountingOMinimal.Section6Construction.exists_section6_twisted
