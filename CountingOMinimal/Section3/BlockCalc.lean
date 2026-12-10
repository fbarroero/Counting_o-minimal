/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Block-coordinate definability calculus

`DMapOn` for `init` and `lastCoord`, and the pairing lemma
`DMapOn S D a → graphOn s definable → DMapOn S D (fun u => snocPt (a u) (s u))`, which is what
the definability of a cell's height-keeping chart consumes at the `graph` and `ivl`
constructors.  Member `m1` of swarm `smxdcm4f9`; see `docs/plan.md` §5o-octies, §5o-nonies.
-/
import CountingOMinimal.Section3.ChartFree

open Set Function Filter Topology
namespace CountingOMinimal
noncomputable section
variable {S : OMinStructure}

/-! ## 1. The two block index maps of the pairing -/

/-- `(q, z) ↦ (q, init z)` on indices, for `q : Space d`, `z : Space (n+1)`. -/
def pairIdxA (d n : ℕ) : Fin (d + n) → Fin (d + (n + 1)) :=
  fun i => ⟨(i : ℕ), by have := i.isLt; omega⟩

/-- `(q, z) ↦ (q, lastCoord z)` on indices. -/
def pairIdxB (d n : ℕ) : Fin (d + 1) → Fin (d + (n + 1)) :=
  Fin.lastCases ⟨d + n, by omega⟩ (fun i => ⟨(i : ℕ), by have := i.isLt; omega⟩)

theorem coordMap_pairIdxA {d n : ℕ} (q : Space d) (z : Space (n + 1)) :
    coordMap (pairIdxA d n) (pair q z) = pair q (init z) := by
  funext i
  show pair q z (pairIdxA d n i) = pair q (init z) i
  refine Fin.addCases ?_ ?_ i
  · intro j
    have hidx : pairIdxA d n (Fin.castAdd n j)
        = (Fin.castAdd (n + 1) j : Fin (d + (n + 1))) :=
      Fin.ext (by simp [pairIdxA])
    rw [hidx]
    show Fin.append q z (Fin.castAdd (n + 1) j)
      = Fin.append q (fun i => z (Fin.castSucc i)) (Fin.castAdd n j)
    rw [Fin.append_left, Fin.append_left]
  · intro j
    have hidx : pairIdxA d n (Fin.natAdd d j)
        = (Fin.natAdd d (Fin.castSucc j) : Fin (d + (n + 1))) :=
      Fin.ext (by simp [pairIdxA])
    rw [hidx]
    show Fin.append q z (Fin.natAdd d (Fin.castSucc j))
      = Fin.append q (fun i => z (Fin.castSucc i)) (Fin.natAdd d j)
    rw [Fin.append_right, Fin.append_right]

theorem coordMap_pairIdxB {d n : ℕ} (q : Space d) (z : Space (n + 1)) :
    coordMap (pairIdxB d n) (pair q z) = snocPt q (lastCoord z) := by
  funext i
  show pair q z (pairIdxB d n i) = snocPt q (lastCoord z) i
  refine Fin.addCases ?_ ?_ i
  · intro j
    have hidx : pairIdxB d n (Fin.castAdd 1 j)
        = (Fin.castAdd (n + 1) j : Fin (d + (n + 1))) := by
      rw [show Fin.castAdd 1 j = Fin.castSucc j from rfl]
      simp only [pairIdxB]
      rw [Fin.lastCases_castSucc]
      rfl
    rw [hidx]
    show Fin.append q z (Fin.castAdd (n + 1) j) = snocPt q (lastCoord z) (Fin.castAdd 1 j)
    rw [Fin.append_left]
    exact (congrFun (init_snocPt q (lastCoord z)) j).symm
  · intro j
    have hj : (j : ℕ) = 0 := by have := j.isLt; omega
    have hidx : pairIdxB d n (Fin.natAdd d j) = (⟨d + n, by omega⟩ : Fin (d + (n + 1))) := by
      rw [show (Fin.natAdd d j : Fin (d + 1)) = Fin.last d from Fin.ext (by simp [hj])]
      simp only [pairIdxB]
      rw [Fin.lastCases_last]
    rw [hidx]
    show Fin.append q z (⟨d + n, by omega⟩ : Fin (d + (n + 1)))
      = snocPt q (lastCoord z) (Fin.natAdd d j)
    rw [show (Fin.natAdd d j : Fin (d + 1)) = Fin.last d from Fin.ext (by simp [hj])]
    rw [show snocPt q (lastCoord z) (Fin.last d) = lastCoord z from lastCoord_snocPt q (lastCoord z)]
    rw [show (⟨d + n, by omega⟩ : Fin (d + (n + 1))) = Fin.natAdd d (Fin.last n) from
      Fin.ext (by simp)]
    rw [Fin.append_right]
    rfl

/-! ## 2. The pairing lemma -/

/-- **The graph of `u ↦ snocPt (a u) (s u)` is definable** when `a` is definable on `D` and `s`
has a definable graph.  (The domain constraint `fst q ∈ D` travels with `a`'s graph, since
`DMapOn` records it.) -/
theorem definable_snocPtPair {d n : ℕ} {D : Set (Space d)} {a : Space d → Space n}
    {s : Space d → ℝ} (ha : DMapOn S D a) (hs : S.Definable (d + 1) (graphOn s)) :
    DMapOn S D (fun u => snocPt (a u) (s u)) := by
  classical
  have h1 : S.Definable (d + (n + 1))
      {q : Space (d + (n + 1)) | coordMap (pairIdxA d n) q ∈
        {q : Space (d + n) | fst q ∈ D ∧ snd q = a (fst q)}} :=
    definable_coordMap_preimage S (pairIdxA d n) ha
  have h2 : S.Definable (d + (n + 1))
      {q : Space (d + (n + 1)) | coordMap (pairIdxB d n) q ∈ graphOn s} :=
    definable_coordMap_preimage S (pairIdxB d n) hs
  have hW := lemma_3_1_i_proof S h1 h2
  convert hW using 2
  ext q
  have hqa : q = pair (fst q) (snd q) := (pair_fst_snd q).symm
  have hkey : (coordMap (pairIdxA d n) q ∈
        {q : Space (d + n) | fst q ∈ D ∧ snd q = a (fst q)})
      ↔ (fst q ∈ D ∧ init (snd q) = a (fst q)) := by
    conv_lhs => rw [hqa, coordMap_pairIdxA]
    simp only [mem_ofPred_eq, fst_pair, snd_pair]
  have hkey2 : (coordMap (pairIdxB d n) q ∈ graphOn s)
      ↔ lastCoord (snd q) = s (fst q) := by
    conv_lhs => rw [hqa, coordMap_pairIdxB]
    simp only [graphOn, mem_ofPred_eq, lastCoord_snocPt, init_snocPt, fst_pair]
    exact eq_comm
  show (fst q ∈ D ∧ snd q = snocPt (a (fst q)) (s (fst q))) ↔
    ((coordMap (pairIdxA d n) q ∈ {q : Space (d + n) | fst q ∈ D ∧ snd q = a (fst q)}) ∧
      (coordMap (pairIdxB d n) q ∈ graphOn s))
  rw [hkey, hkey2]
  constructor
  · rintro ⟨hD, hq⟩
    exact ⟨⟨hD, by rw [hq, init_snocPt]⟩, by rw [hq, lastCoord_snocPt]⟩
  · rintro ⟨⟨hD, h1⟩, h2⟩
    exact ⟨hD, by rw [← h1, ← h2, snocPt_init_lastCoord]⟩

/-! ## 3. `init` and `lastCoord` are definable blocks -/

/-- The graph of `lastCoord : Space (n+1) → ℝ` is definable. -/
theorem definable_graphOn_lastCoord (n : ℕ) :
    S.Definable (n + 1 + 1) (graphOn (fun p : Space (n + 1) => lastCoord p)) := by
  have h := S.definable_eq (n + 1 + 1) (Fin.last (n + 1)) (Fin.castSucc (Fin.last n))
  have hset : graphOn (fun p : Space (n + 1) => lastCoord p)
      = {q : Space (n + 1 + 1) | q (Fin.last (n + 1)) = q (Fin.castSucc (Fin.last n))} := by
    ext q
    simp only [graphOn, mem_ofPred_eq, lastCoord, init]
    exact eq_comm
  rw [hset]
  exact h


end
end CountingOMinimal

#print axioms CountingOMinimal.definable_snocPtPair
#print axioms CountingOMinimal.definable_graphOn_lastCoord
