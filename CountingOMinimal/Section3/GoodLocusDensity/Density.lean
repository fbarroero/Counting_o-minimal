/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# The non-normal-height function and the bad locus at general base dimension

Follows the argument of `tonysf/lean-OMIN` (v4.30.0-rc1); the Lean code was written for this
repository: see `NOTICE`.
-/
import CountingOMinimal.Section3.GoodLocusDensity.Definable

open Set Function
open scoped Topology

namespace CountingOMinimal
namespace GFD

noncomputable section

variable {m : ℕ}
variable {S : OMinStructure}

/-! ## 1. The vertical read-off of a point of `Space (m+1)` -/

/-- The index map `Fin (m+1) → Fin ((m+1)+1)` picking the point `(init p, u)` out of `(p, u)`. -/
def initU : Fin (m + 1) → Fin ((m + 1) + 1) :=
  Fin.lastCases (Fin.natAdd (m + 1) (0 : Fin 1)) (fun j => Fin.castAdd 1 (Fin.castSucc j))

theorem coordMap_initU {p : Space (m + 1)} {u : Space 1} :
    coordMap (initU (m := m)) (pair p u) = snocPt (init p) (u 0) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [coordMap, initU, snocPt_last]
  · simp only [coordMap, initU, Fin.lastCases_castSucc, pair, Fin.append_left, snocPt_castSucc,
      init]

/-! ## 2. The heights in `[-1,1]` and the non-normal heights -/

/-- `{p : Space (m+1) | lastCoord p ∈ Icc (-1) 1}`. -/
def heightIcc (m : ℕ) : Set (Space (m + 1)) := {p | lastCoord p ∈ Icc (-1 : ℝ) 1}

theorem definable_heightIcc (S : OMinStructure) : S.Definable (m + 1) (heightIcc m) := by
  have h1 : S.Definable (m + 1) {p : Space (m + 1) | p (Fin.last m) < -1} := by
    have h := def_coord_lt_const (S := S) (Fin.last m) (-1 : ℝ)
    simpa using h
  have h2 : S.Definable (m + 1) {p : Space (m + 1) | 1 < p (Fin.last m)} := by
    have h := definable_lt_coord_const (S := S) (1 : ℝ) (Fin.last m)
    simpa using h
  have hset : heightIcc m
      = ({p : Space (m + 1) | p (Fin.last m) < -1})ᶜ ∩
        ({p : Space (m + 1) | 1 < p (Fin.last m)})ᶜ := by
    ext p
    simp only [heightIcc, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_Icc, lastCoord,
      not_lt]
  rw [hset]
  exact lemma_3_1_i_proof S (S.definable_compl _ h1) (S.definable_compl _ h2)

/-- The definable relation "the height `lastCoord p` is non-normal over `init p`". -/
def nonNormalRel (A : Set (Space (m + 1))) : Set (Space (m + 1)) :=
  {p | p ∈ heightIcc m ∧ ¬ NormalPt A p}

theorem definable_nonNormalRel (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) : S.Definable (m + 1) (nonNormalRel A) :=
  lemma_3_1_i_proof S (definable_heightIcc (S := S) (m := m))
    (S.definable_compl _ (definable_normalPt (S := S) (m := m) hA))

/-- The non-normal heights of `A` over `x`. -/
def nonNormalHeights (A : Set (Space (m + 1))) (x : Space m) : Set ℝ :=
  {t : ℝ | snocPt x t ∈ nonNormalRel A}

theorem mem_nonNormalHeights {A : Set (Space (m + 1))} {x : Space m} {t : ℝ} :
    t ∈ nonNormalHeights A x ↔ t ∈ Icc (-1 : ℝ) 1 ∧ ¬ NormalHeightG A x t := by
  simp [nonNormalHeights, nonNormalRel, heightIcc, NormalHeightG, init_snocPt]

/-- The set of base points carrying a non-normal height in `[-1,1]`. -/
def badLocus (A : Set (Space (m + 1))) : Set (Space m) :=
  {x | ∃ t : ℝ, snocPt x t ∈ nonNormalRel A}

theorem mem_badLocus {A : Set (Space (m + 1))} {x : Space m} :
    x ∈ badLocus A ↔ (nonNormalHeights A x).Nonempty := Iff.rfl

theorem definable_badLocus (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) : S.Definable m (badLocus A) := by
  have h := definable_projLast S 1 (definable_nonNormalRel (S := S) (m := m) hA)
  have hset : {x : Space m | ∃ z : Space 1, pair x z ∈ nonNormalRel A} = badLocus A := by
    ext x
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨z 0, ?_⟩
      rw [← pair_one_snocPt, show (fun _ : Fin 1 => z 0) = z from mk1_eta z]
      exact hz
    · rintro ⟨t, ht⟩
      refine ⟨mk1 t, ?_⟩
      have hpe : pair x (mk1 t) = snocPt x t := by simpa [mk1] using pair_one_snocPt x t
      rwa [hpe]
  rw [hset] at h
  exact h

/-- The complement of the bad locus is the good locus. -/
theorem not_bad_iff {A : Set (Space (m + 1))} {x : Space m} :
    x ∉ badLocus A ↔ ∀ t ∈ Icc (-1 : ℝ) 1, NormalHeightG A x t := by
  simp only [mem_badLocus, Set.Nonempty, not_exists, mem_nonNormalHeights, not_and]
  constructor
  · intro h t ht
    by_contra hn
    exact h t ht hn
  · intro h t ht hn
    exact hn (h t ht)

/-! ## 3. `β`, the least non-normal height -/

theorem isCompact_nonNormalHeights {A : Set (Space (m + 1))} (x : Space m) :
    IsCompact (nonNormalHeights A x) := by
  have hopen : IsOpen {p : Space (m + 1) | NormalPt A p} := isOpen_normalPt (m := m) A
  have hcont : Continuous (fun t : ℝ => snocPt x t) := by
    refine continuous_pi fun i => ?_
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have h : (fun t : ℝ => snocPt x t (Fin.last m)) = fun t => t := by
        funext t; rw [snocPt_last]
      rw [h]; exact continuous_id
    · have h : (fun t : ℝ => snocPt x t (Fin.castSucc j)) = fun _ => x j := by
        funext t; rw [snocPt_castSucc]
      rw [h]; exact continuous_const
  have hclosed : IsClosed {t : ℝ | snocPt x t ∈ {p : Space (m + 1) | ¬ NormalPt A p}} :=
    hopen.isClosed_compl.preimage hcont
  have hset : nonNormalHeights A x
      = Icc (-1 : ℝ) 1 ∩ {t : ℝ | snocPt x t ∈ {p : Space (m + 1) | ¬ NormalPt A p}} := by
    ext t
    simp only [nonNormalHeights, nonNormalRel, heightIcc, mem_ofPred_eq, mem_inter_iff, mem_Icc,
      mem_setOf_eq, lastCoord_snocPt]
  rw [hset]
  exact isCompact_Icc.inter_right hclosed

/-- **`β x`**: the least non-normal height of the fibre over `x`. -/
noncomputable def beta (A : Set (Space (m + 1))) (x : Space m) : ℝ :=
  sInf (nonNormalHeights A x)

theorem beta_isLeast {A : Set (Space (m + 1))} {x : Space m} (hx : x ∈ badLocus A) :
    IsLeast (nonNormalHeights A x) (beta A x) :=
  (isCompact_nonNormalHeights (A := A) x).isLeast_sInf hx

theorem beta_mem {A : Set (Space (m + 1))} {x : Space m} (hx : x ∈ badLocus A) :
    beta A x ∈ Icc (-1 : ℝ) 1 ∧ ¬ NormalHeightG A x (beta A x) :=
  mem_nonNormalHeights.mp (beta_isLeast hx).1

/-! ## 4. Definability of `β` on the bad locus -/

/-- The graph of `β` as a set of `(x,t)`: `t` is non-normal and no smaller height is. -/
def betaGraph (A : Set (Space (m + 1))) : Set (Space (m + 1)) :=
  {p | p ∈ nonNormalRel A ∧
    ¬ ∃ u : Space 1, pair p u ∈ {q : Space ((m + 1) + 1) |
      coordMap (initU (m := m)) q ∈ nonNormalRel A ∧
        q (Fin.natAdd (m + 1) (0 : Fin 1)) < q (Fin.castAdd 1 (Fin.last m))}}

theorem definable_betaGraph (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) : S.Definable (m + 1) (betaGraph A) := by
  have h1 : S.Definable ((m + 1) + 1) {q : Space ((m + 1) + 1) |
      coordMap (initU (m := m)) q ∈ nonNormalRel A} :=
    definable_coordMap_preimage S (initU (m := m)) (definable_nonNormalRel (S := S) (m := m) hA)
  have h2 : S.Definable ((m + 1) + 1) {q : Space ((m + 1) + 1) |
      q (Fin.natAdd (m + 1) (0 : Fin 1)) < q (Fin.castAdd 1 (Fin.last m))} :=
    def_coord_lt S (Fin.natAdd (m + 1) (0 : Fin 1)) (Fin.castAdd 1 (Fin.last m))
  have h3 : S.Definable (m + 1) {p : Space (m + 1) | ∃ u : Space 1, pair p u ∈
      {q : Space ((m + 1) + 1) |
        coordMap (initU (m := m)) q ∈ nonNormalRel A ∧
          q (Fin.natAdd (m + 1) (0 : Fin 1)) < q (Fin.castAdd 1 (Fin.last m))}} :=
    definable_projLast S 1 (lemma_3_1_i_proof S h1 h2)
  exact lemma_3_1_i_proof S (definable_nonNormalRel (S := S) (m := m) hA)
    (S.definable_compl _ h3)

/-- **`betaGraph` is exactly the graph of `β` over the bad locus.** -/
theorem betaGraph_eq (A : Set (Space (m + 1))) :
    betaGraph A = {p : Space (m + 1) | init p ∈ badLocus A ∧ beta A (init p) = lastCoord p} := by
  ext p
  constructor
  · rintro ⟨hpNN, hmin⟩
    have hp' : snocPt (init p) (lastCoord p) ∈ nonNormalRel A := by
      rwa [snocPt_init_lastCoordG]
    have hbase : init p ∈ badLocus A := ⟨lastCoord p, hp'⟩
    have hleast := beta_isLeast hbase
    have hpNNmem : beta A (init p) ∈ nonNormalHeights A (init p) := hleast.1
    have hpEq : beta A (init p) = lastCoord p := by
      refine le_antisymm (hleast.2 hp') ?_
      by_contra hlt
      push_neg at hlt
      refine hmin ⟨mk1 (beta A (init p)), ⟨?_, ?_⟩⟩
      · rw [coordMap_initU]
        exact hpNNmem
      · simp only [pair, Fin.append_right, mk1_apply, Fin.append_left]
        exact hlt
    exact ⟨hbase, hpEq⟩
  · rintro ⟨hbase, hval⟩
    have hpNNmem : beta A (init p) ∈ nonNormalHeights A (init p) := (beta_isLeast hbase).1
    have hpNN : p ∈ nonNormalRel A := by
      have h2 : snocPt (init p) (lastCoord p) ∈ nonNormalRel A := by
        rw [← hval]
        exact hpNNmem
      rwa [snocPt_init_lastCoordG] at h2
    refine ⟨hpNN, ?_⟩
    rintro ⟨u, hu1, hu2⟩
    have hu1' : u 0 ∈ nonNormalHeights A (init p) := by
      have h := hu1
      rw [coordMap_initU] at h
      exact h
    have hle := (beta_isLeast hbase).2 hu1'
    have hlt : u 0 < lastCoord p := by
      simpa [pair, lastCoord] using hu2
    rw [hval] at hle
    exact absurd hle (not_le.mpr hlt)

end
end GFD
end CountingOMinimal
