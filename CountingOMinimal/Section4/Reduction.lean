/-
Copyright: TBD (the repository has no licence or copyright holder yet).

# §4 of Barroero--Widmer: Lemma 4.1 from the component clause of Corollary 3.13

The paper's §4 is the definition of a Davenport constant — `CountingOMinimal.IsDavenportConstant`,
in `CountingOMinimal/Basic.lean` — and Lemma 4.1, and nothing else.

This file proves Lemma 4.1 the way the paper does.  `lemma_4_1_proof` takes the component clause
of Corollary 3.13 for one-dimensional fibres as an explicit hypothesis `h313` and carries out the
coordinate bookkeeping that turns it into a Davenport constant: a finite cover of `ℝ` by
`OrdConnected` sets is a union of intervals, an endomorphism acts line by line, and the constant
is a finite sum over `(s, i) : Finset (Fin n) × Fin n`.  The bookkeeping does not care how
Corollary 3.13 is obtained, which is why it is stated with `h313` rather than with Theorem 3.6.

Who discharges `h313`:

* `lemma_4_1_of_theorem_3_6` (`Section3/Corollary313.lean`) from Theorem 3.6;
* `lemma_4_1_unconditional` (`Section3/CR/Main.lean`) from the §3 closure;
* `lemma_4_1_of_section3` below, from the `sorry`-ed `corollary_3_13` of the statement layer —
  the paper-literal branch, and the only one whose axiom print is not clean.

`Section4/Uniform.lean` proves the same lemma by an independent route that uses no cell
decomposition at all; `Section4.lean` holds the paper-literal statement
`CountingOMinimal.Statement.lemma_4_1`, proved from `lemma_4_1_unconditional`.

## Contents

* `isUnionOfIntervals_of_finite_cover`, `Davenport.IsUnionOfIntervals.mono` — the interval
  bookkeeping, and `conditions_of_component_bound`, `isUnionOfIntervals_of_component_bound` —
  components to intervals;
* the definability lemmas the fibre argument needs (`OMinStructure.definable_inter`,
  `definable_proj_iter`, the block swap `blockSwap`);
* `image_eq_endApply_image`, `isDavenportConstant_of_line_sections` — the reduction of a general
  `Ψ` to line sections;
* `lineFam` and the algebraic sets `bigSet`, `castSet`, `projSet`, `swapSet` that express a line
  section as a fibre of a definable family;
* `lemma_4_1_proof` and `lemma_4_1_of_section3` at the end.
-/

import CountingOMinimal.Section3
import CountingOMinimal.Section3.Elementary

open MeasureTheory Set Function

namespace CountingOMinimal

noncomputable section

/-! ## Component bounds and unions of intervals -/

/-- A cover of `ℝ` by `Fintype.card ι ≤ M` intervals is a union of at most `M` intervals. -/
theorem isUnionOfIntervals_of_finite_cover {ι : Type*} [Fintype ι] {M : ℕ}
    (hM : Fintype.card ι ≤ M) (I : ι → Set ℝ) (hoc : ∀ i, (I i).OrdConnected) :
    Davenport.IsUnionOfIntervals M (⋃ i, I i) := by
  classical
  set I' : Fin M → Set ℝ := fun k =>
    if h : (k : ℕ) < Fintype.card ι then I ((Fintype.equivFin ι).symm ⟨k.1, h⟩) else ∅ with hI'
  have hI'k : ∀ k : Fin M, I' k = (if h : (k : ℕ) < Fintype.card ι then
      I ((Fintype.equivFin ι).symm ⟨k.1, h⟩) else ∅) := fun k => rfl
  refine ⟨I', ?_, ?_⟩
  · intro k
    rw [hI'k]
    split_ifs with h
    · exact hoc _
    · exact ordConnected_empty
  · refine le_antisymm (Set.iUnion_subset fun i => ?_) (Set.iUnion_subset fun k => ?_)
    · intro t ht
      have hlt : (((Fintype.equivFin ι) i : Fin (Fintype.card ι)) : ℕ) < M :=
        lt_of_lt_of_le ((Fintype.equivFin ι) i).2 hM
      refine Set.mem_iUnion.mpr ⟨⟨((Fintype.equivFin ι) i : Fin _).1, hlt⟩, ?_⟩
      rw [hI'k, dif_pos (((Fintype.equivFin ι) i).2)]
      rw [show (⟨((Fintype.equivFin ι) i : Fin _).1, ((Fintype.equivFin ι) i).2⟩ :
        Fin (Fintype.card ι)) = (Fintype.equivFin ι) i from Fin.ext rfl]
      rwa [Equiv.symm_apply_apply]
    · intro t ht
      rw [hI'k] at ht
      split_ifs at ht with h
      · exact Set.mem_iUnion.mpr ⟨_, ht⟩
      · exact absurd ht (notMem_empty t)

/-- The set of reals corresponding to a preconnected subset of `Space 1` is an interval. -/
theorem ordConnected_of_preconnected_one {J : Set (Space 1)} (hJ : IsPreconnected J) :
    {t : ℝ | (fun _ : Fin 1 => t) ∈ J}.OrdConnected := by
  have hsub : {t : ℝ | (fun _ : Fin 1 => t) ∈ J} = (fun x : Space 1 => x 0) '' J := by
    ext t
    constructor
    · intro ht
      exact ⟨fun _ => t, ht, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' : (fun _ : Fin 1 => x 0) = x := by
        funext i
        congr 1
        exact Fin.ext (by omega)
      show (fun _ : Fin 1 => x 0) ∈ J
      rw [hx']
      exact hx
  rw [hsub]
  exact (hJ.image _ (continuous_apply 0).continuousOn).ordConnected

/-- `IsUnionOfIntervals` is monotone in the number of intervals. -/
theorem Davenport.IsUnionOfIntervals.mono {h h' : ℕ} (hh : h ≤ h') {S : Set ℝ}
    (H : Davenport.IsUnionOfIntervals h S) : Davenport.IsUnionOfIntervals h' S := by
  classical
  obtain ⟨I, hI, hS⟩ := H
  subst hS
  set I' : Fin h' → Set ℝ := fun k => if hk : (k : ℕ) < h then I ⟨k.1, hk⟩ else ∅ with hI'
  have hI'k : ∀ k : Fin h', I' k = (if hk : (k : ℕ) < h then I ⟨k.1, hk⟩ else ∅) := fun k => rfl
  refine ⟨I', ?_, ?_⟩
  · intro k
    rw [hI'k]
    split_ifs with hk
    · exact hI _
    · exact ordConnected_empty
  · refine le_antisymm (Set.iUnion_subset fun i => ?_) (Set.iUnion_subset fun k => ?_)
    · intro t ht
      exact Set.mem_iUnion.mpr ⟨⟨i.1, lt_of_lt_of_le i.2 hh⟩, by
        rw [hI'k]; simpa using ht⟩
    · intro t ht
      rw [hI'k] at ht
      split_ifs at ht with hk
      · exact Set.mem_iUnion.mpr ⟨_, ht⟩
      · exact absurd ht (notMem_empty t)

/-- **Lemma 4.1, the non-definable part.**  If all the line sections of `D` (and of its
coordinate projections, packaged as `Davenport.cyl`) have at most `M` connected components, then
`M` is a Davenport constant for `D`. -/
theorem conditions_of_component_bound {n : ℕ} {D : Set (Space n)} {M : ℕ}
    (h : ∀ (S : Finset (Fin n)) (i : Fin n), i ∈ S → ∀ x : Space n,
      ENat.card (ConnectedComponents ↥(Davenport.lineSection (Davenport.cyl S D) i x)) ≤ M) :
    Davenport.Conditions M D := by
  classical
  refine ⟨fun S i hi x => ?_⟩
  set L := Davenport.lineSection (Davenport.cyl S D) i x with hL
  have hcomp := h S i hi x
  haveI hfin : Finite (ConnectedComponents ↥L) :=
    ENat.card_lt_top.mp (lt_of_le_of_lt hcomp (by simp))
  letI := Fintype.ofFinite (ConnectedComponents ↥L)
  have hcard : Fintype.card (ConnectedComponents ↥L) ≤ M := by
    have h1 : ENat.card (ConnectedComponents ↥L) ≤ (M : ℕ∞) := hcomp
    rwa [ENat.card_eq_coe_fintype_card, Nat.cast_le] at h1
  set J : ConnectedComponents ↥L → Set ℝ :=
    fun c => (fun q : ↥L => q.1) '' ((↑) ⁻¹' ({c} : Set (ConnectedComponents ↥L))) with hJ
  have hcover : L = ⋃ c, J c := by
    ext t
    constructor
    · intro ht
      rw [Set.mem_iUnion]
      refine ⟨↑(⟨t, ht⟩ : ↥L), ?_⟩
      rw [Set.mem_image]
      exact ⟨⟨t, ht⟩, rfl, rfl⟩
    · intro hmem
      rw [Set.mem_iUnion] at hmem
      obtain ⟨c, q, hq, hqt⟩ := hmem
      rw [← hqt]
      exact q.2
  rw [hcover]
  refine isUnionOfIntervals_of_finite_cover hcard J (fun c => ?_)
  obtain ⟨q, hq⟩ := ConnectedComponents.surjective_coe c
  have hpre : ((↑) ⁻¹' ({c} : Set (ConnectedComponents ↥L))) = connectedComponent q := by
    rw [← hq]; exact connectedComponents_preimage_singleton
  show ((fun q : ↥L => q.1) '' ((↑) ⁻¹' ({c} : Set (ConnectedComponents ↥L)))).OrdConnected
  rw [hpre]
  exact (isPreconnected_connectedComponent.image _
    continuous_subtype_val.continuousOn).ordConnected

end

end CountingOMinimal


open MeasureTheory Set Function

namespace CountingOMinimal

noncomputable section

namespace OMinStructure

variable (S : OMinStructure)

/-! ## Intersections and transporters -/

/-- Closure of definability under intersections (from closure under complements and unions). -/
theorem definable_inter {n : ℕ} {A B : Set (Space n)} (hA : S.Definable n A)
    (hB : S.Definable n B) : S.Definable n (A ∩ B) := by
  have h := S.definable_compl n (S.definable_union n (S.definable_compl n hA)
    (S.definable_compl n hB))
  simpa [Set.compl_union] using h

/-- Definability is invariant under an equality of the ambient dimensions. -/
theorem definable_spaceCast {N M : ℕ} (h : N = M) {A : Set (Space N)} (hA : S.Definable N A) :
    S.Definable M {p : Space M | (fun i : Fin N => p (Fin.cast h i)) ∈ A} := by
  subst h
  have hset : {p : Space N | (fun i : Fin N => p (Fin.cast rfl i)) ∈ A} = A := by
    have hid : ∀ p : Space N, (fun i : Fin N => p (Fin.cast rfl i)) = p := fun p => by
      funext i
      exact congrArg p (Fin.ext rfl)
    ext p
    show (fun i : Fin N => p (Fin.cast rfl i)) ∈ A ↔ p ∈ A
    rw [hid p]
  rw [hset]
  exact hA

/-- Add `D` free coordinates at the front of `A ⊆ ℝᵏ`. -/
theorem definable_addFreeFront (D : ℕ) {k : ℕ} {A : Set (Space k)} (hA : S.Definable k A) :
    S.Definable (k + D) {p : Space (k + D) | (fun i : Fin k => p ⟨i.1 + D, by omega⟩) ∈ A} := by
  induction D with
  | zero =>
    have hset : {p : Space (k + 0) | (fun i : Fin k => p ⟨i.1 + 0, by omega⟩) ∈ A} = A := by
      have hid : ∀ p : Space (k + 0), (fun i : Fin k => p ⟨i.1 + 0, by omega⟩) = p := fun p => by
        funext i
        exact congrArg p (Fin.ext (Nat.add_zero i.1))
      ext p
      show (fun i : Fin k => p ⟨i.1 + 0, by omega⟩) ∈ A ↔ p ∈ A
      rw [hid p]
    rw [hset]
    exact hA
  | succ D ih =>
    exact S.definable_snoc (k + D) ih

/-! ## Eliminating a suffix -/

/-- `snocPt` is the append of a one-term tuple. -/
theorem snocPt_eq_append {n : ℕ} (x : Space n) (t : ℝ) :
    snocPt x t = Fin.append x (fun _ : Fin 1 => t) := by
  funext i
  refine Fin.addCases (m := n) (fun l => ?_) (fun r => ?_) i
  · rw [Fin.append_left]
    simp only [snocPt, Fin.val_castAdd, dite_eq_left l.isLt]
  · rw [Fin.append_right]
    have hr : r = 0 := Fin.ext (by omega)
    subst hr
    simp [snocPt, Fin.natAdd]

/-- `snocPt` interacts with `pair`. -/
theorem snocPt_pair {K n : ℕ} (x : Space K) (y : Space n) (t : ℝ) :
    snocPt (pair x y) t = pair x (snocPt y t) := by
  have h1 : snocPt (pair x y) t = Fin.append (Fin.append x y) (fun _ : Fin 1 => t) :=
    snocPt_eq_append _ _
  have h2 : snocPt y t = Fin.append y (fun _ : Fin 1 => t) := snocPt_eq_append _ _
  rw [h1, h2]
  simp only [pair]
  have h3 := Fin.append_assoc x y (fun _ : Fin 1 => t)
  rw [h3]
  funext i
  simp only [Function.comp_apply]
  congr 1

/-- Reassembling a point from its initial part and its last coordinate. -/
theorem snocPt_init_last {n : ℕ} (y : Space (n + 1)) :
    snocPt (init y) (lastCoord y) = y := by
  funext i
  by_cases h : (i : ℕ) < n
  · simp only [snocPt, h, dite_eq_left, init]
    exact congrArg y (Fin.ext rfl)
  · have hi : (i : ℕ) = n := by omega
    simp only [snocPt, h, dite_eq_right, lastCoord]
    exact congrArg y (Fin.ext hi.symm)

/-- Eliminate the last `n` coordinates. -/
theorem definable_proj_iter (K n : ℕ) {B : Set (Space (K + n))}
    (hB : S.Definable (K + n) B) :
    S.Definable K {x : Space K | ∃ y : Space n, pair x y ∈ B} := by
  induction n with
  | zero =>
    have hset : {x : Space K | ∃ y : Space 0, pair x y ∈ B} = B := by
      ext x
      constructor
      · rintro ⟨y, hy⟩
        have hx : pair x y = x := by
          funext i
          exact Fin.append_left x y i
        rwa [hx] at hy
      · intro hx
        refine ⟨Fin.elim0, ?_⟩
        have hx' : pair x (Fin.elim0 : Fin 0 → ℝ) = x := by
          funext i
          exact Fin.append_left x Fin.elim0 i
        rwa [hx']
    rw [hset]
    exact hB
  | succ n ih =>
    have hstep : S.Definable (K + n) {x : Space (K + n) | ∃ t : ℝ, snocPt x t ∈ B} :=
      S.definable_proj (K + n) hB
    have ih' : S.Definable K {x : Space K | ∃ y : Space n, ∃ t : ℝ, snocPt (pair x y) t ∈ B} :=
      ih hstep
    have hset : {x : Space K | ∃ y : Space n, ∃ t : ℝ, snocPt (pair x y) t ∈ B} =
        {x : Space K | ∃ y : Space (n + 1), pair x y ∈ B} := by
      ext x
      constructor
      · rintro ⟨y, t, ht⟩
        exact ⟨snocPt y t, by rwa [snocPt_pair] at ht⟩
      · rintro ⟨y, hy⟩
        exact ⟨init y, lastCoord y, by rw [snocPt_pair, snocPt_init_last]; exact hy⟩
    rw [hset] at ih'
    exact ih'

end OMinStructure

end

end CountingOMinimal


open MeasureTheory Set Function

namespace CountingOMinimal

noncomputable section

/-! ## The permutation -/

/-- Swap the block of the `b` coordinates `[a, a+b)` with the block of the `c` coordinates
`[a+b, a+b+c)`. -/
def blockSwapFun (a b c : ℕ) (i : Fin (a + b + c)) : Fin (a + b + c) :=
  if h : (i : ℕ) < a then ⟨i.1, by omega⟩
  else if h2 : (i : ℕ) < a + b then ⟨i.1 + c, by omega⟩
  else ⟨i.1 - b, by omega⟩

/-- The inverse of `blockSwapFun`. -/
def blockSwapInv (a b c : ℕ) (j : Fin (a + b + c)) : Fin (a + b + c) :=
  if h : (j : ℕ) < a then ⟨j.1, by omega⟩
  else if h2 : (j : ℕ) < a + c then ⟨j.1 + b, by omega⟩
  else ⟨j.1 - c, by omega⟩

theorem blockSwapFun_of_lt {a b c : ℕ} {i : Fin (a + b + c)} (h : (i : ℕ) < a) :
    blockSwapFun a b c i = ⟨i.1, by omega⟩ := by
  simp only [blockSwapFun]
  rw [dif_pos h]

theorem blockSwapFun_of_mid {a b c : ℕ} {i : Fin (a + b + c)} (h1 : ¬ (i : ℕ) < a)
    (h2 : (i : ℕ) < a + b) : blockSwapFun a b c i = ⟨i.1 + c, by omega⟩ := by
  simp only [blockSwapFun]
  rw [dif_neg h1, dif_pos h2]

theorem blockSwapFun_of_ge {a b c : ℕ} {i : Fin (a + b + c)} (h1 : ¬ (i : ℕ) < a)
    (h2 : ¬ (i : ℕ) < a + b) : blockSwapFun a b c i = ⟨i.1 - b, by omega⟩ := by
  simp only [blockSwapFun]
  rw [dif_neg h1, dif_neg h2]

theorem blockSwapInv_of_lt {a b c : ℕ} {j : Fin (a + b + c)} (h : (j : ℕ) < a) :
    blockSwapInv a b c j = ⟨j.1, by omega⟩ := by
  simp only [blockSwapInv]
  rw [dif_pos h]

theorem blockSwapInv_of_mid {a b c : ℕ} {j : Fin (a + b + c)} (h1 : ¬ (j : ℕ) < a)
    (h2 : (j : ℕ) < a + c) : blockSwapInv a b c j = ⟨j.1 + b, by omega⟩ := by
  simp only [blockSwapInv]
  rw [dif_neg h1, dif_pos h2]

theorem blockSwapInv_of_ge {a b c : ℕ} {j : Fin (a + b + c)} (h1 : ¬ (j : ℕ) < a)
    (h2 : ¬ (j : ℕ) < a + c) : blockSwapInv a b c j = ⟨j.1 - c, by omega⟩ := by
  simp only [blockSwapInv]
  rw [dif_neg h1, dif_neg h2]

theorem blockSwap_left (a b c : ℕ) :
    Function.LeftInverse (blockSwapInv a b c) (blockSwapFun a b c) := by
  intro i
  by_cases h1 : (i : ℕ) < a
  · rw [blockSwapFun_of_lt h1, blockSwapInv_of_lt (a := a) (b := b) (c := c) (by simpa using h1)]
  · by_cases h2 : (i : ℕ) < a + b
    · rw [blockSwapFun_of_mid h1 h2]
      have hge : ¬ ((⟨i.1 + c, by omega⟩ : Fin (a + b + c)) : ℕ) < a := by simp; omega
      rw [blockSwapInv_of_ge hge (by simp; omega)]
      apply Fin.ext
      simp only []
      omega
    · rw [blockSwapFun_of_ge h1 h2]
      have hlt : (⟨i.1 - b, by omega⟩ : Fin (a + b + c)) < a + c := by
        simp only [Fin.lt_def]; omega
      rw [blockSwapInv_of_mid (by simp; omega) hlt]
      apply Fin.ext
      simp only []
      omega

theorem blockSwap_right (a b c : ℕ) :
    Function.RightInverse (blockSwapInv a b c) (blockSwapFun a b c) := by
  intro j
  by_cases h1 : (j : ℕ) < a
  · rw [blockSwapInv_of_lt h1, blockSwapFun_of_lt (a := a) (b := b) (c := c) (by simpa using h1)]
  · by_cases h2 : (j : ℕ) < a + c
    · rw [blockSwapInv_of_mid h1 h2]
      have hge : ¬ ((⟨j.1 + b, by omega⟩ : Fin (a + b + c)) : ℕ) < a + b := by simp; omega
      rw [blockSwapFun_of_ge (by simp; omega) hge]
      apply Fin.ext
      simp only []
      omega
    · rw [blockSwapInv_of_ge h1 h2]
      have hlt : (⟨j.1 - c, by omega⟩ : Fin (a + b + c)) < a + b := by
        simp only [Fin.lt_def]; omega
      rw [blockSwapFun_of_mid (by simp; omega) hlt]
      apply Fin.ext
      simp only []
      omega

/-- The permutation of `Fin (a+b+c)` that swaps the blocks of sizes `b` and `c` after a prefix of
size `a`. -/
noncomputable def blockSwap (a b c : ℕ) : Equiv.Perm (Fin (a + b + c)) where
  toFun := blockSwapFun a b c
  invFun := blockSwapInv a b c
  left_inv := blockSwap_left a b c
  right_inv := blockSwap_right a b c

/-- The preimage of a definable set under a permutation of the coordinates is definable
(Lemma 3.1 (iv)). -/
theorem OMinStructure.definable_permSpace_preimage (S : OMinStructure)
    (hiv : ∀ {N : ℕ} {A : Set (Space N)}, S.Definable N A →
      ∀ σ : Equiv.Perm (Fin N), S.Definable N (permSpace σ '' A))
    {N : ℕ} (σ : Equiv.Perm (Fin N)) {A : Set (Space N)} (hA : S.Definable N A) :
    S.Definable N {p : Space N | permSpace σ p ∈ A} := by
  have h := hiv hA σ.symm
  have hset : permSpace σ.symm '' A = {p : Space N | permSpace σ p ∈ A} := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      simp only [mem_setOf_eq]
      have hq' : permSpace σ (permSpace σ.symm q) = q := by
        funext i
        simp [permSpace]
      rwa [hq']
    · intro hp
      simp only [mem_setOf_eq] at hp
      exact ⟨permSpace σ p, hp, by funext i; simp [permSpace]⟩
  rwa [hset] at h

end

end CountingOMinimal


namespace CountingOMinimal

noncomputable section


/-! ## A component bound on `Space 1` gives a union of intervals -/

/-- A subset of `Space 1` with at most `M` connected components corresponds to a subset of `ℝ`
that is a union of at most `M` intervals. -/
theorem isUnionOfIntervals_of_component_bound {J : Set (Space 1)} {M : ℕ}
    (h : ENat.card (ConnectedComponents ↥J) ≤ M) :
    Davenport.IsUnionOfIntervals M {t : ℝ | (fun _ : Fin 1 => t) ∈ J} := by
  classical
  haveI hfin : Finite (ConnectedComponents ↥J) :=
    ENat.card_lt_top.mp (lt_of_le_of_lt h (by simp))
  letI := Fintype.ofFinite (ConnectedComponents ↥J)
  have hcard : Fintype.card (ConnectedComponents ↥J) ≤ M := by
    have h1 : ENat.card (ConnectedComponents ↥J) ≤ (M : ℕ∞) := h
    rwa [ENat.card_eq_coe_fintype_card, Nat.cast_le] at h1
  set J' : ConnectedComponents ↥J → Set ℝ :=
    fun c => (fun q : ↥J => q.1 0) '' ((↑) ⁻¹' ({c} : Set (ConnectedComponents ↥J))) with hJ'
  have hcover : {t : ℝ | (fun _ : Fin 1 => t) ∈ J} = ⋃ c, J' c := by
    ext t
    constructor
    · intro ht
      rw [Set.mem_iUnion]
      refine ⟨↑(⟨fun _ => t, ht⟩ : ↥J), ?_⟩
      rw [Set.mem_image]
      exact ⟨⟨fun _ => t, ht⟩, rfl, rfl⟩
    · intro hmem
      rw [Set.mem_iUnion] at hmem
      obtain ⟨c, q, -, hqt⟩ := hmem
      show ((fun _ : Fin 1 => t) : Space 1) ∈ J
      have hgoal : ((fun _ : Fin 1 => t) : Space 1) = q.1 := by
        funext i
        have hi : i = 0 := Fin.ext (by omega)
        rw [hi]
        exact hqt.symm
      rw [hgoal]
      exact q.2
  rw [hcover]
  refine isUnionOfIntervals_of_finite_cover hcard J' (fun c => ?_)
  obtain ⟨q, hq⟩ := ConnectedComponents.surjective_coe c
  have hpre : ((↑) ⁻¹' ({c} : Set (ConnectedComponents ↥J))) = connectedComponent q := by
    rw [← hq]; exact connectedComponents_preimage_singleton
  show ((fun q : ↥J => q.1 0) '' ((↑) ⁻¹' ({c} : Set (ConnectedComponents ↥J)))).OrdConnected
  rw [hpre]
  exact (isPreconnected_connectedComponent.image _
    ((continuous_apply 0).comp continuous_subtypeVal).continuousOn).ordConnected

/-! ## Evaluating `Fin.append` at an arbitrary index -/

/-- `Fin.append a b` reads `a` on the first `m` coordinates and `b` on the last `n`. -/
theorem Fin.append_apply {m n : ℕ} {α : Sort*} (a : Fin m → α) (b : Fin n → α)
    (i : Fin (m + n)) :
    Fin.append a b i = if h : (i : ℕ) < m then a ⟨i.1, h⟩ else b ⟨i.1 - m, by omega⟩ := by
  refine Fin.addCases (m := m) (fun l => ?_) (fun r => ?_) i
  · rw [Fin.append_left]
    split_ifs with h
    · congr 1
    · exact absurd (by simpa using l.isLt : ((Fin.castAdd n l : Fin (m + n)) : ℕ) < m) h
  · rw [Fin.append_right]
    split_ifs with h
    · exact absurd h (by simp [Fin.natAdd])
    · exact congrArg b (Fin.ext (by simp [Fin.natAdd]; try omega))

/-! ## Endomorphisms as points of `ℝ^{n²}` (§3, display (3.1)) -/

/-- Every linear endomorphism of `ℝⁿ` is `endApply p` for some point `p` of `ℝ^{n²}`
(display (3.1) of the paper): `p` records the images of the standard basis. -/
theorem exists_end_apply_eq {n : ℕ} (φ : Space n →ₗ[ℝ] Space n) :
    ∃ p : End n, ∀ x : Space n, endApply p x = φ x := by
  classical
  refine ⟨ofMatrix (LinearMap.toMatrix' φ), fun x => ?_⟩
  rw [endApply, toMatrix_ofMatrix, LinearMap.toMatrix'_mulVec]

/-- The image of a set under a linear endomorphism is the image under `endApply p` for the
matrix `p` of (3.1). -/
theorem image_eq_endApply_image {n : ℕ} (φ : Space n →ₗ[ℝ] Space n) (D : Set (Space n)) :
    ∃ p : End n, φ '' D = endApply p '' D := by
  obtain ⟨p, hp⟩ := exists_end_apply_eq φ
  exact ⟨p, by rw [show (⇑φ) = endApply p from funext fun x => (hp x).symm]⟩

/-! ## Components of the line sections give Davenport's conditions -/

/-- **Lemma 4.1, second half.**  A uniform bound on the number of connected components of the
line sections of `Ψ(Z_T)` and of their coordinate projections is a Davenport constant. -/
theorem isDavenportConstant_of_line_sections {m n : ℕ} {Z : Set (Space (m + n))} {M : ℕ}
    (h : ∀ (T : Space m) (Ψ : Space n →ₗ[ℝ] Space n) (s : Finset (Fin n)) (i : Fin n)
      (x : Space n),
      ENat.card (ConnectedComponents
        ↥(Davenport.lineSection (Davenport.cyl s (Ψ '' fiber Z T)) i x)) ≤ M) :
    ∀ (T : Space m) (Ψ : Space n →ₗ[ℝ] Space n), IsDavenportConstant M (Ψ '' fiber Z T) := by
  intro T Ψ
  refine conditions_of_component_bound (D := Ψ '' fiber Z T) (fun s i _ x => ?_)
  exact h T Ψ s i x

/-- **Lemma 4.1, second half**, in the form of the paper's quantifiers. -/
theorem exists_isDavenportConstant_of_line_sections {m n : ℕ} {Z : Set (Space (m + n))}
    (h : ∃ M : ℕ, ∀ (T : Space m) (Ψ : Space n →ₗ[ℝ] Space n) (s : Finset (Fin n)) (i : Fin n)
      (x : Space n),
      ENat.card (ConnectedComponents
        ↥(Davenport.lineSection (Davenport.cyl s (Ψ '' fiber Z T)) i x)) ≤ M) :
    ∃ M : ℕ, ∀ (T : Space m) (Ψ : Space n →ₗ[ℝ] Space n),
      IsDavenportConstant M (Ψ '' fiber Z T) := by
  obtain ⟨M, hM⟩ := h
  exact ⟨M, isDavenportConstant_of_line_sections hM⟩

variable {m n : ℕ}

/-! ## The §4 family whose fibre is a line section

Layout of `Space ((n + n*n + m) + 1)`: `x` in `[0,n)`, `Ψ` in `[n, n+n*n)`, `T` in
`[n+n*n, n+n*n+m)`, and the section coordinate last. -/

/-- `T`-part of a point of `Space ((n + n*n + m) + 1)`. -/
def lfT (n : ℕ) (q : Space ((n + n * n + m) + 1)) : Space m :=
  fun τ => q ⟨n + n * n + τ.1, by omega⟩

/-- `x`-part of a point of `Space ((n + n*n + m) + 1)`. -/
def lfx (n : ℕ) (q : Space ((n + n * n + m) + 1)) : Space n :=
  fun i => q ⟨i.1, by omega⟩

/-- `Ψ`-part of a point of `Space ((n + n*n + m) + 1)`. -/
def lfP (n : ℕ) (q : Space ((n + n * n + m) + 1)) : Space (n * n) :=
  fun v => q ⟨n + v.1, by omega⟩

/-- The section coordinate of a point of `Space ((n + n*n + m) + 1)`. -/
def lft (n m : ℕ) (q : Space ((n + n * n + m) + 1)) : ℝ := q ⟨n + n * n + m, by omega⟩

/-- **§4** The family whose fibre at `(x,Ψ,T)` is the section of `cyl s (Ψ(Z_T))` by the line
through `x` parallel to the `i`-th coordinate axis. -/
def lineFam (Z : Set (Space (m + n))) (s : Finset (Fin n)) (i : Fin n) :
    Set (Space ((n + n * n + m) + 1)) :=
  {q | ∃ z : Space n,
    pair (fun τ : Fin m => q ⟨n + n * n + τ.1, by omega⟩) z ∈ Z ∧
      ∀ j ∈ s, (∑ k : Fin n,
          q ⟨n + (finProdFinEquiv (j, k)).1, by omega⟩ * z k)
        = (if j = i then q ⟨n + n * n + m, by omega⟩ else q ⟨j.1, by omega⟩)}


/-! ## The big layout and its definability -/

/-- `MvPolynomial.eval` commutes with a choice between two variables. -/
theorem MvPolynomial.eval_ite_X {N : ℕ} (p : Space N) (c : Prop) [Decidable c]
    {A B : Fin N} :
    MvPolynomial.eval p (if c then MvPolynomial.X A else MvPolynomial.X B)
      = if c then p A else p B := by
  split_ifs with h <;> simp

/-- The polynomial whose vanishing encodes `x = Ψ z` (as a sum of squares, so that a single
`IsSemialgebraic.zero` suffices). -/
noncomputable def eqPoly (s : Finset (Fin n)) (i : Fin n) :
    MvPolynomial (Fin ((m + n) + (n + n * n + 1))) ℝ :=
  ∑ j ∈ s, ((∑ k : Fin n,
      MvPolynomial.X ⟨n + (finProdFinEquiv (j, k)).1, by omega⟩ *
        MvPolynomial.X ⟨(n + n * n + 1) + m + k.1, by omega⟩) -
    (if j = i then MvPolynomial.X ⟨n + n * n, by omega⟩
      else MvPolynomial.X ⟨j.1, by omega⟩)) ^ 2

/-- The pre-projection set in the layout `(x, Ψ, t, T, z)` of `Space ((m+n) + (n+n*n+1))`:
`Z` pulled back along the trailing block `(T,z)`, cut out by the equations `x = Ψ z`. -/
def bigSet (Z : Set (Space (m + n))) (s : Finset (Fin n)) (i : Fin n) :
    Set (Space ((m + n) + (n + n * n + 1))) :=
  {p | (fun v : Fin (m + n) => p ⟨v.1 + (n + n * n + 1), by omega⟩) ∈ Z ∧
    ∀ j ∈ s, (∑ k : Fin n, p ⟨n + (finProdFinEquiv (j, k)).1, by omega⟩ *
        p ⟨(n + n * n + 1) + m + k.1, by omega⟩)
      = (if j = i then p ⟨n + n * n, by omega⟩ else p ⟨j.1, by omega⟩)}

theorem OMinStructure.definable_bigSet (S : OMinStructure) {Z : Set (Space (m + n))}
    (hZ : S.Definable (m + n) Z) (s : Finset (Fin n)) (i : Fin n) :
    S.Definable ((m + n) + (n + n * n + 1)) (bigSet Z s i) := by
  classical
  have h1 : S.Definable ((m + n) + (n + n * n + 1))
      {p : Space ((m + n) + (n + n * n + 1)) |
        (fun v : Fin (m + n) => p ⟨v.1 + (n + n * n + 1), by omega⟩) ∈ Z} :=
    S.definable_addFreeFront (n + n * n + 1) hZ
  have h2 : S.Definable ((m + n) + (n + n * n + 1))
      {p : Space ((m + n) + (n + n * n + 1)) | ∀ j ∈ s,
        (∑ k : Fin n, p ⟨n + (finProdFinEquiv (j, k)).1, by omega⟩ *
            p ⟨(n + n * n + 1) + m + k.1, by omega⟩)
          = (if j = i then p ⟨n + n * n, by omega⟩ else p ⟨j.1, by omega⟩)} := by
    have hsem : S.Definable ((m + n) + (n + n * n + 1))
        {p : Space ((m + n) + (n + n * n + 1)) |
          MvPolynomial.eval p (eqPoly (m := m) (n := n) s i) = 0} :=
      S.semialgebraic _ (IsSemialgebraic.zero _)
    have hEq : {p : Space ((m + n) + (n + n * n + 1)) | ∀ j ∈ s,
        (∑ k : Fin n, p ⟨n + (finProdFinEquiv (j, k)).1, by omega⟩ *
            p ⟨(n + n * n + 1) + m + k.1, by omega⟩)
          = (if j = i then p ⟨n + n * n, by omega⟩ else p ⟨j.1, by omega⟩)} =
        {p : Space ((m + n) + (n + n * n + 1)) |
          MvPolynomial.eval p (eqPoly (m := m) (n := n) s i) = 0} := by
      ext p
      simp only [mem_setOf_eq, eqPoly, map_sum, map_pow, map_sub, map_mul, MvPolynomial.eval_X,
        MvPolynomial.eval_ite_X, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _),
        sq_eq_zero_iff, sub_eq_zero]
    rw [hEq]
    exact hsem
  exact S.definable_inter h1 h2

/-! ## The chain of coordinate operations -/

/-- The pre-projection set transported to the layout `(x, Ψ, t, T, z)`
with the block `(T,z)` as the trailing `m+n` coordinates. -/
def castSet (Z : Set (Space (m + n))) (s : Finset (Fin n)) (i : Fin n) :
    Set (Space (((n + n * n + 1) + m) + n)) :=
  {q | (fun v : Fin ((m + n) + (n + n * n + 1)) =>
      q (Fin.cast (by omega : (m + n) + (n + n * n + 1) = ((n + n * n + 1) + m) + n) v))
    ∈ bigSet Z s i}

/-- Eliminating the existential `z`. -/
def projSet (Z : Set (Space (m + n))) (s : Finset (Fin n)) (i : Fin n) :
    Set (Space ((n + n * n + 1) + m)) :=
  {q | ∃ y : Space n, pair q y ∈ castSet Z s i}

/-- Moving the section coordinate after the parameter block `T`. -/
def swapSet (Z : Set (Space (m + n))) (s : Finset (Fin n)) (i : Fin n) :
    Set (Space ((n + n * n + 1) + m)) :=
  {q | permSpace (blockSwap (n + n * n) 1 m) q ∈ projSet Z s i}

/-- The transported family, in the layout of `lineFam`. -/
def finalSet (Z : Set (Space (m + n))) (s : Finset (Fin n)) (i : Fin n) :
    Set (Space ((n + n * n + m) + 1)) :=
  {q | (fun v : Fin ((n + n * n + 1) + m) =>
      q (Fin.cast (by omega : (n + n * n + 1) + m = (n + n * n + m) + 1) v))
    ∈ swapSet Z s i}

theorem OMinStructure.definable_finalSet (S : OMinStructure)
    (hiv : ∀ {N : ℕ} {A : Set (Space N)}, S.Definable N A →
      ∀ σ : Equiv.Perm (Fin N), S.Definable N (permSpace σ '' A))
    {Z : Set (Space (m + n))}
    (hZ : S.Definable (m + n) Z) (s : Finset (Fin n)) (i : Fin n) :
    S.Definable ((n + n * n + m) + 1) (finalSet Z s i) := by
  classical
  have hb := S.definable_bigSet hZ s i
  have hc : S.Definable (((n + n * n + 1) + m) + n) (castSet Z s i) :=
    S.definable_spaceCast (by omega) hb
  have hp : S.Definable ((n + n * n + 1) + m) (projSet Z s i) :=
    S.definable_proj_iter _ _ hc
  have hs : S.Definable ((n + n * n + 1) + m) (swapSet Z s i) :=
    S.definable_permSpace_preimage hiv (blockSwap (n + n * n) 1 m) hp
  exact S.definable_spaceCast (by omega) hs

variable {m n : ℕ}

/-! ## Identifying `finalSet` with the paper's family -/

/-- `Fin.cast` only changes the bound, not the value. -/
theorem Fin.cast_eq_mk {N M : ℕ} (h : N = M) (v : Fin N) :
    (Fin.cast h v : Fin M) = ⟨v.1, by omega⟩ := Fin.ext rfl

/-- The action of `blockSwap` in the three blocks of coordinates. -/
theorem blockSwap_apply_lt {a b c : ℕ} {i : Fin (a + b + c)} (h : (i : ℕ) < a) :
    (blockSwap a b c) i = ⟨i.1, by omega⟩ := blockSwapFun_of_lt h

theorem blockSwap_apply_mid {a b c : ℕ} {i : Fin (a + b + c)} (h1 : ¬ (i : ℕ) < a)
    (h2 : (i : ℕ) < a + b) : (blockSwap a b c) i = ⟨i.1 + c, by omega⟩ :=
  blockSwapFun_of_mid h1 h2

theorem blockSwap_apply_ge {a b c : ℕ} {i : Fin (a + b + c)} (h1 : ¬ (i : ℕ) < a)
    (h2 : ¬ (i : ℕ) < a + b) : (blockSwap a b c) i = ⟨i.1 - b, by omega⟩ :=
  blockSwapFun_of_ge h1 h2

/-- The point of `Space ((m+n)+(n+n*n+1))` attached to `q : Space ((n+n*n+m)+1)` and
`y : Space n`: the inverse image of the four coordinate changes of the chain. -/
def Phi (n m : ℕ) (q : Space ((n + n * n + m) + 1)) (y : Space n) :
    Space ((m + n) + (n + n * n + 1)) :=
  fun v => pair (permSpace (blockSwap (n + n * n) 1 m)
      (fun u : Fin ((n + n * n + 1) + m) =>
        q (Fin.cast (by omega : (n + n * n + 1) + m = (n + n * n + m) + 1) u))) y
    (Fin.cast (by omega : (m + n) + (n + n * n + 1) = ((n + n * n + 1) + m) + n) v)

/-- On the `(x,Ψ)` block the chain is the identity. -/
theorem Phi_of_lt {q : Space ((n + n * n + m) + 1)} {y : Space n}
    {w : Fin ((m + n) + (n + n * n + 1))} (hw : w.1 < n + n * n) :
    Phi n m q y w = q ⟨w.1, by omega⟩ := by
  show pair (permSpace (blockSwap (n + n * n) 1 m)
      (fun u : Fin ((n + n * n + 1) + m) =>
        q (Fin.cast (by omega : (n + n * n + 1) + m = (n + n * n + m) + 1) u))) y
    (Fin.cast (by omega : (m + n) + (n + n * n + 1) = ((n + n * n + 1) + m) + n) w)
    = q ⟨w.1, by omega⟩
  rw [pair, Fin.cast_eq_mk, Fin.append_apply, dif_pos (by simp only [Fin.val_mk]; omega)]
  simp only [permSpace]
  rw [Fin.cast_eq_mk, blockSwap_apply_lt (a := n + n * n) (b := 1) (c := m) (by simpa using hw)]

/-- On the section coordinate the chain reads the last coordinate of `q`. -/
theorem Phi_of_last {q : Space ((n + n * n + m) + 1)} {y : Space n}
    {w : Fin ((m + n) + (n + n * n + 1))} (hw : w.1 = n + n * n) :
    Phi n m q y w = q ⟨n + n * n + m, by omega⟩ := by
  show pair (permSpace (blockSwap (n + n * n) 1 m)
      (fun u : Fin ((n + n * n + 1) + m) =>
        q (Fin.cast (by omega : (n + n * n + 1) + m = (n + n * n + m) + 1) u))) y
    (Fin.cast (by omega : (m + n) + (n + n * n + 1) = ((n + n * n + 1) + m) + n) w)
    = q ⟨n + n * n + m, by omega⟩
  rw [pair, Fin.cast_eq_mk, Fin.append_apply, dif_pos (by simp only [Fin.val_mk]; omega)]
  simp only [permSpace]
  rw [Fin.cast_eq_mk, blockSwap_apply_mid (a := n + n * n) (b := 1) (c := m)
    (by simp only [Fin.val_mk]; omega) (by simp only [Fin.val_mk]; omega)]
  congr 1
  exact Fin.ext (by simp only [Fin.val_mk]; omega)

/-- On the `T` block the chain reads the `T` block of `q`. -/
theorem Phi_of_T {q : Space ((n + n * n + m) + 1)} {y : Space n} (τ : Fin m) :
    Phi n m q y ⟨(n + n * n + 1) + τ.1, by omega⟩ = q ⟨n + n * n + τ.1, by omega⟩ := by
  show pair (permSpace (blockSwap (n + n * n) 1 m)
      (fun u : Fin ((n + n * n + 1) + m) =>
        q (Fin.cast (by omega : (n + n * n + 1) + m = (n + n * n + m) + 1) u))) y
    (Fin.cast (by omega : (m + n) + (n + n * n + 1) = ((n + n * n + 1) + m) + n)
      ⟨(n + n * n + 1) + τ.1, by omega⟩)
    = q ⟨n + n * n + τ.1, by omega⟩
  rw [pair, Fin.cast_eq_mk, Fin.append_apply, dif_pos (by simp only [Fin.val_mk]; omega)]
  simp only [permSpace]
  rw [Fin.cast_eq_mk, blockSwap_apply_ge (a := n + n * n) (b := 1) (c := m)
    (by simp only [Fin.val_mk]; omega) (by simp only [Fin.val_mk]; omega)]
  congr 1
  exact Fin.ext (by simp only [Fin.val_mk]; omega)

/-- On the `z` block the chain reads `y`. -/
theorem Phi_of_z {q : Space ((n + n * n + m) + 1)} {y : Space n} (k : Fin n) :
    Phi n m q y ⟨((n + n * n + 1) + m) + k.1, by omega⟩ = y k := by
  show pair (permSpace (blockSwap (n + n * n) 1 m)
      (fun u : Fin ((n + n * n + 1) + m) =>
        q (Fin.cast (by omega : (n + n * n + 1) + m = (n + n * n + m) + 1) u))) y
    (Fin.cast (by omega : (m + n) + (n + n * n + 1) = ((n + n * n + 1) + m) + n)
      ⟨((n + n * n + 1) + m) + k.1, by omega⟩)
    = y k
  rw [pair, Fin.cast_eq_mk, Fin.append_apply, dif_neg (by simp only [Fin.val_mk]; omega)]
  exact congrArg y (Fin.ext (by simp))

/-! ### The evaluations of `Phi` at the coordinates used by `bigSet` and `lineFam` -/

theorem Phi_apply_P {q : Space ((n + n * n + m) + 1)} {y : Space n} (j k : Fin n) :
    Phi n m q y ⟨n + (finProdFinEquiv (j, k)).1, by omega⟩
      = q ⟨n + (finProdFinEquiv (j, k)).1, by omega⟩ :=
  Phi_of_lt (q := q) (y := y) (by
    have h : ((finProdFinEquiv (j, k) : Fin (n * n)) : ℕ) < n * n := (finProdFinEquiv (j, k)).2
    show n + ((finProdFinEquiv (j, k) : Fin (n * n)) : ℕ) < n + n * n
    omega)

theorem Phi_apply_x {q : Space ((n + n * n + m) + 1)} {y : Space n} (j : Fin n) :
    Phi n m q y ⟨j.1, by omega⟩ = q ⟨j.1, by omega⟩ :=
  Phi_of_lt (q := q) (y := y) (by
    show ((j : Fin n) : ℕ) < n + n * n
    have h := j.2
    omega)

theorem Phi_apply_t {q : Space ((n + n * n + m) + 1)} {y : Space n} :
    Phi n m q y ⟨n + n * n, by omega⟩ = q ⟨n + n * n + m, by omega⟩ :=
  Phi_of_last (q := q) (y := y) rfl

theorem Phi_apply_z {q : Space ((n + n * n + m) + 1)} {y : Space n} (k : Fin n) :
    Phi n m q y ⟨(n + n * n + 1) + m + k.1, by omega⟩ = y k :=
  Phi_of_z (q := q) (y := y) k

/-- The values of `Phi` along the trailing `(T,z)` block, as read by `Z`. -/
theorem Phi_apply_shift {q : Space ((n + n * n + m) + 1)} {y : Space n} (v : Fin (m + n)) :
    Phi n m q y ⟨v.1 + (n + n * n + 1), by omega⟩
      = (if h : v.1 < m then q ⟨n + n * n + v.1, by omega⟩ else y ⟨v.1 - m, by omega⟩) := by
  have h : (⟨v.1 + (n + n * n + 1), by omega⟩ : Fin ((m + n) + (n + n * n + 1)))
      = ⟨(n + n * n + 1) + v.1, by omega⟩ := Fin.ext (by simp only [Fin.val_mk]; omega)
  rw [h]
  by_cases hv : v.1 < m
  · rw [dif_pos hv]
    have hidx : (⟨(n + n * n + 1) + v.1, by omega⟩ : Fin ((m + n) + (n + n * n + 1)))
        = ⟨(n + n * n + 1) + (⟨v.1, hv⟩ : Fin m).1, by omega⟩ := Fin.ext rfl
    rw [hidx, Phi_of_T]
  · rw [dif_neg hv]
    have hidx : (⟨(n + n * n + 1) + v.1, by omega⟩ : Fin ((m + n) + (n + n * n + 1)))
        = ⟨(n + n * n + 1) + m + (⟨v.1 - m, by omega⟩ : Fin n).1, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_mk]; omega)
    rw [hidx, Phi_of_z]

/-! ### The identification -/

theorem mem_finalSet_iff {Z : Set (Space (m + n))} {s : Finset (Fin n)} {i : Fin n}
    {q : Space ((n + n * n + m) + 1)} :
    q ∈ finalSet Z s i ↔ ∃ y : Space n, Phi n m q y ∈ bigSet Z s i := by
  simp only [finalSet, swapSet, projSet, castSet, Phi, bigSet, mem_setOf_eq]

theorem finalSet_eq_lineFam {Z : Set (Space (m + n))} (s : Finset (Fin n)) (i : Fin n) :
    finalSet Z s i = lineFam Z s i := by
  have hfun : ∀ (q : Space ((n + n * n + m) + 1)) (y : Space n),
      (fun v : Fin (m + n) => Phi n m q y ⟨v.1 + (n + n * n + 1), by omega⟩)
        = pair (lfT n q) y := by
    intro q y
    funext v
    rw [Phi_apply_shift, pair, Fin.append_apply]
    by_cases hv : v.1 < m
    · rw [dif_pos hv, dif_pos hv]
      rfl
    · rw [dif_neg hv, dif_neg hv]
  ext q
  rw [mem_finalSet_iff]
  simp only [lineFam, bigSet, mem_setOf_eq]
  constructor
  · rintro ⟨y, ⟨hZ, hpoly⟩⟩
    exact ⟨y, by rwa [hfun q y] at hZ, fun j hj => by
      have := hpoly j hj
      simpa only [Phi_apply_P, Phi_apply_x, Phi_apply_t, Phi_apply_z] using this⟩
  · rintro ⟨y, hZ, hpoly⟩
    exact ⟨y, by rwa [hfun q y], fun j hj => by
      have := hpoly j hj
      simpa only [Phi_apply_P, Phi_apply_x, Phi_apply_t, Phi_apply_z] using this⟩

/-- **§4**: the family `lineFam Z s i` is definable. -/
theorem OMinStructure.definable_lineFam (S : OMinStructure)
    (hiv : ∀ {N : ℕ} {A : Set (Space N)}, S.Definable N A →
      ∀ σ : Equiv.Perm (Fin N), S.Definable N (permSpace σ '' A))
    {Z : Set (Space (m + n))} (hZ : S.Definable (m + n) Z) (s : Finset (Fin n)) (i : Fin n) :
    S.Definable ((n + n * n + m) + 1) (lineFam Z s i) := by
  rw [← finalSet_eq_lineFam]
  exact S.definable_finalSet hiv hZ s i
variable {m n : ℕ}

/-! ## Reading the coordinates of `pair (pair x p) T` -/

theorem pair_pair_x {x : Space n} {p : Space (n * n)} {T : Space m} (j : Fin n) :
    pair (pair x p) T ⟨j.1, by omega⟩ = x j := by
  simp only [pair, Fin.append_apply]
  rw [dif_pos (by omega), dif_pos (by omega)]

theorem pair_pair_p {x : Space n} {p : Space (n * n)} {T : Space m} (v : Fin (n * n)) :
    pair (pair x p) T ⟨n + v.1, by omega⟩ = p v := by
  simp only [pair, Fin.append_apply]
  rw [dif_pos (by omega), dif_neg (by omega)]
  exact congrArg p (Fin.ext (by simp))

theorem pair_pair_T {x : Space n} {p : Space (n * n)} {T : Space m} (τ : Fin m) :
    pair (pair x p) T ⟨n + n * n + τ.1, by omega⟩ = T τ := by
  simp only [pair, Fin.append_apply]
  rw [dif_neg (by omega)]
  exact congrArg T (Fin.ext (by simp))

theorem pair_last {a : Space (n + n * n + m)} (u : Space 1) :
    pair a u ⟨n + n * n + m, by omega⟩ = u 0 := by
  simp only [pair, Fin.append_apply]
  rw [dif_neg (by omega)]
  exact congrArg u (Fin.ext (by omega))

/-! ## The line sections of `cyl s (endApply p '' Z_T)` are the fibres of `lineFam` -/

/-- The line section of `cyl s R` through `x` in the `i`-th direction, for `i ∈ s`, is the set of
points of `R` whose `i`-th coordinate is `t` and whose `s`-coordinates off `i` are those of `x`. -/
theorem lineSection_cyl_eq {R : Set (Space n)} {s : Finset (Fin n)} {i : Fin n} (hi : i ∈ s)
    (x : Space n) :
    Davenport.lineSection (Davenport.cyl s R) i x
      = {t : ℝ | ∃ y ∈ R, y i = t ∧ ∀ j ∈ s, j ≠ i → y j = x j} := by
  ext t
  constructor
  · rintro ⟨y, hy, hyi, hyx⟩
    obtain ⟨y', hy', hyy'⟩ := Davenport.mem_cyl.mp hy
    exact ⟨y', hy', by rw [hyy' i hi]; exact hyi,
      fun j hj hji => by rw [hyy' j hj]; exact hyx j hji⟩
  · rintro ⟨y', hy', hy'i, hy'x⟩
    refine ⟨fun j => if j ∈ s then y' j else x j, Davenport.mem_cyl.mpr ⟨y', hy', ?_⟩, ?_, ?_⟩
    · intro j hj
      simp only [hj, if_pos]
    · simp only [hi, if_pos]
      exact hy'i
    · intro j hji
      by_cases hj : j ∈ s
      · simp only [hj, if_pos]
        exact hy'x j hj hji
      · show (if j ∈ s then y' j else x j) = x j
        rw [if_neg hj]

/-! ## Reading the coordinates of `q = (x, Ψ, T, t)` in the layout of `lineFam` -/

/-- The three blocks of `pair (pair x p) T`. -/
theorem pair_pair_apply {x : Space n} {p : Space (n * n)} {T : Space m}
    (w : Fin ((n + n * n) + m)) :
    pair (pair x p) T w = if h : (w : ℕ) < n then x ⟨w.1, h⟩
      else if h2 : (w : ℕ) < n + n * n then p ⟨w.1 - n, by omega⟩
      else T ⟨w.1 - (n + n * n), by omega⟩ := by
  rw [pair, Fin.append_apply]
  by_cases h1 : (w : ℕ) < n + n * n
  · rw [dif_pos h1, pair, Fin.append_apply]
    by_cases h : (w : ℕ) < n
    · rw [dif_pos h, dif_pos h]
    · rw [dif_neg h, dif_neg h, dif_pos h1]
  · rw [dif_neg (show ¬ ((w : ℕ) < n) by omega), dif_neg h1, dif_neg h1]

/-- The outer block of `pair (pair (pair x p) T) (fun _ => t)`. -/
theorem q_apply {x : Space n} {p : Space (n * n)} {T : Space m} {t : ℝ}
    (w : Fin (((n + n * n) + m) + 1)) (hw : (w : ℕ) < (n + n * n) + m) :
    pair (pair (pair x p) T) (fun _ : Fin 1 => t) w
      = pair (pair x p) T ⟨w.1, by omega⟩ := by
  rw [pair, Fin.append_apply, dif_pos hw]

theorem q_T {x : Space n} {p : Space (n * n)} {T : Space m} {t : ℝ} (τ : Fin m) :
    pair (pair (pair x p) T) (fun _ : Fin 1 => t) ⟨n + n * n + τ.1, by omega⟩ = T τ := by
  have h2 : n + n * n + τ.1 < ((n + n * n) + m) + 1 := by have := τ.2; omega
  have h1 : n + n * n + τ.1 < (n + n * n) + m := by have := τ.2; omega
  have h3 : ¬ (n + n * n + τ.1 < n) := by have := τ.2; omega
  have h4 : ¬ (n + n * n + τ.1 < n + n * n) := by omega
  have h5 : n + n * n + τ.1 - (n + n * n) = ((τ : Fin m) : ℕ) := by omega
  rw [q_apply (w := ⟨n + n * n + τ.1, h2⟩) h1, pair_pair_apply, dif_neg h3, dif_neg h4]
  exact congrArg T (Fin.ext h5)

theorem q_P {x : Space n} {p : Space (n * n)} {T : Space m} {t : ℝ} (j k : Fin n) :
    pair (pair (pair x p) T) (fun _ : Fin 1 => t)
        ⟨n + (finProdFinEquiv (j, k)).1, by omega⟩ = p (finProdFinEquiv (j, k)) := by
  have hv : ((finProdFinEquiv (j, k) : Fin (n * n)) : ℕ) < n * n := (finProdFinEquiv (j, k)).2
  have h2 : n + ((finProdFinEquiv (j, k) : Fin (n * n)) : ℕ) < ((n + n * n) + m) + 1 := by omega
  have h1 : n + ((finProdFinEquiv (j, k) : Fin (n * n)) : ℕ) < (n + n * n) + m := by omega
  have h3 : ¬ (n + ((finProdFinEquiv (j, k) : Fin (n * n)) : ℕ) < n) := by omega
  have h4 : n + ((finProdFinEquiv (j, k) : Fin (n * n)) : ℕ) < n + n * n := by omega
  have h5 : n + ((finProdFinEquiv (j, k) : Fin (n * n)) : ℕ) - n
      = ((finProdFinEquiv (j, k) : Fin (n * n)) : ℕ) := by omega
  rw [q_apply (w := ⟨n + (finProdFinEquiv (j, k)).1, h2⟩) h1, pair_pair_apply, dif_neg h3,
    dif_pos h4]
  exact congrArg p (Fin.ext h5)

theorem q_t {x : Space n} {p : Space (n * n)} {T : Space m} {t : ℝ} :
    pair (pair (pair x p) T) (fun _ : Fin 1 => t) ⟨n + n * n + m, by omega⟩ = t := by
  have h : ¬ (n + n * n + m < (n + n * n) + m) := by omega
  rw [pair, Fin.append_apply, dif_neg h]

theorem q_x {x : Space n} {p : Space (n * n)} {T : Space m} {t : ℝ} (j : Fin n) :
    pair (pair (pair x p) T) (fun _ : Fin 1 => t) ⟨j.1, by omega⟩ = x j := by
  have h2 : ((j : Fin n) : ℕ) < ((n + n * n) + m) + 1 := by have := j.2; omega
  have h1 : ((j : Fin n) : ℕ) < (n + n * n) + m := by have := j.2; omega
  have h3 : ((j : Fin n) : ℕ) < n := j.2
  have h4 : ((⟨j.1, by omega⟩ : Fin (n + n * n + m)) : ℕ) = ((j : Fin n) : ℕ) := rfl
  rw [q_apply (w := ⟨j.1, h2⟩) h1, pair_pair_apply, dif_pos h3]

/-- The `Matrix.mulVec` formula for `endApply`. -/
theorem sum_eq_endApply (p : End n) (z : Space n) (j : Fin n) :
    (∑ k : Fin n, p (finProdFinEquiv (j, k)) * z k) = endApply p z j := rfl

/-- **§4**: the fibre of `lineFam` is the paper's line section. -/
theorem fiber_lineFam_iff (Z : Set (Space (m + n))) (s : Finset (Fin n)) (i : Fin n)
    (p : End n) (x : Space n) (T : Space m) (t : ℝ) :
    ((fun _ : Fin 1 => t) ∈ fiber (lineFam Z s i) (pair (pair x p) T)) ↔
      ∃ z : Space n, pair T z ∈ Z ∧
        ∀ j ∈ s, (endApply p z) j = (if j = i then t else x j) := by
  have hT : (fun τ : Fin m => pair (pair (pair x p) T) (fun _ : Fin 1 => t)
      ⟨n + n * n + τ.1, by omega⟩) = T := funext fun τ => q_T τ
  simp only [mem_fiber, lineFam, mem_setOf_eq, hT, q_P, q_t, q_x, sum_eq_endApply]

/-- **§4**: the section of `cyl s (endApply p '' Z_T)` is the fibre of `lineFam`. -/
theorem lineSection_eq_fiber (p : End n) (Z : Set (Space (m + n))) {s : Finset (Fin n)}
    {i : Fin n} (hi : i ∈ s) (x : Space n) (T : Space m) :
    Davenport.lineSection (Davenport.cyl s (endApply p '' fiber Z T)) i x
      = {t : ℝ | (fun _ : Fin 1 => t)
        ∈ fiber (lineFam Z s i) (pair (pair x p) T)} := by
  rw [lineSection_cyl_eq hi x]
  ext t
  simp only [mem_setOf_eq]
  rw [fiber_lineFam_iff]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, hyi, hyx⟩
    refine ⟨z, hz, fun j hj => ?_⟩
    by_cases hji : j = i
    · subst hji; rw [if_pos rfl]; exact hyi
    · rw [if_neg hji]; exact hyx j hj hji
  · rintro ⟨z, hz, hp⟩
    exact ⟨endApply p z, ⟨z, hz, rfl⟩, by rw [hp i hi, if_pos rfl], fun j hj hji => by
      rw [hp j hj, if_neg hji]⟩
variable {m n : ℕ}

/-! ## Lemma 4.1 -/

/-- **Lemma 4.1** (Barroero–Widmer, §4).  Let `Z ⊆ ℝ^{m+n}` be a definable family.  Then there
is `M = M_Z` such that for every `T ∈ ℝ^m` and every endomorphism `Ψ` of `ℝⁿ` the number `M` is a
Davenport constant for `Ψ(Z_T)`.

The one remaining §3 input is carried as an explicit hypothesis:

* `h313` is the component clause of **Corollary 3.13** (for one-dimensional fibres, uniformly in
  the parameter dimension) — `corollary_3_13` of `Section3.lean` with `n = 1`, first conjunct
  dropped.

Lemma 3.1 (iv), the other §3 input, is now **proved** (`lemma_3_1_iv_proof` in
`CountingOMinimal/Section3/Elementary.lean`) and is no longer a hypothesis.  Nothing else is
assumed: the proof uses only `CountingOMinimal.Davenport.*`, the interface `Basic.lean`
and Mathlib. -/
theorem lemma_4_1_proof {m n : ℕ} (S : OMinStructure) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z)
    (h313 : ∀ {k : ℕ} (W : Set (Space (k + 1))), S.Definable (k + 1) W →
      ∃ M : ℕ, ∀ a : Space k, ENat.card (ConnectedComponents ↥(fiber W a)) ≤ M) :
    ∃ M : ℕ, ∀ (T : Space m) (Ψ : Space n →ₗ[ℝ] Space n),
      IsDavenportConstant M (Ψ '' fiber Z T) := by
  classical
  have hiv : ∀ {N : ℕ} {A : Set (Space N)}, S.Definable N A →
      ∀ σ : Equiv.Perm (Fin N), S.Definable N (permSpace σ '' A) :=
    fun hA σ => lemma_3_1_iv_proof S hA σ
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0
    exact ⟨0, fun T Ψ => ⟨fun s i hi _ => i.elim0⟩⟩
  · choose M0 hM0 using fun q : Finset (Fin n) × Fin n =>
      h313 (lineFam Z q.1 q.2) (S.definable_lineFam hiv hZ q.1 q.2)
    refine ⟨∑ q : Finset (Fin n) × Fin n, M0 q, fun T Ψ => ?_⟩
    obtain ⟨p, hp⟩ := image_eq_endApply_image Ψ (fiber Z T)
    rw [hp]
    refine ⟨fun s i hi x => ?_⟩
    have h := isUnionOfIntervals_of_component_bound
      (J := fiber (lineFam Z s i) (pair (pair x p) T)) (hM0 (s, i) _)
    rw [← lineSection_eq_fiber p Z hi x T] at h
    exact Davenport.IsUnionOfIntervals.mono
      (Finset.single_le_sum (f := M0) (fun q _ => Nat.zero_le _) (Finset.mem_univ (s, i))) h
variable {m n : ℕ}

/-- `lemma_4_1_proof` with the remaining §3 hypothesis discharged from the assumed §3 statement
layer: this is the paper's Lemma 4.1 itself, conditional only on `corollary_3_13` (still
`sorry`-ed in `Section3.lean`), hence with `sorryAx` in its axiom print.  Lemma 3.1 (iv)
is no longer cited: it is proved. -/
theorem lemma_4_1_of_section3 {m n : ℕ} (S : OMinStructure) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) :
    ∃ M : ℕ, ∀ (T : Space m) (Ψ : Space n →ₗ[ℝ] Space n),
      IsDavenportConstant M (Ψ '' fiber Z T) :=
  lemma_4_1_proof S Z hZ
    (fun {k} W hW => by
      obtain ⟨M, hM⟩ := corollary_3_13 (S := S) (m := k) (n := 1) (by norm_num) hW
      exact ⟨M, fun a => (hM a).2⟩)


end

end CountingOMinimal
