/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import Mathlib
import CountingOMinimal.Davenport.Defs
import CountingOMinimal.Basic
import CountingOMinimal.Section3Defs
import CountingOMinimal.Section3.CR.Main
import CountingOMinimal.Section3.BaseCase36
import CountingOMinimal.Section3.FamAdapt
import CountingOMinimal.Section3.DimCell
import CountingOMinimal.Section3.Step36
import CountingOMinimal.Section3.Prop312

/-!
# §3 of Barroero--Widmer: Theorem 3.6 in the paper-literal form

Definition 3.5 of the paper is *inductive*: a decomposition of `ℝ` is a cut
`{(-∞, a₁), (a₁, a₂), …, (a_k, ∞), {a₁}, …, {a_k}}`, and a decomposition of `ℝⁿ⁺¹` is a finite
partition into cells **whose projections form a decomposition of `ℝⁿ`**.  What the §3 campaign
proved (`Section3/CR/Main.lean`, `theorem36Hypothesis_unconditional`) is the adapted cell partition
`IsCellPartitionAdapted`, which is strictly weaker: `Section3/Bridge.lean` machine-checks a cell
partition of `ℝ²` that is not a decomposition in Definition 3.5's sense.

This file closes the gap.  The induction carries Definition 3.5's projection clause: given a
family-adapted cell partition `D₀` of `ℝⁿ⁺¹` (from the proved family form of the adapted theorem),
apply the induction hypothesis to **all** projections `init '' C` simultaneously, obtaining a
literal decomposition `E` of `ℝⁿ` adapted to them, and refine `D₀` over `E`:
`{C ∩ init ⁻¹' B : C ∈ D₀, B ∈ E, B ⊆ init '' C}`.  Each member is a cell (`isCell_restrict_init`,
by cases on `C`'s constructor: restricting a graph or an interval over a cell of its projection is
again a graph or an interval), the members partition `ℝⁿ⁺¹`, and — the point of the construction —
their projections are *exactly* `E`, because `E` partitions every `init '' C` and every `B ∈ E` is
nonempty.  So `IsDecomposition.succ` applies, and with it the paper's Theorem 3.6 and Corollary
3.13's decomposition form.

Provenance: swarm `smxg9uxjw`, member m1; verified line by line and recompiled by the coordinator.
`Section3.lean` states the paper's items and calls `theorem_3_6_literal` and
`corollary_3_13_decomposition_of_literal`.
-/

open Set Function

namespace CountingOMinimal

noncomputable section

/-- The projection of a subset of `Space (n + 1)` onto its first `n` coordinates,
in the form used by `OMinStructure.definable_proj`. -/
theorem exists_snocPt_iff_mem_init_image {n : ℕ} {C : Set (Space (n + 1))} (x : Space n) :
    (∃ t : ℝ, snocPt x t ∈ C) ↔ x ∈ init '' C := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨snocPt x t, ht, init_snocPt x t⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨lastCoord p, by simpa only [snocPt_init_lastCoord] using hp⟩

theorem definable_init_image {S : OMinStructure} {n : ℕ} {C : Set (Space (n + 1))}
    (hC : S.Definable (n + 1) C) : S.Definable n (init '' C) := by
  have h := S.definable_proj n hC
  convert h using 1
  ext x
  exact (exists_snocPt_iff_mem_init_image x).symm

/-- Restrict a cell to a cell contained in its projection.  Unlike intersection of arbitrary
cells, this operation preserves the cell constructors, and its projection is exactly the
prescribed base cell. -/
theorem isCell_restrict_init {S : OMinStructure} {n d e : ℕ}
    {C : Set (Space (n + 1))} {B : Set (Space n)}
    (hC : IsCell S (n + 1) C d) (hB : IsCell S n B e)
    (hsub : B ⊆ init '' C) :
    ∃ d' : ℕ, IsCell S (n + 1) {p | p ∈ C ∧ init p ∈ B} d' ∧
      init '' {p | p ∈ C ∧ init p ∈ B} = B := by
  cases hC with
  | point r => exact (isCell_zero_false (S := S) hB).elim
  | interval a b hab => exact (isCell_zero_false (S := S) hB).elim
  | @graph n X d f hX hf hd =>
      have hBX : B ⊆ X := by
        intro x hx
        obtain ⟨p, hp, hpx⟩ := hsub hx
        rw [← hpx]
        exact hp.1
      have hdef : S.Definable (n + 1)
          {p : Space (n + 1) | init p ∈ B ∧ lastCoord p = f (init p)} := by
        have hi := definable_inter' (S := S) hd
          (definable_cylinder (S := S) (IsCell.definable S hB))
        convert hi using 1
        ext p
        constructor
        · rintro ⟨hBp, hf⟩
          exact ⟨⟨hBX hBp, hf⟩, hBp⟩
        · rintro ⟨hXC, hBp⟩
          exact ⟨hBp, hXC.2⟩
      have heq : {p | p ∈ {q : Space (n + 1) | init q ∈ X ∧ lastCoord q = f (init q)} ∧
          init p ∈ B} = {p : Space (n + 1) | init p ∈ B ∧ lastCoord p = f (init p)} := by
        ext p
        constructor
        · rintro ⟨⟨hXp, hfp⟩, hBp⟩
          exact ⟨hBp, hfp⟩
        · rintro ⟨hBp, hfp⟩
          exact ⟨⟨hBX hBp, hfp⟩, hBp⟩
      rw [heq]
      exact ⟨e, IsCell.graph hB (hf.mono hBX) hdef, init_image_graph⟩
  | @ivl n X d f g hX hf hg hfd hgd hfg =>
      have hBX : B ⊆ X := by
        intro x hx
        obtain ⟨p, hp, hpx⟩ := hsub hx
        rw [← hpx]
        exact hp.1
      have hdefF : S.Definable (n + 1)
          {p : Space (n + 1) | init p ∈ B ∧ f (init p) = (lastCoord p : EReal)} := by
        have hi := definable_inter' (S := S) hfd
          (definable_cylinder (S := S) (IsCell.definable S hB))
        convert hi using 1
        ext p
        constructor
        · rintro ⟨hBp, hf⟩
          exact ⟨⟨hBX hBp, hf⟩, hBp⟩
        · rintro ⟨hXC, hBp⟩
          exact ⟨hBp, hXC.2⟩
      have hdefG : S.Definable (n + 1)
          {p : Space (n + 1) | init p ∈ B ∧ g (init p) = (lastCoord p : EReal)} := by
        have hi := definable_inter' (S := S) hgd
          (definable_cylinder (S := S) (IsCell.definable S hB))
        convert hi using 1
        ext p
        constructor
        · rintro ⟨hBp, hf⟩
          exact ⟨⟨hBX hBp, hf⟩, hBp⟩
        · rintro ⟨hXC, hBp⟩
          exact ⟨hBp, hXC.2⟩
      have heq : {p | p ∈ {q : Space (n + 1) | init q ∈ X ∧
            f (init q) < (lastCoord q : EReal) ∧ (lastCoord q : EReal) < g (init q)} ∧
          init p ∈ B} = {p : Space (n + 1) | init p ∈ B ∧
            f (init p) < (lastCoord p : EReal) ∧ (lastCoord p : EReal) < g (init p)} := by
        ext p
        constructor
        · rintro ⟨⟨hXp, hfp, hgp⟩, hBp⟩
          exact ⟨hBp, hfp, hgp⟩
        · rintro ⟨hBp, hfp, hgp⟩
          exact ⟨⟨hBX hBp, hfp, hgp⟩, hBp⟩
      rw [heq]
      exact ⟨e + 1, IsCell.ivl hB (hf.mono hBX) (hg.mono hBX) hdefF hdefG
        (fun x hx => hfg x (hBX hx)),
        init_image_ivl (fun x hx => hfg x (hBX hx))⟩

/-- The finite-family strengthening of Definition 3.5's cell-decomposition theorem. -/
def LiteralDecompositionFam (S : OMinStructure) (n : ℕ) : Prop :=
  ∀ (As : Finset (Set (Space n))), (∀ A ∈ As, S.Definable n A) →
    ∃ D : Finset (Set (Space n)), IsDecomposition S n D ∧ ∀ A ∈ As, Partitions D A

theorem literalDecompositionFam_one (S : OMinStructure) : LiteralDecompositionFam S 1 := by
  classical
  intro As hAs
  let ι := {A : Set (Space 1) // A ∈ As}
  let a : ι → Set (Space 1) := fun A => A
  obtain ⟨D, hcell, hdisj, hcover, hpart⟩ :=
    theorem36_one_family S a (fun A => hAs A A.2)
  have hne : ∀ C ∈ D, C.Nonempty := by
    intro C hC
    obtain ⟨d, hd⟩ := hcell C hC
    exact IsCell.nonempty hd
  obtain ⟨k, b, hb, hEq⟩ :=
    exists_cellsOfCut_of_cellPartition (S := S) hcell hne hdisj hcover
  refine ⟨D, ?_, ?_⟩
  · rw [hEq]
    exact IsDecomposition.cut b hb
  · intro A hA
    exact hpart ⟨A, hA⟩


/-- Restrict every cell of `D₀` to every cell of `E` contained in its projection. -/
def refineOver {n : ℕ} (D₀ : Finset (Set (Space (n + 1))))
    (E : Finset (Set (Space n))) : Finset (Set (Space (n + 1))) := by
  classical
  exact ((D₀ ×ˢ E).filter fun CB => CB.2 ⊆ init '' CB.1).image fun CB =>
    {p | p ∈ CB.1 ∧ init p ∈ CB.2}

theorem mem_refineOver_iff {n : ℕ} {D₀ : Finset (Set (Space (n + 1)))}
    {E : Finset (Set (Space n))} {Q : Set (Space (n + 1))} :
    Q ∈ refineOver D₀ E ↔ ∃ C ∈ D₀, ∃ B ∈ E, ∃ _hsub : B ⊆ init '' C,
      Q = {p | p ∈ C ∧ init p ∈ B} := by
  classical
  constructor
  · intro hQ
    rw [refineOver] at hQ
    obtain ⟨⟨C, B⟩, hCB, hEq⟩ := Finset.mem_image.mp hQ
    have hmem := Finset.mem_filter.mp hCB
    have hprod := Finset.mem_product.mp hmem.1
    exact ⟨C, hprod.1, B, hprod.2, hmem.2, hEq.symm⟩
  · rintro ⟨C, hC, B, hB, hsub, rfl⟩
    rw [refineOver]
    apply Finset.mem_image.mpr
    refine ⟨(C, B), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hC, hB⟩, hsub⟩

/-- The successor step for literal decompositions.  No new analysis is needed: the input
partition is supplied by the proved family-adapted form of Theorem 3.6, and the induction
hypothesis is used simultaneously on all of its projections. -/
theorem literalDecompositionFam_succ (S : OMinStructure) {n : ℕ} (_hn : 0 < n)
    (ih : LiteralDecompositionFam S n) : LiteralDecompositionFam S (n + 1) := by
  classical
  intro As hAs
  obtain ⟨D₀, hcell₀, hdisj₀, hcover₀, hpart₀⟩ :=
    cellDecompositionFam_of_piecewiseContinuity
      (piecewiseContinuity_succ_unconditional (S := S) n) As hAs
  let Ps : Finset (Set (Space n)) := D₀.image fun C => init '' C
  have hPs : ∀ B ∈ Ps, S.Definable n B := by
    intro B hB
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨d, hd⟩ := hcell₀ C hC
    exact definable_init_image (IsCell.definable S hd)
  obtain ⟨E, hE, hpartE⟩ := ih Ps hPs
  obtain ⟨hcellE, hcoverE, hdisjE⟩ := isDecomposition_facts S hE
  have hsub_of_mem {C : Set (Space (n + 1))} (hC : C ∈ D₀)
      {B : Set (Space n)} (hB : B ∈ E) {x : Space n} (hxB : x ∈ B)
      (hxC : x ∈ init '' C) : B ⊆ init '' C := by
    have hproj : init '' C ∈ Ps := Finset.mem_image.mpr ⟨C, hC, rfl⟩
    rcases hpartE (init '' C) hproj B hB with hsub | hdis
    · exact hsub
    · exact (Set.disjoint_left.mp hdis hxB hxC).elim
  let D : Finset (Set (Space (n + 1))) := refineOver D₀ E
  have hcellD : ∀ Q ∈ D, ∃ d : ℕ, IsCell S (n + 1) Q d := by
    intro Q hQ
    obtain ⟨C, hC, B, hB, hsub, rfl⟩ := mem_refineOver_iff.mp hQ
    obtain ⟨d, hd⟩ := hcell₀ C hC
    obtain ⟨e, he⟩ := hcellE B hB
    obtain ⟨d', hd', -⟩ := isCell_restrict_init hd he hsub
    exact ⟨d', hd'⟩
  have hcoverD : ∀ p : Space (n + 1), ∃ Q ∈ D, p ∈ Q := by
    intro p
    obtain ⟨C, hC, hpC⟩ := hcover₀ p
    obtain ⟨B, hB, hpB⟩ := hcoverE (init p)
    have hxC : init p ∈ init '' C := ⟨p, hpC, rfl⟩
    have hsub := hsub_of_mem hC hB hpB hxC
    exact ⟨{q | q ∈ C ∧ init q ∈ B},
      mem_refineOver_iff.mpr ⟨C, hC, B, hB, hsub, rfl⟩, hpC, hpB⟩
  have hdisjD : ∀ Q ∈ D, ∀ Q' ∈ D, Q ≠ Q' → Disjoint Q Q' := by
    intro Q hQ Q' hQ' hne
    obtain ⟨C, hC, B, hB, hsub, rfl⟩ := mem_refineOver_iff.mp hQ
    obtain ⟨C', hC', B', hB', hsub', rfl⟩ := mem_refineOver_iff.mp hQ'
    rw [Set.disjoint_left]
    rintro p ⟨hpC, hpB⟩ ⟨hpC', hpB'⟩
    by_cases hCC : C = C'
    · subst C'
      by_cases hBB : B = B'
      · subst B'
        exact hne rfl
      · exact Set.disjoint_left.mp (hdisjE B hB B' hB' hBB) hpB hpB'
    · exact Set.disjoint_left.mp (hdisj₀ C hC C' hC' hCC) hpC hpC'
  have hpartD : ∀ A ∈ As, Partitions D A := by
    intro A hA Q hQ
    obtain ⟨C, hC, B, hB, hsub, rfl⟩ := mem_refineOver_iff.mp hQ
    rcases hpart₀ A hA C hC with hsubA | hdisA
    · exact Or.inl (fun _ hp => hsubA hp.1)
    · refine Or.inr (Set.disjoint_left.mpr ?_)
      intro p hp hpA
      exact Set.disjoint_left.mp hdisA hp.1 hpA
  have hprojD : D.image (fun Q => init '' Q) = E := by
    ext B
    constructor
    · intro hB
      obtain ⟨Q, hQ, hEq⟩ := Finset.mem_image.mp hB
      obtain ⟨C, hC, B', hB', hsub, rfl⟩ := mem_refineOver_iff.mp hQ
      obtain ⟨d, hd⟩ := hcell₀ C hC
      obtain ⟨e, he⟩ := hcellE B' hB'
      obtain ⟨d', hd', hIm⟩ := isCell_restrict_init hd he hsub
      rw [← hEq, hIm]
      exact hB'
    · intro hB
      obtain ⟨e, he⟩ := hcellE B hB
      obtain ⟨x, hx⟩ := IsCell.nonempty he
      obtain ⟨C, hC, hpC⟩ := hcover₀ (snocPt x 0)
      have hxC : x ∈ init '' C := ⟨snocPt x 0, hpC, init_snocPt x 0⟩
      have hsub := hsub_of_mem hC hB hx hxC
      obtain ⟨d, hd⟩ := hcell₀ C hC
      obtain ⟨d', hd', hIm⟩ := isCell_restrict_init hd he hsub
      apply Finset.mem_image.mpr
      exact ⟨{p | p ∈ C ∧ init p ∈ B},
        mem_refineOver_iff.mpr ⟨C, hC, B, hB, hsub, rfl⟩, hIm⟩
  refine ⟨D, ?_, hpartD⟩
  apply IsDecomposition.succ hcellD hcoverD hdisjD
  rw [hprojD]
  exact hE

/-- Every positive dimension has decompositions adapted simultaneously to any finite family of
definable sets. -/
theorem literalDecompositionFam_all (S : OMinStructure) :
    ∀ n : ℕ, 0 < n → LiteralDecompositionFam S n := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ n ih =>
      intro hn
      rcases Nat.eq_zero_or_pos n with rfl | hn'
      · exact literalDecompositionFam_one S
      · exact literalDecompositionFam_succ S hn' (ih hn')

/-- **Theorem 3.6, in the paper-literal `IsDecomposition` form.** -/
theorem theorem_3_6_literal (S : OMinStructure) {n : ℕ} (hn : 0 < n)
    {A : Set (Space n)} (hA : S.IsDefinable n A) :
    ∃ D : Finset (Set (Space n)), IsDecomposition S n D ∧ Partitions D A := by
  classical
  change S.Definable n A at hA
  obtain ⟨D, hD, hpart⟩ := literalDecompositionFam_all S n hn {A} (by simpa using hA)
  exact ⟨D, hD, hpart A (Finset.mem_singleton_self A)⟩


/-- Proposition 3.12(2), with the positive fibre dimension needed by Corollary 3.13. -/
theorem proposition_3_12_decomposition_pos (S : OMinStructure) {m n : ℕ} (hn : 0 < n)
    {D : Finset (Set (Space (m + n)))} (hD : IsDecomposition S (m + n) D) (a : Space m) :
    IsDecomposition S n (fibreDecomp D a) := by
  have hcut : CutIsPartition := by
    intro k b hb
    exact ⟨cellsOfCut_disjoint hb, cellsOfCut_cover hb⟩
  have hnormal : CellPartitionIsCut S := by
    intro E hcell hdisj hcover
    have hne : ∀ C ∈ E, C.Nonempty := by
      intro C hC
      obtain ⟨d, hd⟩ := hcell C hC
      exact IsCell.nonempty hd
    exact exists_cellsOfCut_of_cellPartition (S := S) hcell hne hdisj hcover
  exact proposition_3_12_decomposition_of_cut hcut hnormal n hn m hD a

/-- **Corollary 3.13, decomposition form.**  The proof applies Proposition 3.12 only at the
positive fibre dimension in the statement, rather than using the stronger auxiliary hypothesis
of `corollary_3_13_decomposition_of_theorem_3_6` at dimension zero. -/
theorem corollary_3_13_decomposition_of_literal (S : OMinStructure) {m n : ℕ} (hn : 0 < n)
    {Z : Set (Space (m + n))} (hZ : S.IsDefinableFamily Z) :
    ∃ M : ℕ, ∀ a : Space m,
      ∃ D : Finset (Set (Space n)),
        IsDecomposition S n D ∧ Partitions D (fiber Z a) ∧ D.card ≤ M := by
  classical
  change S.Definable (m + n) Z at hZ
  obtain ⟨D, hD, hpart⟩ := theorem_3_6_literal S (n := m + n) (by omega) hZ
  refine ⟨D.card, fun a => ⟨fibreDecomp D a,
    proposition_3_12_decomposition_pos S hn hD a, ?_, ?_⟩⟩
  · intro C₀ hC₀
    rw [fibreDecomp] at hC₀
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hC₀
    have hCD : C ∈ D := (Finset.mem_filter.mp hC).1
    rcases hpart C hCD with hsub | hdisj
    · exact Or.inl fun x hx => hsub hx
    · refine Or.inr ?_
      rw [Set.disjoint_left] at hdisj ⊢
      exact fun x hx hx' => hdisj hx hx'
  · rw [fibreDecomp]
    exact le_trans Finset.card_image_le (Finset.card_filter_le D _)

#print axioms CountingOMinimal.isCell_restrict_init
#print axioms CountingOMinimal.literalDecompositionFam_succ
#print axioms CountingOMinimal.literalDecompositionFam_all
#print axioms CountingOMinimal.theorem_3_6_literal

end

end CountingOMinimal
#print axioms CountingOMinimal.proposition_3_12_decomposition_pos
#print axioms CountingOMinimal.corollary_3_13_decomposition_of_literal
