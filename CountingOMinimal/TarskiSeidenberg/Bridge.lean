/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Basic
import CountingOMinimal.TarskiSeidenberg.Main

/-!
# Tarski--Seidenberg for the repository's `IsSemialgebraic`

The prior-art development `TS` (`jbaelaw/tarski-seidenberg-lean-20261011`) proves
`TS.IsSemialgebraic.image_proj`: the image of a semialgebraic subset of `ℝ^(Option ι)` under the
projection forgetting the coordinate `none` is semialgebraic.  Here we translate between
`CountingOMinimal.IsSemialgebraic` and `TS.IsSemialgebraic`, and deduce the repository's
projection axiom from it.
-/

noncomputable section

open Set

namespace CountingOMinimal

/-- Rewriting a semialgebraic set along an equality. -/
theorem IsSemialgebraic.of_eq {n : ℕ} {A B : Set (Space n)} (h : IsSemialgebraic n A)
    (hAB : A = B) : IsSemialgebraic n B := hAB ▸ h

theorem tsSemialgebraic_of_isSemialgebraic {n : ℕ} {A : Set (Space n)} (h : IsSemialgebraic n A) : TS.IsSemialgebraic A := by
  induction h with
  | zero p => exact TS.isSemialgebraic_zero p
  | lt p =>
      have hAB : {x : Space n | 0 < MvPolynomial.eval x (-p)}
          = {x : Space n | MvPolynomial.eval x p < 0} := by
        ext x
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, MvPolynomial.eval_neg]
        exact neg_pos
      exact TS.Semialg.of_eq (TS.isSemialgebraic_pos (-p)) hAB
  | empty => exact TS.Semialg.empty
  | compl _ ih => exact TS.Semialg.compl ih
  | union _ _ ih₁ ih₂ => exact TS.Semialg.union ih₁ ih₂

theorem isSemialgebraic_of_tsSemialgebraic {n : ℕ} {A : Set (Space n)} (h : TS.IsSemialgebraic A) : IsSemialgebraic n A := by
  induction h with
  | pos hr =>
      obtain ⟨p, hp⟩ := hr
      have hAB : {x : Space n | 0 < MvPolynomial.eval x p}
          = {x : Space n | MvPolynomial.eval x (-p) < 0} := by
        ext x
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, MvPolynomial.eval_neg]
        exact (neg_lt_zero (a := MvPolynomial.eval x p)).symm
      have hmain : IsSemialgebraic n {x : Space n | 0 < MvPolynomial.eval x p} :=
        IsSemialgebraic.of_eq (IsSemialgebraic.lt (-p)) hAB.symm
      rw [← hp]
      exact hmain
  | univ => exact IsSemialgebraic.of_eq (IsSemialgebraic.compl IsSemialgebraic.empty) (by simp)
  | compl _ ih => exact IsSemialgebraic.compl ih
  | inter _ _ ih₁ ih₂ =>
      exact IsSemialgebraic.of_eq
        (IsSemialgebraic.compl (IsSemialgebraic.union ih₁.compl ih₂.compl)) (by ext x; simp)


/-! ### Tarski--Seidenberg in the repository's coordinates -/

/-- Reassembling a point of `ℝ^{n+1}` from its first `n` coordinates and its last one. -/
theorem snocPt_init_lastCoord {n : ℕ} (y : Space (n + 1)) :
    snocPt (init y) (lastCoord y) = y := by
  funext i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · simp [snocPt, init]
  · simp [snocPt, lastCoord]

/-- **Tarski--Seidenberg** in the form of the repository's projection axiom
(`OMinStructure.definable_proj` for `Definable := IsSemialgebraic`). -/
theorem isSemialgebraic_proj {n : ℕ} {A : Set (Space (n + 1))} (hA : IsSemialgebraic (n + 1) A) :
    IsSemialgebraic n {x : Space n | ∃ t : ℝ, snocPt x t ∈ A} := by
  classical
  have hcomp : ∀ y : Space (n + 1),
      TS.projNone (fun j : Option (Fin n) => y (finSuccEquivLast.symm j)) = init y := by
    intro y
    funext i
    simp [TS.projNone, init]
  have h1 : TS.IsSemialgebraic
      ((fun y : Space (n + 1) => fun j : Option (Fin n) => y (finSuccEquivLast.symm j)) '' A) :=
    (tsSemialgebraic_of_isSemialgebraic hA).reindex finSuccEquivLast
  have h2 : TS.IsSemialgebraic (TS.projNone ''
      ((fun y : Space (n + 1) => fun j : Option (Fin n) => y (finSuccEquivLast.symm j)) '' A)) :=
    h1.image_proj
  have hEq : TS.projNone ''
      ((fun y : Space (n + 1) => fun j : Option (Fin n) => y (finSuccEquivLast.symm j)) '' A)
      = {x : Space n | ∃ t : ℝ, snocPt x t ∈ A} := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨lastCoord y, ?_⟩
      rw [hcomp y, snocPt_init_lastCoord]
      exact hy
    · rintro ⟨t, ht⟩
      exact ⟨_, ⟨snocPt x t, ht, rfl⟩, by simpa using hcomp (snocPt x t)⟩
  exact isSemialgebraic_of_tsSemialgebraic (hEq ▸ h2)

end CountingOMinimal
