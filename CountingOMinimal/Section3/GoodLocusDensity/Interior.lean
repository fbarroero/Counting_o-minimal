/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Interior of the bad locus and the least non-normal height

Follows the argument of `tonysf/lean-OMIN` (v4.30.0-rc1); the Lean code was written for this
repository: see `NOTICE`.
-/
import CountingOMinimal.Section3.GoodLocusDensity.Density

open Set Function
open scoped Topology

namespace CountingOMinimal
namespace GFD

noncomputable section

variable {m : ℕ}
variable {S : OMinStructure}

/-! ## 1. `x ∈ interior A` in terms of coordinate boxes

The tree has no `definableInterior`; this file provides it.  `interior A` is the first-order
condition `∃ d > 0, ∀ y, |y - x| < d → y ∈ A`, which the block calculus of `Definable.lean`
expresses directly. -/

theorem mem_interior_iff_inBall {A : Set (Space m)} {x : Space m} :
    x ∈ interior A ↔ ∃ d : ℝ, 0 < d ∧ ∀ y : Space m, inBall y x d → y ∈ A := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  constructor
  · rintro ⟨e, he, hsub⟩
    refine ⟨e, he, fun y hy => hsub ?_⟩
    show y ∈ Metric.ball x e
    rw [Metric.mem_ball]
    rwa [← inBall_iff_dist y x he]
  · rintro ⟨e, he, hsub⟩
    refine ⟨e, he, fun y hy => hsub y ?_⟩
    rw [inBall_iff_dist y x he]
    exact hy

/-! ## 2. The block coordinates of `(x, d, y)` and `(q, z)` -/

@[simp] theorem xd_x (x : Space m) (d : Space 1) (i : Fin m) :
    pair x d (Fin.castAdd 1 i) = x i := Fin.append_left x d i

@[simp] theorem xd_d (x : Space m) (d : Space 1) :
    pair x d (Fin.natAdd m (0 : Fin 1)) = d 0 := Fin.append_right x d (0 : Fin 1)

@[simp] theorem qz_y (q : Space (m + 1)) (z : Space m) (i : Fin m) :
    pair q z (Fin.natAdd (m + 1) i) = z i := by
  show Fin.append q z (Fin.natAdd (m + 1) i) = z i
  rw [Fin.append_right]

@[simp] theorem qz_x (q : Space (m + 1)) (z : Space m) (i : Fin m) :
    pair q z (Fin.castAdd m (Fin.castAdd 1 i)) = q (Fin.castAdd 1 i) := by
  show Fin.append q z (Fin.castAdd m (Fin.castAdd 1 i)) = q (Fin.castAdd 1 i)
  rw [Fin.append_left]

@[simp] theorem qz_d (q : Space (m + 1)) (z : Space m) :
    pair q z (Fin.castAdd m (Fin.natAdd m (0 : Fin 1))) = q (Fin.natAdd m (0 : Fin 1)) := by
  show Fin.append q z (Fin.castAdd m (Fin.natAdd m (0 : Fin 1))) = q (Fin.natAdd m (0 : Fin 1))
  rw [Fin.append_left]

@[simp] theorem qz_coordMap (q : Space (m + 1)) (z : Space m) :
    coordMap (fun i : Fin m => Fin.natAdd (m + 1) i) (pair q z) = z := by
  funext i
  simp [coordMap]

/-! ## 3. Definability of the interior -/

theorem definable_interior (S : OMinStructure) {A : Set (Space m)} (hA : S.Definable m A) :
    S.Definable m (interior A) := by
  have hball : S.Definable ((m + 1) + m) {q : Space ((m + 1) + m) |
      ∀ i : Fin m, |q (Fin.natAdd (m + 1) i) - q (Fin.castAdd m (Fin.castAdd 1 i))| <
        q (Fin.castAdd m (Fin.natAdd m (0 : Fin 1)))} :=
    definable_abs_sub_lt_family S (fun i => Fin.natAdd (m + 1) i)
      (fun i => Fin.castAdd m (Fin.castAdd 1 i)) (Fin.castAdd m (Fin.natAdd m (0 : Fin 1)))
  have hyA : S.Definable ((m + 1) + m) {q : Space ((m + 1) + m) |
      coordMap (fun i : Fin m => Fin.natAdd (m + 1) i) q ∈ A} :=
    definable_coordMap_preimage S (fun i : Fin m => Fin.natAdd (m + 1) i) hA
  have hbody : S.Definable ((m + 1) + m) {q : Space ((m + 1) + m) |
      ¬ ((∀ i : Fin m, |q (Fin.natAdd (m + 1) i) - q (Fin.castAdd m (Fin.castAdd 1 i))| <
          q (Fin.castAdd m (Fin.natAdd m (0 : Fin 1)))) ∧
        coordMap (fun i : Fin m => Fin.natAdd (m + 1) i) q ∉ A)} :=
    S.definable_compl _ (lemma_3_1_i_proof S hball (S.definable_compl _ hyA))
  have h1 : S.Definable (m + 1) {q : Space (m + 1) |
      ∀ z : Space m, ¬ ((∀ i : Fin m,
          |z i - q (Fin.castAdd 1 i)| < q (Fin.natAdd m (0 : Fin 1))) ∧ z ∉ A)} := by
    have h := definable_forallBlock S m hbody
    convert h using 1
    ext q
    constructor <;> · intro hz z; simpa using hz z
  have h2 : S.Definable (m + 1) {q : Space (m + 1) | 0 < q (Fin.natAdd m (0 : Fin 1))} :=
    definable_pos_coord (S := S) (Fin.natAdd m (0 : Fin 1))
  have h3 : S.Definable m {x : Space m | ∃ d : Space 1, (pair x d) ∈
      ({q : Space (m + 1) | 0 < q (Fin.natAdd m (0 : Fin 1))} ∩
        {q : Space (m + 1) | ∀ z : Space m, ¬ ((∀ i : Fin m,
          |z i - q (Fin.castAdd 1 i)| < q (Fin.natAdd m (0 : Fin 1))) ∧ z ∉ A)})} :=
    definable_projLast S 1 (lemma_3_1_i_proof S h2 h1)
  have hset : {x : Space m | ∃ d : Space 1, (pair x d) ∈
      ({q : Space (m + 1) | 0 < q (Fin.natAdd m (0 : Fin 1))} ∩
        {q : Space (m + 1) | ∀ z : Space m, ¬ ((∀ i : Fin m,
          |z i - q (Fin.castAdd 1 i)| < q (Fin.natAdd m (0 : Fin 1))) ∧ z ∉ A)})}
      = interior A := by
    ext x
    rw [mem_interior_iff_inBall]
    constructor
    · rintro ⟨d, hd, hz⟩
      refine ⟨d 0, by simpa using hd, fun z hzz => ?_⟩
      by_contra hzA
      exact hz z ⟨fun i => by simpa using hzz i, hzA⟩
    · rintro ⟨d, hd, hsub⟩
      refine ⟨mk1 d, by simpa using hd, fun z hz => ?_⟩
      exact hz.2 (hsub z (fun i => by simpa using hz.1 i))
  rw [← hset]
  exact h3

end
end GFD
end CountingOMinimal
