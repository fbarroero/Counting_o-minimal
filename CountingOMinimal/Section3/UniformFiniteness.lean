/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# `u1` (uniform finiteness of the vertical fibres of a definable `A ⊆ ℝ²`): complete proof

GENERATED FILE — member m5 of swarm `smxd4hr63`, direction `d9`.

This is the concatenation, in one module, of

  * `.ultramath/smxd4hr63/m2/HeightNormal.lean`   (member m2, direction d1):
    the normal-height notion `NormalHeight`, its definability, and the good height locus;
  * `.ultramath/smxd4hr63/m7/NormalBridge.lean`   (member m7, direction d8):
    `NormalAt` and the hard bridge `locConstCount_of_normal`;
  * `.ultramath/smxd4hr63/m7/HeightUnit.lean`     (member m7): height normalisation;
  * `.ultramath/smxd4hr63/m5/Bridge.lean`         (member m5): the identification of the two
    normal-height notations and the assembly `u1_target`.

Nothing is changed in the concatenated bodies; only the module headers are merged.  It compiles
with a single `lake env lean` and `#print axioms CountingOMinimal.u1_target` reports
`[propext, Classical.choice, Quot.sound]`.

Check (from the repo root):

    export PATH=$PWD/.scratch/verify/toolchain/bin:$PATH
    lake env lean .ultramath/smxd4hr63/m5/U1Complete.lean
-/
import CountingOMinimal.Section3.GoodDense
import CountingOMinimal.Section3.Normal
import CountingOMinimal.Section3.Theorem36Induction
import CountingOMinimal.Section3.Core

open Set Function
open scoped Topology

namespace CountingOMinimal
noncomputable section

/-! ## Part 1: .ultramath/smxd4hr63/m2/HeightNormal.lean -/

section Part_m2_HeightNormal

variable (S : OMinStructure)

/-! ## 0. The point `(y,s)` of `ℝ²` and reading off the coordinates of `pair` -/

/-- `snocPt` depends on `y : Space 1` only through `y 0`. -/
theorem snocPt_sm (y : Space 1) (s : ℝ) : snocPt (sm (y 0)) s = snocPt y s := by
  funext i
  fin_cases i <;> simp [snocPt]

/-- `snocPt y s` only depends on `y` through `y 0`. -/
theorem snocPt_eq_mk (y : Space 1) (s : ℝ) : snocPt y s = mk (y 0) s := by
  rw [mk]
  have h : y = sm (y 0) := (sm_surjective y).symm
  rw [h]; simp

/-- The coordinates of `pair q w` for `q : Space 6` (box and base block) and `w : Space 2`
(the probe point). -/
theorem pair_six_two (q : Space 6) (w : Space 2) :
    (pair q w) 0 = q 0 ∧ (pair q w) 1 = q 1 ∧ (pair q w) 2 = q 2 ∧
      (pair q w) 3 = q 3 ∧ (pair q w) 4 = q 4 ∧ (pair q w) 5 = q 5 ∧
      (pair q w) 6 = w 0 ∧ (pair q w) 7 = w 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show Fin.append q w (0 : Fin 8) = q 0
    rw [show (0 : Fin 8) = Fin.castAdd 2 (0 : Fin 6) from rfl, Fin.append_left]
  · show Fin.append q w (1 : Fin 8) = q 1
    rw [show (1 : Fin 8) = Fin.castAdd 2 (1 : Fin 6) from rfl, Fin.append_left]
  · show Fin.append q w (2 : Fin 8) = q 2
    rw [show (2 : Fin 8) = Fin.castAdd 2 (2 : Fin 6) from rfl, Fin.append_left]
  · show Fin.append q w (3 : Fin 8) = q 3
    rw [show (3 : Fin 8) = Fin.castAdd 2 (3 : Fin 6) from rfl, Fin.append_left]
  · show Fin.append q w (4 : Fin 8) = q 4
    rw [show (4 : Fin 8) = Fin.castAdd 2 (4 : Fin 6) from rfl, Fin.append_left]
  · show Fin.append q w (5 : Fin 8) = q 5
    rw [show (5 : Fin 8) = Fin.castAdd 2 (5 : Fin 6) from rfl, Fin.append_left]
  · show Fin.append q w (6 : Fin 8) = w 0
    rw [show (6 : Fin 8) = Fin.natAdd 6 (0 : Fin 2) from rfl, Fin.append_right]
  · show Fin.append q w (7 : Fin 8) = w 1
    rw [show (7 : Fin 8) = Fin.natAdd 6 (1 : Fin 2) from rfl, Fin.append_right]

/-- The coordinates of `pair z p` for `z : Space 4` (the box) and `p : Space 2` (the height). -/
theorem pair_four_two (z : Space 4) (p : Space 2) :
    (pair z p) 0 = z 0 ∧ (pair z p) 1 = z 1 ∧ (pair z p) 2 = z 2 ∧
      (pair z p) 3 = z 3 ∧ (pair z p) 4 = p 0 ∧ (pair z p) 5 = p 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show Fin.append z p (0 : Fin 6) = z 0
    rw [show (0 : Fin 6) = Fin.castAdd 2 (0 : Fin 4) from rfl, Fin.append_left]
  · show Fin.append z p (1 : Fin 6) = z 1
    rw [show (1 : Fin 6) = Fin.castAdd 2 (1 : Fin 4) from rfl, Fin.append_left]
  · show Fin.append z p (2 : Fin 6) = z 2
    rw [show (2 : Fin 6) = Fin.castAdd 2 (2 : Fin 4) from rfl, Fin.append_left]
  · show Fin.append z p (3 : Fin 6) = z 3
    rw [show (3 : Fin 6) = Fin.castAdd 2 (3 : Fin 4) from rfl, Fin.append_left]
  · show Fin.append z p (4 : Fin 6) = p 0
    rw [show (4 : Fin 6) = Fin.natAdd 4 (0 : Fin 2) from rfl, Fin.append_right]
  · show Fin.append z p (5 : Fin 6) = p 1
    rw [show (5 : Fin 6) = Fin.natAdd 4 (1 : Fin 2) from rfl, Fin.append_right]

/-! ## 1. The empty-box alternative -/

/-- **`p` is a height at which `A` is locally empty.**  There is an open box
`(u1,u2) × (i1,i2)` around `p = (x,t)` meeting `A` in no point at all. -/
def EmptyBox (A : Set (Space 2)) (p : Space 2) : Prop :=
  ∃ u1 u2 i1 i2 : ℝ, u1 < p 0 ∧ p 0 < u2 ∧ i1 < p 1 ∧ p 1 < i2 ∧
    ∀ (y : Space 1) (s : ℝ), u1 < y 0 → y 0 < u2 → i1 < s → s < i2 → snocPt y s ∉ A

/-- The set of heights at which `A` is locally empty. -/
def emptyHeightSet (A : Set (Space 2)) : Set (Space 2) := {p | EmptyBox A p}

/-! ## 2. Definability of the empty-box alternative -/

/-- The body of the empty-box formula in `Space 8 = (u1,u2,i1,i2,x,t,y,s)`: the probe point
`(y,s)` is not in `A` or is outside the box. -/
def ehProbe (A : Set (Space 2)) : Set (Space 8) :=
  {q | ¬(q 0 < q 6 ∧ q 6 < q 1 ∧ q 2 < q 7 ∧ q 7 < q 3 ∧ mk (q 6) (q 7) ∈ A)}

theorem definable_ehProbe {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 8 (ehProbe A) := by
  have h1 := def_coord_lt S (0 : Fin 8) (6 : Fin 8)
  have h2 := def_coord_lt S (6 : Fin 8) (1 : Fin 8)
  have h3 := def_coord_lt S (2 : Fin 8) (7 : Fin 8)
  have h4 := def_coord_lt S (7 : Fin 8) (3 : Fin 8)
  have h5 := definable_mk_mem S hA (6 : Fin 8) (7 : Fin 8)
  have h := lemma_3_1_i_proof S (lemma_3_1_i_proof S
    (lemma_3_1_i_proof S (lemma_3_1_i_proof S h1 h2) h3) h4) h5
  have hset : ({q : Space 8 | q 0 < q 6} ∩ {q : Space 8 | q 6 < q 1} ∩
      {q : Space 8 | q 2 < q 7} ∩ {q : Space 8 | q 7 < q 3} ∩
      {q : Space 8 | mk (q 6) (q 7) ∈ A})ᶜ = ehProbe A := by
    ext q
    simp only [ehProbe, mem_compl_iff, mem_inter_iff, mem_ofPred_eq]
    tauto
  rw [← hset]
  exact S.definable_compl 8 h

/-- Universal elimination of the probe point: the box `(u1,u2) × (i1,i2)` around the base point
`(x,t)` meets `A` in nothing. -/
def ehSix (A : Set (Space 2)) : Set (Space 6) := {q | ∀ w : Space 2, pair q w ∈ ehProbe A}

theorem definable_ehSix {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 6 (ehSix A) :=
  definable_forallBlock S 2 (definable_ehProbe S hA)

theorem mem_ehSix {A : Set (Space 2)} {q : Space 6} :
    q ∈ ehSix A ↔ ∀ (y : Space 1) (s : ℝ),
      q 0 < y 0 → y 0 < q 1 → q 2 < s → s < q 3 → snocPt y s ∉ A := by
  constructor
  · intro h y s h1 h2 h3 h4 h5
    have hz := h (snocPt y s)
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := pair_six_two q (snocPt y s)
    have hy : (snocPt y s) 0 = y 0 := by simp [snocPt]
    have hs : (snocPt y s) 1 = s := by simp [snocPt]
    rw [ehProbe, mem_ofPred_eq, e1, e2, e3, e4, e7, e8, hy, hs] at hz
    exact hz ⟨h1, h2, h3, h4, by simpa [snocPt_eq_mk] using h5⟩
  · intro h w
    rw [ehProbe, mem_ofPred_eq]
    rintro ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := pair_six_two q w
    simp only [e1, e2, e3, e4, e7, e8] at h1 h2 h3 h4 h5
    exact h (sm (w 0)) (w 1) h1 h2 h3 h4 (by simpa [snocPt_eq_mk] using h5)

/-- The body of the empty-box formula in `Space 6 = (u1,u2,i1,i2,x,t)`. -/
def ehBody (A : Set (Space 2)) : Set (Space 6) := boxPiece ∩ ehSix A

theorem definable_ehBody {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 6 (ehBody A) :=
  lemma_3_1_i_proof S (definable_boxPiece S) (definable_ehSix S hA)

theorem mem_ehBody {A : Set (Space 2)} {q : Space 6} :
    q ∈ ehBody A ↔
      (q 0 < q 4 ∧ q 4 < q 1 ∧ q 2 < q 5 ∧ q 5 < q 3) ∧
        ∀ (y : Space 1) (s : ℝ),
          q 0 < y 0 → y 0 < q 1 → q 2 < s → s < q 3 → snocPt y s ∉ A := by
  rw [ehBody, mem_inter_iff, mem_boxPiece, mem_ehSix]

theorem mem_ehBody_pair {A : Set (Space 2)} {z : Space 4} {p : Space 2} :
    pair z p ∈ ehBody A ↔
      (z 0 < p 0 ∧ p 0 < z 1 ∧ z 2 < p 1 ∧ p 1 < z 3) ∧
        ∀ (y : Space 1) (s : ℝ),
          z 0 < y 0 → y 0 < z 1 → z 2 < s → s < z 3 → snocPt y s ∉ A := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := pair_four_two z p
  rw [mem_ehBody, e1, e2, e3, e4, e5, e6]

/-- **The set of heights at which `A` is locally empty is definable.** -/
theorem definable_emptyHeightSet {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 2 (emptyHeightSet A) := by
  have h := definable_projFirst (S := S) (m := 4) (n := 2) (definable_ehBody S hA)
  have hset : {p : Space 2 | ∃ z : Space 4, pair z p ∈ ehBody A} = emptyHeightSet A := by
    ext p
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z 0, z 1, z 2, z 3, (mem_ehBody_pair (A := A)).mp hz |>.1 |>.1,
        (mem_ehBody_pair (A := A)).mp hz |>.1 |>.2.1,
        (mem_ehBody_pair (A := A)).mp hz |>.1 |>.2.2.1,
        (mem_ehBody_pair (A := A)).mp hz |>.1 |>.2.2.2,
        (mem_ehBody_pair (A := A)).mp hz |>.2⟩
    · rintro ⟨u1, u2, i1, i2, h1, h2, h3, h4, huniv⟩
      refine ⟨![u1, u2, i1, i2], (mem_ehBody_pair (A := A)).mpr ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩⟩
      · simpa using h1
      · simpa using h2
      · simpa using h3
      · simpa using h4
      · exact huniv
  rw [← hset]
  exact h

/-! ## 3. The normal-height locus -/

/-- **The set of normal heights of `A`.**  A height `p = (x,t)` is normal if `A` is locally empty
at `p` or `p` is a normal point of `A`.

This is lean-OMIN's `normalFiberPoint A x t`, in the "slab" form of their
`normalFiberPoint_iff`; the empty-box disjunct is the part that lets `t` be a height at which the
fibre is empty. -/
def normalHeightSet (A : Set (Space 2)) : Set (Space 2) := emptyHeightSet A ∪ normalSet A

/-- The height `t` is a **normal height at `x`** for `A`: `(x,t)` is a normal height. -/
def NormalHeight (A : Set (Space 2)) (x : Space 1) (t : ℝ) : Prop :=
  snocPt x t ∈ normalHeightSet A

theorem normalHeight_iff {A : Set (Space 2)} {x : Space 1} {t : ℝ} :
    NormalHeight A x t ↔ EmptyBox A (snocPt x t) ∨ Normal A (snocPt x t) := by
  rw [NormalHeight, normalHeightSet, mem_union, emptyHeightSet, normalSet, mem_ofPred_eq,
    mem_ofPred_eq]

/-- **Step 1 of the chain: the set of normal heights of a definable `A ⊆ ℝ²` is definable.**
(lean-OMIN's `definableNormalFiberPoints`, in the slab form of their `normalFiberPoint_iff`.) -/
theorem definable_normalHeightSet {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 2 (normalHeightSet A) :=
  S.definable_union 2 (definable_emptyHeightSet S hA) (definable_normalSet S hA)


/-! ## 4. Metric and continuity calculus on `Space 1` -/

/-- The distance on `Space 1` is the distance of the only coordinate. -/
theorem dist_spaceOne (y x : Space 1) : dist y x = |y 0 - x 0| := by
  rw [← sm_surjective y, ← sm_surjective x]
  show dist (fun _ : Fin 1 => y 0) (fun _ : Fin 1 => x 0) = |y 0 - x 0|
  rw [dist_pi_const, Real.dist_eq]

/-- An open subset of `Space 1` containing `x` contains a symmetric interval around `x`. -/
theorem exists_interval_subset_of_isOpen {U : Set (Space 1)} (hU : IsOpen U) {x : Space 1}
    (hx : x ∈ U) : ∃ d : ℝ, 0 < d ∧ ∀ y : Space 1, |y 0 - x 0| < d → y ∈ U := by
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp hU x hx
  exact ⟨d, hd, fun y hy => hball (by rwa [Metric.mem_ball, dist_spaceOne])⟩

/-- An open subset of `Space 1` containing `x` meets every interval around `x 0`. -/
theorem mem_of_abs_lt_of_isOpen {U : Set (Space 1)} (hU : IsOpen U) {x : Space 1} (hx : x ∈ U) :
    ∃ d : ℝ, 0 < d ∧ ∀ y : Space 1, |y 0 - x 0| < d → y ∈ U :=
  exists_interval_subset_of_isOpen hU hx

/-- The ε-δ form of `ContinuousOn` at a point of `Space 1`, in coordinates. -/
theorem continuousOn_delta {U : Set (Space 1)} {f : Space 1 → ℝ} (hf : ContinuousOn f U)
    {x : Space 1} (hx : x ∈ U) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y : Space 1, y ∈ U → |y 0 - x 0| < δ →
      |f y - f x| < ε := by
  intro ε hε
  have hc : ContinuousWithinAt f U x := hf x hx
  obtain ⟨δ, hδ, hb⟩ := Metric.continuousWithinAt_iff.mp hc ε hε
  refine ⟨δ, hδ, fun y hy hd => ?_⟩
  have h := hb hy (by rwa [dist_spaceOne])
  rwa [Real.dist_eq] at h

/-! ## 5. From a continuous section to normal heights (the three cases) -/

/-- **Graph case.**  If over an open `U ∋ x` the set `A` is the graph of a continuous function
`f` whose values stay in the vertical interval `(t - r, t + r)`, and `t = f x`, then `(x,t)` is a
normal point of `A` (in the sense of `Normal`, hence a normal height). -/
theorem normal_of_graph {A : Set (Space 2)} {U : Set (Space 1)} {f : Space 1 → ℝ} {t r : ℝ}
    (hU : IsOpen U) (hf : ContinuousOn f U) (hr : 0 < r)
    (hmap : ∀ y ∈ U, |f y - t| < r)
    (hgraph : ∀ y ∈ U, ∀ s : ℝ, |s - t| < r → (snocPt y s ∈ A ↔ s = f y))
    {x : Space 1} (hx : x ∈ U) (hval : t = f x) : Normal A (snocPt x t) := by
  obtain ⟨d, hd, hdU⟩ := exists_interval_subset_of_isOpen hU hx
  have hp : snocPt x t ∈ A :=
    (hgraph x hx t (by rw [sub_self, abs_zero]; exact hr)).mpr hval
  have hbox1 : (snocPt x t) 0 = x 0 := by simp [snocPt]
  have hbox2 : (snocPt x t) 1 = t := by simp [snocPt]
  refine ⟨hp, x 0 - d, x 0 + d, t - r, t + r, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hbox1]; linarith
  · rw [hbox1]; linarith
  · rw [hbox2]; linarith
  · rw [hbox2]; linarith
  · intro x' h1 h2
    have hx' : sm x' ∈ U := by
      refine hdU (sm x') ?_
      simp only [sm]
      rw [abs_lt]; constructor <;> linarith
    have hfx : |f (sm x') - t| < r := hmap (sm x') hx'
    refine ⟨f (sm x'), ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [abs_lt] at hfx; linarith [hfx.1]
    · rw [abs_lt] at hfx; linarith [hfx.2]
    · exact (hgraph (sm x') hx' (f (sm x')) hfx).mpr rfl
    · intro y hy
      have hyr : |y - t| < r := by
        rw [abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2.1]⟩
      exact (hgraph (sm x') hx' y hyr).mp hy.2.2
  · intro x0 h1 h2 y0 h3 h4 h5 ε hε
    have hx0 : sm x0 ∈ U := by
      refine hdU (sm x0) ?_
      simp only [sm]
      rw [abs_lt]; constructor <;> linarith
    have hy0 : y0 = f (sm x0) := by
      have hyr : |y0 - t| < r := by
        rw [abs_lt]; exact ⟨by linarith, by linarith⟩
      exact (hgraph (sm x0) hx0 y0 hyr).mp h5
    obtain ⟨δ, hδ, hδ'⟩ := continuousOn_delta hf hx0 ε hε
    refine ⟨min δ d, lt_min hδ hd, fun x' k1 k2 hxd y k3 k4 hmem => ?_⟩
    have hx' : sm x' ∈ U := by
      refine hdU (sm x') ?_
      simp only [sm]
      rw [abs_lt]
      have := lt_of_lt_of_le hxd (min_le_right δ d)
      constructor <;> linarith
    have hyr : |y - t| < r := by
      rw [abs_lt]; exact ⟨by linarith, by linarith⟩
    have hy : y = f (sm x') := (hgraph (sm x') hx' y hyr).mp hmem
    have hxd' : |x' - x0| < δ := lt_of_lt_of_le hxd (min_le_left δ d)
    rw [hy, hy0]
    exact hδ' (sm x') hx' (by simpa using hxd')

/-- **Empty case.**  If over an open `U ∋ x` the set `A` misses the vertical strip
`(t - r, t + r)`, then `(x,t)` has an empty box. -/
theorem emptyBox_of_empty {A : Set (Space 2)} {U : Set (Space 1)} {t r : ℝ}
    (hU : IsOpen U) (hr : 0 < r)
    (hempty : ∀ y ∈ U, ∀ s : ℝ, |s - t| < r → snocPt y s ∉ A)
    {x : Space 1} (hx : x ∈ U) : EmptyBox A (snocPt x t) := by
  obtain ⟨d, hd, hdU⟩ := exists_interval_subset_of_isOpen hU hx
  have hbox1 : (snocPt x t) 0 = x 0 := by simp [snocPt]
  have hbox2 : (snocPt x t) 1 = t := by simp [snocPt]
  refine ⟨x 0 - d, x 0 + d, t - r, t + r, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hbox1]; linarith
  · rw [hbox1]; linarith
  · rw [hbox2]; linarith
  · rw [hbox2]; linarith
  · intro y s h1 h2 h3 h4
    have hyU : sm (y 0) ∈ U := by
      refine hdU (sm (y 0)) ?_
      simp only [sm]
      rw [abs_lt]; constructor <;> linarith
    have hmain := hempty (sm (y 0)) hyU s (by rw [abs_lt]; constructor <;> linarith)
    simpa only [snocPt_sm] using hmain

/-- **Off-graph case.**  If over an open `U ∋ x` the set `A` is the graph of a continuous `f` and
`f x ≠ t`, then `(x,t)` has an empty box (shrinking to a strip where `f` is far from `t`). -/
theorem emptyBox_of_graph_ne {A : Set (Space 2)} {U : Set (Space 1)} {f : Space 1 → ℝ} {t r : ℝ}
    (hU : IsOpen U) (hf : ContinuousOn f U) (hr : 0 < r)
    (hgraph : ∀ y ∈ U, ∀ s : ℝ, |s - t| < r → (snocPt y s ∈ A ↔ s = f y))
    {x : Space 1} (hx : x ∈ U) (hne : f x ≠ t) : EmptyBox A (snocPt x t) := by
  have hpos : 0 < |f x - t| := by
    rw [abs_pos]
    exact sub_ne_zero.mpr hne
  obtain ⟨d, hd, hdU⟩ := exists_interval_subset_of_isOpen hU hx
  obtain ⟨δ, hδ, hδ'⟩ := continuousOn_delta hf hx (|f x - t| / 2) (by linarith)
  have hbox1 : (snocPt x t) 0 = x 0 := by simp [snocPt]
  have hbox2 : (snocPt x t) 1 = t := by simp [snocPt]
  refine ⟨x 0 - min d δ, x 0 + min d δ, t - min r (|f x - t| / 2),
    t + min r (|f x - t| / 2), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hbox1]; linarith [lt_min hd hδ]
  · rw [hbox1]; linarith [lt_min hd hδ]
  · rw [hbox2]; linarith [lt_min hr (by linarith : (0 : ℝ) < |f x - t| / 2)]
  · rw [hbox2]; linarith [lt_min hr (by linarith : (0 : ℝ) < |f x - t| / 2)]
  · intro y s h1 h2 h3 h4
    have hyd : |y 0 - x 0| < min d δ := by
      rw [abs_lt]; constructor <;> linarith
    have hyU : sm (y 0) ∈ U := by
      refine hdU (sm (y 0)) ?_
      simp only [sm]
      exact lt_of_lt_of_le hyd (min_le_left d δ)
    have hfar : |f (sm (y 0)) - f x| < |f x - t| / 2 :=
      hδ' (sm (y 0)) hyU (by simpa using lt_of_lt_of_le hyd (min_le_right d δ))
    have hsep : |f x - t| / 2 < |f (sm (y 0)) - t| := by
      have h1' : |f x - t| ≤ |f x - f (sm (y 0))| + |f (sm (y 0)) - t| := by
        have h := abs_add_le (f x - f (sm (y 0))) (f (sm (y 0)) - t)
        rwa [show f x - f (sm (y 0)) + (f (sm (y 0)) - t) = f x - t by ring] at h
      rw [abs_sub_comm (f (sm (y 0))) (f x)] at hfar
      linarith
    have hs : |s - t| < r := by
      rw [abs_lt]
      constructor <;> linarith [min_le_left r (|f x - t| / 2)]
    have hst : s ≠ f (sm (y 0)) := by
      intro hcon
      have hlt : |s - t| < |f x - t| / 2 := by
        rw [abs_lt]
        constructor <;> linarith [min_le_right r (|f x - t| / 2)]
      rw [hcon] at hlt
      linarith
    have hmain : snocPt (sm (y 0)) s ∉ A := fun hmem => hst ((hgraph (sm (y 0)) hyU s hs).mp hmem)
    simpa only [snocPt_sm] using hmain

/-! ## 6. The continuous-gap lemma (lean-OMIN's `normalFiberPoint_of_continuous_gap`)

This is the bridge from the analysis in `GoodFiberDensity.lean` to the normal-height notion: if on
an open set `U` the functions `β`, `lo`, `hi` are continuous, `lo < β < hi`, no fibre member other
than `β y` lies in `(lo y, hi y)`, and membership of `β y` in the fibre is independent of `y`, then
`β x` is a normal height at `x`. -/

theorem normalHeight_of_continuous_gap {A : Set (Space 2)} {U : Set (Space 1)}
    {β lo hi : Space 1 → ℝ} {x : Space 1}
    (hU : IsOpen U) (hx : x ∈ U) (hβ : ContinuousOn β U)
    (hlo : ContinuousOn lo U) (hhi : ContinuousOn hi U)
    (hgap : ∀ y ∈ U, lo y < β y ∧ β y < hi y ∧
      ∀ t : ℝ, snocPt y t ∈ A → t ≠ β y → t ≤ lo y ∨ hi y ≤ t)
    (htrace : ∀ y ∈ U, (snocPt y (β y) ∈ A ↔ snocPt x (β x) ∈ A)) :
    NormalHeight A x (β x) := by
  classical
  have hβlo : lo x < β x := (hgap x hx).1
  have hβhi : β x < hi x := (hgap x hx).2.1
  set r : ℝ := min (β x - lo x) (hi x - β x) / 2 with hrdef
  have hmin : 0 < min (β x - lo x) (hi x - β x) := lt_min (by linarith) (by linarith)
  have hr : 0 < r := by rw [hrdef]; linarith
  have hrleft : r < β x - lo x := by
    rw [hrdef]
    have h := min_le_left (β x - lo x) (hi x - β x)
    linarith
  have hrright : r < hi x - β x := by
    rw [hrdef]
    have h := min_le_right (β x - lo x) (hi x - β x)
    linarith
  set W : Set (Space 1) :=
    (U ∩ β ⁻¹' Metric.ball (β x) r) ∩
      ((U ∩ lo ⁻¹' Set.Iio (β x - r)) ∩ (U ∩ hi ⁻¹' Set.Ioi (β x + r))) with hWdef
  have hW : IsOpen W := by
    rw [hWdef]
    exact (hβ.isOpen_inter_preimage hU Metric.isOpen_ball).inter
      ((hlo.isOpen_inter_preimage hU isOpen_Iio).inter
        (hhi.isOpen_inter_preimage hU isOpen_Ioi))
  have hxW : x ∈ W := by
    refine ⟨⟨hx, ?_⟩, ⟨hx, by show lo x < β x - r; linarith⟩,
      ⟨hx, by show β x + r < hi x; linarith⟩⟩
    simpa using Metric.mem_ball_self (x := β x) (ε := r) hr
  have hWU : W ⊆ U := fun y hy => hy.1.1
  -- the gap: on `W` the only fibre member in the band is `β y`
  have hkey : ∀ y ∈ W, ∀ s : ℝ, |s - β x| < r → (snocPt y s ∈ A → s = β y) := by
    intro y hy s hs hmem
    by_contra hne
    have hylow : lo y < β x - r := hy.2.1.2
    have hyhigh : β x + r < hi y := hy.2.2.2
    rcases (hgap y (hWU hy)).2.2 s hmem hne with hle | hge
    · rw [abs_lt] at hs; linarith
    · rw [abs_lt] at hs; linarith
  by_cases hxA : snocPt x (β x) ∈ A
  · -- the fibre point is present at `x`: the graph alternative
    refine Or.inr (normal_of_graph hW (hβ.mono hWU) hr ?_ ?_ hxW rfl)
    · intro y hy
      have h := hy.1.2
      simpa only [mem_preimage, Metric.mem_ball, Real.dist_eq] using h
    · intro y hy s hs
      exact ⟨hkey y hy s hs, fun hcon => hcon ▸ (htrace y (hWU hy)).mpr hxA⟩
  · -- the fibre point is absent at `x`: the empty alternative
    refine Or.inl (emptyBox_of_empty hW hr ?_ hxW)
    intro y hy s hs hmem
    exact hxA ((htrace y (hWU hy)).mp (hkey y hy s hs hmem ▸ hmem))

/-! ## 7. Every height is normal at a good base point (their `normalFiberPoint_of_good`)

`Good A x` (from `Section3/GoodDense.lean`) says that over an open `U ∋ x` the fibre of `A` is the
range of finitely many pointwise-distinct continuous functions of the base variable.  At such a
point every real height is a normal height: a height outside the fibre has an empty box (the
sections stay away from it), a height `t j x` in the fibre has the graph of `t j`. -/

theorem normalHeight_of_good {A : Set (Space 2)} {k : ℕ} {t : Fin k → Space 1 → ℝ}
    {U : Set (Space 1)} (hU : IsOpen U) (hcont : ∀ i, ContinuousOn (t i) U)
    (hfib : ∀ y ∈ U, vfib A y = Set.range (fun i => t i y))
    (hinj : ∀ y ∈ U, Function.Injective (fun i => t i y))
    {x : Space 1} (hx : x ∈ U) (s : ℝ) : NormalHeight A x s := by
  classical
  rcases Nat.eq_zero_or_pos k with hk | hk
  · -- no sections: the fibre is empty on `U`
    subst hk
    refine Or.inl (emptyBox_of_empty (r := 1) hU one_pos ?_ hx)
    intro y hy u _ hmem
    have hmem' : u ∈ vfib A y := mem_vfib.mpr hmem
    rw [hfib y hy] at hmem'
    obtain ⟨i, -⟩ := hmem'
    exact i.elim0
  have hne0 : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  haveI : Nonempty (Fin k) := hne0
  by_cases hex : ∃ j : Fin k, t j x = s
  · obtain ⟨j, hj⟩ := hex
    set c : Fin k → ℝ := fun i => if i = j then 1 else |t i x - s| / 2 with hcdef
    have hcpos : ∀ i : Fin k, 0 < c i := by
      intro i
      by_cases hij : i = j
      · simp [c, hij]
      · have hne : t i x ≠ s := fun hcon => hij (hinj x hx (hcon.trans hj.symm))
        have h2 : 0 < |t i x - s| := abs_pos.mpr (sub_ne_zero.mpr hne)
        simp only [c, hij, ite_false]
        linarith
    set r : ℝ := (Finset.univ : Finset (Fin k)).inf' Finset.univ_nonempty c with hrdef
    have hrpos : 0 < r := hrdef ▸ Finset.lt_inf'_iff Finset.univ_nonempty |>.mpr (fun i _ => hcpos i)
    have hrle : ∀ i : Fin k, r ≤ c i := fun i => hrdef ▸ Finset.inf'_le c (Finset.mem_univ i)
    set V : Set (Space 1) := ⋂ i : Fin k, U ∩ (t i) ⁻¹' Metric.ball (t i x) r with hVdef
    have hV : IsOpen V := by
      rw [hVdef]
      exact isOpen_iInter_of_finite fun i => (hcont i).isOpen_inter_preimage hU Metric.isOpen_ball
    have hxV : x ∈ V := by
      refine mem_iInter.mpr fun i => ⟨hx, ?_⟩
      simpa using Metric.mem_ball_self (x := t i x) (ε := r) hrpos
    have hmemV {y : Space 1} (hy : y ∈ V) (i : Fin k) : |t i y - t i x| < r := by
      have h := (mem_iInter.mp hy i).2
      simpa only [mem_preimage, Metric.mem_ball, Real.dist_eq] using h
    have hVU : V ⊆ U := fun y hy => (mem_iInter.mp hy ⟨0, hk⟩).1
    refine Or.inr (normal_of_graph hV ((hcont j).mono hVU) hrpos ?_ ?_ hxV hj.symm)
    · intro y hy
      have hj' : |t j y - t j x| < r := hmemV hy j
      rwa [hj] at hj'
    · intro y hy u hu
      have hyU : y ∈ U := hVU hy
      constructor
      · intro hmem
        have hu' : u ∈ Set.range (fun i => t i y) := by
          rw [← hfib y hyU]; exact mem_vfib.mpr hmem
        obtain ⟨i, hi⟩ := hu'
        by_cases hij : i = j
        · rw [← hi, hij]
        · exfalso
          have hfar : |t i y - t i x| < r := hmemV hy i
          have hne : t i x ≠ s := fun hcon => hij (hinj x hx (hcon.trans hj.symm))
          have hpos : 0 < |t i x - s| := abs_pos.mpr (sub_ne_zero.mpr hne)
          have hge : r ≤ |t i x - s| / 2 := by simpa [c, hij] using hrle i
          have hsplit : |t i x - s| ≤ |t i x - t i y| + |t i y - s| := by
            have h := abs_add_le (t i x - t i y) (t i y - s)
            rwa [show t i x - t i y + (t i y - s) = t i x - s by ring] at h
          rw [abs_sub_comm] at hfar
          have hus : |u - s| = |t i y - s| := by rw [← hi]
          linarith
      · rintro rfl
        refine mem_vfib.mp ?_
        rw [hfib y hyU]
        exact Set.mem_range_self j
  · -- the height is outside the fibre at `x`: empty alternative
    have hne : ∀ i : Fin k, t i x ≠ s := fun i hi => hex ⟨i, hi⟩
    set c : Fin k → ℝ := fun i => |t i x - s| / 2 with hcdef
    have hcpos : ∀ i : Fin k, 0 < c i := by
      intro i
      have h2 : 0 < |t i x - s| := abs_pos.mpr (sub_ne_zero.mpr (hne i))
      simp only [c]
      linarith
    set r : ℝ := (Finset.univ : Finset (Fin k)).inf' Finset.univ_nonempty c with hrdef
    have hrpos : 0 < r := hrdef ▸ Finset.lt_inf'_iff Finset.univ_nonempty |>.mpr (fun i _ => hcpos i)
    have hrle : ∀ i : Fin k, r ≤ c i := fun i => hrdef ▸ Finset.inf'_le c (Finset.mem_univ i)
    set V : Set (Space 1) := ⋂ i : Fin k, U ∩ (t i) ⁻¹' Metric.ball (t i x) r with hVdef
    have hV : IsOpen V := by
      rw [hVdef]
      exact isOpen_iInter_of_finite fun i => (hcont i).isOpen_inter_preimage hU Metric.isOpen_ball
    have hxV : x ∈ V := by
      refine mem_iInter.mpr fun i => ⟨hx, ?_⟩
      simpa using Metric.mem_ball_self (x := t i x) (ε := r) hrpos
    have hmemV {y : Space 1} (hy : y ∈ V) (i : Fin k) : |t i y - t i x| < r := by
      have h := (mem_iInter.mp hy i).2
      simpa only [mem_preimage, Metric.mem_ball, Real.dist_eq] using h
    have hVU : V ⊆ U := fun y hy => (mem_iInter.mp hy ⟨0, hk⟩).1
    refine Or.inl (emptyBox_of_empty (r := r) hV hrpos ?_ hxV)
    intro y hy u hu hmem
    have hu' : u ∈ Set.range (fun i => t i y) := by
      rw [← hfib y (hVU hy)]; exact mem_vfib.mpr hmem
    obtain ⟨i, hi⟩ := hu'
    have hfar : |t i y - t i x| < r := hmemV hy i
    have hpos : 0 < |t i x - s| := abs_pos.mpr (sub_ne_zero.mpr (hne i))
    have hge : r ≤ |t i x - s| / 2 := by simpa [c] using hrle i
    have hsplit : |t i x - s| ≤ |t i x - t i y| + |t i y - s| := by
      have h := abs_add_le (t i x - t i y) (t i y - s)
      rwa [show t i x - t i y + (t i y - s) = t i x - s by ring] at h
    rw [abs_sub_comm] at hfar
    have hus : |u - s| = |t i y - s| := by rw [← hi]
    linarith

/-- **Every height is normal at a `Good` base point** (lean-OMIN's `normalFiberPoint_of_good`). -/
theorem normalHeight_of_goodSet {A : Set (Space 2)} {x : Space 1} (h : Good A x) (s : ℝ) :
    NormalHeight A x s := by
  obtain ⟨k, t, U, hU, hxU, hcont, hfib, hinj⟩ := h
  exact normalHeight_of_good hU hcont hfib hinj hxU s

/-- **All heights in a set `B` are normal at a `Good` base point.** -/
theorem forall_normalHeight_of_good {A : Set (Space 2)} {x : Space 1} {B : Set ℝ}
    (h : Good A x) : ∀ t ∈ B, NormalHeight A x t :=
  fun t _ => normalHeight_of_goodSet h t

/-! ## 8. The definable good-height locus (step 2 of the chain)

lean-OMIN's `goodFiberLocus A` is the set of base points `x` at which every height in the compact
set `[-1,1]` is normal; under the standing hypothesis that all fibres of `A` lie in `[-1,1]` this is
equivalent to their topological "good" notion, and it is definable because it is a bounded
universal quantification over a definable relation.

We state it for a general definable set `B` of heights, which is the form the induction over a
bounded height range needs. -/

/-- **The good height locus** of `A` relative to a definable set `B` of heights: the base points
at which every height in `B` is normal. -/
def goodHeightLocus (A : Set (Space 2)) (B : Set ℝ) : Set (Space 1) :=
  {x | ∀ t ∈ B, NormalHeight A x t}

theorem mem_goodHeightLocus {A : Set (Space 2)} {B : Set ℝ} {x : Space 1} :
    x ∈ goodHeightLocus A B ↔ ∀ t ∈ B, NormalHeight A x t := Iff.rfl

/-- **Step 2 of the chain: the good height locus is definable.**  (lean-OMIN's
`definableGoodFiberLocus`, with the compact height range abstracted to a definable `B`.) -/
theorem definable_goodHeightLocus {A : Set (Space 2)} (hA : S.Definable 2 A) {B : Set ℝ}
    (hB : S.Definable 1 {z : Space 1 | z 0 ∈ B}) : S.Definable 1 (goodHeightLocus A B) := by
  classical
  have hB2 : S.Definable 2 {p : Space 2 | p 1 ∈ B} := by
    have h := definable_coordMem S hB (1 : Fin 2)
    have hset : {x : Space 2 | (fun _ : Fin 1 => x 1) ∈ {z : Space 1 | z 0 ∈ B}}
        = {p : Space 2 | p 1 ∈ B} := by
      ext p
      simp only [mem_ofPred_eq]
    rwa [hset] at h
  have hgood : S.Definable 2 {p : Space 2 | p 1 ∈ B → p ∈ normalHeightSet A} := by
    have h := S.definable_union 2 (S.definable_compl 2 hB2)
      (definable_normalHeightSet S hA)
    have hset : ({p : Space 2 | p 1 ∈ B})ᶜ ∪ normalHeightSet A
        = {p : Space 2 | p 1 ∈ B → p ∈ normalHeightSet A} := by
      ext p
      simp only [mem_union, mem_compl_iff, mem_ofPred_eq]
      tauto
    rwa [hset] at h
  have h := definable_forallBlock S 1 hgood
  have hset : {x : Space 1 | ∀ z : Space 1, pair x z ∈
        {p : Space 2 | p 1 ∈ B → p ∈ normalHeightSet A}} = goodHeightLocus A B := by
    ext x
    simp only [mem_ofPred_eq, goodHeightLocus]
    constructor
    · intro h t ht
      have hz := h (sm t)
      rw [pair_eq_snocPt, sm_apply] at hz
      exact hz (by simpa [snocPt] using ht)
    · intro h z hmem
      have hz := h (z 0)
      rw [pair_eq_snocPt]
      exact hz (by simpa [snocPt] using hmem)
  rwa [hset] at h

/-- The paper's compact height range `[-1,1]` inside `Space 1`. -/
theorem definable_unitHeightRange :
    S.Definable 1 {z : Space 1 | z 0 ∈ Set.Icc (-1 : ℝ) 1} := by
  have h1 : S.Definable 1 {z : Space 1 | (-1 : ℝ) ≤ z 0} := by
    have h := S.definable_compl 1 (def_coord_lt_const S (0 : Fin 1) (-1))
    convert h using 2
    ext z
    simp
  have h2 : S.Definable 1 {z : Space 1 | z 0 ≤ (1 : ℝ)} := by
    have h := S.definable_compl 1 (def_coord_const_lt S (1 : ℝ) (0 : Fin 1))
    convert h using 2
    ext z
    simp
  have h := lemma_3_1_i_proof S h1 h2
  have hset : {z : Space 1 | (-1 : ℝ) ≤ z 0} ∩ {z : Space 1 | z 0 ≤ (1 : ℝ)}
      = {z : Space 1 | z 0 ∈ Set.Icc (-1 : ℝ) 1} := by
    ext z
    simp [Set.mem_Icc]
  rwa [hset] at h

/-- **The good height locus over the compact height range `[-1,1]` is definable.** -/
theorem definable_goodHeightLocus_unit {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 1 (goodHeightLocus A (Set.Icc (-1 : ℝ) 1)) :=
  definable_goodHeightLocus S hA (definable_unitHeightRange S)

/-- **`Good` points are in every good height locus** (the converse inclusion of the density step,
one half of the equivalence between `Good` and "all heights normal"). -/
theorem goodSet_subset_goodHeightLocus {A : Set (Space 2)} {B : Set ℝ} :
    {x : Space 1 | Good A x} ⊆ goodHeightLocus A B :=
  fun _ hx => forall_normalHeight_of_good hx

/-! ## 9. The normal-height locus is open (their `isOpen_normalFiberPoints`) -/

theorem snocPt_mk_self (p : Space 2) : snocPt (sm (p 0)) (p 1) = p := by
  rw [snocPt_eq_mk]
  exact mk_eta p

theorem mem_normalHeightSet_iff {A : Set (Space 2)} {p : Space 2} :
    p ∈ normalHeightSet A ↔ NormalHeight A (sm (p 0)) (p 1) := by
  rw [NormalHeight, snocPt_mk_self]

/-- The vertical line `t ↦ (x,t)` is continuous. -/
theorem continuous_snocPt_right (x : Space 1) : Continuous (fun t : ℝ => snocPt x t) := by
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact (continuous_const : Continuous fun _ : ℝ => x 0).congr (fun t => by simp [snocPt])
  · exact continuous_id.congr (fun t => by simp [snocPt])

/-- The open base interval of a normal box, as a subset of `Space 1`. -/
theorem isOpen_baseBox (u1 u2 : ℝ) : IsOpen {y : Space 1 | y 0 ∈ Set.Ioo u1 u2} :=
  isOpen_Ioo.preimage (continuous_apply 0)

theorem mk_mem_of_sheet {A : Set (Space 2)} {u1 u2 i1 i2 : ℝ}
    (huniq : ∀ x : ℝ, u1 < x → x < u2 → ∃! y : ℝ, i1 < y ∧ y < i2 ∧ mk x y ∈ A)
    {y : Space 1} (hy : y 0 ∈ Set.Ioo u1 u2) {s : ℝ} (hs1 : i1 < s) (hs2 : s < i2) :
    (mk (y 0) s ∈ A ↔ s = sheet huniq (y 0)) := by
  have hzbox : mk (y 0) s ∈ boxSet u1 u2 i1 i2 := ⟨hy.1, hy.2, hs1, hs2⟩
  constructor
  · intro hmem
    have hboth : mk (y 0) s ∈ A ∩ boxSet u1 u2 i1 i2 := ⟨hmem, hzbox⟩
    rw [normal_graph_eq huniq] at hboth
    simpa using hboth.2
  · intro hseq
    have hgr : mk (y 0) s ∈ {z : Space 2 | z 0 ∈ Set.Ioo u1 u2 ∧
        z 1 = sheet huniq (z 0)} := ⟨hy, by simpa using hseq⟩
    rw [← normal_graph_eq huniq] at hgr
    exact hgr.1

/-- **The set of normal heights is open** (lean-OMIN's `isOpen_normalFiberPoints`).

At a normal point `p` the box of `p` works: a point `q` of the box either lies on the sheet of `p`
(and is then a normal point of `A` in the same box) or off it (and then is itself a height with an
empty box, because the sheet is continuous and stays inside the box). -/
theorem isOpen_normalHeightSet (A : Set (Space 2)) : IsOpen (normalHeightSet A) := by
  rw [isOpen_iff_forall_mem_open]
  intro p hp
  rw [normalHeightSet, mem_union, normalSet, emptyHeightSet, mem_ofPred_eq,
    mem_ofPred_eq] at hp
  rcases hp with hp | hp
  · obtain ⟨u1, u2, i1, i2, h1, h2, h3, h4, hno⟩ := hp
    exact ⟨boxSet u1 u2 i1 i2, fun q hq =>
      Or.inl ⟨u1, u2, i1, i2, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2, hno⟩,
      isOpen_boxSet u1 u2 i1 i2, ⟨h1, h2, h3, h4⟩⟩
  · obtain ⟨-, u1, u2, i1, i2, h1, h2, h3, h4, huniq, hcont⟩ := hp
    refine ⟨boxSet u1 u2 i1 i2, fun q hq => ?_, isOpen_boxSet u1 u2 i1 i2,
      ⟨h1, h2, h3, h4⟩⟩
    by_cases hval : q 1 = sheet huniq (q 0)
    · -- on the sheet: a normal point of `A` in the same box
      have hqA : q ∈ A := by
        have hmem : q ∈ A ∩ boxSet u1 u2 i1 i2 := by
          rw [normal_graph_eq huniq]
          exact ⟨⟨hq.1, hq.2.1⟩, hval⟩
        exact hmem.1
      exact Or.inr (normal_of_mem_box huniq hcont hqA hq)
    · -- off the sheet: an empty box
      have hrpos : 0 < min (q 1 - i1) (i2 - q 1) :=
        lt_min (by linarith [hq.2.2.1]) (by linarith [hq.2.2.2])
      have hgraphcond : ∀ y ∈ {y : Space 1 | y 0 ∈ Set.Ioo u1 u2}, ∀ s : ℝ,
          |s - q 1| < min (q 1 - i1) (i2 - q 1) →
          (snocPt y s ∈ A ↔ s = (fun y : Space 1 => sheet huniq (y 0)) y) := by
        intro y hy s hs
        have hs1 : i1 < s := by
          have := min_le_left (q 1 - i1) (i2 - q 1)
          rw [abs_lt] at hs; linarith
        have hs2 : s < i2 := by
          have := min_le_right (q 1 - i1) (i2 - q 1)
          rw [abs_lt] at hs; linarith
        rw [snocPt_eq_mk]
        exact mk_mem_of_sheet huniq hy hs1 hs2
      have hres := emptyBox_of_graph_ne (A := A)
        (U := {y : Space 1 | y 0 ∈ Set.Ioo u1 u2})
        (f := fun y : Space 1 => sheet huniq (y 0)) (t := q 1)
        (r := min (q 1 - i1) (i2 - q 1))
        (isOpen_baseBox u1 u2)
        ((sheet_continuousOn huniq hcont).comp (continuous_apply 0).continuousOn
          (fun y hy => hy))
        hrpos hgraphcond (x := sm (q 0)) ⟨hq.1, hq.2.1⟩
        (fun hcon => hval hcon.symm)
      rw [snocPt_mk_self] at hres
      exact Or.inl hres

/-! ## 10. The least non-normal height `β` (their `NonnormalHeight.lean`) -/

/-- The **non-normal heights** of `A` restricted to the compact range `[-1,1]`: the heights
`(x,t)` with `t ∈ [-1,1]` at which `A` is not normal. -/
def nonnormalHeightSet (A : Set (Space 2)) : Set (Space 2) :=
  {p | p 1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p ∉ normalHeightSet A}

theorem definable_nonnormalHeightSet {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 2 (nonnormalHeightSet A) := by
  have h1 : S.Definable 2 {p : Space 2 | p 1 ∈ Set.Icc (-1 : ℝ) 1} := by
    have h := definable_coordMem S (definable_unitHeightRange S) (1 : Fin 2)
    have hset : {x : Space 2 | (fun _ : Fin 1 => x 1) ∈ {z : Space 1 | z 0 ∈ Set.Icc (-1 : ℝ) 1}}
        = {p : Space 2 | p 1 ∈ Set.Icc (-1 : ℝ) 1} := by
      ext p; simp only [mem_ofPred_eq]
    rwa [hset] at h
  have h := lemma_3_1_i_proof S h1 (S.definable_compl 2 (definable_normalHeightSet S hA))
  have hset : {p : Space 2 | p 1 ∈ Set.Icc (-1 : ℝ) 1} ∩ (normalHeightSet A)ᶜ
      = nonnormalHeightSet A := by
    ext p; simp [nonnormalHeightSet]
  rwa [hset] at h

theorem isClosed_nonnormalHeightSet (A : Set (Space 2)) : IsClosed (nonnormalHeightSet A) := by
  have h1 : IsClosed {p : Space 2 | p 1 ∈ Set.Icc (-1 : ℝ) 1} :=
    isClosed_Icc.preimage (continuous_apply (1 : Fin 2))
  have h2 : IsClosed (normalHeightSet A)ᶜ := (isOpen_normalHeightSet A).isClosed_compl
  have hset : {p : Space 2 | p 1 ∈ Set.Icc (-1 : ℝ) 1} ∩ (normalHeightSet A)ᶜ
      = nonnormalHeightSet A := by
    ext p; simp [nonnormalHeightSet]
  rw [← hset]
  exact h1.inter h2

/-- The set of non-normal heights over `x`, as a subset of `ℝ`. -/
theorem isClosed_level_nonnormal (A : Set (Space 2)) (x : Space 1) :
    IsClosed {t : ℝ | snocPt x t ∈ nonnormalHeightSet A} :=
  (isClosed_nonnormalHeightSet A).preimage (continuous_snocPt_right x)

theorem bddBelow_level_nonnormal (A : Set (Space 2)) (x : Space 1) :
    BddBelow {t : ℝ | snocPt x t ∈ nonnormalHeightSet A} := by
  refine ⟨-1, fun t ht => ?_⟩
  exact (ht : snocPt x t ∈ nonnormalHeightSet A).1.1

theorem isLeast_sInf_level_nonnormal (A : Set (Space 2)) (x : Space 1)
    (hne : ({t : ℝ | snocPt x t ∈ nonnormalHeightSet A}).Nonempty) :
    IsLeast {t : ℝ | snocPt x t ∈ nonnormalHeightSet A}
      (sInf {t : ℝ | snocPt x t ∈ nonnormalHeightSet A}) := by
  have hcl := isClosed_level_nonnormal A x
  have hbdd := bddBelow_level_nonnormal A x
  refine ⟨?_, fun u hu => csInf_le hbdd hu⟩
  have := hcl.csInf_mem hne hbdd
  exact this

/-! ## 11. Definability of the graphs and of `β` -/

/-- The coordinates of `pair p z` for `p : Space 2` and `z : Space 1`. -/
theorem pair_two_one (p : Space 2) (z : Space 1) :
    (pair p z) 0 = p 0 ∧ (pair p z) 1 = p 1 ∧ (pair p z) 2 = z 0 := by
  refine ⟨?_, ?_, ?_⟩
  · show Fin.append p z (0 : Fin 3) = p 0
    rw [show (0 : Fin 3) = Fin.castAdd 1 (0 : Fin 2) from rfl, Fin.append_left]
  · show Fin.append p z (1 : Fin 3) = p 1
    rw [show (1 : Fin 3) = Fin.castAdd 1 (1 : Fin 2) from rfl, Fin.append_left]
  · show Fin.append p z (2 : Fin 3) = z 0
    rw [show (2 : Fin 3) = Fin.natAdd 2 (0 : Fin 1) from rfl, Fin.append_right]

/-- `init p` is `sm (p 0)`. -/
theorem init_eq_sm (p : Space 2) : init p = sm (p 0) := by
  funext i
  fin_cases i
  rfl

/-- `snocPt (init p) u` is `mk (p 0) u`. -/
theorem snocPt_init_eq_mk (p : Space 2) (u : ℝ) : snocPt (init p) u = mk (p 0) u := by
  rw [init_eq_sm]
  exact snocPt_eq_mk (sm (p 0)) u

/-- `{p : Space 2 | ∃ u < p 1, (p 0, u) is a non-normal height}` is definable. -/
theorem definable_nonnormal_below {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 2 {p : Space 2 | ∃ u : ℝ,
      snocPt (init p) u ∈ nonnormalHeightSet A ∧ u < p 1} := by
  have hmm : S.Definable 2 (nonnormalHeightSet A) := definable_nonnormalHeightSet S hA
  have hbody : S.Definable 3 {q : Space 3 | mk (q 0) (q 2) ∈ nonnormalHeightSet A ∧ q 2 < q 1} :=
    lemma_3_1_i_proof S (definable_mk_mem S hmm (0 : Fin 3) (2 : Fin 3))
      (def_coord_lt S (2 : Fin 3) (1 : Fin 3))
  have h := definable_projLast S 1 hbody
  have hset : {p : Space 2 | ∃ z : Space 1, pair p z ∈
        {q : Space 3 | mk (q 0) (q 2) ∈ nonnormalHeightSet A ∧ q 2 < q 1}}
      = {p : Space 2 | ∃ u : ℝ, snocPt (init p) u ∈ nonnormalHeightSet A ∧ u < p 1} := by
    ext p
    constructor
    · rintro ⟨z, hz1, hz2⟩
      obtain ⟨e0, e1, e2⟩ := pair_two_one p z
      simp only [e0, e1, e2] at hz1 hz2
      exact ⟨z 0, by rwa [snocPt_init_eq_mk], hz2⟩
    · rintro ⟨u, hu1, hu2⟩
      refine ⟨sm u, ?_, ?_⟩
      · obtain ⟨e0, e1, e2⟩ := pair_two_one p (sm u)
        simp only [e0, e2]
        rw [snocPt_init_eq_mk] at hu1
        simpa [sm] using hu1
      · obtain ⟨e0, e1, e2⟩ := pair_two_one p (sm u)
        simp only [e1, e2]
        simpa [sm] using hu2
  rwa [hset] at h

/-- The base points at which there is no non-normal height in `[-1,1]`. -/
theorem definable_no_nonnormal {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 1 {x : Space 1 | ∀ t : ℝ, snocPt x t ∉ nonnormalHeightSet A} := by
  have hmm : S.Definable 2 (nonnormalHeightSet A) := definable_nonnormalHeightSet S hA
  have h := S.definable_compl 1 (definable_projLast S 1 hmm)
  have hset : ({x : Space 1 | ∃ u : Space 1, pair x u ∈ nonnormalHeightSet A})ᶜ
      = {x : Space 1 | ∀ t : ℝ, snocPt x t ∉ nonnormalHeightSet A} := by
    ext x
    simp only [mem_compl_iff, mem_ofPred_eq]
    constructor
    · intro h t ht
      exact h ⟨sm t, by rwa [pair_eq_snocPt]⟩
    · rintro h ⟨u, hu⟩
      exact h (u 0) (by rwa [pair_eq_snocPt] at hu)
  rwa [hset] at h

/-! ## 12. `β`, the least non-normal height -/

/-- The base points at which there is no non-normal height at all. -/
def nonnormalFree (A : Set (Space 2)) : Set (Space 1) :=
  {x | ∀ t : ℝ, snocPt x t ∉ nonnormalHeightSet A}

theorem definable_nonnormalFree {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 1 (nonnormalFree A) :=
  definable_no_nonnormal S hA

theorem snocPt_init_last_two (p : Space 2) : snocPt (init p) (p 1) = p := by
  rw [init_eq_sm]
  exact snocPt_mk_self p

/-- **lean-OMIN's `definableNonnormalHeight`.**  There is a definable function `β : ℝ → ℝ`
whose graph is definable and whose value at a base point `x` with a non-normal height in
`[-1,1]` is the least such height. -/
theorem exists_definable_nonnormal_height {A : Set (Space 2)} (hA : S.Definable 2 A) :
    ∃ β : ℝ → ℝ, S.Definable 2 (graphF β) ∧
      ∀ x : ℝ, (∃ t : ℝ, snocPt (sm x) t ∈ nonnormalHeightSet A) →
        β x ∈ Set.Icc (-1 : ℝ) 1 ∧ ¬ NormalHeight A (sm x) (β x) := by
  classical
  set Sx : ℝ → Set ℝ := fun x => {t : ℝ | snocPt (sm x) t ∈ nonnormalHeightSet A} with hSxdef
  set β : ℝ → ℝ := fun x => if (Sx x).Nonempty then sInf (Sx x) else 0 with hβdef
  -- the two pieces of the graph
  set G1 : Set (Space 2) := nonnormalHeightSet A ∩
    {p : Space 2 | ¬ ∃ u : ℝ, snocPt (init p) u ∈ nonnormalHeightSet A ∧ u < p 1}
    with hG1def
  set G2 : Set (Space 2) := {p : Space 2 | p 1 = 0} ∩
    {p : Space 2 | (fun _ : Fin 1 => p 0) ∈ nonnormalFree A} with hG2def
  have hG1 : S.Definable 2 G1 :=
    lemma_3_1_i_proof S (definable_nonnormalHeightSet S hA)
      (S.definable_compl 2 (definable_nonnormal_below S hA))
  have hzero : S.Definable 2 {p : Space 2 | p 1 = 0} := by
    have h1 : S.Definable 2 {p : Space 2 | ¬ ((0 : ℝ) < p 1)} :=
      S.definable_compl 2 (def_coord_const_lt S (0 : ℝ) (1 : Fin 2))
    have h2 : S.Definable 2 {p : Space 2 | ¬ (p 1 < (0 : ℝ))} :=
      S.definable_compl 2 (def_coord_lt_const S (1 : Fin 2) (0 : ℝ))
    have h := lemma_3_1_i_proof S h1 h2
    have hset : {p : Space 2 | ¬ ((0 : ℝ) < p 1)} ∩ {p : Space 2 | ¬ (p 1 < (0 : ℝ))}
        = {p : Space 2 | p 1 = 0} := by
      ext p
      simp only [mem_inter_iff, mem_ofPred_eq, not_lt]
      constructor
      · rintro ⟨ha, hb⟩; linarith
      · intro ha; exact ⟨by linarith, by linarith⟩
    rwa [hset] at h
  have hG2 : S.Definable 2 G2 :=
    lemma_3_1_i_proof S hzero (definable_coordMem S (definable_nonnormalFree S hA) (0 : Fin 2))
  refine ⟨β, ?_, ?_⟩
  · -- the graph of `β` is `G1 ∪ G2`
    have hset : graphF β = G1 ∪ G2 := by
      ext p
      have hself : snocPt (init p) (p 1) = p := snocPt_init_last_two p
      have hinit : init p = sm (p 0) := init_eq_sm p
      constructor
      · intro hp
        rw [graphF, mem_ofPred_eq] at hp
        by_cases hne : (Sx (p 0)).Nonempty
        · have hval : β (p 0) = sInf (Sx (p 0)) := by rw [hβdef]; exact dif_pos hne
          have hleast := isLeast_sInf_level_nonnormal A (sm (p 0)) hne
          have hpv : p 1 = sInf (Sx (p 0)) := by rw [hp, hval]
          have hmem : p 1 ∈ Sx (p 0) := by
            rw [hpv]
            exact hleast.1
          have hN : p ∈ nonnormalHeightSet A := by
            have h2 : snocPt (sm (p 0)) (p 1) ∈ nonnormalHeightSet A := hmem
            rwa [← hinit, hself] at h2
          refine Or.inl ⟨hN, ?_⟩
          rintro ⟨u, hu, hlt⟩
          have hu' : u ∈ Sx (p 0) := by rwa [hinit] at hu
          have hle := hleast.2 hu'
          rw [hpv] at hlt
          exact absurd hle (not_le.mpr hlt)
        · have hval : β (p 0) = 0 := by rw [hβdef]; exact dif_neg hne
          have hempty : Sx (p 0) = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
          have hfree : sm (p 0) ∈ nonnormalFree A := by
            rw [nonnormalFree, mem_ofPred_eq]
            intro t ht
            have : t ∈ Sx (p 0) := ht
            rw [hempty] at this
            exact this
          refine Or.inr ⟨?_, ?_⟩
          · show p 1 = 0
            rw [hp, hval]
          · show (fun _ : Fin 1 => p 0) ∈ nonnormalFree A
            exact hfree
      · rintro (⟨hN, hmin⟩ | ⟨hz, hfree⟩)
        · -- `p` is the least non-normal height over `p 0`
          have hmem : p 1 ∈ Sx (p 0) := by
            have h2 : snocPt (init p) (p 1) ∈ nonnormalHeightSet A := by
              rw [hself]; exact hN
            rwa [hinit] at h2
          have hne : (Sx (p 0)).Nonempty := ⟨p 1, hmem⟩
          have hval : β (p 0) = sInf (Sx (p 0)) := by rw [hβdef]; exact dif_pos hne
          have hle : sInf (Sx (p 0)) = p 1 := by
            refine le_antisymm ?_ ?_
            · exact csInf_le (bddBelow_level_nonnormal A (sm (p 0))) hmem
            · refine le_csInf hne fun u hu => ?_
              exact le_of_not_gt fun hlt => hmin ⟨u, by rwa [hinit], hlt⟩
          rw [graphF, mem_ofPred_eq, ← hle, ← hval]
        · -- there is no non-normal height, so `β = 0`
          have hfree' : ∀ t : ℝ, snocPt (sm (p 0)) t ∉ nonnormalHeightSet A := hfree
          have hempty : Sx (p 0) = ∅ := by
            rw [← Set.not_nonempty_iff_eq_empty]
            rintro ⟨t, ht⟩
            exact hfree' t ht
          have hval : β (p 0) = 0 := by
            rw [hβdef]
            exact dif_neg (by rw [hempty]; exact Set.not_nonempty_empty)
          rw [graphF, mem_ofPred_eq, hval, hz]
    rw [hset]
    exact S.definable_union 2 hG1 hG2
  · -- the value at a base point with a non-normal height
    intro x hne
    have hval : β x = sInf (Sx x) := by rw [hβdef]; exact dif_pos hne
    have hleast := isLeast_sInf_level_nonnormal A (sm x) hne
    have hmem : snocPt (sm x) (β x) ∈ nonnormalHeightSet A := by
      rw [hval]; exact hleast.1
    exact ⟨hmem.1, hmem.2⟩

/-! ## 13. Coste's open-subset continuity on `Space 1` (their `OpenSubsetContinuity`)

The density crux of `GoodFiberDensity.lean` iterates lean-OMIN's `OpenSubsetContinuity` four times
(once each for `β`, `lo`, `hi` and the fibre indicator `χ`).  Their proof derives it from piecewise
continuity on a cylindrical cell decomposition.  In our tree that engine is
`Section3/Theorem36Induction.exists_cut_continuousOn` / `piecewise_continuous_one`, and the
derivation is the following three lemmas. -/

/-- An open subset of `Space 1` containing `x` contains a nondegenerate interval around `x`. -/
theorem exists_open_interval_subset {A : Set (Space 1)} (hA : IsOpen A) {x : Space 1}
    (hx : x ∈ A) : ∃ u v : ℝ, u < x 0 ∧ x 0 < v ∧ ∀ y : Space 1, u < y 0 → y 0 < v → y ∈ A := by
  obtain ⟨d, hd, hdU⟩ := exists_interval_subset_of_isOpen hA hx
  refine ⟨x 0 - d, x 0 + d, by linarith, by linarith, fun y h1 h2 => ?_⟩
  refine hdU y ?_
  rw [abs_lt]; constructor <;> linarith

/-- **Coste's open-subset continuity** (lean-OMIN's `OMinStructure.OpenSubsetContinuity`, `m = 1`):
a definable `f : ℝ → ℝ` which is piecewise continuous is continuous on some nonempty open
definable subset of any nonempty open definable `A`. -/
theorem exists_open_subset_continuousOn (S : OMinStructure) {f : Space 1 → ℝ}
    {A : Set (Space 1)} (hA : S.Definable 1 A) (hf : S.Definable 2 (graphOn f))
    (hAo : IsOpen A) (hne : A.Nonempty) :
    ∃ V : Set (Space 1), V ⊆ A ∧ S.Definable 1 V ∧ IsOpen V ∧ V.Nonempty ∧ ContinuousOn f V := by
  classical
  obtain ⟨x, hx⟩ := hne
  obtain ⟨u, v, hux, hxv, hsub⟩ := exists_open_interval_subset hAo hx
  obtain ⟨k, a, ha, hbd, hcont⟩ := exists_cut_continuousOn S hA hf
  -- a point of the interval avoiding the finitely many cut points
  have hfin : (Set.range a).Finite := Set.finite_range a
  obtain ⟨t, htI, htnotin⟩ := (Set.Ioo_infinite (hux.trans hxv)).sdiff hfin |>.nonempty
  have hyA : sm t ∈ A := hsub (sm t) (by simpa using htI.1) (by simpa using htI.2)
  obtain ⟨C, hC, hyC⟩ := cellsOfCut_cover (a := a) ha (sm t)
  rcases mem_cellsOfCut.mp hC with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · refine ⟨cutIvl a i, ?_, ?_, isOpen_cutIvl a i, ⟨sm t, hyC⟩, hcont _ (mem_cellsOfCut.mpr (Or.inl ⟨i, rfl⟩))⟩
    · -- the cell lies inside `A`
      rcases partitions_cellsOfCut ha hbd (C := cutIvl a i)
        (mem_cellsOfCut.mpr (Or.inl ⟨i, rfl⟩)) with hsub' | hdis
      · exact hsub'
      · exact absurd hyA (Set.disjoint_left.mp hdis hyC)
    · exact IsCell.definable S (isCell_cutIvl S ha i)
  · -- a cut point: impossible, `t` avoids the cut set
    exfalso
    have hmem : (sm t) 0 = a i := by simpa [cutPt] using hyC
    exact htnotin ⟨i, by simpa using hmem.symm⟩

end Part_m2_HeightNormal

/-! ## Part 2: .ultramath/smxd4hr63/m7/NormalBridge.lean -/

section Part_m7_NormalBridge

variable {S : OMinStructure}

/-! ## 1. Normal heights -/

/-- **A height `t` is normal for `A` at the base point `x`** if some box around `(x,t)` meets
`A` either in nothing or in the graph of a single continuous function of the base coordinate.
This is the reference's `normalFiberPoint A x t` (`Chapter2/NormalFibers.lean`), transcribed to
our interface: `snocPt y s` is their `Fin.append y (scalarToRn1 s)`, and `|s - t| < r` is their
`Metric.ball t r`. -/
def NormalAt (A : Set (Space 2)) (x : Space 1) (t : ℝ) : Prop :=
  ∃ (U : Set (Space 1)) (r : ℝ), IsOpen U ∧ x ∈ U ∧ 0 < r ∧
    ((∀ y ∈ U, ∀ s : ℝ, |s - t| < r → snocPt y s ∉ A) ∨
      ∃ f : Space 1 → ℝ, ContinuousOn f U ∧ (∀ y ∈ U, |f y - t| < r) ∧
        ∀ y ∈ U, ∀ s : ℝ, |s - t| < r → (snocPt y s ∈ A ↔ s = f y))

/-- The set of `(x,t)` such that `t` is a normal height of `A` at `x`, as a subset of `Space 2`. -/
def normalHeights (A : Set (Space 2)) : Set (Space 2) :=
  {p | NormalAt A (init p) (lastCoord p)}

theorem mem_normalHeights {A : Set (Space 2)} {p : Space 2} :
    p ∈ normalHeights A ↔ NormalAt A (init p) (lastCoord p) := Iff.rfl

/-- **An empty slab at a non-fibre normal height.**  If `t` is normal at `x` and `(x,t) ∉ A`,
then below every height near `t` the family is empty over a neighbourhood of `x`.
(The reference's private `exists_empty_slab_of_normal`.) -/
theorem exists_empty_slab_of_normal {A : Set (Space 2)} {x : Space 1} {t : ℝ}
    (h : NormalAt A x t) (ht : t ∉ vfib A x) :
    ∃ (V : Set (Space 1)) (ρ : ℝ), IsOpen V ∧ x ∈ V ∧ 0 < ρ ∧
      ∀ y ∈ V, ∀ s : ℝ, |s - t| < ρ → snocPt y s ∉ A := by
  obtain ⟨U, r, hUo, hxU, hr, hempty | ⟨f, hcont, hfmap, hgraph⟩⟩ := h
  · exact ⟨U, r, hUo, hxU, hr, hempty⟩
  -- the graph case: the graph avoids the height `t` at `x`
  have hfx : f x ≠ t := by
    intro heq
    apply ht
    rw [mem_vfib]
    exact (hgraph x hxU t (by simpa using hr)).mpr heq.symm
  have hpos : 0 < |f x - t| := abs_sub_pos.mpr hfx
  set c : ℝ := |f x - t| / 2 with hc
  have hcpos : 0 < c := by rw [hc]; linarith
  set V : Set (Space 1) := U ∩ {y : Space 1 | |f y - f x| < c} with hV
  have hVo : IsOpen V := by
    have hopen : IsOpen (Set.Ioo (f x - c) (f x + c)) := isOpen_Ioo
    have hpre := hcont.isOpen_inter_preimage hUo hopen
    have hset : U ∩ f ⁻¹' Set.Ioo (f x - c) (f x + c) = V := by
      rw [hV]
      ext y
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, Set.mem_Ioo]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, by rw [abs_lt]; constructor <;> linarith⟩
      · rintro ⟨h1, h2⟩
        rw [abs_lt] at h2
        exact ⟨h1, by linarith [h2.1], by linarith [h2.2]⟩
    rw [hset] at hpre
    exact hpre
  refine ⟨V, min r c, hVo, ⟨hxU, by simpa using hcpos⟩, lt_min hr hcpos, ?_⟩
  rintro y ⟨hyU, hyf⟩ s hs hmem
  have hs' : |s - t| < r := lt_of_lt_of_le hs (min_le_left _ _)
  have hsf : s = f y := (hgraph y hyU s hs').mp hmem
  have h2 : |s - t| < c := lt_of_lt_of_le hs (min_le_right _ _)
  rw [hsf] at h2
  have h3 : |f y - f x| < c := hyf
  have h4 : |f x - t| ≤ |f x - f y| + |f y - t| := by
    have h5 := abs_add_le (f x - f y) (f y - t)
    rwa [show f x - f y + (f y - t) = f x - t from by ring] at h5
  have h6 : |f x - f y| = |f y - f x| := abs_sub_comm _ _
  rw [hc] at h2 h3
  linarith

/-! ## 2. A finite-intersection tool for `∀ᶠ` -/

/-- A finite conjunction of `∀ᶠ` statements. -/
theorem eventually_finset_all {ι : Type*} {α : Type*} {l : Filter α} {T : Finset ι}
    {p : α → ι → Prop} (h : ∀ i ∈ T, ∀ᶠ x in l, p x i) :
    ∀ᶠ x in l, ∀ i ∈ T, p x i := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : ∀ᶠ x in l, p x a := h a (Finset.mem_insert_self a s)
    have h2 : ∀ᶠ x in l, ∀ i ∈ s, p x i :=
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    filter_upwards [h1, h2] with x hx1 hx2
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact hx1
    · exact hx2 i hi'

/-! ## 3. Normality at every height of a compact window gives a locally constant count -/

/-- **The compactness bridge.**  Let `A ⊆ ℝ²` be definable with finite fibres, all of whose
heights lie in `[-1,1]`.  If every height `t ∈ [-1,1]` is normal at the base point `x`, then the
fibre cardinality of `A` is locally constant at `x`.

This is the reference's `OMinStructure.exists_local_fiberGraphs_of_normal` together with
`mem_goodFiberLocus_of_normal` (`Chapter2/NormalFibers.lean`), in the form that
`Section3/GoodDense.lean`'s `u1_of_dense_definable_locConst` consumes: finitely many graph slabs
through the fibre of `x`, and empty slabs on the compact remainder of `[-1,1]`. -/
theorem eventually_ncard_eq_of_normal {A : Set (Space 2)} (hA : S.Definable 2 A) {x : Space 1}
    (hfin : ∀ y : Space 1, (vfib A y).Finite)
    (hbounded : ∀ p ∈ A, lastCoord p ∈ Set.Icc (-1 : ℝ) 1)
    (hnorm : ∀ t ∈ Set.Icc (-1 : ℝ) 1, NormalAt A x t) :
    ∀ᶠ y in 𝓝 x, (vfib A y).ncard = (vfib A x).ncard := by
  classical
  have hfinx : (vfib A x).Finite := hfin x
  set m : ℕ := (vfib A x).ncard with hm
  -- the fibre of `x`, enumerated increasingly
  set t : Fin m → ℝ := fun j => levelFun S hA m j x with htdef
  have hspec := enumFun_spec S hA m hfinx hm.symm
  have hstrict : StrictMono t := hspec.1
  have hrange : Set.range t = vfib A x := hspec.2
  have htmem : ∀ j : Fin m, t j ∈ vfib A x := fun j => by
    rw [← hrange]
    exact Set.mem_range_self j
  have htIcc : ∀ j : Fin m, t j ∈ Set.Icc (-1 : ℝ) 1 := fun j =>
    hbounded (snocPt x (t j)) (mem_vfib.mp (htmem j))
  -- graph data at every height of the fibre
  have hex : ∀ j : Fin m, ∃ (U : Set (Space 1)) (r : ℝ) (g : Space 1 → ℝ),
      IsOpen U ∧ x ∈ U ∧ 0 < r ∧ ContinuousOn g U ∧ (∀ y ∈ U, |g y - t j| < r) ∧
        g x = t j ∧ ∀ y ∈ U, ∀ s : ℝ, |s - t j| < r → (snocPt y s ∈ A ↔ s = g y) := by
    intro j
    rcases hnorm (t j) (htIcc j) with ⟨U, r, hUo, hxU, hr, hempty | hgraph⟩
    · exfalso
      exact hempty x hxU (t j) (by simpa using hr) (mem_vfib.mp (htmem j))
    · obtain ⟨g, hcont, hgmap, hggraph⟩ := hgraph
      have hgx : g x = t j :=
        ((hggraph x hxU (t j) (by simpa using hr)).mp (mem_vfib.mp (htmem j))).symm
      exact ⟨U, r, g, hUo, hxU, hr, hcont, hgmap, hgx, hggraph⟩
  choose U r g hUo hxU hr hcont hgmap hgx hggraph using hex
  -- eventually the boxes and their closeness bounds hold
  have h_ev_U : ∀ᶠ y in 𝓝 x, ∀ j : Fin m, y ∈ U j :=
    Filter.eventually_all.mpr (fun j => (hUo j).mem_nhds (hxU j))
  have close_ev : ∀ (j : Fin m) (δ : ℝ), 0 < δ → ∀ᶠ y in 𝓝 x, |g j y - t j| < δ := by
    intro j δ hδ
    have hcontAt : ContinuousAt (g j) x := (hcont j).continuousAt ((hUo j).mem_nhds (hxU j))
    have hmem : Set.Ioo (t j - δ) (t j + δ) ∈ 𝓝 (g j x) := by
      rw [hgx j]
      exact isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    filter_upwards [hcontAt.eventually hmem] with y hy
    rw [abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have h_ev_close : ∀ᶠ y in 𝓝 x, ∀ j : Fin m, |g j y - t j| < r j :=
    Filter.eventually_all.mpr (fun j => close_ev j (r j) (hr j))
  have h_ev_distinct : ∀ᶠ y in 𝓝 x, ∀ p : Fin m × Fin m, p.1 ≠ p.2 → g p.1 y ≠ g p.2 y := by
    rw [Filter.eventually_all]
    rintro ⟨j, j'⟩
    by_cases hjj : j = j'
    · filter_upwards with y
      simp [hjj]
    · have htne : t j ≠ t j' := fun h => hjj (hstrict.injective h)
      have hδpos : 0 < |t j - t j'| / 4 :=
        div_pos (abs_sub_pos.mpr htne) (by norm_num)
      filter_upwards [close_ev j (|t j - t j'| / 4) hδpos,
        close_ev j' (|t j - t j'| / 4) hδpos] with y h1 h2 hne heq
      apply hne
      have h3 : |t j - t j'| ≤ |t j - g j y| + |g j y - t j'| := by
        have h4 := abs_add_le (t j - g j y) (g j y - t j')
        rwa [show t j - g j y + (g j y - t j') = t j - t j' from by ring] at h4
      rw [abs_sub_comm (g j y) (t j)] at h1
      rw [← heq] at h2
      have h5 : |g j y - t j'| ≤ |g j y - t j| + |t j - t j'| := by
        have h4 := abs_add_le (g j y - t j) (t j - t j')
        rwa [show g j y - t j + (t j - t j') = g j y - t j' from by ring] at h4
      linarith
  -- the compact remainder of the height window
  set C : Set ℝ := Set.Icc (-1 : ℝ) 1 \ ⋃ j : Fin m, Set.Ioo (t j - r j) (t j + r j) with hCdef
  have hCcompact : IsCompact C := isCompact_Icc.diff (isOpen_iUnion fun j => isOpen_Ioo)
  have hCmem : ∀ s ∈ C, s ∈ Set.Icc (-1 : ℝ) 1 := fun s hs => (hCdef ▸ hs).1
  have hCnotfib : ∀ s ∈ C, s ∉ vfib A x := by
    intro s hs hmem
    have hsr : s ∈ Set.range t := by rw [hrange]; exact hmem
    obtain ⟨j, hj⟩ := hsr
    have hout : s ∉ ⋃ j : Fin m, Set.Ioo (t j - r j) (t j + r j) := (hCdef ▸ hs).2
    apply hout
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    rw [← hj]
    exact Set.mem_Ioo.mpr ⟨by linarith [hr j], by linarith [hr j]⟩
  -- empty slabs on the compact remainder
  have hex2 : ∀ s : C, ∃ (V : Set (Space 1)) (ρ : ℝ), IsOpen V ∧ x ∈ V ∧ 0 < ρ ∧
      ∀ y ∈ V, ∀ u : ℝ, |u - (s : ℝ)| < ρ → snocPt y u ∉ A :=
    fun s => exists_empty_slab_of_normal (hnorm (s : ℝ) (hCmem (s : ℝ) s.2))
      (hCnotfib (s : ℝ) s.2)
  choose Vv ρ hVo hxV hρpos hEmpty using hex2
  have hcover : C ⊆ ⋃ s : C, Set.Ioo ((s : ℝ) - ρ s) ((s : ℝ) + ρ s) := by
    intro s hs
    refine Set.mem_iUnion.mpr ⟨⟨s, hs⟩, ?_⟩
    exact Set.mem_Ioo.mpr ⟨by linarith [hρpos ⟨s, hs⟩], by linarith [hρpos ⟨s, hs⟩]⟩
  obtain ⟨T, hT⟩ := hCcompact.elim_finite_subcover
    (fun s : C => Set.Ioo ((s : ℝ) - ρ s) ((s : ℝ) + ρ s)) (fun _ => isOpen_Ioo) hcover
  have h_ev_empty : ∀ᶠ y in 𝓝 x, ∀ s ∈ T, ∀ u : ℝ, |u - (s : ℝ)| < ρ s → snocPt y u ∉ A :=
    eventually_finset_all (fun s _ =>
      Filter.mem_of_superset ((hVo s).mem_nhds (hxV s)) (fun y hy => hEmpty s y hy))
  -- the conclusion
  filter_upwards [h_ev_U, h_ev_close, h_ev_distinct, h_ev_empty] with y hyU hyclose hydist hyempty
  have hsub : vfib A y ⊆ Set.range (fun j : Fin m => g j y) := by
    intro s hs
    have hsI : s ∈ Set.Icc (-1 : ℝ) 1 := by
      have h := hbounded (snocPt y s) (mem_vfib.mp hs)
      rwa [lastCoord_snocPt] at h
    by_cases hcov : ∃ j : Fin m, |s - t j| < r j
    · obtain ⟨j, hj⟩ := hcov
      exact ⟨j, ((hggraph j y (hyU j) s hj).mp (mem_vfib.mp hs)).symm⟩
    · have hsC : s ∈ C := by
        refine ⟨hsI, ?_⟩
        intro hmem
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
        have hj' : |s - t j| < r j := by
          rw [abs_lt]
          exact ⟨by linarith [(Set.mem_Ioo.mp hj).1], by linarith [(Set.mem_Ioo.mp hj).2]⟩
        exact hcov ⟨j, hj'⟩
      obtain ⟨s0, hs0T, hs0⟩ := Set.mem_iUnion₂.mp (hT hsC)
      have hlt : |s - (s0 : ℝ)| < ρ s0 := by
        rw [abs_lt]
        exact ⟨by linarith [Set.mem_Ioo.mp hs0], by linarith [Set.mem_Ioo.mp hs0]⟩
      exact absurd (mem_vfib.mp hs) (hyempty s0 hs0T s hlt)
  have hsup : Set.range (fun j : Fin m => g j y) ⊆ vfib A y := by
    rintro s ⟨j, rfl⟩
    exact mem_vfib.mpr ((hggraph j y (hyU j) (g j y) (hyclose j)).mpr rfl)
  have hinj : Function.Injective (fun j : Fin m => g j y) := by
    intro j j' heq
    by_contra hne
    exact hydist (j, j') hne heq
  have hset : vfib A y = Set.range (fun j : Fin m => g j y) := Set.Subset.antisymm hsub hsup
  rw [hset, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **Normality at every height of the compact window gives local constancy of the count**,
in the `LocConstCount` form of `Section3/GoodDense.lean`. -/
theorem locConstCount_of_normal {A : Set (Space 2)} (hA : S.Definable 2 A) {x : Space 1}
    (hfin : ∀ y : Space 1, (vfib A y).Finite)
    (hbounded : ∀ p ∈ A, lastCoord p ∈ Set.Icc (-1 : ℝ) 1)
    (hnorm : ∀ t ∈ Set.Icc (-1 : ℝ) 1, NormalAt A x t) :
    LocConstCount A x := by
  have hev := eventually_ncard_eq_of_normal (S := S) hA hfin hbounded hnorm
  refine ⟨(vfib A x).ncard, ?_⟩
  filter_upwards [hev] with y hy
  have h1 : (fibOne A y).ncard = (vfib A y).ncard := (ncard_vfib_eq A y).symm
  rw [h1, hy]
end Part_m7_NormalBridge

/-! ## Part 3: .ultramath/smxd4hr63/m7/HeightUnit.lean -/

section Part_m7_HeightUnit

variable (S : OMinStructure)

/-! ## 1. The height map `t ↦ t/(1+|t|)` -/

/-- The injection `ℝ → (-1,1)`, `t ↦ t/(1+|t|)`; the reference's `realToOpenUnitInterval`. -/
def unitMap (t : ℝ) : ℝ := t / (1 + |t|)

theorem one_add_abs_pos (t : ℝ) : 0 < 1 + |t| := by
  have h := abs_nonneg t
  linarith

theorem unitMap_mem (t : ℝ) : unitMap t ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hpos : 0 < 1 + |t| := one_add_abs_pos t
  have hneg : -(1 + |t|) < t := by
    have := neg_abs_le t
    linarith
  have hlt : t < 1 + |t| := by
    have := le_abs_self t
    linarith
  rw [unitMap]
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hpos]
    linarith
  · rw [div_lt_one hpos]
    linarith

theorem unitMap_of_nonneg {t : ℝ} (ht : 0 ≤ t) : unitMap t = t / (1 + t) := by
  rw [unitMap, abs_of_nonneg ht]

theorem unitMap_of_nonpos {t : ℝ} (ht : t ≤ 0) : unitMap t = t / (1 - t) := by
  rw [unitMap, abs_of_nonpos ht]
  ring_nf

theorem unitMap_pos {t : ℝ} (ht : 0 < t) : 0 < unitMap t := by
  rw [unitMap]
  exact div_pos ht (one_add_abs_pos t)

theorem unitMap_neg {t : ℝ} (ht : t < 0) : unitMap t < 0 := by
  rw [unitMap]
  exact div_neg_of_neg_of_pos ht (one_add_abs_pos t)

theorem unitMap_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ unitMap t := by
  rw [unitMap]
  exact div_nonneg ht (one_add_abs_pos t).le

theorem unitMap_nonpos {t : ℝ} (ht : t ≤ 0) : unitMap t ≤ 0 := by
  rw [unitMap]
  exact div_nonpos_of_nonpos_of_nonneg ht (one_add_abs_pos t).le

theorem unitMap_eq_zero {t : ℝ} (ht : t = 0) : unitMap t = 0 := by
  simp [unitMap, ht]

theorem unitMap_pos_iff {t : ℝ} : 0 < unitMap t ↔ 0 < t := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    exact absurd h (not_lt.mpr (unitMap_nonpos hc))
  · exact unitMap_pos

theorem unitMap_nonneg_iff {t : ℝ} : 0 ≤ unitMap t ↔ 0 ≤ t := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    exact absurd h (not_le.mpr (unitMap_neg hc))
  · exact unitMap_nonneg

theorem unitMap_eq_zero_iff {t : ℝ} : unitMap t = 0 ↔ t = 0 := by
  constructor
  · intro h
    by_contra hc
    rcases lt_or_gt_of_ne hc with hlt | hgt
    · exact absurd h (ne_of_lt (unitMap_neg hlt))
    · exact absurd h (ne_of_gt (unitMap_pos hgt))
  · exact unitMap_eq_zero

/-- The inverse formula `s ↦ s/(1-|s|)` on `(-1,1)`. -/
def unitInv (s : ℝ) : ℝ := s / (1 - |s|)

theorem unitInv_unitMap (t : ℝ) : unitInv (unitMap t) = t := by
  have hmem := unitMap_mem t
  have hlt : |unitMap t| < 1 := by
    rw [abs_lt]
    exact ⟨hmem.1, hmem.2⟩
  rcases le_total 0 t with ht | ht
  · have h1 : 0 < 1 + t := by linarith
    have hs : 0 ≤ unitMap t := unitMap_nonneg ht
    rw [unitInv, abs_of_nonneg hs, unitMap_of_nonneg ht]
    have : t / (1 + t) < 1 := by rw [div_lt_one h1]; linarith
    field_simp
    ring
  · have h1 : 0 < 1 - t := by linarith
    have hs : unitMap t ≤ 0 := unitMap_nonpos ht
    rw [unitInv, abs_of_nonpos hs, unitMap_of_nonpos ht]
    have hq : t / (1 - t) ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht h1.le
    field_simp
    ring

/-- `unitMap` is injective. -/
theorem unitMap_injective : Injective unitMap := by
  intro t u h
  have h1 : unitInv (unitMap t) = unitInv (unitMap u) := by rw [h]
  rwa [unitInv_unitMap, unitInv_unitMap] at h1

theorem unitMap_inj_iff {t u : ℝ} : unitMap t = unitMap u ↔ t = u :=
  ⟨fun h => unitMap_injective h, fun h => by rw [h]⟩

/-! ## 2. The graph of `unitMap` is definable -/

/-- The graph of `unitMap` as a subset of `Space 2`: `p = (t, s)` with `s = t/(1+|t|)`. -/
def graphUnitMap : Set (Space 2) := {p | p 1 = unitMap (p 0)}

theorem mem_graphUnitMap {p : Space 2} : p ∈ graphUnitMap ↔ p 1 = unitMap (p 0) := Iff.rfl

/-- The plus-branch polynomial: `s * (1 + t) - t`. -/
def unitPolyPlus : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 1 * (1 + MvPolynomial.X 0) - MvPolynomial.X 0

/-- The minus-branch polynomial: `s * (1 - t) - t`. -/
def unitPolyMinus : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 1 * (1 - MvPolynomial.X 0) - MvPolynomial.X 0

theorem eval_unitPolyPlus (p : Space 2) :
    MvPolynomial.eval p unitPolyPlus = p 1 * (1 + p 0) - p 0 := by
  simp [unitPolyPlus]

theorem eval_unitPolyMinus (p : Space 2) :
    MvPolynomial.eval p unitPolyMinus = p 1 * (1 - p 0) - p 0 := by
  simp [unitPolyMinus]

/-- Semialgebraic sets in dimension two are closed under binary intersection. -/
theorem isSemialgebraic_interUF {A B : Set (Space 2)} (hA : IsSemialgebraic 2 A)
    (hB : IsSemialgebraic 2 B) : IsSemialgebraic 2 (A ∩ B) := by
  have h := IsSemialgebraic.compl (IsSemialgebraic.union (IsSemialgebraic.compl hA)
    (IsSemialgebraic.compl hB))
  convert h using 2
  ext p
  simp only [mem_compl_iff, mem_union, mem_inter_iff, not_or, not_not]

theorem isSemialgebraic_graphUnitMap : IsSemialgebraic 2 graphUnitMap := by
  -- the two branches `t ≥ 0` and `t ≤ 0`
  have hplus : IsSemialgebraic 2 {p : Space 2 | p 1 * (1 + p 0) - p 0 = 0} := by
    have h := IsSemialgebraic.zero (n := 2) unitPolyPlus
    convert h using 2
    funext p
    rw [eval_unitPolyPlus]
  have hminus : IsSemialgebraic 2 {p : Space 2 | p 1 * (1 - p 0) - p 0 = 0} := by
    have h := IsSemialgebraic.zero (n := 2) unitPolyMinus
    convert h using 2
    funext p
    rw [eval_unitPolyMinus]
  have hge : IsSemialgebraic 2 {p : Space 2 | 0 ≤ p 0} := by
    have h := IsSemialgebraic.compl (IsSemialgebraic.lt (n := 2) (MvPolynomial.X 0))
    convert h using 2
    funext p
    show (0 ≤ p 0) = ¬ ((MvPolynomial.eval p) (MvPolynomial.X 0) < 0)
    rw [MvPolynomial.eval_X]
    exact propext ⟨fun hle => not_lt.mpr hle, fun hnlt => not_lt.mp hnlt⟩
  have hle : IsSemialgebraic 2 {p : Space 2 | p 0 ≤ 0} := by
    have h0 : IsSemialgebraic 2 {p : Space 2 | 0 < p 0} := by
      have h := IsSemialgebraic.lt (n := 2) (MvPolynomial.C 0 - MvPolynomial.X 0)
      convert h using 2
      funext p
      rw [map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]
      exact propext ⟨fun hp => by linarith, fun hp => by linarith⟩
    have h := IsSemialgebraic.compl h0
    convert h using 2
    funext p
    exact propext ⟨fun hle => not_lt.mpr hle, fun hnlt => not_lt.mp hnlt⟩
  have hset : graphUnitMap =
      ({p : Space 2 | 0 ≤ p 0} ∩ {p : Space 2 | p 1 * (1 + p 0) - p 0 = 0}) ∪
        ({p : Space 2 | p 0 ≤ 0} ∩ {p : Space 2 | p 1 * (1 - p 0) - p 0 = 0}) := by
    ext p
    constructor
    · intro hp
      have h : p 1 = p 0 / (1 + |p 0|) := hp
      rcases le_total 0 (p 0) with h0 | h0
      · have h2 : p 1 * (1 + p 0) = p 0 := by
          rw [abs_of_nonneg h0] at h
          rw [h, div_mul_cancel₀ _ (by linarith : (1 : ℝ) + p 0 ≠ 0)]
        exact Or.inl ⟨h0, by show p 1 * (1 + p 0) - p 0 = 0; rw [h2]; ring⟩
      · have h2 : p 1 * (1 - p 0) = p 0 := by
          rw [abs_of_nonpos h0] at h
          rw [show (1:ℝ) + -p 0 = 1 - p 0 from by ring] at h
          rw [h, div_mul_cancel₀ _ (by linarith : (1 : ℝ) - p 0 ≠ 0)]
        exact Or.inr ⟨h0, by show p 1 * (1 - p 0) - p 0 = 0; rw [h2]; ring⟩
    · rintro (⟨h0, he⟩ | ⟨h0, he⟩)
      · simp only [mem_ofPred_eq] at h0 he
        rw [mem_graphUnitMap, unitMap, abs_of_nonneg h0]
        rw [eq_div_iff (by linarith : (1 : ℝ) + p 0 ≠ 0)]
        linarith
      · simp only [mem_ofPred_eq] at h0 he
        rw [mem_graphUnitMap, unitMap, abs_of_nonpos h0]
        rw [show (1:ℝ) + -p 0 = 1 - p 0 from by ring]
        rw [eq_div_iff (by linarith : (1 : ℝ) - p 0 ≠ 0)]
        linarith
  rw [hset]
  exact IsSemialgebraic.union (isSemialgebraic_interUF hge hplus)
    (isSemialgebraic_interUF hle hminus)

theorem definable_graphUnitMap : S.Definable 2 graphUnitMap :=
  S.semialgebraic 2 isSemialgebraic_graphUnitMap


/-! ## 3. The height-normalised family -/

/-- `init` and `lastCoord` on `Space 2`. -/
theorem init_two_pt (p : Space 2) : init p = (fun _ : Fin 1 => p 0) := by
  funext i
  fin_cases i
  rfl

theorem lastCoord_two_pt (p : Space 2) : lastCoord p = p 1 := rfl

/-- The coordinates of `pair z p` for `z : Space 1`, `p : Space 2`. -/
theorem pair_one_two_zero (z : Space 1) (p : Space 2) : pair z p 0 = z 0 := by
  have h := Fin.append_left z p (0 : Fin 1)
  simpa [pair] using h

theorem pair_one_two_one (z : Space 1) (p : Space 2) : pair z p 1 = p 0 := by
  have h := Fin.append_right z p (0 : Fin 2)
  simpa [pair] using h

theorem pair_one_two_two (z : Space 1) (p : Space 2) : pair z p 2 = p 1 := by
  have h := Fin.append_right z p (1 : Fin 2)
  simpa [pair] using h

/-- The height-normalised family: `(x,s) ∈ unitFib A` iff some height `t` of the fibre of `A`
at `x` satisfies `s = t/(1+|t|)`. -/
def unitFib (A : Set (Space 2)) : Set (Space 2) :=
  {p | ∃ t : ℝ, snocPt (init p) t ∈ A ∧ lastCoord p = unitMap t}

theorem mem_unitFib {A : Set (Space 2)} {p : Space 2} :
    p ∈ unitFib A ↔ ∃ t : ℝ, snocPt (init p) t ∈ A ∧ lastCoord p = unitMap t :=
  Iff.rfl

/-- The auxiliary set in `Space 3` whose projection onto the last two coordinates is
`unitFib A`: its point `(t, x, s)` records that `(x,t) ∈ A` and `s = t/(1+|t|)`. -/
def rawUnit (A : Set (Space 2)) : Set (Space 3) :=
  {q | coordMap (fun i : Fin 2 => if (i : ℕ) = 0 then 1 else 0) q ∈ A ∧
    coordMap (fun i : Fin 2 => if (i : ℕ) = 0 then 0 else 2) q ∈ graphUnitMap}

theorem coordMap_unitA (q : Space 3) :
    coordMap (fun i : Fin 2 => if (i : ℕ) = 0 then 1 else 0) q
      = snocPt (fun _ : Fin 1 => q 1) (q 0) := by
  funext i
  fin_cases i <;> rfl

theorem coordMap_unitG (q : Space 3) :
    coordMap (fun i : Fin 2 => if (i : ℕ) = 0 then 0 else 2) q
      = snocPt (fun _ : Fin 1 => q 0) (q 2) := by
  funext i
  fin_cases i <;> rfl

theorem definable_rawUnit {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 3 (rawUnit A) := by
  have h1 : S.Definable 3
      {q : Space 3 | coordMap (fun i : Fin 2 => if (i : ℕ) = 0 then 1 else 0) q ∈ A} :=
    definable_coordMap_preimage S _ hA
  have h2 : S.Definable 3
      {q : Space 3 | coordMap (fun i : Fin 2 => if (i : ℕ) = 0 then 0 else 2) q
        ∈ graphUnitMap} :=
    definable_coordMap_preimage S _ (definable_graphUnitMap S)
  exact lemma_3_1_i_proof S h1 h2

theorem mem_rawUnit {A : Set (Space 2)} {q : Space 3} :
    q ∈ rawUnit A ↔ snocPt (fun _ : Fin 1 => q 1) (q 0) ∈ A ∧ q 2 = unitMap (q 0) := by
  have hzero : (snocPt (fun _ : Fin 1 => q 0) (q 2)) 0 = q 0 := by simp [snocPt]
  have hone : (snocPt (fun _ : Fin 1 => q 0) (q 2)) 1 = q 2 := by simp [snocPt]
  rw [rawUnit, mem_ofPred_eq, coordMap_unitA, coordMap_unitG, mem_graphUnitMap]
  rw [hzero, hone]

/-- **The height-normalised family is definable**: `unitFib A` is the projection of
`rawUnit A` onto the last two coordinates. -/
theorem definable_unitFib {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 2 (unitFib A) := by
  have hraw := definable_rawUnit S hA
  have hproj : S.Definable 2 {p : Space 2 | ∃ z : Space 1, pair z p ∈ rawUnit A} :=
    definable_projFirst S hraw
  convert hproj using 2
  ext p
  constructor
  · rintro ⟨t, ht, hlast⟩
    refine ⟨fun _ => t, ?_⟩
    rw [mem_rawUnit, pair_one_two_zero, pair_one_two_one, pair_one_two_two]
    rw [init_two_pt] at ht
    rw [lastCoord_two_pt] at hlast
    exact ⟨ht, hlast⟩
  · rintro ⟨z, hz⟩
    rw [mem_rawUnit, pair_one_two_zero, pair_one_two_one, pair_one_two_two] at hz
    obtain ⟨h1, h2⟩ := hz
    refine ⟨z 0, ?_, ?_⟩
    · rw [init_two_pt]; exact h1
    · rw [lastCoord_two_pt]; exact h2

/-- **The fibre of the height-normalised family is the image of the fibre** under `unitMap`. -/
theorem vfib_unitFib (A : Set (Space 2)) (x : Space 1) :
    vfib (unitFib A) x = unitMap '' vfib A x := by
  ext y
  rw [mem_vfib, mem_unitFib, Set.mem_image]
  constructor
  · rintro ⟨t, ht, hlast⟩
    simp only [init_snocPt, lastCoord_snocPt] at ht hlast
    exact ⟨t, mem_vfib.mpr ht, hlast.symm⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t, ?_, rfl⟩
    simpa using mem_vfib.mp ht

theorem finite_vfib_unitFib {A : Set (Space 2)} (hfin : ∀ x : Space 1, (vfib A x).Finite)
    (x : Space 1) : (vfib (unitFib A) x).Finite := by
  rw [vfib_unitFib]
  exact (hfin x).image _

theorem ncard_vfib_unitFib (A : Set (Space 2)) (x : Space 1) :
    (vfib (unitFib A) x).ncard = (vfib A x).ncard := by
  rw [vfib_unitFib, Set.ncard_image_of_injective _ unitMap_injective]

/-- **Every height of the height-normalised family lies in `(-1,1) ⊆ [-1,1]`.** -/
theorem height_unitFib {A : Set (Space 2)} {p : Space 2} (hp : p ∈ unitFib A) :
    lastCoord p ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨t, -, hlast⟩ := hp
  rw [hlast]
  exact ⟨(unitMap_mem t).1.le, (unitMap_mem t).2.le⟩

/-! ## 4. Uniform finiteness follows from the height-bounded case -/

/-- **Height normalisation.**  If uniform finiteness holds for definable families whose heights
all lie in `[-1,1]`, it holds for every definable family with finite fibres.  (The reference's
`OMinStructure.uniformFiniteness_of_unitFibers`.) -/
theorem u1_of_heightBounded
    (hbdd : ∀ (B : Set (Space 2)), S.Definable 2 B →
      (∀ p ∈ B, lastCoord p ∈ Set.Icc (-1 : ℝ) 1) →
      (∀ x : Space 1, (vfib B x).Finite) →
      ∃ M : ℕ, ∀ x : Space 1, (vfib B x).ncard ≤ M)
    {A : Set (Space 2)} (hA : S.Definable 2 A) (hfin : ∀ x : Space 1, (vfib A x).Finite) :
    ∃ M : ℕ, ∀ x : Space 1, (vfib A x).ncard ≤ M := by
  obtain ⟨M, hM⟩ := hbdd (unitFib A) (definable_unitFib S hA) (fun p hp => height_unitFib hp)
    (fun x => finite_vfib_unitFib hfin x)
  exact ⟨M, fun x => by rw [← ncard_vfib_unitFib]; exact hM x⟩

/-- **Height normalisation**, in the `fiber`/`fibOne` form used by `Section3/GoodDense.lean`
and by the target `u1`. -/
theorem u1_of_heightBounded_fiber
    (hbdd : ∀ (B : Set (Space 2)), S.Definable 2 B →
      (∀ p ∈ B, lastCoord p ∈ Set.Icc (-1 : ℝ) 1) →
      (∀ x : Space 1, (vfib B x).Finite) →
      ∃ M : ℕ, ∀ x : Space 1, (vfib B x).ncard ≤ M)
    {A : Set (Space 2)} (hA : S.Definable 2 A)
    (hfin : ∀ x : Space 1, (fiber (m := 1) (n := 1) A x).Finite) :
    ∃ M : ℕ, ∀ x : Space 1, (fiber (m := 1) (n := 1) A x).ncard ≤ M := by
  have hfin' : ∀ x : Space 1, (vfib A x).Finite :=
    fun x => (finite_vfib_iff A x).mpr (hfin x)
  obtain ⟨M, hM⟩ := u1_of_heightBounded S hbdd hA hfin'
  exact ⟨M, fun x => by rw [← ncard_vfib_eq]; exact hM x⟩
end Part_m7_HeightUnit

/-! ## Part 4: .ultramath/smxd4hr63/m5/Bridge.lean -/

section Part_m5_Bridge

variable {S : OMinStructure}

/-! ## 1. The two notations for "normal height" agree -/

/-- `|s - t| < min (t - i1) (i2 - t)` puts `s` inside `(i1, i2)`. -/
theorem abs_sub_lt_min_imp {s t i1 i2 : ℝ} (h1 : i1 < t) (h2 : t < i2)
    (hs : |s - t| < min (t - i1) (i2 - t)) : i1 < s ∧ s < i2 := by
  rw [abs_lt] at hs
  obtain ⟨h3, h4⟩ := hs
  constructor
  · linarith [min_le_left (t - i1) (i2 - t)]
  · linarith [min_le_right (t - i1) (i2 - t)]

/-- The open interval `(u1,u2)` in `Space 1`. -/
theorem isOpen_baseBoxM5 {u1 u2 : ℝ} : IsOpen {y : Space 1 | u1 < y 0 ∧ y 0 < u2} := by
  have h1 : IsOpen {y : Space 1 | u1 < y 0} :=
    isOpen_lt continuous_const (continuous_apply (0 : Fin 1))
  have h2 : IsOpen {y : Space 1 | y 0 < u2} :=
    isOpen_lt (continuous_apply (0 : Fin 1)) continuous_const
  have hset : {y : Space 1 | u1 < y 0 ∧ y 0 < u2}
      = {y : Space 1 | u1 < y 0} ∩ {y : Space 1 | y 0 < u2} := by
    ext y; simp
  rw [hset]
  exact h1.inter h2

/-- The symmetric window `|y 0 - x 0| < δ` in `Space 1`. -/
theorem isOpen_absWindow {x : Space 1} {δ : ℝ} : IsOpen {y : Space 1 | |y 0 - x 0| < δ} := by
  have hb : IsOpen (Metric.ball x δ) := Metric.isOpen_ball
  have hset : {y : Space 1 | |y 0 - x 0| < δ} = Metric.ball x δ := by
    ext y
    simp [Metric.mem_ball, dist_spaceOne]
  rw [hset]
  exact hb

/-- The two coordinates of `snocPt`. -/
@[simp] theorem snocPt_coord_zero (x : Space 1) (t : ℝ) : (snocPt x t) 0 = x 0 := by
  simp [snocPt]

@[simp] theorem snocPt_coord_one (x : Space 1) (t : ℝ) : (snocPt x t) 1 = t := by
  simp [snocPt]

/-- The open window `(u1,u2) ∩ (x - δ, x + δ)` in `Space 1`. -/
theorem isOpen_baseWindow {x : Space 1} {u1 u2 δ : ℝ} :
    IsOpen {y : Space 1 | u1 < y 0 ∧ y 0 < u2 ∧ |y 0 - x 0| < δ} := by
  have hset : {y : Space 1 | u1 < y 0 ∧ y 0 < u2 ∧ |y 0 - x 0| < δ}
      = {y : Space 1 | u1 < y 0 ∧ y 0 < u2} ∩ {y : Space 1 | |y 0 - x 0| < δ} := by
    ext y; simp [and_assoc]
  rw [hset]
  exact isOpen_baseBoxM5.inter isOpen_absWindow

/-- `NormalHeight` implies `NormalAt`: the first-order disjunction ("empty box or normal point")
gives the function-existential form. -/
theorem normalAt_of_normalHeight {A : Set (Space 2)} {x : Space 1} {t : ℝ}
    (h : NormalHeight A x t) : NormalAt A x t := by
  rw [NormalHeight, normalHeightSet, mem_union, emptyHeightSet, normalSet, mem_ofPred_eq,
    mem_ofPred_eq] at h
  rcases h with hEmpty | hNorm
  · -- the empty box gives the empty disjunct
    obtain ⟨u1, u2, i1, i2, h1, h2, h3, h4, huniv⟩ := hEmpty
    rw [snocPt_coord_zero] at h1 h2
    rw [snocPt_coord_one] at h3 h4
    refine ⟨{y : Space 1 | u1 < y 0 ∧ y 0 < u2}, min (t - i1) (i2 - t), isOpen_baseBoxM5,
      ⟨h1, h2⟩, lt_min (by linarith) (by linarith), Or.inl ?_⟩
    · rintro y ⟨hy1, hy2⟩ s hs
      obtain ⟨hs1, hs2⟩ := abs_sub_lt_min_imp h3 h4 hs
      exact huniv y s hy1 hy2 hs1 hs2
  · -- a normal point gives the graph disjunct
    obtain ⟨hpA, u1, u2, i1, i2, h1, h2, h3, h4, huniq, hcontNN⟩ := hNorm
    rw [snocPt_coord_zero] at h1 h2
    rw [snocPt_coord_one] at h3 h4
    have hp : mk (x 0) t ∈ A := by
      rw [← snocPt_eq_mk]
      exact hpA
    -- the sheet of the normal box
    set σ : ℝ → ℝ := sheet huniq with hσ
    have hσmem : ∀ z ∈ Set.Ioo u1 u2, i1 < σ z ∧ σ z < i2 ∧ mk z (σ z) ∈ A :=
      fun z hz => sheet_mem huniq hz.1 hz.2
    have hσx : σ (x 0) = t :=
      (sheet_unique huniq h1 h2 h3 h4 hp).symm
    have hσcont : ContinuousOn σ (Set.Ioo u1 u2) := sheet_continuousOn huniq hcontNN
    -- a smaller window on which the sheet stays within `r / 2` of `t`
    set r : ℝ := min (t - i1) (i2 - t) / 2 with hr
    have hrpos : 0 < r := by
      rw [hr]; have := lt_min (show (0:ℝ) < t - i1 by linarith) (show (0:ℝ) < i2 - t by linarith)
      linarith
    obtain ⟨δ, hδ, hδspec⟩ :=
      Metric.continuousWithinAt_iff.mp (hσcont (x 0) ⟨h1, h2⟩) (r / 2) (by linarith)
    have hkey : ∀ z ∈ Set.Ioo u1 u2, |z - x 0| < δ → |σ z - t| < r := by
      intro z hz hzd
      have h := hδspec hz (by rwa [Real.dist_eq])
      rw [Real.dist_eq, hσx] at h
      linarith
    refine ⟨{y : Space 1 | u1 < y 0 ∧ y 0 < u2 ∧ |y 0 - x 0| < δ}, r, isOpen_baseWindow,
      ⟨h1, h2, by simp only [sub_self, abs_zero]; exact hδ⟩, hrpos, Or.inr ⟨fun y => σ (y 0), ?_, ?_, ?_⟩⟩
    · -- continuity
      exact hσcont.comp (continuous_apply (0 : Fin 1)).continuousOn (fun y hy => ⟨hy.1, hy.2.1⟩)
    · -- the graph lies in the vertical window
      intro y hy
      exact hkey (y 0) ⟨hy.1, hy.2.1⟩ hy.2.2
    · -- the box meets `A` exactly in the graph
      intro y hy s hs
      obtain ⟨hy1, hy2, hyd⟩ := hy
      have hsr : |s - t| < r := hs
      have hsin : i1 < s ∧ s < i2 := by
        have h2r : r ≤ min (t - i1) (i2 - t) := by rw [hr]; linarith
        exact abs_sub_lt_min_imp h3 h4 (lt_of_lt_of_le hs h2r)
      constructor
      · intro hA
        have : s = σ (y 0) :=
          sheet_unique huniq hy1 hy2 hsin.1 hsin.2 (by rwa [snocPt_eq_mk] at hA)
        exact this
      · rintro rfl
        rw [snocPt_eq_mk]
        exact (hσmem (y 0) ⟨hy1, hy2⟩).2.2

/-- `NormalAt` implies `NormalHeight`: m2's three case lemmas. -/
theorem normalHeight_of_normalAt {A : Set (Space 2)} {x : Space 1} {t : ℝ}
    (h : NormalAt A x t) : NormalHeight A x t := by
  obtain ⟨U, r, hUo, hxU, hr, hempty | ⟨f, hcont, hfmap, hgraph⟩⟩ := h
  · exact mem_union_left _ (emptyBox_of_empty hUo hr hempty hxU)
  · rcases Classical.em (f x = t) with hfx | hfx
    · exact mem_union_right _ (normal_of_graph hUo hcont hr hfmap hgraph hxU hfx.symm)
    · exact mem_union_left _ (emptyBox_of_graph_ne hUo hcont hr hgraph hxU hfx)

/-- **The two notations define the same set.** -/
theorem normalHeights_eq_normalHeightSet {A : Set (Space 2)} :
    normalHeights A = normalHeightSet A := by
  ext p
  show NormalAt A (init p) (lastCoord p) ↔ p ∈ normalHeightSet A
  have hinit : snocPt (init p) (lastCoord p) = p := by
    rw [← snocPt_sm (y := init p) (s := lastCoord p)]
    have h0 : (init p) 0 = p 0 := rfl
    rw [h0]
    exact snocPt_mk_self p
  constructor
  · intro h
    rw [← hinit]
    exact normalHeight_of_normalAt h
  · intro h
    rw [← hinit] at h
    exact normalAt_of_normalHeight h

/-- **The set of `NormalAt`-heights of a definable family is definable** — m2's
`definable_normalHeightSet` transferred along the equality above. -/
theorem definable_normalHeights {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 2 (normalHeights A) := by
  rw [normalHeights_eq_normalHeightSet]
  exact definable_normalHeightSet S hA

/-! ## 2. Assembly: `u1` -/

/-- The good-height locus of `[-1,1]` is the set of points at which every height in `[-1,1]` is
normal in the `NormalAt` sense. -/
theorem goodHeightLocus_Icc_eq {A : Set (Space 2)} :
    goodHeightLocus A (Set.Icc (-1 : ℝ) 1)
      = {x : Space 1 | ∀ t ∈ Set.Icc (-1 : ℝ) 1, NormalAt A x t} := by
  ext x
  rw [mem_goodHeightLocus]
  exact forall_congr' fun t => forall_congr' fun _ =>
    ⟨normalAt_of_normalHeight, normalHeight_of_normalAt⟩

/-- **Density of the `NormalAt` locus**, from the tree's unconditional density of `Good`
(`dense_good`) and m7's `normalAt_of_good`. -/
theorem dense_normalAtLocus {A : Set (Space 2)} (hA : S.Definable 2 A)
    (hfin : ∀ x : Space 1, (vfib A x).Finite) :
    Dense {x : Space 1 | ∀ t ∈ Set.Icc (-1 : ℝ) 1, NormalAt A x t} := by
  rw [← goodHeightLocus_Icc_eq]
  exact (dense_good S hA hfin).mono (fun x hx => goodSet_subset_goodHeightLocus hx)

/-- **Uniform finiteness for height-bounded families** (m7's `hbdd` hypothesis for
`u1_of_heightBounded`), assembled from the pieces above. -/
theorem u1_of_heightBounded' (B : Set (Space 2)) (hB : S.Definable 2 B)
    (hbounded : ∀ p ∈ B, lastCoord p ∈ Set.Icc (-1 : ℝ) 1)
    (hfin : ∀ x : Space 1, (vfib B x).Finite) :
    ∃ M : ℕ, ∀ x : Space 1, (vfib B x).ncard ≤ M := by
  have hD : S.Definable 1 {x : Space 1 | ∀ t ∈ Set.Icc (-1 : ℝ) 1, NormalAt B x t} := by
    rw [← goodHeightLocus_Icc_eq]
    exact definable_goodHeightLocus_unit S hB
  have hdense : Dense {x : Space 1 | ∀ t ∈ Set.Icc (-1 : ℝ) 1, NormalAt B x t} :=
    dense_normalAtLocus hB hfin
  have hlc : ∀ x ∈ {x : Space 1 | ∀ t ∈ Set.Icc (-1 : ℝ) 1, NormalAt B x t},
      LocConstCount B x :=
    fun x hx => locConstCount_of_normal (S := S) hB hfin hbounded hx
  obtain ⟨M, hM⟩ := u1_of_dense_definable_locConst (S := S) (A := B) hD hdense hlc
  exact ⟨M, fun x => by rw [ncard_vfib_eq]; exact hM x⟩

/-- **Uniform finiteness of the vertical fibres of a definable `A ⊆ ℝ²`** — the task's `u1`.
Assembled from m2's definability of the normal-height set, the tree's density of `Good`, m7's
local-constancy bridge and height normalisation. -/
theorem u1_target (S : OMinStructure) : U1 S := by
  intro A hA hfin
  exact u1_of_heightBounded (S := S) (fun B hB hb hf => u1_of_heightBounded' B hB hb hf) hA hfin

/-- The same, in the `fiber`-form of the task. -/
theorem u1_target_fiber (S : OMinStructure) {A : Set (Space 2)} (hA : S.Definable 2 A)
    (hfin : ∀ x : Space 1, (fiber (m := 1) (n := 1) A x).Finite) :
    ∃ M : ℕ, ∀ x : Space 1, (fiber (m := 1) (n := 1) A x).ncard ≤ M := by
  obtain ⟨M, hM⟩ := u1_target S A hA (fun x => (finite_vfib_iff A x).mpr (hfin x))
  exact ⟨M, fun x => by rw [← ncard_vfib_eq]; exact hM x⟩

/-! ## 3. Axiom audit -/
end Part_m5_Bridge


/-! ## The payoff: Theorem 3.6 at `n = 2`, unconditionally -/

/-- **Theorem 3.6 at `n = 2`** (cell decomposition of a definable subset of `ℝ²`), now
unconditional: it follows from `u1_target` through `Planar.theorem36_two_of_fibre_bound`. -/
theorem theorem36_two_unconditional (S : OMinStructure) {A : Set (Space 2)}
    (hA : S.Definable 2 A) (hfin : ∀ x : Space 1, (vfib A x).Finite) :
    ∃ D : Finset (Set (Space 2)), IsCellPartitionAdapted S 2 D A := by
  obtain ⟨M, hM⟩ := u1_target S A hA hfin
  exact theorem36_two_of_fibre_bound (S := S) hA hfin hM

#print axioms CountingOMinimal.theorem36_two_unconditional

/-! ## Axiom audit of the results -/

#print axioms CountingOMinimal.u1_target
#print axioms CountingOMinimal.u1_target_fiber
#print axioms CountingOMinimal.normalAt_of_normalHeight
#print axioms CountingOMinimal.normalHeight_of_normalAt
#print axioms CountingOMinimal.definable_normalHeights
#print axioms CountingOMinimal.dense_normalAtLocus
#print axioms CountingOMinimal.u1_of_heightBounded'
#print axioms CountingOMinimal.locConstCount_of_normal
#print axioms CountingOMinimal.definable_goodHeightLocus_unit
#print axioms CountingOMinimal.u1_of_heightBounded
#print axioms CountingOMinimal.u1_of_dense_definable_locConst
#print axioms CountingOMinimal.dense_good

end
end CountingOMinimal
