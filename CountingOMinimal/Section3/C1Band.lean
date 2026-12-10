/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §3: the band step — the C¹ cell decomposition is complete in every dimension

Paper context: §5, Proposition 5.6, through `Section3/C1Refined.lean`, whose only remaining cell-side
input was `IvlCellRefineContDiff S n` for `n ≥ 2` (successor refinement restricted to outer-`ivl`
cells).  This file proves it in every dimension, and with it the whole ladder:

* `BandStep.ivlCellRefineContDiff_of_lower` — the step, from C¹ refined bases in the relevant lower
  dimensions;
* **`BandStep.ivlCellRefineContDiff_pos_all_proved : ∀ n ≥ 1, IvlCellRefineContDiff S n`**;
* **`BandStep.c1RefinedBase_pos_all_proved : ∀ n ≥ 1, C1RefinedBase S n`** — the adapted
  common-family C¹ cell decomposition, in every positive dimension;
* **`BandStep.piecewiseContDiff_pos_all_proved : ∀ n ≥ 1, PiecewiseContDiff S n`** — every definable
  `f : Space n → ℝ` is C¹ on each member of a finite cell partition of `Space n`, in every positive
  dimension;
* `ivlCellRefineContDiff_two_proved` — the dimension-two instance.

Ingredients: definable cell-preserving charts, C¹ regularity of the inverse chart coordinates and of
the compressed endpoint functions (`contDiff_ccK_one`, `contDiffOn_ccKinv_one`,
`contDiffOn_ccSigInv_one`, `contDiffOn_ccHinv_one`, `contDiffOn_snocPt_one`,
`dmapOn_cellChart_inverse`), transport of lower-dimensional C¹ decompositions through the chart
(`subdecomp_ivl_chart_piece`), strong induction, and the all-dimension C¹ density of
`Section3/C1Density.lean`.

Consequence: with `Section5/TwoDimAssembly.lean`'s general induction
(`isJRectifiableModuloNull_definableContinuous_image_cell`, whose hypothesis is now available in
every dimension), **every bounded definable cell is rectifiable modulo null sets in every
dimension**.  What is still missing for Proposition 5.6 in general is the finiteness clause.

Provenance: swarm `smxelpo2m`, member m1; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section3.C1Density
import CountingOMinimal.Section3.C1Refined
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open Set Function Filter Topology
open scoped Topology ContDiff

namespace CountingOMinimal
namespace BandStep
noncomputable section

/-- The compression used by the cell charts is C¹, including at zero. -/
theorem hasDerivAt_ccK_one (x : ℝ) :
    HasDerivAt ccK (1 / (1 + |x|) ^ 2) x := by
  by_cases hx : x = 0
  · subst x
    have hR : HasDerivAt (fun y : ℝ => y / (1 + y)) 1 0 := by
      have hraw := (hasDerivAt_id (0 : ℝ)).div ((hasDerivAt_id (0 : ℝ)).const_add 1)
        (by norm_num : (1 : ℝ) + 0 ≠ 0)
      convert hraw using 1
      · ext y
        rfl
      · norm_num [id_eq]
    have hL : HasDerivAt (fun y : ℝ => y / (1 - y)) 1 0 := by
      have hraw := (hasDerivAt_id (0 : ℝ)).div ((hasDerivAt_id (0 : ℝ)).const_sub 1)
        (by norm_num : (1 : ℝ) - 0 ≠ 0)
      convert hraw using 1
      · ext y
        rfl
      · norm_num [id_eq]
    have hR' : HasDerivWithinAt ccK 1 (Ici 0) 0 := by
      apply hR.hasDerivWithinAt.congr
      · intro y hy
        exact ccK_of_nonneg hy
      · exact (ccK_of_nonneg (le_refl 0)).symm
    have hL' : HasDerivWithinAt ccK 1 (Iic 0) 0 := by
      apply hL.hasDerivWithinAt.congr
      · intro y hy
        exact ccK_of_nonpos hy
      · exact (ccK_of_nonpos (le_refl 0)).symm
    convert hL'.union hR' using 1 <;> norm_num
  · have hden : HasDerivAt (fun y : ℝ => 1 + |y|) (SignType.sign x) x := by
      simpa using (hasDerivAt_abs hx).const_add 1
    have h := (hasDerivAt_id x).div hden (ne_of_gt (ccK_denom_pos x))
    convert h using 1
    · ext y
      rfl
    · simp only [id_eq]
      have hs := self_mul_sign x
      field_simp <;> nlinarith [hs]

/-- The derivative formula for `ccK`. -/
theorem deriv_ccK_one (x : ℝ) : deriv ccK x = 1 / (1 + |x|) ^ 2 :=
  (hasDerivAt_ccK_one x).deriv

/-- Global C¹ regularity of `ccK`. -/
theorem contDiff_ccK_one : ContDiff ℝ 1 ccK := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_ccK_one x).differentiableAt, ?_⟩
  rw [show deriv ccK = (fun x : ℝ => 1 / (1 + |x|) ^ 2) from funext deriv_ccK_one]
  exact continuous_const.div ((continuous_const.add continuous_abs).pow 2)
    (fun x => pow_ne_zero 2 (ne_of_gt (ccK_denom_pos x)))

/-- The inverse compression has the analogous derivative formula on `(-1,1)`. -/
theorem hasDerivAt_ccKinv_one {x : ℝ} (hx : |x| < 1) :
    HasDerivAt ccKinv (1 / (1 - |x|) ^ 2) x := by
  have hdenpos : 0 < 1 - |x| := by linarith
  by_cases hx0 : x = 0
  · subst x
    have hR : HasDerivAt (fun y : ℝ => y / (1 - y)) 1 0 := by
      have hraw := (hasDerivAt_id (0 : ℝ)).div ((hasDerivAt_id (0 : ℝ)).const_sub 1)
        (by norm_num : (1 : ℝ) - 0 ≠ 0)
      convert hraw using 1
      · ext y
        rfl
      · norm_num [id_eq]
    have hL : HasDerivAt (fun y : ℝ => y / (1 + y)) 1 0 := by
      have hraw := (hasDerivAt_id (0 : ℝ)).div ((hasDerivAt_id (0 : ℝ)).const_add 1)
        (by norm_num : (1 : ℝ) + 0 ≠ 0)
      convert hraw using 1
      · ext y
        rfl
      · norm_num [id_eq]
    have hR' : HasDerivWithinAt ccKinv 1 (Ici 0) 0 := by
      apply hR.hasDerivWithinAt.congr
      · intro y hy
        rw [ccKinv, abs_of_nonneg hy]
      · change (0 : ℝ) / (1 - 0) = ccKinv 0
        simp [ccKinv]
    have hL' : HasDerivWithinAt ccKinv 1 (Iic 0) 0 := by
      apply hL.hasDerivWithinAt.congr
      · intro y hy
        rw [ccKinv, abs_of_nonpos hy]
        congr 2
        ring
      · change (0 : ℝ) / (1 + 0) = ccKinv 0
        simp [ccKinv]
    convert hL'.union hR' using 1 <;> norm_num
  · have hden : HasDerivAt (fun y : ℝ => 1 - |y|) (-SignType.sign x) x := by
      simpa using (hasDerivAt_abs hx0).const_sub 1
    have h := (hasDerivAt_id x).div hden (ne_of_gt hdenpos)
    convert h using 1
    · ext y
      rfl
    · simp only [id_eq]
      have hs := self_mul_sign x
      field_simp <;> nlinarith [hs]

/-- C¹ regularity of `ccKinv` on its natural open interval. -/
theorem contDiffOn_ccKinv_one : ContDiffOn ℝ 1 ccKinv (Ioo (-1 : ℝ) 1) := by
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨?_, by simp, ?_⟩
  · intro x hx
    exact (hasDerivAt_ccKinv_one (abs_lt.2 hx)).differentiableAt.differentiableWithinAt
  · rw [contDiffOn_zero]
    have heq : EqOn (deriv ccKinv) (fun x : ℝ => 1 / (1 - |x|) ^ 2) (Ioo (-1 : ℝ) 1) := by
      intro x hx
      exact (hasDerivAt_ccKinv_one (abs_lt.2 hx)).deriv
    apply ContinuousOn.congr _ heq
    have hc : ContinuousOn (fun x : ℝ => (1 - |x|) ^ 2) (Ioo (-1 : ℝ) 1) :=
      (continuous_const.sub continuous_abs).pow 2 |>.continuousOn
    exact continuousOn_const.div hc (fun x hx => by
      have hpos : 0 < 1 - |x| := by linarith [abs_lt.2 hx]
      exact pow_ne_zero 2 (ne_of_gt hpos))

/-- C¹ regularity of the sigmoid inverse on `(0,1)`. -/
theorem contDiffOn_ccSigInv_one : ContDiffOn ℝ 1 ccSigInv (Ioo (0 : ℝ) 1) := by
  have hlin : ContDiff ℝ 1 (fun w : ℝ => 2 * w - 1) :=
    (contDiff_const.mul contDiff_id).sub contDiff_const
  have hmap : MapsTo (fun w : ℝ => 2 * w - 1) (Ioo (0 : ℝ) 1) (Ioo (-1 : ℝ) 1) := by
    intro x hx
    constructor <;> linarith [hx.1, hx.2]
  change ContDiffOn ℝ 1 (ccKinv ∘ (fun w : ℝ => 2 * w - 1)) (Ioo (0 : ℝ) 1)
  exact contDiffOn_ccKinv_one.comp hlin.contDiffOn hmap

/-- C¹ regularity of the inverse height function, on a region where its
arguments satisfy the same strict inequalities as on an `ivl` cell. -/
theorem contDiffOn_ccHinv_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {A B T : E → ℝ}
    (hA : ContDiffOn ℝ 1 A D) (hB : ContDiffOn ℝ 1 B D) (hT : ContDiffOn ℝ 1 T D)
    (hAB : ∀ x ∈ D, A x < B x)
    (hlo : ∀ x ∈ D, A x < ccK (T x)) (hhi : ∀ x ∈ D, ccK (T x) < B x) :
    ContDiffOn ℝ 1 (fun x => ccHinv (A x) (B x) (T x)) D := by
  have hK : ContDiffOn ℝ 1 (fun x => ccK (T x)) D :=
    contDiff_ccK_one.contDiffOn.comp hT (fun _ _ => mem_univ _)
  have hden : ContDiffOn ℝ 1 (fun x => B x - A x) D := hB.sub hA
  have hw : ContDiffOn ℝ 1 (fun x => (ccK (T x) - A x) / (B x - A x)) D :=
    (hK.sub hA).div hden (fun x hx => ne_of_gt (by linarith [hAB x hx] : 0 < B x - A x))
  have hmap : MapsTo (fun x => (ccK (T x) - A x) / (B x - A x)) D (Ioo (0 : ℝ) 1) := by
    intro x hx
    have hpos : 0 < B x - A x := by linarith [hAB x hx]
    constructor
    · exact div_pos (by linarith [hlo x hx]) hpos
    · rw [div_lt_one hpos]
      linarith [hhi x hx]
  change ContDiffOn ℝ 1
    (ccSigInv ∘ (fun x => (ccK (T x) - A x) / (B x - A x))) D
  exact contDiffOn_ccSigInv_one.comp hw hmap

/-- C¹ constructors for `snocPt`, using the last-coordinate case split. -/
theorem contDiffOn_snocPt_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {D : Set E} {a : E → Space n} {b : E → ℝ}
    (ha : ContDiffOn ℝ 1 a D) (hb : ContDiffOn ℝ 1 b D) :
    ContDiffOn ℝ 1 (fun x => snocPt (a x) (b x)) D := by
  rw [contDiffOn_pi]
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [snocPt] using hb
  · simpa [snocPt] using (contDiffOn_pi.mp ha j)

/-- The inverse of a definable cell chart is definable on the charted cell. -/
theorem dmapOn_cellChart_inverse {S : OMinStructure} {n d : ℕ} {C : Set (Space n)}
    (c : CellChart n d C) (hcdef : S.Definable (d + n) (graphOf c.φ)) :
    DMapOn S C c.ψ := by
  have hpre := definable_coordMap_preimage S (swapIdx d n) hcdef
  rw [DMapOn]
  convert hpre using 2
  ext q
  constructor
  · rintro ⟨hxC, hψ⟩
    rw [coordMap_swapIdx]
    simp only [graphOf, mem_ofPred_eq, fst_pair, snd_pair]
    rw [hψ]
    exact c.right (fst q) hxC
  · intro hq'
    rw [coordMap_swapIdx] at hq'
    simp only [graphOf, mem_ofPred_eq, fst_pair, snd_pair] at hq'
    refine ⟨?_, ?_⟩
    · rw [← hq']
      exact c.mapsTo (mem_univ _)
    · rw [← hq']
      exact (c.left (snd q)).symm

/-- A scalar coordinate of the inverse cell chart is definable on the cell. -/
theorem dRealOn_cellChart_inverse_apply {S : OMinStructure} {n d : ℕ} {C : Set (Space n)}
    (c : CellChart n d C) (hcdef : S.Definable (d + n) (graphOf c.φ)) (i : Fin d) :
    DRealOn S n C (fun x => c.ψ x i) := by
  have hψ := dmapOn_cellChart_inverse c hcdef
  have hcoord : DMapOn S univ (fun u : Space d => fun _ : Fin 1 => u i) := by
    rw [DMapOn]
    have h := S.definable_eq (d + 1) (Fin.last d) (Fin.castSucc i)
    convert h using 2
    ext q
    simp only [mem_ofPred_eq, mem_univ, true_and]
    rw [snd_eq_last', fun_one_eq_iff, fst_eq_init']
    rfl
  have hcomp := definableMap_comp S hψ hcoord (fun _ _ => mem_univ _)
  rw [DRealOn]
  change S.Definable (n + 1) {q : Space (n + 1) | fst q ∈ C ∧
    snd q = (fun _ : Fin 1 => c.ψ (fst q) i)} at hcomp
  convert hcomp using 2
  ext q
  rw [fst_eq_init', snd_eq_last', fun_one_eq_iff]
  constructor <;> rintro ⟨hx, h⟩ <;> exact ⟨hx, h.symm⟩

/-- Refine the base of an `ivl` cell so that the inverse chart and both
compressed endpoints are C¹ on every piece. -/
theorem exists_ivl_base_regular_decomposition {S : OMinStructure} {n d : ℕ}
    {X : Set (Space n)} {f g : Space n → EReal}
    (hXdef : S.Definable n X) (cX : CellChart n d X)
    (hcXdef : S.Definable (d + n) (graphOf cX.φ))
    (hfd : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
      f (init p) = (lastCoord p : EReal)})
    (hgd : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
      g (init p) = (lastCoord p : EReal)})
    (hfg : ∀ x ∈ X, f x < g x) (hbase : C1RefinedBase S n) :
    ∃ D : Finset (Set (Space n)),
      (∀ B ∈ D, ∃ e : ℕ, IsCell S n B e ∧ B ⊆ X) ∧
      (∀ B ∈ D, ∀ B' ∈ D, B ≠ B' → Disjoint B B') ∧
      (∀ x ∈ X, ∃ B ∈ D, x ∈ B) ∧
      ∀ B ∈ D, ContDiffOn ℝ 1 cX.ψ B ∧
        ContDiffOn ℝ 1 (fun x => ccEK (f x)) B ∧
        ContDiffOn ℝ 1 (fun x => ccEK (g x)) B := by
  classical
  have hfd' : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
      (lastCoord p : EReal) = f (init p)} := by
    convert hfd using 2
    ext p
    constructor <;> rintro ⟨hx, h⟩ <;> exact ⟨hx, h.symm⟩
  have hgd' : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
      (lastCoord p : EReal) = g (init p)} := by
    convert hgd using 2
    ext p
    constructor <;> rintro ⟨hx, h⟩ <;> exact ⟨hx, h.symm⟩
  have hfne_top : ∀ x ∈ X, f x ≠ ⊤ := by
    intro x hx htop
    have hlt := hfg x hx
    rw [htop] at hlt
    exact (not_lt_of_ge (show g x ≤ ⊤ from le_top)) hlt
  have hgne_bot : ∀ x ∈ X, g x ≠ ⊥ := by
    intro x hx hbot
    have hlt := hfg x hx
    rw [hbot] at hlt
    exact (not_lt_of_ge (show (⊥ : EReal) ≤ f x from bot_le)) hlt
  let Fbot : Set (Space n) := {x | x ∈ X ∧ f x = ⊥}
  let Gtop : Set (Space n) := {x | x ∈ X ∧ g x = ⊤}
  have hFbot : S.Definable n Fbot := definable_ereal_bot hXdef hfd' hfne_top
  have hGtop : S.Definable n Gtop := definable_ereal_top hXdef hgd' hgne_bot
  have hftr : DRealOn S n X (fun x => (f x).toReal) := by
    rw [dRealOn_iff]
    exact param_definable_ereal_toReal_top hXdef hfd' hfne_top
  have hgtr : DRealOn S n X (fun x => (g x).toReal) := by
    rw [dRealOn_iff]
    exact param_definable_ereal_toReal_bot hXdef hgd' hgne_bot
  let ftr : Space n → ℝ := extendReal X (fun x => (f x).toReal)
  let gtr : Space n → ℝ := extendReal X (fun x => (g x).toReal)
  have hftrd : S.Definable (n + 1) (graphOn ftr) := definable_graphOn_extendReal hXdef hftr
  have hgtrd : S.Definable (n + 1) (graphOn gtr) := definable_graphOn_extendReal hXdef hgtr
  have hftrv : DMapOn S univ (fun x : Space n => fun _ : Fin 1 => ftr x) :=
    dmapOn_univ_of_graphOf (isDefinableMap_fin1_of_graphOn hftrd)
  have hgtrv : DMapOn S univ (fun x : Space n => fun _ : Fin 1 => gtr x) :=
    dmapOn_univ_of_graphOf (isDefinableMap_fin1_of_graphOn hgtrd)
  let hF : Space n → ℝ := fun x => ccK (ftr x)
  let hG : Space n → ℝ := fun x => ccK (gtr x)
  have hFd : S.Definable (n + 1) (graphOn hF) := by
    simpa only [hF] using definable_graphOn_comp S hftrv (definable_graphOn_ccK (S := S))
  have hGd : S.Definable (n + 1) (graphOn hG) := by
    simpa only [hG] using definable_graphOn_comp S hgtrv (definable_graphOn_ccK (S := S))
  let ψe : Fin d → Space n → ℝ := fun i => extendReal X (fun x => cX.ψ x i)
  have hψed : ∀ i, S.Definable (n + 1) (graphOn (ψe i)) := by
    intro i
    exact definable_graphOn_extendReal hXdef (dRealOn_cellChart_inverse_apply cX hcXdef i)
  let fs : Finset (Space n → ℝ) := insert hF (insert hG (Finset.univ.image ψe))
  have hfs : ∀ h ∈ fs, S.Definable (n + 1) (graphOn h) := by
    intro h hh
    simp only [fs, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hh
    rcases hh with rfl | rfl | ⟨i, rfl⟩
    · exact hFd
    · exact hGd
    · exact hψed i
  obtain ⟨D₀, hD₀, hApart, hcont⟩ := hbase {Fbot, Gtop} fs X (by
      intro A hA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl
      · exact hFbot
      · exact hGtop) hfs hXdef
  let D : Finset (Set (Space n)) := D₀.filter (fun B => decide (B ⊆ X))
  have hmem : ∀ {B : Set (Space n)}, B ∈ D ↔ B ∈ D₀ ∧ B ⊆ X := by
    intro B
    simp only [D, Finset.mem_filter, decide_eq_true_eq]
  have hpX : Partitions D₀ X := hD₀.2.2.2
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨e, he⟩ := hD₀.1 B (hmem.mp hB).1
    exact ⟨e, he, (hmem.mp hB).2⟩
  · intro B hB B' hB' hne
    exact hD₀.2.1 B (hmem.mp hB).1 B' (hmem.mp hB').1 hne
  · intro x hx
    obtain ⟨B, hB, hxB⟩ := hD₀.2.2.1 x
    have hBX : B ⊆ X := by
      rcases hpX B hB with hsub | hdis
      · exact hsub
      · exact absurd (Set.disjoint_left.mp hdis hxB hx) not_false
    exact ⟨B, hmem.mpr ⟨hB, hBX⟩, hxB⟩
  · intro B hB
    obtain ⟨hB₀, hBX⟩ := hmem.mp hB
    have hψ : ContDiffOn ℝ 1 cX.ψ B := by
      rw [contDiffOn_pi]
      intro i
      have hi : ψe i ∈ fs := by
        simp only [fs]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
      have hreg := hcont B hB₀ (ψe i) hi
      apply hreg.congr
      intro x hx
      change cX.ψ x i = extendReal X (fun x => cX.ψ x i) x
      exact (extendReal_of_mem (A := X) (f := fun x => cX.ψ x i) (x := x) (hBX hx)).symm
    have hFA : B ⊆ Fbot ∨ Disjoint B Fbot := by
      rcases hApart Fbot (by simp) B hB₀ with hsub | hdis
      · exact Or.inl hsub
      · exact Or.inr hdis
    have ha : ContDiffOn ℝ 1 (fun x => ccEK (f x)) B := by
      rcases hFA with hsub | hdis
      · apply (contDiffOn_const (c := (-1 : ℝ)) (s := B)).congr
        intro x hx
        rw [(hsub hx).2, ccEK_bot]
      · have hreg := hcont B hB₀ hF (by simp [fs])
        apply hreg.congr
        intro x hx
        have hxX := hBX hx
        have hxbot : f x ≠ ⊥ := by
          intro hb
          exact Set.disjoint_left.mp hdis hx ⟨hxX, hb⟩
        change ccEK (f x) = ccK (ftr x)
        rw [show ftr x = (f x).toReal from extendReal_of_mem hxX,
          ccEK, if_neg hxbot, if_neg (hfne_top x hxX)]
    have hGA : B ⊆ Gtop ∨ Disjoint B Gtop := by
      rcases hApart Gtop (by simp) B hB₀ with hsub | hdis
      · exact Or.inl hsub
      · exact Or.inr hdis
    have hb : ContDiffOn ℝ 1 (fun x => ccEK (g x)) B := by
      rcases hGA with hsub | hdis
      · apply (contDiffOn_const (c := (1 : ℝ)) (s := B)).congr
        intro x hx
        rw [(hsub hx).2, ccEK_top]
      · have hreg := hcont B hB₀ hG (by simp [fs])
        apply hreg.congr
        intro x hx
        have hxX := hBX hx
        have hxtop : g x ≠ ⊤ := by
          intro ht
          exact Set.disjoint_left.mp hdis hx ⟨hxX, ht⟩
        change ccEK (g x) = ccK (gtr x)
        rw [show gtr x = (g x).toReal from extendReal_of_mem hxX,
          ccEK, if_neg (hgne_bot x hxX), if_neg hxtop]
    exact ⟨hψ, ha, hb⟩

/-- Transport a C¹ source decomposition through the compressed `ivl` chart,
on a base piece where the inverse base chart and the compressed endpoints are C¹. -/
theorem subdecomp_ivl_chart_piece {S : OMinStructure} {n d : ℕ}
    {X B : Set (Space n)} {f g : Space n → EReal}
    (cX : CellChart n d X) (hcXdef : S.Definable (d + n) (graphOf cX.φ))
    (hcXpres : PreservesCells S cX)
    (hf : ContinuousOn f X) (hg : ContinuousOn g X)
    (hfd : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
      f (init p) = (lastCoord p : EReal)})
    (hgd : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
      g (init p) = (lastCoord p : EReal)})
    (hfg : ∀ x ∈ X, f x < g x)
    (hBdef : S.Definable n B) (hBX : B ⊆ X)
    (hψ : ContDiffOn ℝ 1 cX.ψ B)
    (ha : ContDiffOn ℝ 1 (fun x => ccEK (f x)) B)
    (hb : ContDiffOn ℝ 1 (fun x => ccEK (g x)) B)
    (hsource : C1RefinedBase S (d + 1))
    (g₀ : Space (n + 1) → ℝ) (hg₀ : S.Definable (n + 2) (graphOn g₀)) :
    ∃ D : Finset (Set (Space (n + 1))),
      (∀ C' ∈ D, ∃ e : ℕ, IsCell S (n + 1) C' e ∧
        C' ⊆ {p : Space (n + 1) | init p ∈ B ∧
          f (init p) < (lastCoord p : EReal) ∧ (lastCoord p : EReal) < g (init p)}) ∧
      (∀ C' ∈ D, ∀ C'' ∈ D, C' ≠ C'' → Disjoint C' C'') ∧
      (∀ p ∈ {p : Space (n + 1) | init p ∈ B ∧
          f (init p) < (lastCoord p : EReal) ∧ (lastCoord p : EReal) < g (init p)},
        ∃ C' ∈ D, p ∈ C') ∧
      ∀ C' ∈ D, ContDiffOn ℝ 1 g₀ C' := by
  classical
  let c := ivlChart cX hf hg hfg
  have hcdef : S.Definable ((d + 1) + (n + 1)) (graphOf c.φ) :=
    ivlChart_definable cX hf hg hfg hcXdef hfd hgd
  have hφ : DMapOn S univ cX.φ := dmapOn_univ_of_graphOf hcXdef
  have hcφ : DMapOn S univ c.φ := dmapOn_univ_of_graphOf hcdef
  have hφinit : DMapOn S univ (fun u : Space (d + 1) => cX.φ (init u)) :=
    dmapOn_init_comp_gen hφ
  let T : Set (Space (d + 1)) := {u | cX.φ (init u) ∈ B}
  have hT : S.Definable (d + 1) T := by
    have h := definableMap_preimage S hφinit hBdef
    simpa only [T, mem_univ, true_and] using h
  let G : Space (d + 1) → ℝ := fun u => g₀ (c.φ u)
  have hG : S.Definable ((d + 1) + 1) (graphOn G) := definable_graphOn_comp' hcφ hg₀
  obtain ⟨D, hDcell, hDdisj, hDcov, hDcont⟩ :=
    exists_subdecomp_contDiff_of_c1RefinedBase hsource hT G hG
  have hinj : Function.Injective c.φ := by
    intro u v huv
    rw [← c.left u, ← c.left v, huv]
  refine ⟨D.image (fun E => c.φ '' E), ?_, ?_, ?_, ?_⟩
  · intro C' hC'
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hC'
    obtain ⟨e, hEcell, hET⟩ := hDcell E hE
    obtain ⟨e', hCcell⟩ := ivlChart_preserves cX hf hg hfg hφ hfd hgd hcXpres hEcell
    refine ⟨e', hCcell, ?_⟩
    rintro p ⟨u, hu, rfl⟩
    have huT : cX.φ (init u) ∈ B := hET hu
    have huC := c.mapsTo (mem_univ u)
    have huT' : init (c.φ u) ∈ B := by
      simpa only [c, ivlChart, init_snocPt] using huT
    exact ⟨huT', huC.2.1, huC.2.2⟩
  · intro C' hC' C'' hC'' hne
    obtain ⟨E₁, hE₁, rfl⟩ := Finset.mem_image.mp hC'
    obtain ⟨E₂, hE₂, rfl⟩ := Finset.mem_image.mp hC''
    rw [Set.disjoint_left]
    rintro p ⟨u₁, hu₁, hu₁p⟩ ⟨u₂, hu₂, hu₂p⟩
    have huu : u₁ = u₂ := hinj (by rw [hu₁p, hu₂p])
    by_cases hEE : E₁ = E₂
    · subst E₂
      exact hne rfl
    · exact (Set.disjoint_left.mp (hDdisj E₁ hE₁ E₂ hE₂ hEE)) hu₁ (huu ▸ hu₂)
  · intro p hp
    have hpC : p ∈ {q : Space (n + 1) | init q ∈ X ∧
        f (init q) < (lastCoord q : EReal) ∧ (lastCoord q : EReal) < g (init q)} :=
      ⟨hBX hp.1, hp.2⟩
    have hcpu : c.φ (c.ψ p) = p := c.right p hpC
    have huT : c.ψ p ∈ T := by
      change cX.φ (init (c.ψ p)) ∈ B
      have hi : cX.φ (init (c.ψ p)) = init p := by
        simpa only [c, ivlChart, init_snocPt] using congrArg init hcpu
      rw [hi]
      exact hp.1
    obtain ⟨E, hE, huE⟩ := hDcov (c.ψ p) huT
    exact ⟨c.φ '' E, Finset.mem_image.mpr ⟨E, hE, rfl⟩, c.ψ p, huE, hcpu⟩
  · intro C' hC'
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hC'
    obtain ⟨e, hEcell, hET⟩ := hDcell E hE
    have hmapsB : MapsTo (init : Space (n + 1) → Space n) (c.φ '' E) B := by
      rintro p ⟨u, hu, rfl⟩
      have hu := hET hu
      simpa only [T, Set.mem_setOf_eq, c, ivlChart, init_snocPt] using hu
    have hinitC1 : ContDiff ℝ 1 (init : Space (n + 1) → Space n) :=
      contDiff_pi.mpr (fun i => contDiff_apply ℝ (fun _ : Fin (n + 1) => ℝ) (Fin.castSucc i))
    have hbase : ContDiffOn ℝ 1 (fun p : Space (n + 1) => cX.ψ (init p)) (c.φ '' E) :=
      hψ.comp hinitC1.contDiffOn hmapsB
    have ha' : ContDiffOn ℝ 1 (fun p : Space (n + 1) => ccEK (f (init p))) (c.φ '' E) :=
      ha.comp hinitC1.contDiffOn hmapsB
    have hb' : ContDiffOn ℝ 1 (fun p : Space (n + 1) => ccEK (g (init p))) (c.φ '' E) :=
      hb.comp hinitC1.contDiffOn hmapsB
    have hlast : ContDiffOn ℝ 1 (lastCoord : Space (n + 1) → ℝ) (c.φ '' E) :=
      (contDiff_apply ℝ (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).contDiffOn
    have hv : ContDiffOn ℝ 1 (fun p : Space (n + 1) =>
        ccHinv (ccEK (f (init p))) (ccEK (g (init p))) (lastCoord p)) (c.φ '' E) := by
      apply contDiffOn_ccHinv_one ha' hb' hlast
      · rintro p ⟨u, hu, rfl⟩
        exact ccEK_strictMono (hfg _ (c.mapsTo (mem_univ u)).1)
      · rintro p ⟨u, hu, rfl⟩
        exact ccEK_lt_ccK_of_lt (c.mapsTo (mem_univ u)).2.1
      · rintro p ⟨u, hu, rfl⟩
        exact ccK_lt_ccEK_of_lt (c.mapsTo (mem_univ u)).2.2
    have hsnoc := contDiffOn_snocPt_one hbase hv
    have hψc : ContDiffOn ℝ 1 c.ψ (c.φ '' E) := by
      apply hsnoc.congr
      intro p hp
      have hpX : init p ∈ X := hBX (hmapsB hp)
      simp only [c, ivlChart]
      rw [cX.right (init p) hpX]
    have hmaps : MapsTo c.ψ (c.φ '' E) E := by
      rintro p ⟨u, hu, rfl⟩
      rwa [c.left u]
    have hcomp := (hDcont E hE).comp hψc hmaps
    apply hcomp.congr
    intro p hp
    show g₀ p = G (c.ψ p)
    change g₀ p = g₀ (c.φ (c.ψ p))
    obtain ⟨u, hu, rfl⟩ := hp
    rw [c.left u]

/-- The band step follows from a C¹ refined base at level `n` and the
same refined-base statement at every lower source level. -/
theorem ivlCellRefineContDiff_of_lower {S : OMinStructure} {n : ℕ}
    (hbase : C1RefinedBase S n)
    (hsource : ∀ {d : ℕ}, d < n → C1RefinedBase S (d + 1)) :
    IvlCellRefineContDiff S n := by
  classical
  intro d X f g hX hd hf hg hfd hgd hfg g₀ hg₀
  obtain ⟨cX, hcXdef, hcXpres⟩ := lemma_2_cell_preservation hX
  obtain ⟨Bs, hBcell, hBdisj, hBcov, hBreg⟩ :=
    exists_ivl_base_regular_decomposition (IsCell.definable S hX) cX hcXdef
      hfd hgd hfg hbase
  have hloc : ∀ B ∈ Bs, ∃ E : Finset (Set (Space (n + 1))),
      (∀ C' ∈ E, ∃ e : ℕ, IsCell S (n + 1) C' e ∧
        C' ⊆ {p : Space (n + 1) | init p ∈ B ∧
          f (init p) < (lastCoord p : EReal) ∧ (lastCoord p : EReal) < g (init p)}) ∧
      (∀ C' ∈ E, ∀ C'' ∈ E, C' ≠ C'' → Disjoint C' C'') ∧
      (∀ p ∈ {p : Space (n + 1) | init p ∈ B ∧
          f (init p) < (lastCoord p : EReal) ∧ (lastCoord p : EReal) < g (init p)},
        ∃ C' ∈ E, p ∈ C') ∧ ∀ C' ∈ E, ContDiffOn ℝ 1 g₀ C' := by
    intro B hB
    obtain ⟨e, hBe, hBX⟩ := hBcell B hB
    obtain ⟨hψ, ha, hb⟩ := hBreg B hB
    exact subdecomp_ivl_chart_piece cX hcXdef hcXpres hf hg hfd hgd hfg
      (IsCell.definable S hBe) hBX hψ ha hb (hsource (by omega)) g₀ hg₀
  choose E hE using hloc
  refine ⟨Bs.attach.biUnion (fun B => E B.1 B.2), ?_, ?_, ?_, ?_⟩
  · intro C' hC'
    obtain ⟨B, -, hCE⟩ := Finset.mem_biUnion.mp hC'
    rcases hE B.1 B.2 with ⟨hEc, -, -, -⟩
    obtain ⟨e, hCe, hCB⟩ := hEc C' hCE
    obtain ⟨be, hBe, hBX⟩ := hBcell B.1 B.2
    refine ⟨e, hCe, ?_⟩
    intro p hp
    exact ⟨hBX (hCB hp).1, (hCB hp).2⟩
  · intro C' hC' C'' hC'' hne
    obtain ⟨B₁, -, h₁⟩ := Finset.mem_biUnion.mp hC'
    obtain ⟨B₂, -, h₂⟩ := Finset.mem_biUnion.mp hC''
    by_cases hBB : B₁ = B₂
    · subst B₂
      rcases hE B₁.1 B₁.2 with ⟨-, hEd, -, -⟩
      exact hEd C' h₁ C'' h₂ hne
    · rw [Set.disjoint_left]
      intro p hp₁ hp₂
      rcases hE B₁.1 B₁.2 with ⟨hEc₁, -, -, -⟩
      rcases hE B₂.1 B₂.2 with ⟨hEc₂, -, -, -⟩
      obtain ⟨e₁, hCe₁, hsub₁⟩ := hEc₁ C' h₁
      obtain ⟨e₂, hCe₂, hsub₂⟩ := hEc₂ C'' h₂
      have hval : B₁.1 ≠ B₂.1 := fun h => hBB (Subtype.ext h)
      exact Set.disjoint_left.mp (hBdisj B₁.1 B₁.2 B₂.1 B₂.2 hval)
        (hsub₁ hp₁).1 (hsub₂ hp₂).1
  · intro p hp
    obtain ⟨B, hB, hpB⟩ := hBcov (init p) hp.1
    rcases hE B hB with ⟨-, -, hcover, -⟩
    obtain ⟨C', hC', hpC'⟩ := hcover p ⟨hpB, hp.2⟩
    exact ⟨C', Finset.mem_biUnion.mpr
      ⟨⟨B, hB⟩, Finset.mem_attach _ _, hC'⟩, hpC'⟩
  · intro C' hC'
    obtain ⟨B, -, hCE⟩ := Finset.mem_biUnion.mp hC'
    rcases hE B.1 B.2 with ⟨-, -, -, hcont⟩
    exact hcont C' hCE

/-- Strong induction closes the whole C¹ ladder in every positive dimension. -/
theorem c1RefinedBase_pos_all_proved (S : OMinStructure) :
    ∀ n : ℕ, 1 ≤ n → C1RefinedBase S n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro hn
      by_cases h1 : n = 1
      · subst n
        exact c1RefinedBase_one
      · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
        have hprev : C1RefinedBase S (m + 1) := ih (m + 1) (by omega) (by omega)
        have hivl : IvlCellRefineContDiff S (m + 1) :=
          ivlCellRefineContDiff_of_lower hprev (fun {d} hd =>
            ih (d + 1) (by omega) (by omega))
        have href : CellRefineContDiff S (m + 2) :=
          cellRefineContDiff_succ_of_c1RefinedBase hprev hivl
        exact c1RefinedBase_of_dense
          (cellDecompositionFam_of_piecewiseContinuity
            (piecewiseContinuity_succ_unconditional (m + 1)))
          (cellDecomposition_pos_unconditional (m + 2) (by omega))
          (DefinableFDeriv.denseContDiffOC_all S (m + 2)) href

/-- The band residue is unconditional at every positive level. -/
theorem ivlCellRefineContDiff_pos_all_proved (S : OMinStructure) :
    ∀ n : ℕ, 1 ≤ n → IvlCellRefineContDiff S n := by
  intro n hn
  exact ivlCellRefineContDiff_of_lower (c1RefinedBase_pos_all_proved S n hn)
    (fun {d} _ => c1RefinedBase_pos_all_proved S (d + 1) (by omega))

/-- In particular, the open two-dimensional band step is closed. -/
theorem ivlCellRefineContDiff_two_proved (S : OMinStructure) :
    IvlCellRefineContDiff S 2 :=
  ivlCellRefineContDiff_pos_all_proved S 2 (by omega)

/-- Piecewise C¹ cell decomposition in every positive dimension. -/
theorem piecewiseContDiff_pos_all_proved (S : OMinStructure) :
    ∀ n : ℕ, 1 ≤ n → PiecewiseContDiff S n := by
  intro n hn
  exact piecewiseContDiff_of_c1RefinedBase (c1RefinedBase_pos_all_proved S n hn)

end
end BandStep
end CountingOMinimal

#print axioms CountingOMinimal.BandStep.contDiff_ccK_one
#print axioms CountingOMinimal.BandStep.contDiffOn_ccKinv_one
#print axioms CountingOMinimal.BandStep.contDiffOn_ccSigInv_one
#print axioms CountingOMinimal.BandStep.contDiffOn_ccHinv_one
#print axioms CountingOMinimal.BandStep.contDiffOn_snocPt_one
#print axioms CountingOMinimal.BandStep.dmapOn_cellChart_inverse
#print axioms CountingOMinimal.BandStep.dRealOn_cellChart_inverse_apply
#print axioms CountingOMinimal.BandStep.exists_ivl_base_regular_decomposition
#print axioms CountingOMinimal.BandStep.subdecomp_ivl_chart_piece
#print axioms CountingOMinimal.BandStep.ivlCellRefineContDiff_of_lower
#print axioms CountingOMinimal.BandStep.c1RefinedBase_pos_all_proved
#print axioms CountingOMinimal.BandStep.ivlCellRefineContDiff_pos_all_proved
#print axioms CountingOMinimal.BandStep.ivlCellRefineContDiff_two_proved
#print axioms CountingOMinimal.BandStep.piecewiseContDiff_pos_all_proved
