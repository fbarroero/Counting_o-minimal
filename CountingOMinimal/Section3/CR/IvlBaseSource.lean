/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Cell preservation: the source cells of the `ivl` chart

Part of the cell-preservation / `CellRefine` chain of `docs/plan.md` §5o-octies;
swarm `smxdhmcy3` member `m4` (lemmas 2 and 3).
-/
import CountingOMinimal.Section3.DimCell
import CountingOMinimal.Section3.CR.M1Bridge

open Set Function Filter Topology
namespace CountingOMinimal
noncomputable section
variable {S : OMinStructure}

/-! ## 1. The chart of an `ivl` cell over a `0`-cell base -/

/-- The compressed `ivl` chart over a base chart of index `0`: `Space 1 → Space (m+1)`. -/
def ivlPhi0 {m : ℕ} {X : Set (Space m)} (c' : CellChart m 0 X) (f g : Space m → EReal)
    (u : Space (0 + 1)) : Space (m + 1) :=
  snocPt (c'.φ (init u))
    (ccOmega (ccEK (f (c'.φ (init u)))) (ccEK (g (c'.φ (init u)))) (lastCoord u))

/-- All points of `Space 0` are equal, so the chart of a `0`-cell is constant. -/
theorem ivlPhi0_apply {m : ℕ} {X : Set (Space m)} (c' : CellChart m 0 X) (f g : Space m → EReal)
    (u : Space (0 + 1)) :
    ivlPhi0 c' f g u =
      snocPt (c'.φ (fun i => i.elim0))
        (ccOmega (ccEK (f (c'.φ (fun i => i.elim0))))
          (ccEK (g (c'.φ (fun i => i.elim0)))) (u 0)) := by
  have h : init u = (fun i : Fin 0 => i.elim0) := by funext i; exact i.elim0
  have h0 : lastCoord u = u 0 := rfl
  simp only [ivlPhi0, h, h0]

/-- A point of `Space (0+1)` is determined by its coordinate. -/
theorem spaceOne_eq_fun {x : Space (0 + 1)} : x = fun _ : Fin (0 + 1) => x 0 := by
  funext i
  rw [show i = (0 : Fin (0 + 1)) from Fin.ext (by omega)]

/-- The point cell of `Space (0+1)` with coordinate `r`. -/
theorem singl_eq_pointCell {r : ℝ} :
    ({x : Space (0 + 1) | x 0 = r}) = ({(fun _ : Fin (0 + 1) => r)} : Set (Space (0 + 1))) := by
  ext x
  simp only [mem_ofPred_eq, mem_singleton_iff]
  exact ⟨fun h => spaceOne_eq_fun.trans (by rw [h]), fun h => by rw [h]⟩

/-! ## 2. A point source cell -/

/-- **The image of a point cell under the `ivl` chart** is a point cell (index `0`). -/
theorem image_isCell_ivlPhi_point {m : ℕ} {X : Set (Space m)} (c' : CellChart m 0 X)
    (f g : Space m → EReal) (r : ℝ) :
    ∃ e, IsCell S (m + 1) (ivlPhi0 c' f g '' {x : Space (0 + 1) | x 0 = r}) e := by
  refine ⟨0, ?_⟩
  rw [singl_eq_pointCell, image_singleton]
  exact IsCell.singleton _ (by omega)

/-! ## 3. The graph of a constant `EReal` endpoint over a point cell is definable -/

theorem definable_erealGraph_const {m : ℕ} (x₀ : Space m) (c : EReal) :
    S.Definable (m + 1) {p : Space (m + 1) | init p ∈ ({x₀} : Set (Space m)) ∧
      c = (lastCoord p : EReal)} := by
  have hcyl : S.Definable (m + 1) {p : Space (m + 1) | init p ∈ ({x₀} : Set (Space m))} :=
    S.definable_cons m (definable_singleton S x₀)
  rcases ereal_trichotomy c with rfl | ⟨r, rfl⟩ | rfl
  · have hempty : {p : Space (m + 1) | init p ∈ ({x₀} : Set (Space m)) ∧
        (⊥ : EReal) = (lastCoord p : EReal)} = ∅ := by
      ext p
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro _
      exact (EReal.coe_ne_bot (lastCoord p)).symm
    rw [hempty]
    exact S.definable_empty _
  · have hset : {p : Space (m + 1) | init p ∈ ({x₀} : Set (Space m)) ∧
        ((r : EReal) = (lastCoord p : EReal))}
        = {p : Space (m + 1) | init p ∈ ({x₀} : Set (Space m))} ∩
          {p : Space (m + 1) | lastCoord p = r} := by
      ext p
      simp only [mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, EReal.coe_injective h2.symm⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by rw [h2]⟩
    rw [hset]
    exact S.definable_inter hcyl (definable_lastCoord_eq' m r)
  · have hempty : {p : Space (m + 1) | init p ∈ ({x₀} : Set (Space m)) ∧
        (⊤ : EReal) = (lastCoord p : EReal)} = ∅ := by
      ext p
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro _
      exact (EReal.coe_ne_top (lastCoord p)).symm
    rw [hempty]
    exact S.definable_empty _

/-! ## 4. An interval source cell -/

/-- **The image of an interval cell under the `ivl` chart** is the vertical interval cell over the
base point, with the interpolated `EReal` endpoints `ccEKinj (A + σ̂ a (B-A))` and
`ccEKinj (A + σ̂ b (B-A))`, where `A = ccEK (f x₀)`, `B = ccEK (g x₀)` at the base point `x₀`. -/
theorem image_isCell_ivlPhi_interval {m : ℕ} (hm : 0 < m) {X : Set (Space m)}
    (c' : CellChart m 0 X) {f g : Space m → EReal} (hfg : ∀ x ∈ X, f x < g x)
    {a b : EReal} (hab : a < b) :
    ∃ e, IsCell S (m + 1)
      (ivlPhi0 c' f g '' {x : Space (0 + 1) | a < (x 0 : EReal) ∧ (x 0 : EReal) < b}) e := by
  classical
  set x₀ : Space m := c'.φ (fun i => i.elim0) with hx₀
  have hx₀X : x₀ ∈ X := c'.mapsTo (mem_univ _)
  set A : ℝ := ccEK (f x₀) with hA
  set B : ℝ := ccEK (g x₀) with hB
  have hAm : -1 ≤ A := (ccEK_mem (f x₀)).1
  have hBm : B ≤ 1 := (ccEK_mem (g x₀)).2
  have hAB : A < B := ccEK_strictMono (hfg x₀ hx₀X)
  set F : EReal := ccEKinj (A + ccSigHat a * (B - A)) with hF
  set G : EReal := ccEKinj (A + ccSigHat b * (B - A)) with hG
  have ham := ccSigHat_mem a
  have hbm := ccSigHat_mem b
  have hmemA : A + ccSigHat a * (B - A) ∈ Icc (-1 : ℝ) 1 := by
    refine ⟨?_, ?_⟩ <;> nlinarith [ham.1, ham.2, hAm, hBm]
  have hmemB : A + ccSigHat b * (B - A) ∈ Icc (-1 : ℝ) 1 := by
    refine ⟨?_, ?_⟩ <;> nlinarith [hbm.1, hbm.2, hAm, hBm]
  have hFG : F < G :=
    ccEKinj_strictMonoOn hmemA hmemB (by
      have := ccSigHat_strictMono hab
      nlinarith)
  -- the fibre image identity of m1, read at a real height
  have himg : ∀ t : ℝ, (((fun _ : Fin 1 => t) : Space 1) ∈
      (fun s : Space 1 => fun _ : Fin 1 => ccOmega A B (s 0)) ''
        {s : Space 1 | a < (s 0 : EReal) ∧ (s 0 : EReal) < b}
        ↔ (∃ s : ℝ, a < (s : EReal) ∧ (s : EReal) < b ∧ ccOmega A B s = t)) := by
    intro t
    simp only [mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨s, ⟨h1, h2⟩, hst⟩
      exact ⟨s 0, h1, h2, by simpa using congrFun hst 0⟩
    · rintro ⟨s, h1, h2, hst⟩
      exact ⟨fun _ => s, ⟨h1, h2⟩, by funext i; simpa using hst⟩
  have hsetE : (fun s : Space 1 => fun _ : Fin 1 => ccOmega A B (s 0)) ''
        {s : Space 1 | a < (s 0 : EReal) ∧ (s 0 : EReal) < b}
      = {v : Space 1 | F < (v 0 : EReal) ∧ (v 0 : EReal) < G} := by
    have h := image_ccOmega_Ioo (A := A) (B := B) hAm hBm hAB hab
    rw [← hF, ← hG] at h
    exact h
  have hkey : ∀ t : ℝ, (∃ s : ℝ, a < (s : EReal) ∧ (s : EReal) < b ∧ ccOmega A B s = t) ↔
      F < (t : EReal) ∧ (t : EReal) < G := by
    intro t
    rw [← himg t, hsetE]
    simp only [mem_ofPred_eq]
  have hset : ivlPhi0 c' f g '' {x : Space (0 + 1) | a < (x 0 : EReal) ∧ (x 0 : EReal) < b}
      = {p : Space (m + 1) | init p ∈ ({x₀} : Set (Space m)) ∧
          (fun _ => F) (init p) < (lastCoord p : EReal) ∧
            (lastCoord p : EReal) < (fun _ => G) (init p)} := by
    ext p
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [ivlPhi0_apply]
      have hkey' := hkey (ccOmega A B (u 0))
      have hub : a < ((u 0 : ℝ) : EReal) ∧ ((u 0 : ℝ) : EReal) < b := by
        simpa using hu
      obtain ⟨hF', hG'⟩ := hkey'.1 ⟨u 0, hub.1, hub.2, rfl⟩
      refine ⟨by rw [init_snocPt]; exact hx₀.symm, ?_, ?_⟩
      · rw [lastCoord_snocPt]
        exact hF'
      · rw [lastCoord_snocPt]
        exact hG'
    · rintro ⟨hinit, h1, h2⟩
      have hinit' : init p = x₀ := by simpa using hinit
      obtain ⟨s, hs1, hs2, hst⟩ :=
        (hkey (lastCoord p)).2 ⟨by simpa using h1, by simpa using h2⟩
      refine ⟨(fun _ : Fin (0 + 1) => s), ?_, ?_⟩
      · simpa using ⟨hs1, hs2⟩
      · rw [ivlPhi0_apply]
        rw [hst, ← hx₀, ← hinit']
        exact snocPt_init_lastCoord p
  rw [hset]
  exact ⟨1, IsCell.ivl (IsCell.singleton x₀ hm) continuousOn_const continuousOn_const
    (definable_erealGraph_const x₀ F) (definable_erealGraph_const x₀ G) (fun x _ => hFG)⟩

end
end CountingOMinimal

#print axioms CountingOMinimal.ivlPhi0_apply
#print axioms CountingOMinimal.image_isCell_ivlPhi_point
#print axioms CountingOMinimal.definable_erealGraph_const
#print axioms CountingOMinimal.image_isCell_ivlPhi_interval
