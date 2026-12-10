/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Cell preservation: the `ivl` constructor

Part of the cell-preservation / `CellRefine` chain of `docs/plan.md` §5o-octies;
swarm `smxdhmcy3` member `m4` (lemmas 2 and 3).
-/
import CountingOMinimal.Section3.CR.M2Bridge
import CountingOMinimal.Section3.CR.IvlBaseSource
import CountingOMinimal.Section3.CR.M4Bridge

open Set Function Filter Topology
namespace CountingOMinimal
noncomputable section
variable {S : OMinStructure}

/-! ## 1. The compressed `ivl` chart -/

/-- **The `ivl` chart** of the region `f < last < g` over `X`, off a chart of `X`. -/
def ivlChart {n d : ℕ} {X : Set (Space n)} (c' : CellChart n d X) {f g : Space n → EReal}
    (hf : ContinuousOn f X) (hg : ContinuousOn g X) (hfg : ∀ x ∈ X, f x < g x) :
    CellChart (n + 1) (d + 1) {p : Space (n + 1) | init p ∈ X ∧
      f (init p) < (lastCoord p : EReal) ∧ (lastCoord p : EReal) < g (init p)} where
  φ := fun u => snocPt (c'.φ (init u))
    (ccOmega (ccEK (f (c'.φ (init u)))) (ccEK (g (c'.φ (init u)))) (lastCoord u))
  ψ := fun p => snocPt (c'.ψ (init p))
    (ccHinv (ccEK (f (c'.φ (c'.ψ (init p))))) (ccEK (g (c'.φ (c'.ψ (init p)))))
      (lastCoord p))
  contφ := by
    have hfφ : Continuous (fun u : Space d => f (c'.φ u)) :=
      hf.comp_continuous c'.contφ (fun u => c'.mapsTo (mem_univ u))
    have hgφ : Continuous (fun u : Space d => g (c'.φ u)) :=
      hg.comp_continuous c'.contφ (fun u => c'.mapsTo (mem_univ u))
    have hAcont : Continuous (fun u : Space d => ccEK (f (c'.φ u))) := ccEK_continuous.comp hfφ
    have hBcont : Continuous (fun u : Space d => ccEK (g (c'.φ u))) := ccEK_continuous.comp hgφ
    have homeg : Continuous (fun u : Space (d + 1) =>
        ccOmega (ccEK (f (c'.φ (init u)))) (ccEK (g (c'.φ (init u)))) (lastCoord u)) :=
      ccOmega_continuous (hAcont.comp continuous_init) (hBcont.comp continuous_init)
        continuous_lastCoord
        (fun u => ccEK_strictMono (hfg _ (c'.mapsTo (mem_univ (init u)))))
        (fun u => (ccEK_mem _).1) (fun u => (ccEK_mem _).2)
    exact Continuous.comp continuous_snocPt
      ((Continuous.comp c'.contφ continuous_init).prodMk homeg)
  contψ := by
    intro p hp
    have hAcont : Continuous (fun u : Space d => ccEK (f (c'.φ u))) :=
      ccEK_continuous.comp (hf.comp_continuous c'.contφ (fun u => c'.mapsTo (mem_univ u)))
    have hBcont : Continuous (fun u : Space d => ccEK (g (c'.φ u))) :=
      ccEK_continuous.comp (hg.comp_continuous c'.contφ (fun u => c'.mapsTo (mem_univ u)))
    have hAB : ∀ u : Space d, ccEK (f (c'.φ u)) < ccEK (g (c'.φ u)) :=
      fun u => ccEK_strictMono (hfg _ (c'.mapsTo (mem_univ u)))
    have h1 : ContinuousOn (fun p : Space (n + 1) => c'.ψ (init p))
        {p : Space (n + 1) | init p ∈ X ∧ f (init p) < (lastCoord p : EReal) ∧
          (lastCoord p : EReal) < g (init p)} :=
      ContinuousOn.comp c'.contψ continuous_init.continuousOn (fun p hp => hp.1)
    have h2 : ContinuousOn (fun p : Space (n + 1) => ccEK (f (c'.φ (c'.ψ (init p)))))
        {p : Space (n + 1) | init p ∈ X ∧ f (init p) < (lastCoord p : EReal) ∧
          (lastCoord p : EReal) < g (init p)} :=
      hAcont.comp_continuousOn h1
    have h3 : ContinuousOn (fun p : Space (n + 1) => ccEK (g (c'.φ (c'.ψ (init p)))))
        {p : Space (n + 1) | init p ∈ X ∧ f (init p) < (lastCoord p : EReal) ∧
          (lastCoord p : EReal) < g (init p)} :=
      hBcont.comp_continuousOn h1
    have h4 : ContinuousOn (fun p : Space (n + 1) =>
        ccHinv (ccEK (f (c'.φ (c'.ψ (init p))))) (ccEK (g (c'.φ (c'.ψ (init p)))))
          (lastCoord p))
        {p : Space (n + 1) | init p ∈ X ∧ f (init p) < (lastCoord p : EReal) ∧
          (lastCoord p : EReal) < g (init p)} := by
      refine ccHinv_continuousOn h2 h3 continuous_lastCoord.continuousOn
        (fun p _ => hAB _) (fun p hp => ?_) (fun p hp => ?_)
      · have h1 : c'.φ (c'.ψ (init p)) = init p := c'.right (init p) hp.1
        rw [h1]
        exact ccEK_lt_ccK_of_lt hp.2.1
      · have h1 : c'.φ (c'.ψ (init p)) = init p := c'.right (init p) hp.1
        rw [h1]
        exact ccK_lt_ccEK_of_lt hp.2.2
    exact (Continuous.comp_continuousOn continuous_snocPt (h1.prodMk h4)).continuousWithinAt hp
  mapsTo := by
    intro u _
    have hx : c'.φ (init u) ∈ X := c'.mapsTo (mem_univ (init u))
    have hAB : ccEK (f (c'.φ (init u))) < ccEK (g (c'.φ (init u))) :=
      ccEK_strictMono (hfg _ hx)
    have hm := ccOmega_mem (ccEK_mem _).1 (ccEK_mem _).2 hAB (s := lastCoord u)
    exact ⟨by simpa using hx, by
      simpa only [init_snocPt, lastCoord_snocPt] using lt_of_ccEK_lt_ccK hm.1, by
      simpa only [init_snocPt, lastCoord_snocPt] using lt_of_ccK_lt_ccEK hm.2⟩
  left := by
    intro u
    have hAB : ccEK (f (c'.φ (init u))) < ccEK (g (c'.φ (init u))) :=
      ccEK_strictMono (hfg _ (c'.mapsTo (mem_univ (init u))))
    have key : ccHinv (ccEK (f (c'.φ (init u)))) (ccEK (g (c'.φ (init u))))
        (ccOmega (ccEK (f (c'.φ (init u)))) (ccEK (g (c'.φ (init u)))) (lastCoord u))
        = lastCoord u :=
      ccHinv_ccOmega (ccEK_mem _).1 (ccEK_mem _).2 hAB
    simp only [init_snocPt, lastCoord_snocPt, c'.left, key, snocPt_init_lastCoord]
  right := by
    intro p hp
    have h1 : c'.φ (c'.ψ (init p)) = init p := c'.right (init p) hp.1
    have hAB : ccEK (f (c'.φ (c'.ψ (init p)))) < ccEK (g (c'.φ (c'.ψ (init p)))) := by
      rw [h1]
      exact ccEK_strictMono (hfg _ hp.1)
    have hlo : ccEK (f (c'.φ (c'.ψ (init p)))) < ccK (lastCoord p) := by
      rw [h1]; exact ccEK_lt_ccK_of_lt hp.2.1
    have hhi : ccK (lastCoord p) < ccEK (g (c'.φ (c'.ψ (init p)))) := by
      rw [h1]; exact ccK_lt_ccEK_of_lt hp.2.2
    have key := ccOmega_ccHinv (ccEK_mem _).1 (ccEK_mem _).2 hAB hlo hhi
    rw [h1] at key
    simp only [init_snocPt, lastCoord_snocPt, h1, key, snocPt_init_lastCoord]

@[simp]
theorem ivlChart_φ {n d : ℕ} {X : Set (Space n)} (c' : CellChart n d X) {f g : Space n → EReal}
    (hf : ContinuousOn f X) (hg : ContinuousOn g X) (hfg : ∀ x ∈ X, f x < g x) :
    (ivlChart c' hf hg hfg).φ = ivlPhi c' f g := rfl

/-- **The `ivl` chart is definable**, from the base chart's definability and the definability of
the two endpoint graphs (the landed `dmapOn_ivl_chart`). -/
theorem ivlChart_definable {n d : ℕ} {X : Set (Space n)} (c' : CellChart n d X)
    {f g : Space n → EReal} (hf : ContinuousOn f X) (hg : ContinuousOn g X)
    (hfg : ∀ x ∈ X, f x < g x)
    (hc'd : S.Definable (d + n) (graphOf c'.φ))
    (hfd : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
      f (init p) = (lastCoord p : EReal)})
    (hgd : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
      g (init p) = (lastCoord p : EReal)}) :
    S.Definable ((d + 1) + (n + 1)) (graphOf (ivlChart c' hf hg hfg).φ) := by
  rw [ivlChart_φ]
  exact graphOf_of_dmapOn_univ (dmapOn_ivl_chart (S := S) (f := f) (g := g)
    (dmapOn_univ_of_graphOf hc'd) (fun u => c'.mapsTo (mem_univ u)) hfd hgd hfg)


/-! ## 2. Cell preservation for the `ivl` chart -/

/-- The `m = 0` case of an interval source cell: the image is an honest interval cell of
`Space 1` (there is no base point to carry). -/
theorem image_isCell_ivlPhi_interval_zero {X : Set (Space 0)} (c' : CellChart 0 0 X)
    {f g : Space 0 → EReal} (hfg : ∀ x ∈ X, f x < g x) {a b : EReal} (hab : a < b) :
    ∃ e, IsCell S (0 + 1)
      (ivlPhi0 c' f g '' {x : Space (0 + 1) | a < (x 0 : EReal) ∧ (x 0 : EReal) < b}) e := by
  classical
  set x₀ : Space 0 := fun i => i.elim0 with hx₀
  have hφx : ∀ u : Space 0, c'.φ u = x₀ := fun u => by funext i; exact i.elim0
  have hx₀X : x₀ ∈ X := hφx x₀ ▸ c'.mapsTo (mem_univ x₀)
  set F : EReal := ccEKinj (ccEK (f x₀) + ccSigHat a * (ccEK (g x₀) - ccEK (f x₀))) with hF
  set G : EReal := ccEKinj (ccEK (f x₀) + ccSigHat b * (ccEK (g x₀) - ccEK (f x₀))) with hG
  have hAm : -1 ≤ ccEK (f x₀) := (ccEK_mem (f x₀)).1
  have hBm : ccEK (g x₀) ≤ 1 := (ccEK_mem (g x₀)).2
  have hAB : ccEK (f x₀) < ccEK (g x₀) := ccEK_strictMono (hfg x₀ hx₀X)
  have ham := ccSigHat_mem a
  have hbm := ccSigHat_mem b
  have hmemA : ccEK (f x₀) + ccSigHat a * (ccEK (g x₀) - ccEK (f x₀)) ∈ Icc (-1 : ℝ) 1 := by
    refine ⟨?_, ?_⟩ <;> nlinarith [ham.1, ham.2, hAm, hBm]
  have hmemB : ccEK (f x₀) + ccSigHat b * (ccEK (g x₀) - ccEK (f x₀)) ∈ Icc (-1 : ℝ) 1 := by
    refine ⟨?_, ?_⟩ <;> nlinarith [hbm.1, hbm.2, hAm, hBm]
  have hFG : F < G :=
    ccEKinj_strictMonoOn hmemA hmemB (by
      have := ccSigHat_strictMono hab
      nlinarith)
  have hconst : ivlPhi0 c' f g =
      (fun s : Space (0 + 1) => fun _ : Fin (0 + 1) => ccOmega (ccEK (f x₀)) (ccEK (g x₀)) (s 0)) := by
    funext u
    rw [ivlPhi0_apply, hφx]
    have hsp : snocPt x₀ (ccOmega (ccEK (f x₀)) (ccEK (g x₀)) (u 0))
        = fun _ : Fin (0 + 1) => ccOmega (ccEK (f x₀)) (ccEK (g x₀)) (u 0) := by
      funext i
      rw [show i = (Fin.last 0 : Fin (0 + 1)) from Fin.ext (by simp)]
      simp only [snocPt, Fin.val_last, dite_eq_right (Nat.lt_irrefl 0)]
    rw [hsp]
  rw [hconst]
  have h := image_ccOmega_Ioo (A := ccEK (f x₀)) (B := ccEK (g x₀)) hAm hBm hAB hab
  rw [← hF, ← hG] at h
  refine ⟨1, ?_⟩
  rw [h]
  exact IsCell.interval F G hFG

/-- **Cell preservation for the `ivl` chart**, from the base chart's preservation. -/
theorem ivlChart_preserves {n d : ℕ} {X : Set (Space n)} (c' : CellChart n d X)
    {f g : Space n → EReal} (hf : ContinuousOn f X) (hg : ContinuousOn g X)
    (hfg : ∀ x ∈ X, f x < g x)
    (hφ' : DMapOn S univ c'.φ)
    (hfd : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
      f (init p) = (lastCoord p : EReal)})
    (hgd : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
      g (init p) = (lastCoord p : EReal)})
    (hims : ∀ {E : Set (Space d)} {e : ℕ}, IsCell S d E e → ∃ e', IsCell S n (c'.φ '' E) e')
    {E : Set (Space (d + 1))} {e : ℕ} (hE : IsCell S (d + 1) E e) :
    ∃ e', IsCell S (n + 1) ((ivlChart c' hf hg hfg).φ '' E) e' := by
  rw [ivlChart_φ]
  have hdm : DMapOn S univ (ivlPhi c' f g) :=
    dmapOn_ivl_chart (S := S) hφ' (fun u => c'.mapsTo (mem_univ u)) hfd hgd hfg
  cases hE with
  | point r =>
      exact image_isCell_ivlPhi_point c' f g r
  | interval a b hab =>
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        exact image_isCell_ivlPhi_interval_zero c' hfg hab
      · exact image_isCell_ivlPhi_interval hn c' hfg hab
  | graph hX' hf' hd' =>
      exact image_isCell_graph_source (m := n) (d' := d) (c' := c') (f := f) (g := g)
        hdm hf hg hfg hims hX' hf' hd'
  | ivl hX' hf' hg' hfd' hgd' hfg' =>
      exact image_isCell_ivl_source (m := n) (d' := d) (c' := c') (f := f) (g := g)
        hφ' hdm hf hg hfg hfd hgd hims hX' hf' hg' hfd' hgd' hfg'

/-! ## 3. The `ivl` step in the form the induction consumes -/

/-- **The `ivl` constructor of lemma 2**: one chart of the strip, definable and cell-preserving,
from the base cell's chart. -/
theorem ivl_isCellImg {m d : ℕ} {X : Set (Space m)} {f g : Space m → EReal}
    (hf : ContinuousOn f X) (hg : ContinuousOn g X)
    (hfd : S.Definable (m + 1) {p : Space (m + 1) | init p ∈ X ∧
      f (init p) = (lastCoord p : EReal)})
    (hgd : S.Definable (m + 1) {p : Space (m + 1) | init p ∈ X ∧
      g (init p) = (lastCoord p : EReal)})
    (hfg : ∀ x ∈ X, f x < g x) (ih : IsCellImg S m d X) :
    IsCellImg S (m + 1) (d + 1) {p : Space (m + 1) | init p ∈ X ∧
      f (init p) < (lastCoord p : EReal) ∧ (lastCoord p : EReal) < g (init p)} := by
  obtain ⟨c', hc'd, hc'p⟩ := ih
  refine ⟨ivlChart c' hf hg hfg, ivlChart_definable c' hf hg hfg hc'd hfd hgd, ?_⟩
  intro E e hE
  exact ivlChart_preserves c' hf hg hfg (dmapOn_univ_of_graphOf hc'd) hfd hgd hc'p hE

end
end CountingOMinimal

#print axioms CountingOMinimal.ivlChart_definable
#print axioms CountingOMinimal.image_isCell_ivlPhi_interval_zero
#print axioms CountingOMinimal.ivlChart_preserves
#print axioms CountingOMinimal.ivl_isCellImg
