/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Cell preservation: the `graph` constructor

Part of the cell-preservation / `CellRefine` chain of `docs/plan.md` §5o-octies;
swarm `smxdhmcy3` member `m4` (lemmas 2 and 3).
-/
import CountingOMinimal.Section3.CellChartDefinable

open Set Function Filter Topology
namespace CountingOMinimal
noncomputable section
variable {S : OMinStructure}

/-! ## 1. The image of a set under the `graph` chart -/

/-- The `graph` chart sends a set of parameters to the graph of `f` over the base image. -/
theorem image_graphChart {n d : ℕ} (φ' : Space d → Space n) (f : Space n → ℝ)
    (E : Set (Space d)) :
    (fun u : Space d => snocPt (φ' u) (f (φ' u))) '' E
      = {p : Space (n + 1) | init p ∈ φ' '' E ∧ lastCoord p = f (init p)} := by
  ext p
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu, (init_snocPt _ _).symm⟩, by rw [lastCoord_snocPt, init_snocPt]⟩
  · rintro ⟨⟨u, hu, hup⟩, hlast⟩
    refine ⟨u, hu, ?_⟩
    show snocPt (φ' u) (f (φ' u)) = p
    rw [hup, ← hlast, snocPt_init_lastCoord]

/-! ## 2. Definability of the graph of `f` over a definable subset of its domain -/

/-- The graph of `f` over a definable subset `Y` of `X` is definable, if it is over `X`. -/
theorem definable_graphOn_subset {n : ℕ} {X Y : Set (Space n)} {f : Space n → ℝ}
    (hY : Y ⊆ X)
    (hgr : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)})
    (hYd : S.Definable n Y) :
    S.Definable (n + 1) {p : Space (n + 1) | init p ∈ Y ∧ lastCoord p = f (init p)} := by
  have hcyl : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ Y} := S.definable_cons n hYd
  have h := S.definable_inter hgr hcyl
  have hset : ({p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)} ∩
      {p : Space (n + 1) | init p ∈ Y})
      = {p : Space (n + 1) | init p ∈ Y ∧ lastCoord p = f (init p)} := by
    ext p
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨-, h2⟩, h1⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨hY h1, h2⟩, h1⟩
  rwa [hset] at h

/-- The image of a definable set under a definable map with full domain is definable. -/
theorem definable_image_univ {d n : ℕ} {φ : Space d → Space n} (hφ : DMapOn S univ φ)
    {E : Set (Space d)} (hE : S.Definable d E) : S.Definable n (φ '' E) := by
  have h := definableMap_image (S := S) (D := univ) (φ := φ) hE hφ
  rwa [inter_univ] at h

/-! ## 3. The `graph` case of cell preservation -/

/-- **Cell preservation for the `graph` chart.**  If the base image `φ' '' E` of a cell `E` is a
cell, then so is the image of `E` under the graph chart, with the same index. -/
theorem exists_isCell_image_graphChart {n d : ℕ} {X : Set (Space n)} {f : Space n → ℝ}
    {φ' : Space d → Space n} (hmaps : ∀ u, φ' u ∈ X) (hφd : DMapOn S univ φ')
    (hf : ContinuousOn f X)
    (hgr : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)})
    {E : Set (Space d)} {e : ℕ} (hE : IsCell S d E e)
    (hEim : ∃ e', IsCell S n (φ' '' E) e') :
    ∃ e', IsCell S (n + 1) ((fun u => snocPt (φ' u) (f (φ' u))) '' E) e' := by
  obtain ⟨e', he'⟩ := hEim
  refine ⟨e', ?_⟩
  rw [image_graphChart]
  have him : S.Definable n (φ' '' E) := definable_image_univ hφd (IsCell.definable S hE)
  have hsub : φ' '' E ⊆ X := image_subset_iff.2 (fun u _ => hmaps u)
  exact IsCell.graph he' (hf.mono hsub) (definable_graphOn_subset hsub hgr him)

/-! ## 4. The chart itself, and its definability -/

/-- **The graph chart**: the compression-free chart of a `graph` cell, built from the chart of
its base. -/
def graphChart {n d : ℕ} {X : Set (Space n)} (c' : CellChart n d X) (f : Space n → ℝ)
    (hf : ContinuousOn f X) :
    CellChart (n + 1) d {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)} where
  φ := fun u => snocPt (c'.φ u) (f (c'.φ u))
  ψ := fun p => c'.ψ (init p)
  contφ := Continuous.comp continuous_snocPt
    (c'.contφ.prodMk (hf.comp_continuous c'.contφ (fun u => c'.mapsTo (mem_univ u))))
  contψ := ContinuousOn.comp c'.contψ continuous_init.continuousOn (fun p hp => hp.1)
  mapsTo := fun u _ => ⟨by simpa using c'.mapsTo (mem_univ u), by simp⟩
  left := fun u => by
    show c'.ψ (init (snocPt (c'.φ u) (f (c'.φ u)))) = u
    rw [init_snocPt]
    exact c'.left u
  right := fun p hp => by
    show snocPt (c'.φ (c'.ψ (init p))) (f (c'.φ (c'.ψ (init p)))) = p
    rw [c'.right (init p) hp.1, ← hp.2]
    exact snocPt_init_lastCoord p

@[simp]
theorem graphChart_φ {n d : ℕ} {X : Set (Space n)} (c' : CellChart n d X) (f : Space n → ℝ)
    (hf : ContinuousOn f X) :
    (graphChart c' f hf).φ = fun u => snocPt (c'.φ u) (f (c'.φ u)) := rfl

/-- **The graph chart is definable**, given a definable base chart. -/
theorem graphChart_definable {n d : ℕ} {X : Set (Space n)} (c' : CellChart n d X)
    (f : Space n → ℝ) (hf : ContinuousOn f X)
    (hd : S.Definable (d + n) (graphOf c'.φ))
    (hgr : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)}) :
    S.Definable (d + (n + 1)) (graphOf (graphChart c' f hf).φ) := by
  have hφ' : DMapOn S univ c'.φ := dmapOn_univ_of_graphOf hd
  have hs_def : S.Definable (d + 1) (graphOn (fun u : Space d => f (c'.φ u))) :=
    definable_graphOn_comp_sub hφ' (fun u => c'.mapsTo (mem_univ u)) hgr
  have hdm : DMapOn S univ (fun u : Space d => snocPt (c'.φ u) (f (c'.φ u))) :=
    definable_snocPtPair (S := S) hφ' hs_def
  exact graphOf_of_dmapOn_univ hdm

/-- **The `graph` step of lemma 2** in the form the induction consumes: one chart, both
properties (definable, cell-preserving). -/
theorem graph_step {n d : ℕ} {X : Set (Space n)} (f : Space n → ℝ) (c' : CellChart n d X)
    (hf : ContinuousOn f X)
    (hgr : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)})
    (hd : S.Definable (d + n) (graphOf c'.φ))
    (ih : ∀ {E : Set (Space d)} {e : ℕ}, IsCell S d E e → ∃ e', IsCell S n (c'.φ '' E) e') :
    ∃ c : CellChart (n + 1) d {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)},
      S.Definable (d + (n + 1)) (graphOf c.φ) ∧
        ∀ {E : Set (Space d)} {e : ℕ}, IsCell S d E e → ∃ e', IsCell S (n + 1) (c.φ '' E) e' := by
  refine ⟨graphChart c' f hf, graphChart_definable c' f hf hd hgr, ?_⟩
  intro E e hE
  exact exists_isCell_image_graphChart (φ' := c'.φ) (fun u => c'.mapsTo (mem_univ u))
    (dmapOn_univ_of_graphOf hd) hf hgr hE (ih hE)

/-! ## 5. The `point` step is vacuous -/

/-- The `point` step of lemma 2, with the cell preservation vacuous: there is no cell of `ℝ⁰`
(`isCell_zero_false`), so the domain of the point chart carries no source cell. -/
theorem point_step (r : ℝ) :
    ∃ c : CellChart 1 0 {x : Space 1 | x 0 = r},
      S.Definable (0 + 1) (graphOf c.φ) ∧
        ∀ {E : Set (Space 0)} {e : ℕ}, IsCell S 0 E e → ∃ e', IsCell S 1 (c.φ '' E) e' := by
  obtain ⟨c, hc⟩ := exists_definableCellChart_point (S := S) r
  exact ⟨c, hc, fun hE => (isCell_zero_false hE).elim⟩

/-! ## 6. Lemma 2 from its four constructor steps -/

/-- **Lemma 2 of four, assembled.**  If the four constructor steps are available in the
chart-carrying form (one chart with both properties: definable and cell-preserving), then every
cell has such a chart. -/
theorem IsCell.exists_cellChart_definable_image_of
    (hpoint : ∀ r : ℝ, ∃ c : CellChart 1 0 {x : Space 1 | x 0 = r},
      S.Definable (0 + 1) (graphOf c.φ) ∧
        ∀ {E : Set (Space 0)} {e : ℕ}, IsCell S 0 E e → ∃ e', IsCell S 1 (c.φ '' E) e')
    (hinterval : ∀ {a b : EReal} (_hab : a < b),
      ∃ c : CellChart 1 1 {x : Space 1 | a < (x 0 : EReal) ∧ (x 0 : EReal) < b},
        S.Definable (1 + 1) (graphOf c.φ) ∧
          ∀ {E : Set (Space 1)} {e : ℕ}, IsCell S 1 E e → ∃ e', IsCell S 1 (c.φ '' E) e')
    (hgraph : ∀ {n d : ℕ} {X : Set (Space n)} {f : Space n → ℝ} (_hf : ContinuousOn f X)
      (_hgr : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)})
      (c' : CellChart n d X), S.Definable (d + n) (graphOf c'.φ) →
      (∀ {E : Set (Space d)} {e : ℕ}, IsCell S d E e → ∃ e', IsCell S n (c'.φ '' E) e') →
      ∃ c : CellChart (n + 1) d {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)},
        S.Definable (d + (n + 1)) (graphOf c.φ) ∧
          ∀ {E : Set (Space d)} {e : ℕ}, IsCell S d E e → ∃ e', IsCell S (n + 1) (c.φ '' E) e')
    (hivl : ∀ {n d : ℕ} {X : Set (Space n)} {f g : Space n → EReal}
      (_hf : ContinuousOn f X) (_hg : ContinuousOn g X)
      (_hfd : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
        f (init p) = (lastCoord p : EReal)})
      (_hgd : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
        g (init p) = (lastCoord p : EReal)})
      (_hfg : ∀ x ∈ X, f x < g x) (c' : CellChart n d X), S.Definable (d + n) (graphOf c'.φ) →
      (∀ {E : Set (Space d)} {e : ℕ}, IsCell S d E e → ∃ e', IsCell S n (c'.φ '' E) e') →
      ∃ c : CellChart (n + 1) (d + 1) {p : Space (n + 1) | init p ∈ X ∧
        f (init p) < (lastCoord p : EReal) ∧ (lastCoord p : EReal) < g (init p)},
        S.Definable ((d + 1) + (n + 1)) (graphOf c.φ) ∧
          ∀ {E : Set (Space (d + 1))} {e : ℕ}, IsCell S (d + 1) E e →
            ∃ e', IsCell S (n + 1) (c.φ '' E) e') :
    ∀ {n d : ℕ} {C : Set (Space n)}, IsCell S n C d →
      ∃ c : CellChart n d C, S.Definable (d + n) (graphOf c.φ) ∧
        ∀ {E : Set (Space d)} {e : ℕ}, IsCell S d E e → ∃ e', IsCell S n (c.φ '' E) e' := by
  intro n d C hC
  induction hC with
  | point r => exact hpoint r
  | interval a b hab => exact hinterval hab
  | graph hX hf hd ih =>
      obtain ⟨c', hc'd, hc'p⟩ := ih
      exact hgraph hf hd c' hc'd hc'p
  | ivl hX hf hg hfd hgd hfg ih =>
      obtain ⟨c', hc'd, hc'p⟩ := ih
      exact hivl hf hg hfd hgd hfg c' hc'd hc'p

/-- **Lemma 2 of four**, with the `graph` and `point` steps discharged: what is left is the
`interval` chart and the `ivl` chart. -/
theorem IsCell.exists_cellChart_definable_image_of_ivl
    (hinterval : ∀ {a b : EReal} (_hab : a < b),
      ∃ c : CellChart 1 1 {x : Space 1 | a < (x 0 : EReal) ∧ (x 0 : EReal) < b},
        S.Definable (1 + 1) (graphOf c.φ) ∧
          ∀ {E : Set (Space 1)} {e : ℕ}, IsCell S 1 E e → ∃ e', IsCell S 1 (c.φ '' E) e')
    (hivl : ∀ {n d : ℕ} {X : Set (Space n)} {f g : Space n → EReal}
      (_hf : ContinuousOn f X) (_hg : ContinuousOn g X)
      (_hfd : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
        f (init p) = (lastCoord p : EReal)})
      (_hgd : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
        g (init p) = (lastCoord p : EReal)})
      (_hfg : ∀ x ∈ X, f x < g x) (c' : CellChart n d X), S.Definable (d + n) (graphOf c'.φ) →
      (∀ {E : Set (Space d)} {e : ℕ}, IsCell S d E e → ∃ e', IsCell S n (c'.φ '' E) e') →
      ∃ c : CellChart (n + 1) (d + 1) {p : Space (n + 1) | init p ∈ X ∧
        f (init p) < (lastCoord p : EReal) ∧ (lastCoord p : EReal) < g (init p)},
        S.Definable ((d + 1) + (n + 1)) (graphOf c.φ) ∧
          ∀ {E : Set (Space (d + 1))} {e : ℕ}, IsCell S (d + 1) E e →
            ∃ e', IsCell S (n + 1) (c.φ '' E) e') :
    ∀ {n d : ℕ} {C : Set (Space n)}, IsCell S n C d →
      ∃ c : CellChart n d C, S.Definable (d + n) (graphOf c.φ) ∧
        ∀ {E : Set (Space d)} {e : ℕ}, IsCell S d E e → ∃ e', IsCell S n (c.φ '' E) e' :=
  IsCell.exists_cellChart_definable_image_of
    (fun r => point_step r) hinterval
    (fun hf hgr c' hd ih => graph_step _ c' hf hgr hd ih) hivl

end
end CountingOMinimal

#print axioms CountingOMinimal.image_graphChart
#print axioms CountingOMinimal.definable_graphOn_subset
#print axioms CountingOMinimal.definable_image_univ
#print axioms CountingOMinimal.exists_isCell_image_graphChart
#print axioms CountingOMinimal.graphChart_definable
#print axioms CountingOMinimal.graph_step
#print axioms CountingOMinimal.point_step
#print axioms CountingOMinimal.IsCell.exists_cellChart_definable_image_of
#print axioms CountingOMinimal.IsCell.exists_cellChart_definable_image_of_ivl
