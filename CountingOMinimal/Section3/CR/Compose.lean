/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Composition of the base chart with the `graph` step

Part of the cell-preservation / `CellRefine` chain of `docs/plan.md` §5o-octies;
swarm `smxdhmcy3` member `m4` (lemmas 2 and 3).
-/
import CountingOMinimal.Section3.CR.M1Bridge
import CountingOMinimal.Section3.CR.GraphCase

open Set Function Filter Topology
namespace CountingOMinimal
noncomputable section
variable {S : OMinStructure}

/-! ## 1. The `graph` step in the bundled shape of m1's induction -/

/-- **The `graph` step of lemma 2**, with the induction hypothesis bundled as in
`IsCell.exists_definableCellChart_image_of_steps`. -/
theorem graph_step_bundled {n d : ℕ} {X : Set (Space n)} {f : Space n → ℝ}
    (hf : ContinuousOn f X)
    (hgr : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)})
    (ih : ∃ c' : CellChart n d X, S.Definable (d + n) (graphOf c'.φ) ∧ PreservesCells S c') :
    ∃ c : CellChart (n + 1) d {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)},
      S.Definable (d + (n + 1)) (graphOf c.φ) ∧ PreservesCells S c := by
  obtain ⟨c', hd, hp⟩ := ih
  obtain ⟨c, hdef, hpres⟩ := graph_step f c' hf hgr hd hp
  exact ⟨c, hdef, hpres⟩

/-! ## 2. Lemma 2 with the `ivl` step as the only hypothesis -/

/-- **Lemma 2 of four, modulo the `ivl` constructor.**  The `point`, `interval` (m1) and `graph`
(this file) steps are proved; `ivl` is the hypothesis, in the form m2 needs to supply. -/
theorem IsCell.exists_cellChart_definable_image_of_ivl_only
    (hivl : ∀ {n d : ℕ} {X : Set (Space n)} {f g : Space n → EReal}
      (_hf : ContinuousOn f X) (_hg : ContinuousOn g X)
      (_hfd : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
        f (init p) = (lastCoord p : EReal)})
      (_hgd : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
        g (init p) = (lastCoord p : EReal)})
      (_hfg : ∀ x ∈ X, f x < g x)
      (_ih : ∃ c' : CellChart n d X, S.Definable (d + n) (graphOf c'.φ) ∧ PreservesCells S c'),
      ∃ c : CellChart (n + 1) (d + 1) {p : Space (n + 1) | init p ∈ X ∧
        f (init p) < (lastCoord p : EReal) ∧ (lastCoord p : EReal) < g (init p)},
        S.Definable ((d + 1) + (n + 1)) (graphOf c.φ) ∧ PreservesCells S c) :
    ∀ {n d : ℕ} {C : Set (Space n)}, IsCell S n C d →
      ∃ c : CellChart n d C, S.Definable (d + n) (graphOf c.φ) ∧ PreservesCells S c :=
  IsCell.exists_definableCellChart_image_of_steps
    (hgraph := fun hf hd ih => graph_step_bundled hf hd ih) hivl

/-- **Lemma 2 modulo `ivl`, in the `DMapOn` form lemma 3 consumes**: the chart map is definable
on all of `Space d` and the chart preserves cells. -/
theorem IsCell.exists_dmapOn_chart_preserving_of_ivl
    (hivl : ∀ {n d : ℕ} {X : Set (Space n)} {f g : Space n → EReal}
      (_hf : ContinuousOn f X) (_hg : ContinuousOn g X)
      (_hfd : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
        f (init p) = (lastCoord p : EReal)})
      (_hgd : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
        g (init p) = (lastCoord p : EReal)})
      (_hfg : ∀ x ∈ X, f x < g x)
      (_ih : ∃ c' : CellChart n d X, S.Definable (d + n) (graphOf c'.φ) ∧ PreservesCells S c'),
      ∃ c : CellChart (n + 1) (d + 1) {p : Space (n + 1) | init p ∈ X ∧
        f (init p) < (lastCoord p : EReal) ∧ (lastCoord p : EReal) < g (init p)},
        S.Definable ((d + 1) + (n + 1)) (graphOf c.φ) ∧ PreservesCells S c) :
    ∀ {n d : ℕ} {C : Set (Space n)}, IsCell S n C d →
      ∃ c : CellChart n d C, DMapOn S univ c.φ ∧ PreservesCells S c :=
  IsCell.exists_chart_preserving_of_steps
    (hgraph := fun hf hd ih => graph_step_bundled hf hd ih) hivl

end
end CountingOMinimal

#print axioms CountingOMinimal.graph_step_bundled
#print axioms CountingOMinimal.IsCell.exists_cellChart_definable_image_of_ivl_only
#print axioms CountingOMinimal.IsCell.exists_dmapOn_chart_preserving_of_ivl
