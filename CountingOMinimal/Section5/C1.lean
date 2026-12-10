/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: from C¹ regularity to countable Lipschitz rectification

Paper: F. Barroero and M. Widmer, *Counting Lattice Points and O-Minimal Structures*,
IMRN 2014, §5, Definition 5.5 and Proposition 5.6.

Definition 5.5 asks a set to be covered up to `H^j`-null error by countably many images of
bounded subsets of `ℝ^j` under Lipschitz maps.  This file proves that **C¹ regularity supplies
that cover**: on an open set a `C¹` map is locally Lipschitz (`ContDiffAt.exists_lipschitzOnWith`),
and on a second-countable space a Lindelöf argument turns the local neighbourhoods into a
countable exact cover by bounded Lipschitz pieces.  No global derivative bound is needed, no
exceptional set appears, and no o-minimality is used.

Consequently (`CellChart.countableJRectification_of_contDiff`) a *C¹ cell chart* rectifies its
cell exactly, and only the finite-measure clause `H^d C ≠ ⊤` of Definition 5.5 remains; that
clause is genuinely independent (`Section5/Reduction.lean`,
`exists_bounded_exact_countable_zero_rectification_measure_top`) and is *automatic* for a
finite exact cover (`isHJRctifiable_of_finite_exact_cover`, in `Section5/Measure.lean`).

The tree's cell charts (`IsCell.exists_definableCellChart`) are continuous, not C¹, so this
file does not by itself prove Proposition 5.6; it fixes the interface that a C¹ (or
Lipschitz-cell) decomposition would plug into.

Provenance: assembled from member m1's `ElementaryGraphs.lean` (swarm `smxdwv9oz`) together
with the measure toolbox of `Section5/Measure.lean`; the duplicated measure lemmas
(`H_apply`, `IsJRectifiable.measure_ne_top`, `IsJRectifiable.isHJRctifiable`,
`isHJRctifiable_of_finite_exact_cover`) were removed in favour of that file.
-/
import CountingOMinimal.Section5.Measure
import CountingOMinimal.Section3.CellChart

namespace CountingOMinimal

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory

noncomputable section

/-- The canonical parametrization of the graph of `f` by its base variables. -/
def graphMap {d k : ℕ} (f : Space d → Space k) (x : Space d) : Space (d + k) :=
  pair x (f x)

@[simp] theorem fst_graphMap {d k : ℕ} (f : Space d → Space k) (x : Space d) :
    fst (graphMap f x) = x := by simp [graphMap]

@[simp] theorem snd_graphMap {d k : ℕ} (f : Space d → Space k) (x : Space d) :
    snd (graphMap f x) = f x := by simp [graphMap]

theorem pair_fst_snd' {d k : ℕ} (p : Space (d + k)) : pair (fst p) (snd p) = p := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [pair, fst]
  · simp [pair, snd]

/-- The graph parametrization is Lipschitz whenever the function is. -/
theorem lipschitzOnWith_graphMap {d k : ℕ} {B : Set (Space d)} {C : NNReal}
    {f : Space d → Space k} (hf : LipschitzOnWith C f B) :
    LipschitzOnWith (1 + C) (graphMap f) B := by
  intro x hx y hy
  change edist (pair x (f x)) (pair y (f y)) ≤ ((1 + C : NNReal) : ENNReal) * edist x y
  change edist (Fin.append x (f x)) (Fin.append y (f y)) ≤
    ((1 + C : NNReal) : ENNReal) * edist x y
  rw [Fin.edist_append_eq_max_edist]
  apply max_le
  · calc
      edist x y = 1 * edist x y := by simp
      _ ≤ ((1 + C : NNReal) : ENNReal) * edist x y := by gcongr; simp
  · exact (hf hx hy).trans (by gcongr; simp)

/-- A bounded Lipschitz graph is rectifiable in the base dimension. -/
theorem isJRectifiable_graph_of_lipschitzOnWith {d k : ℕ} {B : Set (Space d)}
    {C : NNReal} {f : Space d → Space k} (hB : Bornology.IsBounded B)
    (hf : LipschitzOnWith C f B) :
    IsJRectifiable (graphOf f ∩ {p | fst p ∈ B}) d := by
  refine ⟨B, 1 + C, graphMap f, hB, lipschitzOnWith_graphMap hf, ?_⟩
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨by simp [graphOf], by simp [hx]⟩
  · rintro ⟨hp, hxB⟩
    change f (fst p) = snd p at hp
    refine ⟨fst p, hxB, ?_⟩
    rw [graphMap, hp]
    exact pair_fst_snd' p

end
end CountingOMinimal


namespace CountingOMinimal

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory

noncomputable section

private theorem H_apply_aux (n j : ℕ) (A : Set (Space n)) :
    H n j A = MeasureTheory.Measure.euclideanHausdorffMeasure j
      (WithLp.toLp 2 '' A : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [H]
  change (Measure.map (MeasurableEquiv.toLp 2 (Space n)).symm
    (MeasureTheory.Measure.euclideanHausdorffMeasure j : Measure (EuclideanSpace ℝ (Fin n)))) A = _
  rw [MeasurableEquiv.map_apply]
  congr 1
  ext x
  constructor
  · intro hx
    exact ⟨WithLp.ofLp x, hx, by simp⟩
  · rintro ⟨a, ha, rfl⟩
    simpa using ha

/-- A countable exact cover by `j`-rectifiable sets (without a finiteness assertion). -/
def CountableJRectification {n : ℕ} (A : Set (Space n)) (j : ℕ) : Prop :=
  ∃ T : Set (Set (Space n)), T.Countable ∧ (∀ A' ∈ T, IsJRectifiable A' j) ∧ A = ⋃₀ T

/-- An exact countable rectification needs only exact-dimensional measure finiteness. -/
theorem CountableJRectification.isHJRctifiable {n j : ℕ} {A : Set (Space n)}
    (hA : CountableJRectification A j) (hfin : H n j A ≠ ⊤) : IsHJRctifiable A j := by
  obtain ⟨T, hTc, hTr, hunion⟩ := hA
  refine ⟨T, hTc, hTr, ?_, ?_, hfin⟩
  · simpa only [hunion, diff_self, measure_empty]
  · simpa only [← hunion, diff_self, measure_empty]

/-- A `C¹` graph over a bounded open base is an exact countable union of Lipschitz
graphs. No bound on the derivative near the boundary is needed. -/
theorem countableJRectification_graph_of_contDiffOn {d k : ℕ} {B : Set (Space d)}
    {f : Space d → Space k} (hBopen : IsOpen B) (hBbdd : Bornology.IsBounded B)
    (hf : ContDiffOn ℝ 1 f B) :
    CountableJRectification (graphOf f ∩ {p | fst p ∈ B}) d := by
  have hlocal : ∀ x : B, ∃ K : NNReal, ∃ t ∈ nhds (x : Space d), LipschitzOnWith K f t := by
    intro x
    exact (hf.contDiffAt (hBopen.mem_nhds x.property)).exists_lipschitzOnWith
  choose K t ht_mem ht_lip using hlocal
  have hU : ∀ x : B, ∃ U : Set (Space d), U ⊆ t x ∩ B ∧ IsOpen U ∧ (x : Space d) ∈ U := by
    intro x
    exact mem_nhds_iff.1 (Filter.inter_mem (ht_mem x) (hBopen.mem_nhds x.property))
  choose U hUt hUopen hUx using hU
  obtain ⟨r, hrcount, hrU⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun x : B => U x) hUopen
  have hcover : B ⊆ ⋃ x ∈ r, U x := by
    intro x hx
    rw [hrU]
    exact mem_iUnion.2 ⟨⟨x, hx⟩, hUx ⟨x, hx⟩⟩
  let G : B → Set (Space (d + k)) := fun x => graphOf f ∩ {p | fst p ∈ U x}
  let T : Set (Set (Space (d + k))) := (fun x : r => G x.1) '' Set.univ
  haveI : Countable r := hrcount.to_subtype
  refine ⟨T, Set.countable_univ.image _, ?_, ?_⟩
  · intro A hA
    obtain ⟨x, -, rfl⟩ := hA
    have hUB : U x.1 ⊆ B := (hUt x.1).trans inter_subset_right
    have hUbound : Bornology.IsBounded (U x.1) := hBbdd.subset hUB
    exact isJRectifiable_graph_of_lipschitzOnWith hUbound
      ((ht_lip x.1).mono ((hUt x.1).trans inter_subset_left))
  · apply Subset.antisymm
    · intro p hp
      have hpB : fst p ∈ B := hp.2
      obtain ⟨x, hxr, hxU⟩ := mem_iUnion₂.1 (hcover hpB)
      let z : r := ⟨x, hxr⟩
      refine ⟨G z.1, ?_, ?_⟩
      · exact ⟨z, mem_univ z, rfl⟩
      · exact ⟨hp.1, hxU⟩
    · rw [sUnion_subset_iff]
      intro A hA
      obtain ⟨x, -, rfl⟩ := hA
      intro p hp
      exact ⟨hp.1, (hUt x.1 hp.2).2⟩

end
end CountingOMinimal


namespace CountingOMinimal

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory

noncomputable section

/-- A bounded Lipschitz image is rectifiable in the domain dimension. -/
theorem isJRectifiable_image_of_lipschitzOnWith {d n : ℕ} {B : Set (Space d)}
    {f : Space d → Space n} {K : NNReal} (hB : Bornology.IsBounded B)
    (hf : LipschitzOnWith K f B) : IsJRectifiable (f '' B) d :=
  ⟨B, K, f, hB, hf, rfl⟩

/-- A bounded Lipschitz image is rectifiable in the full sense of Definition 5.5. -/
theorem isHJRctifiable_image_of_lipschitzOnWith {d n : ℕ} {B : Set (Space d)}
    {f : Space d → Space n} {K : NNReal} (hB : Bornology.IsBounded B)
    (hf : LipschitzOnWith K f B) : IsHJRctifiable (f '' B) d :=
  (isJRectifiable_image_of_lipschitzOnWith hB hf).isHJRctifiable

/-- The image version of `countableJRectification_graph_of_contDiffOn`: local
`C¹` parametrizations give an exact countable rectification, with no global
Lipschitz bound. -/
theorem countableJRectification_image_of_contDiffOn {d n : ℕ} {B : Set (Space d)}
    {f : Space d → Space n} (hBopen : IsOpen B)
    (hf : ContDiffOn ℝ 1 f B) : CountableJRectification (f '' B) d := by
  have hlocal : ∀ x : B, ∃ K : NNReal, ∃ t ∈ nhds (x : Space d), LipschitzOnWith K f t := by
    intro x
    exact (hf.contDiffAt (hBopen.mem_nhds x.property)).exists_lipschitzOnWith
  choose K t ht_mem ht_lip using hlocal
  have hU : ∀ x : B, ∃ U : Set (Space d),
      U ⊆ (t x ∩ B) ∩ Metric.ball (x : Space d) 1 ∧ IsOpen U ∧ (x : Space d) ∈ U := by
    intro x
    exact mem_nhds_iff.1 (Filter.inter_mem
      (Filter.inter_mem (ht_mem x) (hBopen.mem_nhds x.property))
      (Metric.ball_mem_nhds _ zero_lt_one))
  choose U hUt hUopen hUx using hU
  obtain ⟨r, hrcount, hrU⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun x : B => U x) hUopen
  have hcover : B ⊆ ⋃ x ∈ r, U x := by
    intro x hx
    rw [hrU]
    exact mem_iUnion.2 ⟨⟨x, hx⟩, hUx ⟨x, hx⟩⟩
  let T : Set (Set (Space n)) := (fun x : r => f '' U x.1) '' Set.univ
  haveI : Countable r := hrcount.to_subtype
  refine ⟨T, Set.countable_univ.image _, ?_, ?_⟩
  · intro A hA
    obtain ⟨x, -, rfl⟩ := hA
    exact ⟨U x.1, K x.1, f,
      Metric.isBounded_ball.subset ((hUt x.1).trans inter_subset_right),
      (ht_lip x.1).mono ((hUt x.1).trans (inter_subset_left.trans inter_subset_left)), rfl⟩
  · apply Subset.antisymm
    · rintro y ⟨x, hxB, rfl⟩
      obtain ⟨z, hzr, hzU⟩ := mem_iUnion₂.1 (hcover hxB)
      let w : r := ⟨z, hzr⟩
      refine ⟨f '' U w.1, ⟨w, mem_univ w, rfl⟩, ?_⟩
      refine ⟨x, ?_, rfl⟩
      simpa [w] using hzU
    · rw [sUnion_subset_iff]
      intro A hA
      obtain ⟨x, -, rfl⟩ := hA
      exact Set.image_mono ((hUt x.1).trans (inter_subset_left.trans inter_subset_right))

/-- An open `C¹` parametrized image is `(H^d,d)`-rectifiable as soon as its total
`H^d`-measure is finite. -/
theorem isHJRctifiable_image_of_contDiffOn {d n : ℕ} {B : Set (Space d)}
    {f : Space d → Space n} (hBopen : IsOpen B)
    (hf : ContDiffOn ℝ 1 f B) (hfin : H n d (f '' B) ≠ ⊤) :
    IsHJRctifiable (f '' B) d :=
  (countableJRectification_image_of_contDiffOn hBopen hf).isHJRctifiable hfin

/-- On a bounded convex base, a uniform bound on the within-derivative gives a
single bounded-domain Lipschitz parametrization. -/
theorem isJRectifiable_image_of_bounded_fderivWithin {d n : ℕ} {B : Set (Space d)}
    {f : Space d → Space n} {C : NNReal} (hBbdd : Bornology.IsBounded B)
    (hBconv : Convex ℝ B) (hf : DifferentiableOn ℝ f B)
    (hbound : ∀ x ∈ B, ‖fderivWithin ℝ f B x‖₊ ≤ C) : IsJRectifiable (f '' B) d :=
  ⟨B, C, f, hBbdd, hBconv.lipschitzOnWith_of_nnnorm_fderivWithin_le hf hbound, rfl⟩

/-- Full Definition 5.5 rectifiability for a bounded convex image with bounded
within-derivative, including finite exact-dimensional Hausdorff measure. -/
theorem isHJRctifiable_image_of_bounded_fderivWithin {d n : ℕ} {B : Set (Space d)}
    {f : Space d → Space n} {C : NNReal} (hBbdd : Bornology.IsBounded B)
    (hBconv : Convex ℝ B) (hf : DifferentiableOn ℝ f B)
    (hbound : ∀ x ∈ B, ‖fderivWithin ℝ f B x‖₊ ≤ C) : IsHJRctifiable (f '' B) d :=
  (isJRectifiable_image_of_bounded_fderivWithin hBbdd hBconv hf hbound).isHJRctifiable

/-- A compact convex `C¹` image has one Lipschitz parametrization. -/
theorem isJRectifiable_image_of_contDiffOn_compact_convex {d n : ℕ} {B : Set (Space d)}
    {f : Space d → Space n} (hBcompact : IsCompact B) (hBconv : Convex ℝ B)
    (hf : ContDiffOn ℝ 1 f B) : IsJRectifiable (f '' B) d := by
  obtain ⟨C, hC⟩ := hf.exists_lipschitzOnWith one_ne_zero hBconv hBcompact
  exact ⟨B, C, f, hBcompact.isBounded, hC, rfl⟩

/-- A compact convex `C¹` image is rectifiable in the full sense of Definition 5.5. -/
theorem isHJRctifiable_image_of_contDiffOn_compact_convex {d n : ℕ} {B : Set (Space d)}
    {f : Space d → Space n} (hBcompact : IsCompact B) (hBconv : Convex ℝ B)
    (hf : ContDiffOn ℝ 1 f B) : IsHJRctifiable (f '' B) d :=
  (isJRectifiable_image_of_contDiffOn_compact_convex hBcompact hBconv hf).isHJRctifiable

/-- The graph form of the open-image theorem. -/
theorem isHJRctifiable_graph_of_contDiffOn {d k : ℕ} {B : Set (Space d)}
    {f : Space d → Space k} (hBopen : IsOpen B) (hBbdd : Bornology.IsBounded B)
    (hf : ContDiffOn ℝ 1 f B)
    (hfin : H (d + k) d (graphOf f ∩ {p | fst p ∈ B}) ≠ ⊤) :
    IsHJRctifiable (graphOf f ∩ {p | fst p ∈ B}) d :=
  (countableJRectification_graph_of_contDiffOn hBopen hBbdd hf).isHJRctifiable hfin

end
end CountingOMinimal


namespace CountingOMinimal

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory

noncomputable section

/-- A cell chart is onto its cell. -/
theorem CellChart.image_univ {n d : ℕ} {C : Set (Space n)} (c : CellChart n d C) :
    c.φ '' Set.univ = C := by
  apply Subset.antisymm
  · rintro p ⟨u, -, rfl⟩
    exact c.mapsTo (mem_univ u)
  · intro p hp
    exact ⟨c.ψ p, mem_univ _, c.right p hp⟩

/-- A `C¹` cell chart gives an exact countable rectification of its cell. The
unbounded chart domain causes no problem: all selected Lipschitz pieces have
bounded domains. -/
theorem CellChart.countableJRectification_of_contDiff {n d : ℕ} {C : Set (Space n)}
    (c : CellChart n d C) (hφ : ContDiff ℝ 1 c.φ) : CountableJRectification C d := by
  rw [← c.image_univ]
  exact countableJRectification_image_of_contDiffOn isOpen_univ hφ.contDiffOn

/-- For a `C¹` cell chart, exact-dimensional measure finiteness is the only
additional input required by Definition 5.5. -/
theorem CellChart.isHJRctifiable_of_contDiff {n d : ℕ} {C : Set (Space n)}
    (c : CellChart n d C) (hφ : ContDiff ℝ 1 c.φ) (hfin : H n d C ≠ ⊤) :
    IsHJRctifiable C d :=
  (c.countableJRectification_of_contDiff hφ).isHJRctifiable hfin

end

end CountingOMinimal

#print axioms CountingOMinimal.lipschitzOnWith_graphMap
#print axioms CountingOMinimal.isJRectifiable_graph_of_lipschitzOnWith
#print axioms CountingOMinimal.CountableJRectification.isHJRctifiable
#print axioms CountingOMinimal.countableJRectification_graph_of_contDiffOn
#print axioms CountingOMinimal.isJRectifiable_image_of_lipschitzOnWith
#print axioms CountingOMinimal.isHJRctifiable_image_of_lipschitzOnWith
#print axioms CountingOMinimal.countableJRectification_image_of_contDiffOn
#print axioms CountingOMinimal.isHJRctifiable_image_of_contDiffOn
#print axioms CountingOMinimal.isJRectifiable_image_of_bounded_fderivWithin
#print axioms CountingOMinimal.isHJRctifiable_image_of_bounded_fderivWithin
#print axioms CountingOMinimal.isJRectifiable_image_of_contDiffOn_compact_convex
#print axioms CountingOMinimal.isHJRctifiable_image_of_contDiffOn_compact_convex
#print axioms CountingOMinimal.isHJRctifiable_graph_of_contDiffOn
#print axioms CountingOMinimal.CellChart.image_univ
#print axioms CountingOMinimal.CellChart.countableJRectification_of_contDiff
#print axioms CountingOMinimal.CellChart.isHJRctifiable_of_contDiff
