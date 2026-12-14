/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: Proposition 5.6 reduced to its two remaining geometric inputs

Paper: F. Barroero and M. Widmer, *Counting Lattice Points and O-Minimal Structures*,
IMRN 2014, §5, Proposition 5.6 (p. 4948).

The paper proves Proposition 5.6 from Corollary 3.11 (Pila--Wilkie).  This file proves it
instead from the parts of §3 that are already unconditional (the cell decomposition,
`theorem36Hypothesis_unconditional`, and the *definable* cell charts,
`IsCell.exists_definableCellChart`), leaving exactly two named geometric inputs:

* `DefinableContinuousScalarCountableLipschitz` — every total continuous definable scalar
  function `f : ℝ^d → ℝ` is Lipschitz on each member of a countable family of bounded sets
  covering `ℝ^d`.  This is the regularity of definable functions ("piecewise Lipschitz"), and
  it is the only input needed for the *rectification* half of Definition 5.5: the coordinates
  of a definable cell chart are total continuous definable scalar functions, and a countable
  common refinement of their covers makes the chart itself Lipschitz piece by piece.
* `BoundedCellExactMeasureFinite` (or its sharpened form
  `BoundedPositiveProperCellExactMeasureFinite`) — a bounded cell of index `d` has finite
  `d`-dimensional Hausdorff measure.  This is the `H^d ≠ ⊤` clause; it is *independent* of the
  covers above, as `exists_bounded_exact_countable_zero_rectification_measure_top` shows.

Neither input mentions Pila--Wilkie, `IsLipschitzParameterization` or any statement of §5.
The intermediate form `proposition_5_6_of_positiveProperCellExactRectifiable` reduces instead
to the cell statement `BoundedPositiveProperCellExactRectifiable` (every bounded cell of index
`0 < d < n` is `(H^d,d)`-rectifiable), the form to which `Section5/FiniteCharts.lean` and
`Section5/GraphCharts.lean` reduce it further, by Lipschitz charts.

The measure-theoretic toolbox used below (`H_apply`, `IsJRectifiable.measure_ne_top`,
nullity in higher dimension, closure under unions) is in `Section5/Measure.lean`.
-/
import CountingOMinimal.Section5.Measure
import CountingOMinimal.Section3.CR.Main
import CountingOMinimal.Section3.DimCell

namespace CountingOMinimal

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory

noncomputable section
theorem isJRectifiable_singleton_zero {n : ℕ} (p : Space n) :
    IsJRectifiable ({p} : Set (Space n)) 0 := by
  refine ⟨{0}, 0, fun _ => p, Bornology.isBounded_singleton, ?_, ?_⟩
  · exact (LipschitzWith.const p).lipschitzOnWith
  · simp

/-- A singleton is `(H^0,0)`-rectifiable. -/
theorem isHJRctifiable_singleton_zero {n : ℕ} (p : Space n) :
    IsHJRctifiable ({p} : Set (Space n)) 0 := by
  have hH : H n 0 ({p} : Set (Space n)) = 1 := by
    simp [H_apply, MeasureTheory.Measure.euclideanHausdorffMeasure_zero]
  refine ⟨{{p}}, countable_singleton {p}, ?_, ?_, ?_, ?_⟩
  · intro B hB
    rw [mem_singleton_iff] at hB
    subst B
    exact isJRectifiable_singleton_zero p
  · simp
  · simp
  · simp [hH]

/-- A cell of index zero is a singleton. -/
theorem IsCell.subsingleton_of_index_eq_zero {S : OMinStructure}
    {n d : ℕ} {C : Set (Space n)} (hC : IsCell S n C d) (hd : d = 0) : C.Subsingleton := by
  induction hC with
  | point r =>
      intro x hx y hy
      funext i
      have hi : i = 0 := Fin.eq_zero i
      subst i
      exact hx.trans hy.symm
  | interval a b hab => omega
  | @graph m X k f hX hf hdef ih =>
      intro p hp q hq
      have hinit : init p = init q := ih hd hp.1 hq.1
      funext i
      refine Fin.lastCases ?_ (fun l => ?_) i
      · change lastCoord p = lastCoord q
        rw [hp.2, hq.2, hinit]
      · change init p l = init q l
        rw [hinit]
  | ivl hX hf hg hfd hgd hfg ih => omega

/-- Every cell of index zero is a singleton. -/
theorem IsCell.subsingleton_of_index_zero {S : OMinStructure}
    {n : ℕ} {C : Set (Space n)} (hC : IsCell S n C 0) : C.Subsingleton :=
  hC.subsingleton_of_index_eq_zero rfl

/-- Every index-zero cell is `(H^0,0)`-rectifiable. -/
theorem IsCell.isHJRctifiable_zero {S : OMinStructure}
    {n : ℕ} {C : Set (Space n)} (hC : IsCell S n C 0) : IsHJRctifiable C 0 := by
  obtain ⟨p, hp⟩ := IsCell.nonempty hC
  have hsub := hC.subsingleton_of_index_zero
  have hCp : C = {p} := by
    ext x
    simp only [mem_singleton_iff]
    exact ⟨fun hx => hsub hx hp, fun hx => hx ▸ hp⟩
  rw [hCp]
  exact isHJRctifiable_singleton_zero p

/-- The higher-dimensional Hausdorff-null input to Proposition 5.6. -/
def BoundedDefinableHigherNull (S : OMinStructure) : Prop :=
  ∀ {n : ℕ} {A : Set (Space n)}, S.IsDefinable n A → Bornology.IsBounded A →
    ∀ {d : ℕ}, dim S n A = (d : WithBot ℕ) →
      ∀ j : ℕ, d < j → j ≤ n → H n j A = 0

/-- Rectifiability only for the genuinely difficult cells: positive dimension strictly below
the ambient dimension. -/
def BoundedPositiveProperCellExactRectifiable (S : OMinStructure) : Prop :=
  ∀ {n : ℕ} {C : Set (Space n)} {d : ℕ}, IsCell S n C d →
    0 < d → d < n → Bornology.IsBounded C → IsHJRctifiable C d

/-- Exact-dimensional rectifiability for all bounded cells. -/
def BoundedCellExactRectifiable (S : OMinStructure) : Prop :=
  ∀ {n : ℕ} {C : Set (Space n)} {d : ℕ}, IsCell S n C d →
    Bornology.IsBounded C → IsHJRctifiable C d

/-- A null set is rectifiable with the empty countable family. -/

theorem proposition_5_6_of_higherNull_and_cellExactRectifiable
    (S : OMinStructure) (higher : BoundedDefinableHigherNull S)
    (cells : BoundedCellExactRectifiable S) {n : ℕ} {A : Set (Space n)}
    (hdef : S.IsDefinable n A) (hbdd : Bornology.IsBounded A) {d : ℕ}
    (hdim : dim S n A = (d : WithBot ℕ)) (hd : 0 < d) :
    ∀ j : ℕ, d ≤ j → j ≤ n → IsHJRctifiable A j := by
  classical
  intro j hdj hjn
  rcases hdj.eq_or_lt with hj | hj
  · subst j
    have hn : 0 < n := hd.trans_le hjn
    obtain ⟨D, hDcell, hDdisj, hDcover, hDadapted⟩ :=
      theorem36Hypothesis_unconditional (S := S) n hn A hdef
    let E : Finset (Set (Space n)) := D.filter (fun C => C ⊆ A)
    have hAE : A = ⋃₀ (E : Set (Set (Space n))) := by
      apply Subset.antisymm
      · intro x hxA
        obtain ⟨C, hCD, hxC⟩ := hDcover x
        have hCA : C ⊆ A := by
          rcases hDadapted C hCD with hCA | hdisj
          · exact hCA
          · exact False.elim (Set.disjoint_left.1 hdisj hxC hxA)
        exact ⟨C, by simp [E, hCD, hCA], hxC⟩
      · intro x hx
        obtain ⟨C, hCE, hxC⟩ := hx
        have hCE' : C ∈ E := hCE
        have hCA : C ⊆ A := (Finset.mem_filter.1 hCE').2
        exact hCA hxC
    rw [hAE]
    apply isHJRctifiable_sUnion_finset
    intro C hCE
    have hCE' : C ∈ E := hCE
    have hdata : C ∈ D ∧ C ⊆ A := Finset.mem_filter.1 hCE'
    have hCD : C ∈ D := hdata.1
    have hCA : C ⊆ A := hdata.2
    obtain ⟨e, hC⟩ := hDcell C hCD
    have hCbdd : Bornology.IsBounded C := hbdd.subset hCA
    have hed : e ≤ d := by
      have h := (le_dim_of_cell hC hCA).trans_eq hdim
      exact_mod_cast h
    rcases hed.eq_or_lt with he | he
    · subst e
      exact cells hC hCbdd
    · apply isHJRctifiable_of_measure_eq_zero
      exact higher (IsCell.definable S hC) hCbdd (dim_cell hC) d he hjn
  · exact isHJRctifiable_of_measure_eq_zero (higher hdef hbdd hdim j hj hjn)

/-- Exact-dimensional rectifiability of all bounded cells implies the higher-dimensional
nullity input, again by cell decomposition. -/
theorem boundedDefinableHigherNull_of_cellExactRectifiable
    (S : OMinStructure) (cells : BoundedCellExactRectifiable S) :
    BoundedDefinableHigherNull S := by
  classical
  intro n A hdef hbdd d hdim j hdj hjn
  have hn : 0 < n := by omega
  obtain ⟨D, hDcell, hDdisj, hDcover, hDadapted⟩ :=
    theorem36Hypothesis_unconditional (S := S) n hn A hdef
  let E : Finset (Set (Space n)) := D.filter (fun C => C ⊆ A)
  have hAE : A = ⋃₀ (E : Set (Set (Space n))) := by
    apply Subset.antisymm
    · intro x hxA
      obtain ⟨C, hCD, hxC⟩ := hDcover x
      have hCA : C ⊆ A := by
        rcases hDadapted C hCD with hCA | hdisj
        · exact hCA
        · exact False.elim (Set.disjoint_left.1 hdisj hxC hxA)
      exact ⟨C, by simp [E, hCD, hCA], hxC⟩
    · intro x hx
      obtain ⟨C, hCE, hxC⟩ := hx
      have hCE' : C ∈ E := hCE
      have hCA : C ⊆ A := (Finset.mem_filter.1 hCE').2
      exact hCA hxC
  rw [hAE]
  apply (measure_sUnion_null_iff E.countable_toSet).2
  intro C hCE
  have hCE' : C ∈ E := hCE
  have hdata : C ∈ D ∧ C ⊆ A := Finset.mem_filter.1 hCE'
  have hCD : C ∈ D := hdata.1
  have hCA : C ⊆ A := hdata.2
  obtain ⟨e, hC⟩ := hDcell C hCD
  have hed : e ≤ d := by
    have h := (le_dim_of_cell hC hCA).trans_eq hdim
    exact_mod_cast h
  exact (cells hC (hbdd.subset hCA)).higher_measure_eq_zero (hed.trans_lt hdj)

/-- **Proposition 5.6 with a single geometric gap.** If every bounded cell is
rectifiable in its own dimension, then every bounded definable set satisfies Proposition 5.6. -/
theorem proposition_5_6_of_cellExactRectifiable
    (S : OMinStructure) (cells : BoundedCellExactRectifiable S)
    {n : ℕ} {A : Set (Space n)}
    (hdef : S.IsDefinable n A) (hbdd : Bornology.IsBounded A) {d : ℕ}
    (hdim : dim S n A = (d : WithBot ℕ)) (hd : 0 < d) :
    ∀ j : ℕ, d ≤ j → j ≤ n → IsHJRctifiable A j :=
  proposition_5_6_of_higherNull_and_cellExactRectifiable S
    (boundedDefinableHigherNull_of_cellExactRectifiable S cells) cells hdef hbdd hdim hd

/-- Positive proper-dimensional cell rectifiability suffices for all cells: index-zero cells
are singletons and full-index cells use the identity chart. -/
theorem boundedCellExactRectifiable_of_positiveProper
    (S : OMinStructure) (proper : BoundedPositiveProperCellExactRectifiable S) :
    BoundedCellExactRectifiable S := by
  intro n C d hC hbdd
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst d
    exact hC.isHJRctifiable_zero
  by_cases hdn : d = n
  · subst d
    exact isHJRctifiable_top_of_isBounded hbdd
  · exact proper hC hd (lt_of_le_of_ne hC.index_le hdn) hbdd

/-- **Final reduction.** Proposition 5.6 follows if every bounded cell of dimension `d`
with `0 < d < n` is `(H^d,d)`-rectifiable. No separate higher-nullity assumption remains. -/
theorem proposition_5_6_of_positiveProperCellExactRectifiable
    (S : OMinStructure) (proper : BoundedPositiveProperCellExactRectifiable S)
    {n : ℕ} {A : Set (Space n)}
    (hdef : S.IsDefinable n A) (hbdd : Bornology.IsBounded A) {d : ℕ}
    (hdim : dim S n A = (d : WithBot ℕ)) (hd : 0 < d) :
    ∀ j : ℕ, d ≤ j → j ≤ n → IsHJRctifiable A j :=
  proposition_5_6_of_cellExactRectifiable S
    (boundedCellExactRectifiable_of_positiveProper S proper) hdef hbdd hdim hd


end

end CountingOMinimal

namespace CountingOMinimal

open MeasureTheory Set Function
open scoped ENNReal NNReal

noncomputable section

/-- A countable cover of the whole domain by bounded sets on which `φ` is Lipschitz.
The Lipschitz constant is allowed to depend on the member of the cover. -/
def CountableBoundedLipschitzCover {α β : Type*}
    [PseudoMetricSpace α] [PseudoMetricSpace β] (φ : α → β) : Prop :=
  ∃ T : Set (Set α), T.Countable ∧ ⋃₀ T = univ ∧
    ∀ B ∈ T, Bornology.IsBounded B ∧ ∃ L : NNReal, LipschitzOnWith L φ B

/-- The forward cell chart exhausts its cell. -/
theorem CellChart.range_eq {n d : ℕ} {C : Set (Space n)} (c : CellChart n d C) :
    range c.φ = C := by
  ext p
  constructor
  · rintro ⟨u, rfl⟩
    exact c.mapsTo (mem_univ u)
  · intro hp
    exact ⟨c.ψ p, c.right p hp⟩

/-- A countable bounded-domain Lipschitz cover rectifies the range, provided the
exact-dimensional Hausdorff measure of that range is finite. -/
theorem isHJRctifiable_range_of_countableBoundedLipschitzCover
    {d n : ℕ} {φ : Space d → Space n}
    (hφ : CountableBoundedLipschitzCover φ)
    (hfin : H n d (range φ) ≠ ⊤) : IsHJRctifiable (range φ) d := by
  obtain ⟨T, hTc, hcover, hT⟩ := hφ
  let U : Set (Set (Space n)) := (fun B => φ '' B) '' T
  have hUc : U.Countable := hTc.image _
  have hU : ⋃₀ U = range φ := by
    ext p
    constructor
    · rintro ⟨A, ⟨B, hBT, rfl⟩, x, hxB, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      have hx : x ∈ (univ : Set (Space d)) := mem_univ x
      rw [← hcover] at hx
      obtain ⟨B, hBT, hxB⟩ := hx
      exact ⟨φ '' B, ⟨B, hBT, rfl⟩, x, hxB, rfl⟩
  refine ⟨U, hUc, ?_, ?_, ?_, ?_⟩
  · rintro A ⟨B, hBT, rfl⟩
    obtain ⟨hB, L, hL⟩ := hT B hBT
    exact ⟨B, L, φ, hB, hL, rfl⟩
  · rw [hU]
    simp
  · rw [hU]
    simp
  · exact hfin

/-- Covering each real coordinate on countably many bounded Lipschitz pieces also covers
a finite-dimensional vector-valued map. The common refinement is indexed by tuples of
members of the coordinate covers, hence is countable. -/
theorem countableBoundedLipschitzCover_of_coordinates
    {d n : ℕ} (φ : Space d → Space n)
    (hcoord : ∀ i : Fin n,
      CountableBoundedLipschitzCover (fun x => φ x i : Space d → ℝ)) :
    CountableBoundedLipschitzCover φ := by
  classical
  choose T hTc hcover hT using hcoord
  let V := {F : Fin n → Set (Space d) | ∀ i, F i ∈ T i}
  let inter : (Fin n → Set (Space d)) → Set (Space d) := fun F => ⋂ i, F i
  let W := {p : ℕ × (Fin n → Set (Space d)) | p.2 ∈ V}
  let piece : ℕ × (Fin n → Set (Space d)) → Set (Space d) :=
    fun p => Metric.closedBall 0 (p.1 : ℝ) ∩ inter p.2
  let U : Set (Set (Space d)) := piece '' W
  have hVc : V.Countable := Set.countable_pi hTc
  have hW : W = (Set.univ : Set ℕ) ×ˢ V := by
    ext p
    simp [W]
  have hWc : W.Countable := by
    rw [hW]
    exact Set.countable_univ.prod hVc
  have hUc : U.Countable := hWc.image piece
  have hUcover : ⋃₀ U = univ := by
    apply eq_univ_of_forall
    intro x
    have hx : ∀ i, ∃ B ∈ T i, x ∈ B := by
      intro i
      have hxi : x ∈ (univ : Set (Space d)) := mem_univ x
      rw [← hcover i] at hxi
      exact hxi
    choose B hBT hxB using hx
    obtain ⟨k, hk⟩ := exists_nat_ge (dist x 0)
    have hxk : x ∈ Metric.closedBall (0 : Space d) (k : ℝ) :=
      Metric.mem_closedBall.2 hk
    refine ⟨piece (k, B), ⟨(k, B), (fun i => hBT i), rfl⟩, ?_⟩
    exact ⟨hxk, mem_iInter.2 hxB⟩
  refine ⟨U, hUc, hUcover, ?_⟩
  rintro A ⟨⟨k, F⟩, hFV, rfl⟩
  have hbounded : Bornology.IsBounded (piece (k, F)) :=
    Metric.isBounded_closedBall.subset inter_subset_left
  refine ⟨hbounded, ?_⟩
  choose L hL using fun i => (hT i (F i) (hFV i)).2
  refine ⟨∑ i, L i, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  rw [dist_pi_le_iff (mul_nonneg (by positivity) dist_nonneg)]
  intro i
  have hxi : x ∈ F i := mem_iInter.1 hx.2 i
  have hyi : y ∈ F i := mem_iInter.1 hy.2 i
  calc
    dist (φ x i) (φ y i) ≤ (L i : ℝ) * dist x y :=
      hL i |>.dist_le_mul x hxi y hyi
    _ ≤ (∑ j, L j : NNReal) * dist x y := by
      gcongr
      exact_mod_cast Finset.single_le_sum (fun j _ => by positivity) (Finset.mem_univ i)

/-- The graph of a coordinate evaluation map is definable. -/
theorem definable_dmapOn_eval (S : OMinStructure) {n : ℕ} (i : Fin n) :
    DMapOn S univ (fun y : Space n => (fun _ : Fin 1 => y i)) := by
  let e : Space n → Space 1 := fun y _ => y i
  have hset : {q : Space (n + 1) | fst q ∈ (univ : Set (Space n)) ∧ snd q = e (fst q)} =
      {q : Space (n + 1) | q (Fin.natAdd n 0) = q (Fin.castAdd 1 i)} := by
    ext q
    simp only [mem_ofPred_eq, mem_univ, true_and]
    constructor
    · intro h
      exact congrFun h 0
    · intro h
      funext j
      rw [Subsingleton.elim j 0]
      exact h
  change S.Definable (n + 1)
    {q : Space (n + 1) | fst q ∈ (univ : Set (Space n)) ∧ snd q = e (fst q)}
  rw [hset]
  exact S.definable_eq (n + 1) (Fin.natAdd n 0) (Fin.castAdd 1 i)

/-- Every coordinate of a definable vector-valued map has a definable scalar graph. -/
theorem definable_graphOn_coordinate (S : OMinStructure) {d n : ℕ}
    {φ : Space d → Space n} (hφ : S.Definable (d + n) (graphOf φ)) (i : Fin n) :
    S.Definable (d + 1) (graphOn (fun x => φ x i)) := by
  let e : Space n → Space 1 := fun y _ => y i
  have he : DMapOn S univ e := definable_dmapOn_eval S i
  have hcomp : DMapOn S univ (fun x => e (φ x)) :=
    definableMap_comp S (dmapOn_univ_of_graphOf hφ) he (fun x _ => mem_univ x)
  exact graphOn_of_dmapOn hcomp

/-- The scalar analytic input: every total continuous definable real function has a
countable bounded-domain Lipschitz cover. -/
def DefinableContinuousScalarCountableLipschitz (S : OMinStructure) : Prop :=
  ∀ {d : ℕ} (f : Space d → ℝ), Continuous f → S.Definable (d + 1) (graphOn f) →
    CountableBoundedLipschitzCover f

/-- Scalar countable Lipschitz covers imply them for definable continuous vector maps. -/
theorem countableBoundedLipschitzCover_of_scalarHypothesis
    (S : OMinStructure) (hscalar : DefinableContinuousScalarCountableLipschitz S)
    {d n : ℕ} (φ : Space d → Space n) (hcont : Continuous φ)
    (hdef : S.Definable (d + n) (graphOf φ)) : CountableBoundedLipschitzCover φ := by
  apply countableBoundedLipschitzCover_of_coordinates
  intro i
  exact hscalar (fun x => φ x i) ((continuous_apply i).comp hcont)
    (definable_graphOn_coordinate S hdef i)

/-- Finiteness of bounded cells in their own Hausdorff dimension. This is stated separately
because a countable union of finite-measure rectifiable pieces need not have finite measure. -/
def BoundedCellExactMeasureFinite (S : OMinStructure) : Prop :=
  ∀ {n : ℕ} {C : Set (Space n)} {d : ℕ}, IsCell S n C d →
    Bornology.IsBounded C → H n d C ≠ ⊤

/-- The cell chart turns the scalar analytic input into exact-dimensional cell
rectifiability, once the separate exact-measure finiteness input is available. -/
theorem isHJRctifiable_cell_of_scalarHypothesis
    (S : OMinStructure) (hscalar : DefinableContinuousScalarCountableLipschitz S)
    (hfinite : BoundedCellExactMeasureFinite S)
    {n : ℕ} {C : Set (Space n)} {d : ℕ} (hC : IsCell S n C d)
    (_hbdd : Bornology.IsBounded C) : IsHJRctifiable C d := by
  obtain ⟨c, hcdef⟩ := IsCell.exists_definableCellChart (S := S) hC
  have hcover : CountableBoundedLipschitzCover c.φ :=
    countableBoundedLipschitzCover_of_scalarHypothesis S hscalar c.φ c.contφ hcdef
  have hfin : H n d (range c.φ) ≠ ⊤ := by
    rw [c.range_eq]
    exact hfinite hC _hbdd
  rw [← c.range_eq]
  exact isHJRctifiable_range_of_countableBoundedLipschitzCover hcover hfin

end
end CountingOMinimal


namespace CountingOMinimal

noncomputable section

/-- Bounded-cell exact rectifiability follows from the scalar analytic cover property
and the separate exact-dimensional cell-measure finiteness property. -/
theorem boundedCellExactRectifiable_of_scalarHypothesis
    (S : OMinStructure) (hscalar : DefinableContinuousScalarCountableLipschitz S)
    (hfinite : BoundedCellExactMeasureFinite S) : BoundedCellExactRectifiable S := by
  intro n C d hC hbdd
  exact isHJRctifiable_cell_of_scalarHypothesis S hscalar hfinite hC hbdd

/-- **Proposition 5.6 reduced to scalar Lipschitz covers and cell-measure finiteness.**
No Pila--Wilkie parameterization, no Section 5 theorem, and no differentiability hypothesis
is used. The conclusion is exactly the statement of `proposition_5_6`. -/
theorem proposition_5_6_of_scalarCovers_and_cellMeasureFinite
    (S : OMinStructure) (hscalar : DefinableContinuousScalarCountableLipschitz S)
    (hfinite : BoundedCellExactMeasureFinite S) {n : ℕ} {A : Set (Space n)}
    (hdef : S.IsDefinable n A) (hbdd : Bornology.IsBounded A) {d : ℕ}
    (hdim : dim S n A = (d : WithBot ℕ)) (hd : 0 < d) :
    ∀ j : ℕ, d ≤ j → j ≤ n → IsHJRctifiable A j :=
  proposition_5_6_of_cellExactRectifiable S
    (boundedCellExactRectifiable_of_scalarHypothesis S hscalar hfinite)
    hdef hbdd hdim hd

end
end CountingOMinimal


namespace CountingOMinimal

noncomputable section

/-- Exact-measure finiteness is needed only for positive proper-dimensional bounded cells;
index-zero and full-dimensional cells are already covered by the unconditional base reduction. -/
def BoundedPositiveProperCellExactMeasureFinite (S : OMinStructure) : Prop :=
  ∀ {n : ℕ} {C : Set (Space n)} {d : ℕ}, IsCell S n C d →
    0 < d → d < n → Bornology.IsBounded C → H n d C ≠ ⊤

/-- The positive-proper cell rectifiability input, from scalar Lipschitz covers and only
positive-proper exact-measure finiteness. -/
theorem boundedPositiveProperCellExactRectifiable_of_scalarHypothesis
    (S : OMinStructure) (hscalar : DefinableContinuousScalarCountableLipschitz S)
    (hfinite : BoundedPositiveProperCellExactMeasureFinite S) :
    BoundedPositiveProperCellExactRectifiable S := by
  intro n C d hC hd hdn hbdd
  obtain ⟨c, hcdef⟩ := IsCell.exists_definableCellChart (S := S) hC
  have hcover : CountableBoundedLipschitzCover c.φ :=
    countableBoundedLipschitzCover_of_scalarHypothesis S hscalar c.φ c.contφ hcdef
  have hfin : H n d (Set.range c.φ) ≠ ⊤ := by
    rw [c.range_eq]
    exact hfinite hC hd hdn hbdd
  rw [← c.range_eq]
  exact isHJRctifiable_range_of_countableBoundedLipschitzCover hcover hfin

/-- **Sharpened reduction of Proposition 5.6.** Only positive proper-dimensional cell
measure finiteness is assumed, alongside the scalar Lipschitz-cover property. -/
theorem proposition_5_6_of_scalarCovers_and_positiveProperCellMeasureFinite
    (S : OMinStructure) (hscalar : DefinableContinuousScalarCountableLipschitz S)
    (hfinite : BoundedPositiveProperCellExactMeasureFinite S) {n : ℕ} {A : Set (Space n)}
    (hdef : S.IsDefinable n A) (hbdd : Bornology.IsBounded A) {d : ℕ}
    (hdim : dim S n A = (d : WithBot ℕ)) (hd : 0 < d) :
    ∀ j : ℕ, d ≤ j → j ≤ n → IsHJRctifiable A j :=
  proposition_5_6_of_positiveProperCellExactRectifiable S
    (boundedPositiveProperCellExactRectifiable_of_scalarHypothesis S hscalar hfinite)
    hdef hbdd hdim hd

end
end CountingOMinimal


namespace CountingOMinimal

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The bounded injective sequence `n ↦ (n+1)⁻¹` in `Space 1`. -/
def reciprocalPoint (n : ℕ) : Space 1 := fun _ => ((n : ℝ) + 1)⁻¹

theorem reciprocalPoint_injective : Function.Injective reciprocalPoint := by
  intro m n h
  have h' : ((m : ℝ) + 1)⁻¹ = ((n : ℝ) + 1)⁻¹ := congrFun h 0
  have h'' : (m : ℝ) + 1 = (n : ℝ) + 1 := inv_injective h'
  have hnat : m + 1 = n + 1 := by exact_mod_cast h''
  omega

theorem isBounded_range_reciprocalPoint :
    Bornology.IsBounded (Set.range reciprocalPoint) := by
  refine (Metric.isBounded_closedBall (x := (0 : Space 1)) (r := 1)).subset ?_
  rintro x ⟨n, rfl⟩
  rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity : (0 : ℝ) ≤ 1)]
  intro i
  rw [Subsingleton.elim i 0]
  change dist (((n : ℝ) + 1)⁻¹) 0 ≤ 1
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  apply inv_le_one_of_one_le₀
  have hn : (0 : ℝ) ≤ n := by positivity
  linarith

/-- The range is a bounded set with infinite zero-dimensional Hausdorff measure. -/
theorem H_one_zero_range_reciprocalPoint :
    H 1 0 (Set.range reciprocalPoint) = ⊤ := by
  have hdisj : Pairwise (fun m n => Disjoint
      ({reciprocalPoint m} : Set (Space 1)) ({reciprocalPoint n} : Set (Space 1))) := by
    intro m n hmn
    apply Set.disjoint_left.2
    intro x hxm hxn
    rw [Set.mem_singleton_iff] at hxm hxn
    exact hmn (reciprocalPoint_injective (hxm.symm.trans hxn))
  have hmeas : ∀ n, MeasurableSet ({reciprocalPoint n} : Set (Space 1)) :=
    fun n => measurableSet_singleton _
  have hsingle (n : ℕ) : H 1 0 ({reciprocalPoint n} : Set (Space 1)) = 1 := by
    simp [H_apply, MeasureTheory.Measure.euclideanHausdorffMeasure_zero]
  rw [← Set.iUnion_singleton_eq_range, measure_iUnion hdisj hmeas]
  simp [hsingle]

/-- **The finiteness conjunct is independent of the other rectification data.** A countable
family of bounded-domain Lipschitz images can cover a bounded set exactly, with both symmetric
differences empty, while its exact-dimensional Hausdorff measure is infinite. -/
theorem exists_bounded_exact_countable_zero_rectification_measure_top :
    ∃ (A : Set (Space 1)) (T : Set (Set (Space 1))), Bornology.IsBounded A ∧
      T.Countable ∧ (∀ A' ∈ T, IsJRectifiable A' 0) ∧
      A \ ⋃₀ T = ∅ ∧ (⋃₀ T) \ A = ∅ ∧ H 1 0 A = ⊤ := by
  let T : Set (Set (Space 1)) := Set.range (fun n => ({reciprocalPoint n} : Set (Space 1)))
  have hT : ⋃₀ T = Set.range reciprocalPoint := by
    ext x
    simp only [Set.mem_sUnion, T, Set.mem_range]
    constructor
    · rintro ⟨A, ⟨n, rfl⟩, hx⟩
      exact ⟨n, (Set.mem_singleton_iff.1 hx).symm⟩
    · rintro ⟨n, rfl⟩
      exact ⟨{reciprocalPoint n}, ⟨n, rfl⟩, rfl⟩
  refine ⟨Set.range reciprocalPoint, T, isBounded_range_reciprocalPoint,
    Set.countable_range _, ?_, ?_, ?_, H_one_zero_range_reciprocalPoint⟩
  · rintro A ⟨n, rfl⟩
    exact isJRectifiable_singleton_zero (reciprocalPoint n)
  · rw [hT]
    simp
  · rw [hT]
    simp

end
end CountingOMinimal

#print axioms CountingOMinimal.IsCell.isHJRctifiable_zero
#print axioms CountingOMinimal.proposition_5_6_of_higherNull_and_cellExactRectifiable
#print axioms CountingOMinimal.boundedDefinableHigherNull_of_cellExactRectifiable
#print axioms CountingOMinimal.proposition_5_6_of_cellExactRectifiable
#print axioms CountingOMinimal.boundedCellExactRectifiable_of_positiveProper
#print axioms CountingOMinimal.proposition_5_6_of_positiveProperCellExactRectifiable
#print axioms CountingOMinimal.CellChart.range_eq
#print axioms CountingOMinimal.isHJRctifiable_range_of_countableBoundedLipschitzCover
#print axioms CountingOMinimal.countableBoundedLipschitzCover_of_coordinates
#print axioms CountingOMinimal.isHJRctifiable_cell_of_scalarHypothesis
#print axioms CountingOMinimal.boundedCellExactRectifiable_of_scalarHypothesis
#print axioms CountingOMinimal.proposition_5_6_of_scalarCovers_and_cellMeasureFinite
#print axioms CountingOMinimal.boundedPositiveProperCellExactRectifiable_of_scalarHypothesis
#print axioms CountingOMinimal.proposition_5_6_of_scalarCovers_and_positiveProperCellMeasureFinite
#print axioms CountingOMinimal.exists_bounded_exact_countable_zero_rectification_measure_top
