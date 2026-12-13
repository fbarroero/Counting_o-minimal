/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: Proposition 5.6 in general dimension, from one statement per dimension

Paper: Barroero–Widmer, IMRN 2014, §5, Proposition 5.6.

Rectification modulo null sets is proved in every dimension (`isJRectifiableModuloNull_cell`,
`isJRectifiableModuloNull_cell_all` here).  This file shows that **everything else in Proposition 5.6
in general dimension reduces to a single finiteness statement per `d`**:

* `BoundedCellMeasureFiniteAt S d` — every bounded `d`-index cell has finite `H^d`;
* `proposition_5_6_of_cellMeasureFiniteAt` — from it, Proposition 5.6 for every bounded definable `A`
  of dimension `d`, for all `j` with `d ≤ j ≤ n` (including `d = 0`, and with no finiteness
  induction on lower-index cells: the all-`d` C¹ rectification makes them `H^d`-null by higher
  nullity);
* `boundedCellMeasureFiniteAt_iff` — the statement is *equivalent* to finiteness of `H^d` for every
  bounded definable set of dimension exactly `d`, so nothing is lost by stating it on cells;
* the analytic form `C1FullCellVectorImageMeasureFiniteAt S d` (finite `H^d` for `C¹` images of
  full-index `d`-cells into any `Space m`), with
  `boundedCellMeasureFiniteAt_of_c1FullCell` and
  `proposition_5_6_of_c1FullCellVectorImageMeasureFiniteAt`;
* `H_image_cell_ne_top_of_contDiffOn_bounded_fderivWithin` — a `C¹` image of a bounded full-index cell
  with a uniform derivative bound has finite `H^d` (no convexity, no bounded-image hypothesis);
* **unconditional base cases**: `boundedCellMeasureFiniteAt_zero`, `_one`,
  `c1FullCellVectorImageMeasureFiniteAt_zero`, `_one`, and hence `proposition_5_6_zero` — Proposition
  5.6 at `d ≤ 1` in every ambient dimension, again.

So in general dimension the remaining content is exactly `BoundedCellMeasureFiniteAt S d` for `d ≥ 2`
(or its `C¹`-image form); the finiteness of `d = 2` for `n ≤ 3` is `Extras/Supplements/Section5/SurfacesInR3.lean`.
`Extras/Supplements/Section5/FiniteCoverMeasure.lean` supplies the covering API a slab/grid argument needs.

Provenance: swarm `smxg1v05h`, member m3; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.TwoDimAssembly
import CountingOMinimal.Section3.C1Band

namespace CountingOMinimal

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory Topology ContDiff

noncomputable section

/-- Unconditional modulo-null rectification of a cell at its own index, in every
parameter and ambient dimension. -/
theorem isJRectifiableModuloNull_cell_all (S : OMinStructure)
    {d n : ℕ} {C : Set (Space n)} (hC : IsCell S n C d) :
    IsJRectifiableModuloNull C d := by
  apply isJRectifiableModuloNull_cell S
    (fun k hk _ => BandStep.c1RefinedBase_pos_all_proved S k hk) hC

/-- Exact-dimensional finiteness is needed only for bounded cells of the stated
index, uniformly in the ambient dimension. -/
def BoundedCellMeasureFiniteAt (S : OMinStructure) (d : ℕ) : Prop :=
  ∀ {n : ℕ} {C : Set (Space n)}, IsCell S n C d →
    Bornology.IsBounded C → H n d C ≠ ⊤

/-- If a bounded set is `(H^j,j)`-rectifiable then its `H^j` measure is finite. -/
theorem IsHJRctifiable.measure_ne_top' {n j : ℕ} {A : Set (Space n)}
    (hA : IsHJRctifiable A j) : H n j A ≠ ⊤ := by
  obtain ⟨_, _, _, _, _, hfin⟩ := hA
  exact hfin

/-- **General-dimension assembly.** Finiteness for bounded cells of index `d`
suffices for full rectifiability of every bounded definable `d`-set. There is
no induction hypothesis on finiteness in lower dimensions: those cells are
handled by higher nullity. -/
theorem isHJRctifiable_of_dim_eq_of_cellMeasureFiniteAt
    (S : OMinStructure) {d : ℕ} (hfinite : BoundedCellMeasureFiniteAt S d)
    {n : ℕ} {A : Set (Space n)} (hdef : S.IsDefinable n A)
    (hbdd : Bornology.IsBounded A) (hdim : dim S n A = (d : WithBot ℕ)) :
    IsHJRctifiable A d := by
  classical
  have hdn : d ≤ n := by
    have h := dim_le_rank (S := S) n A
    rw [hdim] at h
    exact_mod_cast h
  by_cases hdn' : d = n
  · subst d
    exact isHJRctifiable_top_of_isBounded hbdd
  · have hn : 0 < n := by omega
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
        exact ((Finset.mem_filter.1 hCE).2) hxC
    rw [hAE]
    apply isHJRctifiable_sUnion_finset
    intro C hCE
    have hdata : C ∈ D ∧ C ⊆ A := Finset.mem_filter.1 hCE
    obtain ⟨e, hC⟩ := hDcell C hdata.1
    have he : e ≤ d := by
      have h := (le_dim_of_cell hC hdata.2).trans_eq hdim
      exact_mod_cast h
    by_cases hed : e = d
    · subst e
      exact (isJRectifiableModuloNull_cell_all S hC).isHJRctifiable
        (hfinite hC (hbdd.subset hdata.2))
    · apply isHJRctifiable_of_measure_eq_zero
      exact (isJRectifiableModuloNull_cell_all S hC).higher_measure_eq_zero (by omega)

/-- (T) at a fixed `d` follows from the same assertion for bounded cells. -/
theorem H_ne_top_of_dim_eq_of_cellMeasureFiniteAt
    (S : OMinStructure) {d : ℕ} (hfinite : BoundedCellMeasureFiniteAt S d)
    {n : ℕ} {A : Set (Space n)} (hdef : S.IsDefinable n A)
    (hbdd : Bornology.IsBounded A) (hdim : dim S n A = (d : WithBot ℕ)) :
    H n d A ≠ ⊤ :=
  (isHJRctifiable_of_dim_eq_of_cellMeasureFiniteAt S hfinite hdef hbdd hdim).measure_ne_top'

/-- Proposition 5.6 at an arbitrary fixed dimension, including `d = 0`, from
cell finiteness at that dimension alone. -/
theorem proposition_5_6_of_cellMeasureFiniteAt
    (S : OMinStructure) {d : ℕ} (hfinite : BoundedCellMeasureFiniteAt S d)
    {n : ℕ} {A : Set (Space n)} (hdef : S.IsDefinable n A)
    (hbdd : Bornology.IsBounded A) (hdim : dim S n A = (d : WithBot ℕ)) :
    ∀ j : ℕ, d ≤ j → j ≤ n → IsHJRctifiable A j := by
  intro j hdj hjn
  have hAd := isHJRctifiable_of_dim_eq_of_cellMeasureFiniteAt S hfinite hdef hbdd hdim
  rcases hdj.eq_or_lt with h | h
  · subst j
    exact hAd
  · exact isHJRctifiable_of_measure_eq_zero (hAd.higher_measure_eq_zero h)

/-- The full Proposition 5.6 follows if, separately at each index `d`, bounded
index-`d` cells have finite `H^d`. -/
theorem proposition_5_6_of_cellMeasureFiniteAt_all
    (S : OMinStructure) (hfinite : ∀ d : ℕ, BoundedCellMeasureFiniteAt S d)
    {n d : ℕ} {A : Set (Space n)} (hdef : S.IsDefinable n A)
    (hbdd : Bornology.IsBounded A) (hdim : dim S n A = (d : WithBot ℕ)) :
    ∀ j : ℕ, d ≤ j → j ≤ n → IsHJRctifiable A j :=
  proposition_5_6_of_cellMeasureFiniteAt S (hfinite d) hdef hbdd hdim

/-- Cell finiteness at fixed `d` is equivalent to finiteness of every bounded
definable set of geometric dimension exactly `d`. -/
theorem boundedCellMeasureFiniteAt_iff (S : OMinStructure) (d : ℕ) :
    BoundedCellMeasureFiniteAt S d ↔
      ∀ {n : ℕ} {A : Set (Space n)}, S.IsDefinable n A →
        Bornology.IsBounded A → dim S n A = (d : WithBot ℕ) → H n d A ≠ ⊤ := by
  constructor
  · intro h n A hdef hbdd hdim
    exact H_ne_top_of_dim_eq_of_cellMeasureFiniteAt S h hdef hbdd hdim
  · intro h n C hC hbdd
    exact h (IsCell.definable S hC) hbdd (dim_cell hC)

/-- Total-map form of the fixed-`d` analytic finiteness input. -/
def BoundedTotalVectorImageMeasureFiniteAt (S : OMinStructure) (d : ℕ) : Prop :=
  ∀ {m : ℕ} (G : Space d → Space m), Continuous G →
    S.Definable (d + m) (graphOf G) →
    Bornology.IsBounded (G '' (univ : Set (Space d))) →
    H m d (G '' (univ : Set (Space d))) ≠ ⊤

/-- A smaller input: bounded `C¹` vector images of full-index `d`-cells. -/
def C1FullCellVectorImageMeasureFiniteAt (S : OMinStructure) (d : ℕ) : Prop :=
  ∀ {m : ℕ} {B : Set (Space d)} {G : Space d → Space m}, IsCell S d B d →
    ContDiffOn ℝ 1 G B → DMapOn S B G →
    Bornology.IsBounded (G '' B) → H m d (G '' B) ≠ ⊤

/-- A definable cell chart reduces arbitrary bounded index-`d` cells to bounded
total continuous definable vector images of the parameter space. -/
theorem boundedCellMeasureFiniteAt_of_totalVectorImage
    (S : OMinStructure) {d : ℕ} (htotal : BoundedTotalVectorImageMeasureFiniteAt S d) :
    BoundedCellMeasureFiniteAt S d := by
  intro n C hC hbdd
  obtain ⟨c, hcdef⟩ := IsCell.exists_definableCellChart (S := S) hC
  have himage : c.φ '' (univ : Set (Space d)) = C := by
    ext y
    constructor
    · rintro ⟨u, -, rfl⟩
      exact c.mapsTo (mem_univ u)
    · intro hy
      obtain ⟨u, hu⟩ := c.surjOn y hy
      exact ⟨u, mem_univ u, hu⟩
  rw [← himage] at hbdd ⊢
  exact htotal c.φ c.contφ hcdef hbdd

/-- Common C1 refinement of all coordinates reduces the total-map input to the
full-index C1-cell input. At `d = 0` the parameter space is a singleton and no
decomposition is needed. -/
theorem boundedTotalVectorImageMeasureFiniteAt_of_c1FullCell
    (S : OMinStructure) {d : ℕ} (hfull : C1FullCellVectorImageMeasureFiniteAt S d) :
    BoundedTotalVectorImageMeasureFiniteAt S d := by
  classical
  intro m G hGcont hGdef hbdd
  by_cases hd : d = 0
  · subst d
    have himage : G '' (univ : Set (Space 0)) = {G 0} := by
      ext y
      constructor
      · rintro ⟨x, -, rfl⟩
        have hx : x = 0 := Subsingleton.elim _ _
        simp [hx]
      · intro hy
        rw [mem_singleton_iff] at hy
        subst y
        exact ⟨0, mem_univ _, rfl⟩
    rw [himage]
    exact (isHJRctifiable_singleton_zero (G 0)).measure_ne_top'
  · have hdpos : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
    let fs : Finset (Space d → ℝ) :=
      Finset.univ.image (fun i : Fin m => fun u => G u i)
    have hfs : ∀ f ∈ fs, S.Definable (d + 1) (graphOn f) := by
      intro f hf
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hf
      exact definable_graphOn_coordinate S hGdef i
    obtain ⟨D, ⟨hDcell, hDdisj, hDcover, -⟩, -, hDcont⟩ :=
      (BandStep.c1RefinedBase_pos_all_proved S d hdpos) ∅ fs (univ : Set (Space d))
        (by simp) hfs (definable_univ S d)
    have hcover : G '' (univ : Set (Space d)) ⊆
        ⋃ B ∈ (D : Set (Set (Space d))), G '' B := by
      rintro y ⟨u, -, rfl⟩
      obtain ⟨B, hBD, huB⟩ := hDcover u
      simp only [mem_iUnion]
      exact ⟨B, hBD, u, huB, rfl⟩
    have hfin : H m d (⋃ B ∈ (D : Set (Set (Space d))), G '' B) ≠ ⊤ := by
      apply measure_biUnion_ne_top D.finite_toSet
      intro B hBD
      obtain ⟨e, hB⟩ := hDcell B hBD
      by_cases hed : e = d
      · subst e
        apply hfull hB
        · apply contDiffOn_pi.mpr
          intro i
          exact hDcont B hBD (fun u => G u i) (Finset.mem_image.mpr
            ⟨i, Finset.mem_univ i, rfl⟩)
        · exact definableMap_restrict S (IsCell.definable S hB)
            (dmapOn_univ_of_graphOf hGdef) (subset_univ B)
        · exact hbdd.subset (image_mono (subset_univ B))
      · have helt : e < d := lt_of_le_of_ne hB.index_le hed
        have hreg : ∀ k : ℕ, 1 ≤ k → k ≤ e → C1RefinedBase S k :=
          fun k hk _ => BandStep.c1RefinedBase_pos_all_proved S k hk
        have hrect := isJRectifiableModuloNull_definableContinuous_image_cell
          S e hreg hB G hGcont hGdef
        rw [hrect.higher_measure_eq_zero helt]
        simp
    exact ne_top_of_le_ne_top hfin (measure_mono hcover)

/-- The fixed-`d` cell problem reduced to bounded C1 vector images of full-index
`d`-cells, uniformly in the target dimension. -/
theorem boundedCellMeasureFiniteAt_of_c1FullCell
    (S : OMinStructure) {d : ℕ} (hfull : C1FullCellVectorImageMeasureFiniteAt S d) :
    BoundedCellMeasureFiniteAt S d :=
  boundedCellMeasureFiniteAt_of_totalVectorImage S
    (boundedTotalVectorImageMeasureFiniteAt_of_c1FullCell S hfull)

/-- Proposition 5.6 at arbitrary fixed `d` from the single C1 vector-image
finiteness statement. -/
theorem proposition_5_6_of_c1FullCellVectorImageMeasureFiniteAt
    (S : OMinStructure) {d : ℕ} (hfull : C1FullCellVectorImageMeasureFiniteAt S d)
    {n : ℕ} {A : Set (Space n)} (hdef : S.IsDefinable n A)
    (hbdd : Bornology.IsBounded A) (hdim : dim S n A = (d : WithBot ℕ)) :
    ∀ j : ℕ, d ≤ j → j ≤ n → IsHJRctifiable A j :=
  proposition_5_6_of_cellMeasureFiniteAt S
    (boundedCellMeasureFiniteAt_of_c1FullCell S hfull) hdef hbdd hdim

/-- There are no parameter cells in `Space 0`, so the zero-dimensional full-cell
analytic input is vacuously unconditional. -/
theorem c1FullCellVectorImageMeasureFiniteAt_zero (S : OMinStructure) :
    C1FullCellVectorImageMeasureFiniteAt S 0 := by
  intro m B G hB
  cases hB

/-- The total vector-image input is unconditional at zero as well. -/
theorem boundedTotalVectorImageMeasureFiniteAt_zero (S : OMinStructure) :
    BoundedTotalVectorImageMeasureFiniteAt S 0 :=
  boundedTotalVectorImageMeasureFiniteAt_of_c1FullCell S
    (c1FullCellVectorImageMeasureFiniteAt_zero S)

/-- The total vector-image input is unconditional in parameter dimension one.
No continuity is needed beyond what is already included in the hypothesis. -/
theorem boundedTotalVectorImageMeasureFiniteAt_one (S : OMinStructure) :
    BoundedTotalVectorImageMeasureFiniteAt S 1 := by
  classical
  intro m G hGcont hGdef hbdd
  let D : Set (Space 1) := {v : Space 1 | -1 < v 0 ∧ v 0 < 1}
  let κ : Space 1 → Space 1 := fun v _ => ccKinv (v 0)
  let Φ : Space 1 → Space m := fun v => G (κ v)
  have hΦ : DMapOn S D Φ := definableMap_comp S dmapOn_ccKinv
    (dmapOn_univ_of_graphOf hGdef) (fun _ _ => Set.mem_univ _)
  have hD : S.Definable 1 D := definable_of_DMapOn S dmapOn_ccKinv
  let f : Fin m → Space 1 → ℝ := fun i v => Φ v i
  let γ : ℝ → Space m := fun t i => OneDim.scalarExtension D (f i) t
  have hf (i : Fin m) : DMapOn S D (fun v : Space 1 => (fun _ : Fin 1 => f i v)) := by
    exact definableMap_comp S hΦ (dmapOn_coord S i) (fun _ _ => Set.mem_univ _)
  have hγdef : ∀ i, S.Definable 2 (graphF (fun t => γ t i)) := by
    intro i
    change S.Definable 2 (graphF (OneDim.scalarExtension D (f i)))
    rw [OneDim.graphF_scalarExtension]
    exact definable_graphOn_extendReal hD (OneDim.dRealOn_of_dmapOn_spaceOne (hf i))
  have hγ_apply {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : γ t = Φ (OneDim.oneReal t) := by
    funext i
    exact extendReal_of_mem (show OneDim.oneReal t ∈ D from ht)
  have himage : γ '' Ioo (-1 : ℝ) 1 = G '' (univ : Set (Space 1)) := by
    ext p
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [hγ_apply ht]
      exact ⟨κ (OneDim.oneReal t), mem_univ _, rfl⟩
    · rintro ⟨u, -, rfl⟩
      let t : ℝ := ccK (u 0)
      have ht : t ∈ Ioo (-1 : ℝ) 1 := by simpa [t] using ccK_mem (u 0)
      refine ⟨t, ht, ?_⟩
      rw [hγ_apply ht]
      change G (fun _ : Fin 1 => ccKinv (ccK (u 0))) = G u
      rw [ccKinv_ccK]
      apply congrArg G
      funext i
      fin_cases i
      rfl
  have hbdd' : Bornology.IsBounded (γ '' Ioo (-1 : ℝ) 1) := by simpa [himage] using hbdd
  have hrect := OneDim.isHJRctifiable_curve_bounded S hγdef (by norm_num : (-1 : ℝ) < 1) hbdd'
  rw [himage] at hrect
  exact hrect.measure_ne_top'

/-- The full-cell C1 vector-image input is also unconditional at `d = 1`:
precompose with the parameter cell's definable chart and apply the total curve theorem. -/
theorem c1FullCellVectorImageMeasureFiniteAt_one (S : OMinStructure) :
    C1FullCellVectorImageMeasureFiniteAt S 1 := by
  classical
  intro m B G hB hGcont hGdef hbdd
  obtain ⟨c, hcdef⟩ := IsCell.exists_definableCellChart (S := S) hB
  let F : Space 1 → Space m := G ∘ c.φ
  have hFcont : Continuous F :=
    hGcont.continuousOn.comp_continuous c.contφ (fun u => c.mapsTo (mem_univ u))
  have hcomp₀ : DMapOn S univ (fun u => G (c.φ u)) := definableMap_comp S
    (φ := c.φ) (ψ := G) (D := univ) (E := B)
    (dmapOn_univ_of_graphOf hcdef) hGdef (fun u _ => c.mapsTo (mem_univ u))
  have hcomp : DMapOn S univ F := by simpa [F, Function.comp_def] using hcomp₀
  have hFdef : S.Definable (1 + m) (graphOf F) := graphOf_of_dmapOn_univ hcomp
  have hFimage : F '' (univ : Set (Space 1)) = G '' B := by
    change (G ∘ c.φ) '' (univ : Set (Space 1)) = G '' B
    rw [image_comp, image_univ, c.range_eq]
  rw [← hFimage] at hbdd ⊢
  exact boundedTotalVectorImageMeasureFiniteAt_one S F hFcont hFdef hbdd

/-- The fixed-index cell hypothesis is unconditional at index zero. -/
theorem boundedCellMeasureFiniteAt_zero (S : OMinStructure) :
    BoundedCellMeasureFiniteAt S 0 := by
  intro n C hC _
  exact hC.isHJRctifiable_zero.measure_ne_top'

/-- The fixed-index cell hypothesis is unconditional at index one, by the landed
all-ambient-dimension curve theorem. -/
theorem boundedCellMeasureFiniteAt_one (S : OMinStructure) :
    BoundedCellMeasureFiniteAt S 1 := by
  intro n C hC hbdd
  exact (OneDim.isHJRctifiable_cell_of_index_one S hC hbdd).measure_ne_top'

/-- Index-zero Proposition 5.6 through the general assembly. -/
theorem proposition_5_6_zero (S : OMinStructure)
    {n : ℕ} {A : Set (Space n)} (hdef : S.IsDefinable n A)
    (hbdd : Bornology.IsBounded A) (hdim : dim S n A = (0 : WithBot ℕ)) :
    ∀ j : ℕ, 0 ≤ j → j ≤ n → IsHJRctifiable A j :=
  proposition_5_6_of_cellMeasureFiniteAt S (boundedCellMeasureFiniteAt_zero S)
    hdef hbdd hdim

/-- On a full-index cell, a uniform within-derivative bound immediately supplies
the analytic finiteness input. No convexity or bounded-image hypothesis is needed. -/
theorem H_image_cell_ne_top_of_contDiffOn_bounded_fderivWithin
    (S : OMinStructure) {d m : ℕ} {B : Set (Space d)} {G : Space d → Space m}
    {K : NNReal} (hB : IsCell S d B d) (hBbdd : Bornology.IsBounded B)
    (hG : ContDiffOn ℝ 1 G B)
    (hK : ∀ x ∈ B, ‖fderivWithin ℝ G B x‖₊ ≤ K) : H m d (G '' B) ≠ ⊤ :=
  (isHJRctifiable_image_of_contDiffOn_bounded_fderivWithin
    (hB.isOpen_of_index_eq rfl) hBbdd hG hK).measure_ne_top'

/-- Ordinary-derivative variant of `H_image_cell_ne_top_of_contDiffOn_bounded_fderivWithin`. -/
theorem H_image_cell_ne_top_of_contDiffOn_bounded_fderiv
    (S : OMinStructure) {d m : ℕ} {B : Set (Space d)} {G : Space d → Space m}
    {K : NNReal} (hB : IsCell S d B d) (hBbdd : Bornology.IsBounded B)
    (hG : ContDiffOn ℝ 1 G B) (hK : ∀ x ∈ B, ‖fderiv ℝ G x‖₊ ≤ K) :
    H m d (G '' B) ≠ ⊤ :=
  (isHJRctifiable_image_of_contDiffOn_bounded_fderiv
    (hB.isOpen_of_index_eq rfl) hBbdd hG hK).measure_ne_top'

end

end CountingOMinimal

#print axioms CountingOMinimal.isJRectifiableModuloNull_cell_all
#print axioms CountingOMinimal.isHJRctifiable_of_dim_eq_of_cellMeasureFiniteAt
#print axioms CountingOMinimal.H_ne_top_of_dim_eq_of_cellMeasureFiniteAt
#print axioms CountingOMinimal.proposition_5_6_of_cellMeasureFiniteAt
#print axioms CountingOMinimal.proposition_5_6_of_cellMeasureFiniteAt_all
#print axioms CountingOMinimal.boundedCellMeasureFiniteAt_iff
#print axioms CountingOMinimal.boundedCellMeasureFiniteAt_of_totalVectorImage
#print axioms CountingOMinimal.boundedTotalVectorImageMeasureFiniteAt_of_c1FullCell
#print axioms CountingOMinimal.boundedCellMeasureFiniteAt_of_c1FullCell
#print axioms CountingOMinimal.proposition_5_6_of_c1FullCellVectorImageMeasureFiniteAt
#print axioms CountingOMinimal.boundedCellMeasureFiniteAt_zero
#print axioms CountingOMinimal.boundedCellMeasureFiniteAt_one
#print axioms CountingOMinimal.proposition_5_6_zero
#print axioms CountingOMinimal.H_image_cell_ne_top_of_contDiffOn_bounded_fderivWithin
#print axioms CountingOMinimal.H_image_cell_ne_top_of_contDiffOn_bounded_fderiv
#print axioms CountingOMinimal.boundedTotalVectorImageMeasureFiniteAt_one
#print axioms CountingOMinimal.c1FullCellVectorImageMeasureFiniteAt_one
#print axioms CountingOMinimal.c1FullCellVectorImageMeasureFiniteAt_zero
#print axioms CountingOMinimal.boundedTotalVectorImageMeasureFiniteAt_zero
