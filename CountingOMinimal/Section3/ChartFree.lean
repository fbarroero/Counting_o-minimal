/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# The chart gap at the `m = 3` step: dimension and cell parametrisations, chart-free

Member m1 of swarm `smxd6bnni`, direction d4.  Two files' worth of results in one place:
`CellDim.lean` (the chart-free dimension lemmas) and `CubeImage.lean` (cube images of cells,
`UF_2` assembly).  See `README.md` in this directory for the statements, the exact build command
and the residual obligations.
-/
import CountingOMinimal.Section3.Cells
import CountingOMinimal.Section3.MapCalculus
import CountingOMinimal.Section3.Param
import CountingOMinimal.Section3.WindowLocus

open Set Function
open scoped Topology

namespace CountingOMinimal
noncomputable section



variable (S : OMinStructure)

/-! ## 0. Coordinates: continuity and distance -/

/-- The projection `init : ℝⁿ⁺¹ → ℝⁿ` is continuous. -/
theorem continuous_init {n : ℕ} : Continuous (init : Space (n + 1) → Space n) :=
  continuous_pi fun i => continuous_apply _

/-- The last coordinate is continuous. -/
theorem continuous_lastCoord {n : ℕ} : Continuous (lastCoord : Space (n + 1) → ℝ) :=
  continuous_apply _

/-- A vertical line `t ↦ (x, t)` is continuous. -/
theorem continuous_snocPt_right' {n : ℕ} (x : Space n) :
    Continuous (fun t : ℝ => snocPt x t) :=
  continuous_snocPt.comp (continuous_const.prodMk continuous_id)

/-- The last coordinate as a continuous `EReal`-valued function. -/
theorem continuous_lastCoord_ereal {n : ℕ} :
    Continuous (fun p : Space (n + 1) => ((lastCoord p : ℝ) : EReal)) :=
  continuous_coe_real_ereal.comp continuous_lastCoord

/-- A point of `ℝⁿ⁺¹` read from its coordinates: `(init p, lastCoord p) = p`. -/
theorem snocPt_init_lastCoord'' {n : ℕ} (p : Space (n + 1)) :
    snocPt (init p) (lastCoord p) = p := snocPt_init_lastCoord p

/-- `init` does not increase distances. -/
theorem dist_init_le {n : ℕ} (p q : Space (n + 1)) :
    dist (init p) (init q) ≤ dist p q := by
  rw [dist_pi_le_iff dist_nonneg]
  intro i
  exact (dist_pi_le_iff (f := p) (g := q) dist_nonneg).mp le_rfl (Fin.castSucc i)

/-- Points with the same horizontal coordinate differ only in the last coordinate. -/
theorem dist_snocPt_snocPt {n : ℕ} (x : Space n) (t t' : ℝ) :
    dist (snocPt x t) (snocPt x t') ≤ |t - t'| := by
  rw [dist_pi_le_iff (abs_nonneg _)]
  refine Fin.lastCases ?_ ?_
  · simp only [snocPt, Fin.val_last, Nat.lt_irrefl, dite_false, Real.dist_eq]
    exact le_rfl
  · intro j
    simp only [snocPt, Fin.val_castSucc, dite_eq_left j.isLt, dist_self]
    exact abs_nonneg _

/-! ## 1. Two elementary facts about `EReal` -/

/-- The strict order on `EReal × EReal` is open. -/
theorem isOpen_lt_ereal : IsOpen {q : EReal × EReal | q.1 < q.2} := by
  have h : {q : EReal × EReal | q.1 < q.2}
      = ⋃ c : ℝ, {q : EReal × EReal | q.1 < (c : EReal)} ∩ {q | (c : EReal) < q.2} := by
    ext q
    rw [mem_iUnion]
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hq => (EReal.exists_between_coe_real hq).imp fun _ hc => ⟨hc.1, hc.2⟩,
      fun ⟨_, h1, h2⟩ => h1.trans h2⟩
  rw [h]
  exact isOpen_iUnion fun c =>
    ((isOpen_gt' (c : EReal)).preimage continuous_fst).inter
      ((isOpen_lt' (c : EReal)).preimage continuous_snd)

/-! ## 2. A graph over a cell is nowhere dense -/

/-- Over a point of its domain, the closure of the graph of a continuous function is a graph. -/
theorem lastCoord_eq_of_mem_closure_graph {n : ℕ} {X : Set (Space n)} {f : Space n → ℝ}
    (hf : ContinuousOn f X) {q : Space (n + 1)}
    (hq : q ∈ closure {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)})
    (hqx : init q ∈ X) : lastCoord q = f (init q) := by
  have hcont := (Metric.continuousWithinAt_iff.mp (hf.continuousWithinAt hqx))
  have key : ∀ ε > 0, |lastCoord q - f (init q)| < ε := by
    intro ε hε
    obtain ⟨η, hη, hη'⟩ := hcont (ε / 2) (by linarith)
    set V : Set (Space (n + 1)) :=
      {p | dist (init p) (init q) < η ∧ |lastCoord p - lastCoord q| < ε / 2} with hV
    have hVopen : IsOpen V := by
      have h1 : IsOpen {p : Space (n + 1) | init p ∈ Metric.ball (init q) η} :=
        Metric.isOpen_ball.preimage continuous_init
      have h2 : IsOpen {p : Space (n + 1) | lastCoord p ∈ Metric.ball (lastCoord q) (ε / 2)} :=
        Metric.isOpen_ball.preimage continuous_lastCoord
      have hEq : V = {p : Space (n + 1) | init p ∈ Metric.ball (init q) η} ∩
          {p : Space (n + 1) | lastCoord p ∈ Metric.ball (lastCoord q) (ε / 2)} := by
        ext p
        simp only [hV, mem_inter_iff, mem_ofPred_eq, Metric.mem_ball, Real.dist_eq]
      rw [hEq]
      exact h1.inter h2
    have hVmem : V ∈ 𝓝 q := hVopen.mem_nhds (by simp [hV, hη, hε])
    obtain ⟨p, hpV, hpG⟩ := mem_closure_iff_nhds.mp hq V hVmem
    have hdist : dist (init p) (init q) < η := hpV.1
    have hvert : |lastCoord p - lastCoord q| < ε / 2 := hpV.2
    have hval : dist (f (init p)) (f (init q)) < ε / 2 := hη' hpG.1 hdist
    rw [Real.dist_eq] at hval
    have hvert' : |lastCoord q - lastCoord p| < ε / 2 := by
      rwa [abs_sub_comm]
    have htri : |lastCoord q - f (init q)|
        ≤ |lastCoord q - lastCoord p| + |lastCoord p - f (init q)| := by
      calc |lastCoord q - f (init q)|
          = |(lastCoord q - lastCoord p) + (lastCoord p - f (init q))| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have hlast : lastCoord p = f (init p) := hpG.2
    have htri' : |lastCoord p - f (init q)| = |f (init p) - f (init q)| := by rw [hlast]
    rw [htri'] at htri
    linarith

  have hzero : lastCoord q - f (init q) = 0 := by
    by_contra h
    have hpos : 0 < |lastCoord q - f (init q)| := abs_pos.mpr h
    exact absurd (key _ hpos) (lt_irrefl _)
  linarith

/-- Points with the same last coordinate are at horizontal distance. -/
theorem dist_snocPt_snocPt_left {n : ℕ} (x y : Space n) (t : ℝ) :
    dist (snocPt x t) (snocPt y t) ≤ dist x y := by
  rw [dist_pi_le_iff dist_nonneg]
  intro i
  by_cases h : (i : ℕ) < n
  · simp only [snocPt, dite_eq_left h]
    exact (dist_pi_le_iff (f := x) (g := y) dist_nonneg).mp le_rfl ⟨i, h⟩
  · have hi : i = Fin.last n := by
      ext
      simp only [Fin.val_last]
      have := i.isLt
      omega
    subst hi
    simp only [snocPt, Fin.val_last, Nat.lt_irrefl, dite_false, dist_self]
    exact dist_nonneg

/-- The graph of a function continuous on `X` is nowhere dense in `ℝⁿ⁺¹`. -/
theorem interior_closure_graphCell {n : ℕ} {X : Set (Space n)} {f : Space n → ℝ}
    (hf : ContinuousOn f X) :
    interior (closure {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)}) = ∅ := by
  set G : Set (Space (n + 1)) := {p | init p ∈ X ∧ lastCoord p = f (init p)} with hG
  rw [← not_nonempty_iff_eq_empty]
  rintro ⟨q, hq⟩
  -- a point of the interior which lies on the graph
  obtain ⟨p, hpU, hpG⟩ :=
    mem_closure_iff_nhds.mp (interior_subset hq) (interior (closure G)) (isOpen_interior.mem_nhds hq)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hpU)
  -- the vertical perturbation of `p` by `ε / 2` stays in the interior
  have hpp : p = snocPt (init p) (lastCoord p) := (snocPt_init_lastCoord p).symm
  have hdist : dist (snocPt (init p) (lastCoord p + ε / 2)) p < ε := by
    have h := dist_snocPt_snocPt (init p) (lastCoord p + ε / 2) (lastCoord p)
    have hε' : |lastCoord p + ε / 2 - lastCoord p| < ε := by
      rw [show lastCoord p + ε / 2 - lastCoord p = ε / 2 by ring, abs_of_pos (by linarith)]
      linarith
    have h2 : dist (snocPt (init p) (lastCoord p + ε / 2))
        (snocPt (init p) (lastCoord p)) < ε := lt_of_le_of_lt h hε'
    rwa [snocPt_init_lastCoord] at h2
  have hmem : snocPt (init p) (lastCoord p + ε / 2) ∈ closure G :=
    interior_subset (hball hdist)
  have hinit : init (snocPt (init p) (lastCoord p + ε / 2)) ∈ X := by
    rw [init_snocPt]
    exact hpG.1
  have hlast := lastCoord_eq_of_mem_closure_graph hf hmem hinit
  rw [lastCoord_snocPt, init_snocPt] at hlast
  linarith [hpG.2]

/-! ## 3. The region between two continuous `EReal`-valued functions -/

/-- **A region between two continuous `EReal`-valued sections of an open set is open.** -/
theorem isOpen_ivlCell {n : ℕ} {X : Set (Space n)} {f g : Space n → EReal}
    (hX : IsOpen X) (hf : ContinuousOn f X) (hg : ContinuousOn g X)
    (hfg : ∀ x ∈ X, f x < g x) : IsOpen
      {p : Space (n + 1) | init p ∈ X ∧ f (init p) < (lastCoord p : EReal) ∧
        (lastCoord p : EReal) < g (init p)} := by
  have hU : IsOpen (init ⁻¹' X : Set (Space (n + 1))) := hX.preimage continuous_init
  have hF : ContinuousOn (fun p : Space (n + 1) => f (init p)) (init ⁻¹' X) :=
    hf.comp continuous_init.continuousOn fun _ hp => hp
  have hG : ContinuousOn (fun p : Space (n + 1) => g (init p)) (init ⁻¹' X) :=
    hg.comp continuous_init.continuousOn fun _ hp => hp
  have hL : Continuous (fun p : Space (n + 1) => ((lastCoord p : ℝ) : EReal)) :=
    continuous_lastCoord_ereal
  have h1 : IsOpen (init ⁻¹' X ∩
      {p : Space (n + 1) | f (init p) < ((lastCoord p : ℝ) : EReal)}) := by
    have hc : ContinuousOn
        (fun p : Space (n + 1) => (f (init p), ((lastCoord p : ℝ) : EReal))) (init ⁻¹' X) :=
      hF.prodMk hL.continuousOn
    exact hc.isOpen_inter_preimage hU isOpen_lt_ereal
  have h2 : IsOpen (init ⁻¹' X ∩
      {p : Space (n + 1) | ((lastCoord p : ℝ) : EReal) < g (init p)}) := by
    have hc : ContinuousOn
        (fun p : Space (n + 1) => (((lastCoord p : ℝ) : EReal), g (init p))) (init ⁻¹' X) :=
      hL.continuousOn.prodMk hG
    exact hc.isOpen_inter_preimage hU isOpen_lt_ereal
  have hEq : {p : Space (n + 1) | init p ∈ X ∧ f (init p) < (lastCoord p : EReal) ∧
        (lastCoord p : EReal) < g (init p)}
      = (init ⁻¹' X ∩ {p : Space (n + 1) | f (init p) < ((lastCoord p : ℝ) : EReal)}) ∩
        (init ⁻¹' X ∩ {p : Space (n + 1) | ((lastCoord p : ℝ) : EReal) < g (init p)}) := by
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
    tauto
  rw [hEq]
  exact h1.inter h2

/-- **A region is nowhere dense when its base is.**  Only `init '' R ⊆ X` is used. -/
theorem interior_closure_ivlCell {n : ℕ} {X : Set (Space n)} {f g : Space n → EReal}
    (hX : interior (closure X) = ∅) :
    interior (closure {p : Space (n + 1) | init p ∈ X ∧ f (init p) < (lastCoord p : EReal) ∧
      (lastCoord p : EReal) < g (init p)}) = ∅ := by
  set R : Set (Space (n + 1)) :=
    {p | init p ∈ X ∧ f (init p) < (lastCoord p : EReal) ∧
      (lastCoord p : EReal) < g (init p)} with hR
  rw [← not_nonempty_iff_eq_empty]
  rintro ⟨q, hq⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hq)
  -- the whole `ε`-ball around `init q` lies in the closure of the base
  have hsub : Metric.ball (init q) ε ⊆ closure X := by
    intro y hyε
    have hdist : dist (snocPt y (lastCoord q)) q < ε := by
      have h := lt_of_le_of_lt (dist_snocPt_snocPt_left y (init q) (lastCoord q)) hyε
      rwa [snocPt_init_lastCoord] at h
    have hmem : snocPt y (lastCoord q) ∈ interior (closure R) := hball hdist
    have hcl : snocPt y (lastCoord q) ∈ closure R := interior_subset hmem
    have h1 : init '' closure R ⊆ closure (init '' R) :=
      image_closure_subset_closure_image continuous_init
    have h2 : init '' R ⊆ X := by
      rintro z ⟨p, hp, rfl⟩
      exact hp.1
    have hcl' : init (snocPt y (lastCoord q)) ∈ init '' closure R :=
      ⟨snocPt y (lastCoord q), hcl, rfl⟩
    have hinit : init (snocPt y (lastCoord q)) ∈ closure X :=
      Set.mem_of_subset_of_mem (Set.Subset.trans h1 (closure_mono h2)) hcl'
    rwa [init_snocPt] at hinit
  have hmem : init q ∈ interior (closure X) :=
    interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self hε)
  rw [hX] at hmem
  exact hmem

/-! ## 4. The dimension dichotomy -/

/-- **A cell either fills its ambient dimension and is open, or is lower dimensional with
nowhere dense closure.**  This is the chart-free content of the reference's
`IsCylindricalCell.dimension_dichotomy`. -/
theorem isCell_dimension_dichotomy {n d : ℕ} {C : Set (Space n)} (hC : IsCell S n C d) :
    (d = n ∧ IsOpen C) ∨ (d < n ∧ interior (closure C) = ∅) := by
  induction hC with
  | point r =>
      refine Or.inr ⟨by norm_num, ?_⟩
      have hclosed : IsClosed {x : Space 1 | x 0 = r} :=
        isClosed_eq (continuous_apply 0) continuous_const
      rw [hclosed.closure_eq, ← not_nonempty_iff_eq_empty]
      rintro ⟨x, hx⟩
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
      have hx0 : x 0 = r := interior_subset hx
      have hy : (fun _ : Fin 1 => x 0 + ε / 2) ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, dist_pi_lt_iff hε]
        intro i
        rw [Real.dist_eq]
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        rw [show x 0 + ε / 2 - x 0 = ε / 2 by ring, abs_of_pos (by linarith)]
        linarith
      have hfe : x 0 + ε / 2 = r := by
        have := interior_subset (hball hy)
        simpa using this
      linarith
  | interval a b hab =>
      refine Or.inl ⟨rfl, ?_⟩
      have h : {x : Space 1 | a < (x 0 : EReal) ∧ (x 0 : EReal) < b}
          = (fun x : Space 1 => ((x 0 : ℝ) : EReal)) ⁻¹' (Ioo a b) := rfl
      rw [h]
      exact isOpen_Ioo.preimage (continuous_coe_real_ereal.comp (continuous_apply 0))
  | graph hX hf hdf ih =>
      refine Or.inr ⟨?_, interior_closure_graphCell hf⟩
      rcases ih with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
  | ivl hX hf hg hfd hgd hfg ih =>
      rcases ih with ⟨hdn, hXopen⟩ | ⟨hdn, hXempty⟩
      · exact Or.inl ⟨by omega, isOpen_ivlCell hXopen hf hg hfg⟩
      · exact Or.inr ⟨by omega, interior_closure_ivlCell hXempty⟩

/-- A cell of `ℝⁿ` has index at most `n`. -/
theorem isCell_index_le {n d : ℕ} {C : Set (Space n)} (hC : IsCell S n C d) : d ≤ n :=
  (isCell_dimension_dichotomy S hC).elim (fun h => le_of_eq h.1) (fun h => le_of_lt h.1)

/-- **A cell is open exactly when it fills the ambient dimension.**  This is the chart-free
content of the reference's `IsCylindricalCell.isOpen_iff_dimension_eq`. -/
theorem isCell_isOpen_iff {n d : ℕ} {C : Set (Space n)} (hC : IsCell S n C d) :
    IsOpen C ↔ d = n := by
  constructor
  · intro hop
    rcases isCell_dimension_dichotomy S hC with h | ⟨hdn, hempty⟩
    · exact h.1
    · exfalso
      obtain ⟨x, hx⟩ := IsCell.nonempty hC
      have hx' : x ∈ interior (closure C) := interior_maximal subset_closure hop hx
      rw [hempty] at hx'
      exact hx'
  · intro hdn
    rcases isCell_dimension_dichotomy S hC with h | ⟨hdn', -⟩
    · exact h.2
    · exact absurd hdn hdn'.ne

/-! ## 5. Full-dimensional cells of a finite cover are dense -/

/-- The points lying in a cell of the cover whose index is the ambient dimension. -/
def fullCellSet (S : OMinStructure) {n : ℕ} (D : Finset (Set (Space n))) : Set (Space n) :=
  {x | ∃ C ∈ D, x ∈ C ∧ ∃ d : ℕ, IsCell S n C d ∧ d = n}

/-- The points lying in a cell of the cover of lower index. -/
def lowerCellSet (S : OMinStructure) {n : ℕ} (D : Finset (Set (Space n))) : Set (Space n) :=
  {x | ∃ C ∈ D, x ∈ C ∧ ∃ d : ℕ, IsCell S n C d ∧ d < n}

/-- The union of the lower-dimensional cells of a finite cover is nowhere dense. -/
theorem interior_closure_lowerCellSet {n : ℕ} :
    ∀ (D : Finset (Set (Space n))), (∀ C ∈ D, ∃ d : ℕ, IsCell S n C d) →
      interior (closure (lowerCellSet S D)) = ∅ := by
  classical
  intro D
  induction D using Finset.induction_on with
  | empty =>
      intro _
      have hempty : lowerCellSet S (∅ : Finset (Set (Space n))) = (∅ : Set (Space n)) := by
        rw [← not_nonempty_iff_eq_empty]
        rintro ⟨x, C, hC, -⟩
        exact absurd hC (Finset.notMem_empty C)
      rw [hempty, closure_empty, interior_empty]
  | insert C D hCD ih =>
      intro hcell
      have hcellD : ∀ C' ∈ D, ∃ d : ℕ, IsCell S n C' d :=
        fun C' hC' => hcell C' (Finset.mem_insert_of_mem hC')
      have hih := ih hcellD
      obtain ⟨d, hd⟩ := hcell C (Finset.mem_insert_self C D)
      by_cases hlow : d < n
      · -- the new cell is lower dimensional
        have hCempty : interior (closure C) = ∅ :=
          ((isCell_dimension_dichotomy S hd).resolve_left fun h => absurd h.1 hlow.ne).2
        have hsub : lowerCellSet S (insert C D) ⊆ C ∪ lowerCellSet S D := by
          rintro x ⟨C', hC', hxC', d', hd', hlt⟩
          rcases Finset.mem_insert.mp hC' with rfl | hC'
          · exact Or.inl hxC'
          · exact Or.inr ⟨C', hC', hxC', d', hd', hlt⟩
        have hempty : interior (closure C ∪ closure (lowerCellSet S D)) = ∅ := by
          rw [interior_union_isClosed_of_interior_empty isClosed_closure hih, hCempty]
        refine eq_empty_of_subset_empty ?_
        refine (interior_mono ?_).trans (subset_of_eq hempty)
        rw [← closure_union]
        exact closure_mono hsub
      · -- the new cell is full dimensional, so it contributes no lower-dimensional point
        have hdn : d = n := by
          rcases isCell_dimension_dichotomy S hd with h | h
          · exact h.1
          · exact absurd h.1 hlow
        have hsub : lowerCellSet S (insert C D) ⊆ lowerCellSet S D := by
          rintro x ⟨C', hC', hxC', d', hd', hlt⟩
          rcases Finset.mem_insert.mp hC' with hC'C | hC'
          · -- a lower-dimensional witness for `C` contradicts its openness
            exfalso
            have hdC : IsCell S n C d' := hC'C ▸ hd'
            have hCopen : IsOpen C := (isCell_isOpen_iff S hd).mpr hdn
            have hCempty : interior (closure C) = ∅ :=
              ((isCell_dimension_dichotomy S hdC).resolve_left fun h => absurd h.1 hlt.ne).2
            obtain ⟨z, hz⟩ := IsCell.nonempty hdC
            have hz' : z ∈ interior (closure C) := interior_maximal subset_closure hCopen hz
            rw [hCempty] at hz'
            exact hz'
          · exact ⟨C', hC', hxC', d', hd', hlt⟩
        refine eq_empty_of_subset_empty ?_
        refine (interior_mono ?_).trans (subset_of_eq hih)
        exact closure_mono hsub

/-- **In a finite cover of `ℝⁿ` by cells, the points of full dimension are dense.**  This is the
chart-free content of the reference's `CdcdOf.dense_fullDimension`. -/
theorem dense_fullCellSet {n : ℕ} (D : Finset (Set (Space n)))
    (hcell : ∀ C ∈ D, ∃ d : ℕ, IsCell S n C d)
    (hcov : ∀ p : Space n, ∃ C ∈ D, p ∈ C) : Dense (fullCellSet S D) := by
  classical
  rw [dense_iff_inter_open]
  intro U hU hUne
  by_contra hcon
  have hsub : U ⊆ lowerCellSet S D := by
    intro x hx
    obtain ⟨C, hC, hxC⟩ := hcov x
    obtain ⟨d, hd⟩ := hcell C hC
    by_cases hdn : d = n
    · exact absurd ⟨x, hx, ⟨C, hC, hxC, d, hd, hdn⟩⟩ hcon
    · exact ⟨C, hC, hxC, d, hd, lt_of_le_of_ne (isCell_index_le S hd) hdn⟩
  obtain ⟨x, hx⟩ := hUne
  have hmem : x ∈ interior (closure (lowerCellSet S D)) :=
    interior_maximal (hsub.trans subset_closure) hU hx
  rw [interior_closure_lowerCellSet S D hcell] at hmem
  exact hmem

/-! ## 6. The form consumed by the `m → m + 1` step

The reference uses the two lemmas above exactly as follows: given an open `U` meeting a
decomposition, pick a point of `U` lying in an open full-dimensional cell. -/

/-- **A point of an open set with a full-dimensional cell of the cover through it.** -/
theorem exists_mem_open_of_fullCellSet {n : ℕ} (D : Finset (Set (Space n)))
    (hcell : ∀ C ∈ D, ∃ d : ℕ, IsCell S n C d)
    (hcov : ∀ p : Space n, ∃ C ∈ D, p ∈ C)
    {U : Set (Space n)} (hU : IsOpen U) (hUne : U.Nonempty) :
    ∃ x ∈ U, ∃ C ∈ D, x ∈ C ∧ ∃ d : ℕ, IsCell S n C d ∧ d = n ∧ IsOpen C := by
  obtain ⟨x, hxU, hxF⟩ :=
    (dense_iff_inter_open.mp (dense_fullCellSet S D hcell hcov)) U hU hUne
  obtain ⟨C, hC, hxC, d, hd, hdn⟩ := hxF
  exact ⟨x, hxU, C, hC, hxC, d, hd, hdn, (isCell_isOpen_iff S hd).mpr hdn⟩


/-! # Part II. Cube images of cells -/



variable {S : OMinStructure}

/-! ## 1. The graph of `t ↦ ereInterpOn a b t` is definable -/

/-- A polynomial equation in two variables is definable. -/
theorem definable_poly2_eq (P : MvPolynomial (Fin 2) ℝ) :
    S.Definable 2 {p : Space 2 | MvPolynomial.eval p P = 0} :=
  param_definable_poly_eq (S := S) P

/-- **The graph of the two-variable interpolation is definable**, for any pair of extended
endpoints.  The four cases are the polynomial identities `ereInterpOn_bt_iff`,
`ereInterpOn_bg_iff`, `ereInterpOn_ft_iff`, `ereInterpOn_ff_iff`. -/
theorem definable_ereInterpOn_graph {a b : EReal} (hab : a < b) :
    S.Definable 2 {p : Space 2 | p 1 = ereInterpOn a b (p 0)} := by
  have hb_bot : b ≠ ⊥ := by rintro rfl; exact absurd hab (by simp)
  have ha_top : a ≠ ⊤ := by rintro rfl; exact absurd hab (by simp)
  have hpos : S.Definable 2 {p : Space 2 | 0 < p 0} := param_definable_coord_pos (S := S) 0
  have hlt1 : S.Definable 2 {p : Space 2 | p 0 < 1} := param_definable_coord_lt_one (S := S) 0
  have hunit : S.Definable 2 {p : Space 2 | 0 < p 0 ∧ p 0 < 1} :=
    lemma_3_1_i_proof S hpos hlt1
  have hzero : S.Definable 2 {p : Space 2 | p 1 = 0} := by
    have h := definable_poly2_eq (S := S) (MvPolynomial.X 1)
    convert h using 2
    ext p
    simp
  rcases eq_or_ne a ⊥ with rfl | ha
  · rcases eq_or_ne b ⊤ with rfl | hb
    · -- `(⊥, ⊤)`
      have hcore : S.Definable 2 {p : Space 2 |
          p 1 * p 0 * (1 - p 0) - ((1 - p 0) * (1 - p 0) - p 0 * p 0) = 0} := by
        have h := definable_poly2_eq (S := S)
          (MvPolynomial.X 1 * MvPolynomial.X 0 * (1 - MvPolynomial.X 0) -
            ((1 - MvPolynomial.X 0) * (1 - MvPolynomial.X 0) - MvPolynomial.X 0 * MvPolynomial.X 0))
        convert h using 2
        ext p
        simp [MvPolynomial.eval_sub, MvPolynomial.eval_mul]
      have hset : {p : Space 2 | p 1 = ereInterpOn ⊥ ⊤ (p 0)}
          = ({p : Space 2 | 0 < p 0 ∧ p 0 < 1} ∩ {p : Space 2 |
              p 1 * p 0 * (1 - p 0) - ((1 - p 0) * (1 - p 0) - p 0 * p 0) = 0}) ∪
            ({p : Space 2 | ¬ (0 < p 0 ∧ p 0 < 1)} ∩ {p : Space 2 | p 1 = 0}) := by
        ext p
        rw [mem_union, mem_inter_iff, mem_inter_iff, mem_ofPred_eq, mem_ofPred_eq,
          mem_ofPred_eq, mem_ofPred_eq, ereInterpOn_bt_iff]
        tauto
      rw [hset]
      exact S.definable_union 2 (lemma_3_1_i_proof S hunit hcore)
        (lemma_3_1_i_proof S (S.definable_compl 2 hunit) hzero)
    · -- `(⊥, b)` with `b` finite
      have hcoe : (b.toReal : EReal) = b := EReal.coe_toReal hb hb_bot
      have hcore : S.Definable 2 {p : Space 2 | p 1 * p 0 - (b.toReal * p 0 - (1 - p 0)) = 0} := by
        have h := definable_poly2_eq (S := S)
          (MvPolynomial.X 1 * MvPolynomial.X 0 -
            (MvPolynomial.C b.toReal * MvPolynomial.X 0 - (1 - MvPolynomial.X 0)))
        convert h using 2
        ext p
        simp [MvPolynomial.eval_sub, MvPolynomial.eval_mul]
      have hset : {p : Space 2 | p 1 = ereInterpOn ⊥ b (p 0)}
          = ({p : Space 2 | 0 < p 0 ∧ p 0 < 1} ∩ {p : Space 2 |
              p 1 * p 0 - (b.toReal * p 0 - (1 - p 0)) = 0}) ∪
            ({p : Space 2 | ¬ (0 < p 0 ∧ p 0 < 1)} ∩ {p : Space 2 | p 1 = 0}) := by
        ext p
        rw [mem_union, mem_inter_iff, mem_inter_iff, mem_ofPred_eq, mem_ofPred_eq,
          mem_ofPred_eq, mem_ofPred_eq, ← hcoe, ereInterpOn_bg_iff]
        tauto
      rw [hset]
      exact S.definable_union 2 (lemma_3_1_i_proof S hunit hcore)
        (lemma_3_1_i_proof S (S.definable_compl 2 hunit) hzero)
  · rcases eq_or_ne b ⊤ with rfl | hb
    · -- `(a, ⊤)` with `a` finite
      have hcoe : (a.toReal : EReal) = a := EReal.coe_toReal ha_top ha
      have hcore : S.Definable 2 {p : Space 2 |
          p 1 * (1 - p 0) - (a.toReal * (1 - p 0) + p 0) = 0} := by
        have h := definable_poly2_eq (S := S)
          (MvPolynomial.X 1 * (1 - MvPolynomial.X 0) -
            (MvPolynomial.C a.toReal * (1 - MvPolynomial.X 0) + MvPolynomial.X 0))
        convert h using 2
        ext p
        simp [MvPolynomial.eval_sub, MvPolynomial.eval_mul]
      have hset : {p : Space 2 | p 1 = ereInterpOn a ⊤ (p 0)}
          = ({p : Space 2 | 0 < p 0 ∧ p 0 < 1} ∩ {p : Space 2 |
              p 1 * (1 - p 0) - (a.toReal * (1 - p 0) + p 0) = 0}) ∪
            ({p : Space 2 | ¬ (0 < p 0 ∧ p 0 < 1)} ∩ {p : Space 2 | p 1 = 0}) := by
        ext p
        rw [mem_union, mem_inter_iff, mem_inter_iff, mem_ofPred_eq, mem_ofPred_eq,
          mem_ofPred_eq, mem_ofPred_eq, ← hcoe, ereInterpOn_ft_iff]
        tauto
      rw [hset]
      exact S.definable_union 2 (lemma_3_1_i_proof S hunit hcore)
        (lemma_3_1_i_proof S (S.definable_compl 2 hunit) hzero)
    · -- `(a, b)` both finite
      have hca : (a.toReal : EReal) = a := EReal.coe_toReal ha_top ha
      have hcb : (b.toReal : EReal) = b := EReal.coe_toReal hb hb_bot
      have hcore : S.Definable 2 {p : Space 2 |
          p 1 - (a.toReal + p 0 * (b.toReal - a.toReal)) = 0} := by
        have h := definable_poly2_eq (S := S)
          (MvPolynomial.X 1 - (MvPolynomial.C a.toReal +
            MvPolynomial.X 0 * (MvPolynomial.C b.toReal - MvPolynomial.C a.toReal)))
        convert h using 2
        ext p
        simp [MvPolynomial.eval_sub, MvPolynomial.eval_mul]
      have hset : {p : Space 2 | p 1 = ereInterpOn a b (p 0)}
          = ({p : Space 2 | 0 < p 0 ∧ p 0 < 1} ∩ {p : Space 2 |
              p 1 - (a.toReal + p 0 * (b.toReal - a.toReal)) = 0}) ∪
            ({p : Space 2 | ¬ (0 < p 0 ∧ p 0 < 1)} ∩ {p : Space 2 | p 1 = 0}) := by
        ext p
        rw [mem_union, mem_inter_iff, mem_inter_iff, mem_ofPred_eq, mem_ofPred_eq,
          mem_ofPred_eq, mem_ofPred_eq, ← hca, ← hcb, ereInterpOn_ff_iff]
        tauto
      rw [hset]
      exact S.definable_union 2 (lemma_3_1_i_proof S hunit hcore)
        (lemma_3_1_i_proof S (S.definable_compl 2 hunit) hzero)

/-! ## 2. `Space 1`-valued maps: graphs and the interval cell -/

/-- `pair x y` with a one-dimensional second block is `snocPt`. -/
theorem pair_spaceOne {n : ℕ} (x : Space n) (y : Space 1) :
    pair x y = snocPt x (y 0) := by
  funext i
  by_cases h : (i : ℕ) < n
  · have h' : i = Fin.castAdd 1 ⟨(i : ℕ), h⟩ := Fin.ext rfl
    rw [h']
    simp only [pair, Fin.append_left, snocPt, Fin.val_castAdd, dite_eq_left h]
  · have hi : i = Fin.last n := by
      ext
      simp only [Fin.val_last]
      have := i.isLt
      omega
    subst hi
    simp only [pair, Fin.append_right_eq_snoc, Fin.snoc_last, snocPt, Fin.val_last,
      dite_eq_right (Nat.lt_irrefl n)]

/-- A `Space 1`-valued map is definable exactly when its two-variable graph is. -/
theorem dmapOn_spaceOne_iff {d : ℕ} {ψ : Space d → Space 1} :
    DMapOn S univ ψ ↔ S.Definable (d + 1) {q : Space (d + 1) | lastCoord q = ψ (init q) 0} := by
  have hset : {q : Space (d + 1) | fst q ∈ (univ : Set (Space d)) ∧ snd q = ψ (fst q)}
      = {q : Space (d + 1) | lastCoord q = ψ (init q) 0} := by
    ext q
    rw [mem_ofPred_eq, mem_ofPred_eq]
    constructor
    · rintro ⟨-, h⟩
      show lastCoord q = ψ (init q) 0
      rw [show lastCoord q = (snd q : Space 1) 0 from rfl, show init q = fst q from rfl, ← h]
    · intro h
      refine ⟨trivial, ?_⟩
      show snd q = ψ (fst q)
      funext i
      rw [Subsingleton.elim i 0]
      rw [show (snd q : Space 1) 0 = lastCoord q from rfl, show fst q = init q from rfl]
      exact h
  rw [DMapOn, hset]

/-- The graph of the interval parametrisation is definable. -/
theorem definable_intervalParam_graph {a b : EReal} (hab : a < b) :
    S.Definable 2 (graphOf (fun u : Space 1 => fun _ : Fin 1 => ereInterpOn a b (u 0))) := by
  have hset : graphOf (fun u : Space 1 => fun _ : Fin 1 => ereInterpOn a b (u 0))
      = {p : Space 2 | p 1 = ereInterpOn a b (p 0)} := by
    ext p
    constructor
    · intro h
      have h1 := congrFun h 0
      simpa [graphOf, fst, snd] using h1.symm
    · intro h
      funext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      show ereInterpOn a b (p 0) = snd p 0
      simpa [snd] using h.symm
  rw [hset]
  exact definable_ereInterpOn_graph hab

/-- **The cells of `ℝ` are cube images** (the `point` and `interval` constructors). -/
theorem isCubeImage_interval {a b : EReal} (hab : a < b) :
    IsCubeImage S 1 {x : Space 1 | a < (x 0 : EReal) ∧ (x 0 : EReal) < b} := by
  classical
  refine ⟨fun u : Space 1 => fun _ : Fin 1 => ereInterpOn a b (u 0),
    definable_intervalParam_graph hab, ?_, ?_⟩
  · intro u hu
    have hu0 : 0 < u 0 ∧ u 0 < 1 := hu 0
    have hval : ereInterpOn a b (u 0) = ereInterp a b (u 0) := ereInterpOn_eq hu0.1 hu0.2
    show a < (((fun _ : Fin 1 => ereInterpOn a b (u 0)) : Space 1) 0 : EReal) ∧
      (((fun _ : Fin 1 => ereInterpOn a b (u 0)) : Space 1) 0 : EReal) < b
    rw [hval]
    exact ereInterp_mem hab hu0.1 hu0.2
  · intro y hy
    obtain ⟨t, ht0, ht1, hteq⟩ := ereInterp_surj hab hy.1 hy.2
    refine ⟨fun _ => t, ?_, ?_⟩
    · intro i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      exact ⟨ht0, ht1⟩
    · funext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      show ereInterpOn a b t = y 0
      rw [ereInterpOn_eq ht0 ht1, hteq]

/-! ## 3. Cube images: definability and closure under graphs -/

/-- The open cube is definable. -/
theorem definable_unitCube (d : ℕ) : S.Definable d (unitCube d) := by
  have h : unitCube d = ⋂ i : Fin d, ({x : Space d | 0 < x i} ∩ {x : Space d | x i < 1}) := by
    ext x
    simp only [mem_iInter, mem_inter_iff, mem_ofPred_eq, unitCube]
  rw [h]
  exact definable_setOf_forall S _
    fun i => lemma_3_1_i_proof S (param_definable_coord_pos i) (param_definable_coord_lt_one i)

/-- A map with a definable graph is definable on the whole space. -/
theorem dmapOn_univ_of_graphOf {d n : ℕ} {φ : Space d → Space n}
    (h : S.Definable (d + n) (graphOf φ)) : DMapOn S univ φ := by
  have hset : {q : Space (d + n) | fst q ∈ (univ : Set (Space d)) ∧ snd q = φ (fst q)}
      = graphOf φ := by
    ext q
    simp only [mem_ofPred_eq, mem_univ, true_and, graphOf]
    exact eq_comm
  rw [DMapOn, hset]
  exact h

/-- A map definable on the whole space has a definable graph. -/
theorem graphOf_of_dmapOn_univ {d n : ℕ} {φ : Space d → Space n}
    (h : DMapOn S univ φ) : S.Definable (d + n) (graphOf φ) := by
  have hset : {q : Space (d + n) | fst q ∈ (univ : Set (Space d)) ∧ snd q = φ (fst q)}
      = graphOf φ := by
    ext q
    simp only [mem_ofPred_eq, mem_univ, true_and, graphOf]
    exact eq_comm
  rw [← hset]
  exact h

/-- A cube image is definable. -/
theorem definable_of_isCubeImage {n d : ℕ} {C : Set (Space n)} (h : IsCubeImage S d C) :
    S.Definable n C := by
  obtain ⟨φ, hφ, hmap, hsurj⟩ := h
  have hcube : S.Definable d (unitCube d) := definable_unitCube d
  have himg := definableMap_image S hcube (dmapOn_univ_of_graphOf hφ)
  have hset : φ '' (unitCube d ∩ univ) = C := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hmap hx.1
    · intro hy
      obtain ⟨x, hx, rfl⟩ := hsurj hy
      exact ⟨x, ⟨hx, mem_univ x⟩, rfl⟩
  rwa [hset] at himg

/-- **The graph of a function definable over `X` is definable as a map `X → ℝⁿ⁺¹`.** -/
theorem dmapOn_snocPt_graph {n : ℕ} {X : Set (Space n)} {f : Space n → ℝ}
    (hXdef : S.Definable n X)
    (hf : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)}) :
    DMapOn S X (fun x => snocPt x (f x)) := by
  -- the index maps selecting the blocks of `Space (n + (n+1))`
  have h1 : S.Definable (n + (n + 1))
      {q : Space (n + (n + 1)) | snd q ∈ {p : Space (n + 1) | init p ∈ X ∧
        lastCoord p = f (init p)}} :=
    definable_preimage_coordEmb S (Fin.natAdd n) hf
  have h2 : S.Definable (n + (n + 1)) {q : Space (n + (n + 1)) | init (snd q) = fst q} := by
    have h := definable_setOf_forall S
      (fun i : Fin n => {q : Space (n + (n + 1)) |
        q (Fin.natAdd n (Fin.castSucc i)) = q (Fin.castAdd (n + 1) i)})
      (fun i => S.definable_eq _ _ _)
    have hset : (⋂ i : Fin n, {q : Space (n + (n + 1)) |
        q (Fin.natAdd n (Fin.castSucc i)) = q (Fin.castAdd (n + 1) i)})
        = {q : Space (n + (n + 1)) | init (snd q) = fst q} := by
      ext q
      simp only [mem_iInter, mem_ofPred_eq]
      exact ⟨fun hq => funext hq, fun hq i => congrFun hq i⟩
    rw [hset] at h
    exact h
  have h3 : S.Definable (n + (n + 1)) {q : Space (n + (n + 1)) | fst q ∈ X} :=
    definable_cylFst S (n + 1) hXdef
  have h := lemma_3_1_i_proof S (lemma_3_1_i_proof S h1 h2) h3
  have hset : ({q : Space (n + (n + 1)) | snd q ∈ {p : Space (n + 1) | init p ∈ X ∧
        lastCoord p = f (init p)}} ∩ {q : Space (n + (n + 1)) | init (snd q) = fst q} ∩
        {q : Space (n + (n + 1)) | fst q ∈ X})
      = {q : Space (n + (n + 1)) | fst q ∈ X ∧ snd q = snocPt (fst q) (f (fst q))} := by
    ext q
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨⟨hx, hlast⟩, hinit⟩, -⟩
      refine ⟨?_, ?_⟩
      · rw [← hinit]; exact hx
      · rw [← snocPt_init_lastCoord (snd q), hinit, hlast, hinit]
    · rintro ⟨hx, hq⟩
      have hinit : init (snd q) = fst q := by rw [hq, init_snocPt]
      have hlast : lastCoord (snd q) = f (init (snd q)) := by
        have h1 : lastCoord (snd q) = f (fst q) := by rw [hq, lastCoord_snocPt]
        rw [h1, hinit]
      exact ⟨⟨⟨by rw [hinit]; exact hx, hlast⟩, hinit⟩, hx⟩
  rw [hset] at h
  exact h

/-- **Cube images are closed under taking graphs.** -/
theorem isCubeImage_graph {n d : ℕ} {X : Set (Space n)} {f : Space n → ℝ}
    (hX : IsCubeImage S d X)
    (hf : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)}) :
    IsCubeImage S d {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)} := by
  classical
  obtain ⟨φ, hφ, hmap, hsurj⟩ := hX
  have hXdef : S.Definable n X := definable_of_isCubeImage ⟨φ, hφ, hmap, hsurj⟩
  have hk : DMapOn S X (fun x => snocPt x (f x)) := dmapOn_snocPt_graph hXdef hf
  have hφcube : DMapOn S (unitCube d) φ :=
    definableMap_restrict S (definable_unitCube d) (dmapOn_univ_of_graphOf hφ) (subset_univ _)
  -- a point of `X`, used as the junk value of the parametrisation outside the cube
  have hcubene : (unitCube d).Nonempty := by
    refine ⟨fun _ => 1 / 2, ?_⟩
    intro i
    norm_num
  obtain ⟨u₀, hu₀⟩ := hcubene
  set c : Space (n + 1) := snocPt (φ u₀) (f (φ u₀)) with hc
  have hcX : φ u₀ ∈ X := hmap hu₀
  -- the parametrisation, with a junk value outside the cube
  set ψ : Space d → Space (n + 1) :=
    piecewiseMap (unitCube d) (fun u => snocPt (φ u) (f (φ u))) (fun _ => c) with hψ
  have hψmem : ∀ u ∈ unitCube d, ψ u = snocPt (φ u) (f (φ u)) := fun u hu => piecewiseMap_of_mem hu
  have hcomp : DMapOn S (unitCube d) (fun u => snocPt (φ u) (f (φ u))) :=
    definableMap_comp S hφcube hk hmap
  have hjunk : DMapOn S (unitCube d)ᶜ (fun _ : Space d => c) := by
    have hcompl : S.Definable d (unitCube d)ᶜ := S.definable_compl d (definable_unitCube d)
    have hset : {q : Space (d + (n + 1)) | fst q ∈ (unitCube d)ᶜ ∧ snd q = c}
        = {q : Space (d + (n + 1)) | fst q ∈ (unitCube d)ᶜ} ∩
          {q : Space (d + (n + 1)) | snd q = c} := by
      ext q; simp [mem_inter_iff]
    have h2 : S.Definable (n + 1) ({c} : Set (Space (n + 1))) := by
      have h : ({c} : Set (Space (n + 1)))
          = ⋂ j : Fin (n + 1), {q : Space (n + 1) | q j = c j} := by
        ext q
        simp only [mem_iInter, mem_ofPred_eq, mem_singleton_iff, funext_iff]
      rw [h]
      exact definable_setOf_forall S _
        (fun j => definable_preimage_coordEmb S (fun _ : Fin 1 => j) (S.definable_point (c j)))
    rw [DMapOn, hset]
    exact lemma_3_1_i_proof S (definable_cylFst S (n + 1) hcompl)
      (definable_cylSnd S (j := d) (N := n + 1) h2)
  refine ⟨ψ, graphOf_of_dmapOn_univ (definableMap_piecewise S hcomp hjunk), ?_, ?_⟩
  · intro u hu
    rw [hψmem u hu]
    refine ⟨?_, ?_⟩
    · rw [init_snocPt]; exact hmap hu
    · rw [lastCoord_snocPt, init_snocPt]
  · intro y hy
    obtain ⟨hyX, hyt⟩ := hy
    obtain ⟨u, hu, hEq⟩ := hsurj hyX
    refine ⟨u, hu, ?_⟩
    rw [hψmem u hu, hEq]
    show snocPt (init y) (f (init y)) = y
    rw [← hyt, snocPt_init_lastCoord]

/-! ## 4. Regions over a point: the cells of index one in `ℝ²` -/

/-- A cell lives in positive ambient dimension. -/
theorem isCell_pos {n d : ℕ} {C : Set (Space n)} (hC : IsCell S n C d) : 0 < n := by
  induction hC with
  | point r => exact Nat.one_pos
  | interval a b hab => exact Nat.one_pos
  | graph hX hf hd ih => exact Nat.succ_pos _
  | ivl hX hf hg hfd hgd hfg ih => exact Nat.succ_pos _

/-- A cell's index is at most its ambient dimension. -/
theorem isCell_index_le_ambient {n d : ℕ} {C : Set (Space n)} (hC : IsCell S n C d) : d ≤ n := by
  induction hC with
  | point r => omega
  | interval a b hab => omega
  | graph hX hf hd ih => omega
  | ivl hX hf hg hfd hgd hfg ih => omega

/-- The coordinate identities for the vertical line over a point of `ℝ`. -/
theorem snocPt_one_zero (r : Space 1) (t : ℝ) : snocPt r t 0 = r 0 := by
  have h : (0 : Fin 2) = Fin.castSucc (0 : Fin 1) := Fin.ext rfl
  rw [h, snocPt, Fin.val_castSucc, dite_eq_left (by norm_num)]

theorem snocPt_one_one (r : Space 1) (t : ℝ) : snocPt r t 1 = t := by
  have h : (1 : Fin 2) = Fin.last 1 := Fin.ext rfl
  rw [h, snocPt, Fin.val_last, dite_eq_right (Nat.lt_irrefl 1)]

/-- **A region between two extended endpoints over a point of `ℝ` is a cube image.** -/
theorem isCubeImage_ivl_over_point (r : Space 1) {f g : Space 1 → EReal} (hfg : f r < g r) :
    IsCubeImage S 1 {p : Space 2 | init p = r ∧ f (init p) < (lastCoord p : EReal) ∧
      (lastCoord p : EReal) < g (init p)} := by
  classical
  set ψ : Space 1 → Space 2 := fun u => snocPt r (ereInterpOn (f r) (g r) (u 0)) with hψ
  have hψval : ∀ u : Space 1, ψ u = snocPt r (ereInterpOn (f r) (g r) (u 0)) := fun _ => rfl
  have hgraph : S.Definable (1 + 2) (graphOf ψ) := by
    have h1 : S.Definable 3 {q : Space 3 | q ⟨1, by omega⟩ = r 0} := by
      have h := definable_preimage_coordEmb S (fun _ : Fin 1 => (⟨1, by omega⟩ : Fin 3))
        (S.definable_point (r 0))
      convert h using 2
      ext q
      simp [coordMap]
    have h2 : S.Definable 3
        {q : Space 3 | q ⟨2, by omega⟩ = ereInterpOn (f r) (g r) (q ⟨0, by omega⟩)} := by
      have h := definable_preimage_coordEmb S
        (fun i : Fin 2 => if (i : ℕ) = 0 then (⟨0, by omega⟩ : Fin 3) else ⟨2, by omega⟩)
        (definable_ereInterpOn_graph (S := S) hfg)
      convert h using 2
      ext q
      simp only [coordMap, mem_ofPred_eq, Fin.isValue, Fin.val_zero, Fin.val_one]
      norm_num
    have h := lemma_3_1_i_proof S h1 h2
    have hset : {q : Space 3 | q ⟨1, by omega⟩ = r 0} ∩
        {q : Space 3 | q ⟨2, by omega⟩ = ereInterpOn (f r) (g r) (q ⟨0, by omega⟩)}
        = graphOf ψ := by
      ext q
      simp only [mem_inter_iff, mem_ofPred_eq, graphOf]
      have hfst0 : (fst (m := 1) (n := 2) q : Space 1) 0 = q ⟨0, by omega⟩ := by
        simp only [fst, Fin.val_zero, Nat.zero_add]
        congr 1
      have hsnd0 : (snd (m := 1) (n := 2) q : Space 2) 0 = q ⟨1, by omega⟩ := by
        simp only [snd, Fin.val_zero, Nat.add_zero]
        congr 1
      have hsnd1 : (snd (m := 1) (n := 2) q : Space 2) 1 = q ⟨2, by omega⟩ := by
        simp only [snd, Fin.val_one, Nat.add_one]
        congr 1
      constructor
      · rintro ⟨hq1, hq2⟩
        funext i
        have hi : i = 0 ∨ i = 1 := by have := i.isLt; omega
        rcases hi with rfl | rfl
        · rw [hψval, snocPt_one_zero, hsnd0]; exact hq1.symm
        · rw [hψval, snocPt_one_one, hsnd1, hfst0]; exact hq2.symm
      · intro hq
        refine ⟨?_, ?_⟩
        · rw [← hsnd0, ← congrFun hq 0, hψval, snocPt_one_zero]
        · rw [← hsnd1, ← congrFun hq 1, hψval, snocPt_one_one, hfst0]
    rw [hset] at h
    exact h
  refine ⟨ψ, hgraph, ?_, ?_⟩
  · intro u hu
    have hu0 : 0 < u 0 ∧ u 0 < 1 := hu 0
    have hval : ereInterpOn (f r) (g r) (u 0) = ereInterp (f r) (g r) (u 0) :=
      ereInterpOn_eq hu0.1 hu0.2
    have hmem := ereInterp_mem hfg hu0.1 hu0.2
    rw [hψval]
    refine ⟨by rw [init_snocPt], ?_, ?_⟩
    · rw [lastCoord_snocPt, init_snocPt, hval]; exact hmem.1
    · rw [lastCoord_snocPt, init_snocPt, hval]; exact hmem.2
  · intro y hy
    obtain ⟨hyinit, hy1, hy2⟩ := hy
    have hlt : f r < (lastCoord y : EReal) := by rw [← hyinit]; exact hy1
    have hgt : (lastCoord y : EReal) < g r := by rw [← hyinit]; exact hy2
    obtain ⟨t, ht0, ht1, hteq⟩ := ereInterp_surj hfg hlt hgt
    refine ⟨fun _ => t, ?_, ?_⟩
    · intro i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      exact ⟨ht0, ht1⟩
    · rw [hψval (fun _ => t)]
      have hval : ereInterpOn (f r) (g r) t = ereInterp (f r) (g r) t := ereInterpOn_eq ht0 ht1
      rw [hval, hteq, ← hyinit, snocPt_init_lastCoord]

/-! ## 5. Cells of index at most one are cube images -/

/-- A zero-dimensional cube image is a singleton. -/
theorem exists_singleton_of_isCubeImage_zero {n : ℕ} {X : Set (Space n)}
    (h : IsCubeImage S 0 X) : ∃ c : Space n, X = {c} := by
  obtain ⟨φ, -, hmap, hsurj⟩ := h
  refine ⟨φ (fun _ => 0), ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨u, -, rfl⟩ := hsurj hy
    have hu : u = fun _ => 0 := funext fun i => absurd i.isLt (by omega)
    rw [hu, mem_singleton_iff]
  · intro hy
    rw [mem_singleton_iff] at hy
    subst hy
    exact hmap (fun i => absurd i.isLt (by omega))

/-- A cell in ambient dimension at most one lives in `ℝ`. -/
theorem eq_one_of_isCell {n d : ℕ} {X : Set (Space n)} (hX : IsCell S n X d) (h : n ≤ 1) :
    n = 1 := by
  have := isCell_pos (S := S) hX
  omega

/-- The inductive step for a region cell of index at most one: its base is a point, so the region
is a segment over a point of `ℝ` and the parametrisation of `isCubeImage_ivl_over_point` applies. -/
theorem cubeImage_ivl_step {n d : ℕ} {X : Set (Space n)} {f g : Space n → EReal}
    (hX : IsCell S n X d) (hfg : ∀ x ∈ X, f x < g x)
    (ih : d ≤ 1 → n ≤ 2 → IsCubeImage S d X) (hd : d + 1 ≤ 1) (hn : n + 1 ≤ 2) :
    IsCubeImage S (d + 1) {p : Space (n + 1) | init p ∈ X ∧ f (init p) < (lastCoord p : EReal) ∧
      (lastCoord p : EReal) < g (init p)} := by
  have hd0 : d = 0 := by omega
  subst hd0
  have hn1 : n = 1 := eq_one_of_isCell (S := S) hX (by omega)
  subst hn1
  obtain ⟨c, hXc⟩ := exists_singleton_of_isCubeImage_zero (S := S) (ih (by omega) (by omega))
  rw [hXc] at hfg ⊢
  have hfc : f c < g c := hfg c (mem_singleton c)
  have h := isCubeImage_ivl_over_point (S := S) c hfc (f := f) (g := g)
  convert h using 2
  ext p
  simp only [mem_ofPred_eq, mem_singleton_iff]

/-- **Every cell of index at most one in `ℝ` or `ℝ²` is a cube image.**  These are exactly the
lower-dimensional cells that the uniform-finiteness step at `m = 2` has to bound. -/
theorem isCell_isCubeImage_of_index_le_one :
    ∀ (n d : ℕ) (C : Set (Space n)), IsCell S n C d → d ≤ 1 → n ≤ 2 → IsCubeImage S d C := by
  intro n d C hC
  induction hC with
  | point r =>
      intro _ _
      exact isCubeImage_point S r
  | interval a b hab =>
      intro _ _
      exact isCubeImage_interval (S := S) hab
  | graph hX hf hdf ih =>
      intro hd hn
      exact isCubeImage_graph (S := S) (ih hd (by omega)) hdf
  | ivl hX hf hg hfd hgd hfg ih =>
      intro hd hn
      exact cubeImage_ivl_step (S := S) hX hfg ih hd hn


#print axioms CountingOMinimal.definable_ereInterpOn_graph
#print axioms CountingOMinimal.isCubeImage_interval
#print axioms CountingOMinimal.definable_of_isCubeImage
#print axioms CountingOMinimal.dmapOn_snocPt_graph
#print axioms CountingOMinimal.isCubeImage_graph
#print axioms CountingOMinimal.isCubeImage_ivl_over_point
#print axioms CountingOMinimal.isCell_isCubeImage_of_index_le_one

/-! ## 6. The lower-dimensional cell bound at `m = 2`

`exists_uniformBound_of_definableSurjection` (MapCalculus.lean) reduces the fibre count over a
cell `C ⊆ ℝ²` of index `d < 2` to uniform finiteness at base dimension `d`, provided a definable
surjection `(0,1)^d → C`.  `isCell_isCubeImage_of_index_le_one` supplies the surjection, and the
two lower base dimensions are `d = 0` (trivial) and `d = 1` (`u1`, already proved in this
repository).  The result is `cell_fibreBound_of_index_le_one`, and with
`exists_uniformBound_of_finite_cover` it gives `uf_two_of_fullDimBound`: uniform finiteness in
base dimension two from a cell decomposition of `ℝ²` and a bound on its full-dimensional cells
only. -/

/-- `u1` in the real-fibre form used by the map calculus. -/
theorem u1_preFibR {B : Set (Space 2)} (hB : S.Definable 2 B)
    (hfin : ∀ x : Space 1, (preFibR B x).Finite) :
    ∃ M : ℕ, ∀ x : Space 1, (preFibR B x).ncard ≤ M := by
  classical
  have hfiber : ∀ x : Space 1, (fiber (m := 1) (n := 1) B x).Finite := by
    intro x
    have himg : fiber (m := 1) (n := 1) B x
        = (fun t : ℝ => (fun _ : Fin 1 => t)) '' (preFibR B x) := by
      ext y
      rw [mem_fiber]
      constructor
      · intro hy
        refine ⟨y 0, ?_, ?_⟩
        · rw [preFibR, mem_ofPred_eq, ← pair_spaceOne x y]
          exact hy
        · funext i
          exact congrArg y (Subsingleton.elim (0 : Fin 1) i)
      · rintro ⟨t, ht, rfl⟩
        rw [preFibR, mem_ofPred_eq] at ht
        show pair x (fun _ : Fin 1 => t) ∈ B
        rw [pair_spaceOne]
        exact ht
    rw [himg]
    exact (hfin x).image _
  obtain ⟨M, hM⟩ := u1 S hB hfiber
  refine ⟨M, fun x => ?_⟩
  have hle : (preFibR B x).ncard ≤ (fiber (m := 1) (n := 1) B x).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun t : ℝ => (fun _ : Fin 1 => t)) ?_ ?_ (hfiber x)
    · intro t ht
      rw [mem_fiber, pair_spaceOne]
      exact ht
    · intro a _ b _ hab
      have := congrFun hab 0
      simpa using this
  exact hle.trans (hM x)

/-- Uniform finiteness at the two base dimensions below two, in the form consumed by
`exists_uniformBound_of_definableSurjection` at `m = 2`. -/
theorem ufLower_two :
    ∀ d, d < 2 → ∀ (B : Set (Space (d + 1))), S.Definable (d + 1) B →
      (∀ p : Space d, (preFibR B p).Finite) → ∃ k : ℕ, ∀ p : Space d, (preFibR B p).ncard ≤ k := by
  intro d hd B hB hfin
  have hd2 : d = 0 ∨ d = 1 := by omega
  rcases hd2 with rfl | rfl
  · refine ⟨(preFibR B (fun i => Fin.elim0 i)).ncard, fun p => ?_⟩
    have hp : p = (fun i => Fin.elim0 i) := funext fun i => Fin.elim0 i
    rw [hp]
  · exact u1_preFibR (S := S) hB hfin

/-- **The fibre count is bounded over a cube image of lower dimension.** -/
theorem fibreBound_of_cubeImage {A : Set (Space 3)} (hA : S.Definable 3 A)
    (hfin : ∀ y : Space 2, (preFibR A y).Finite)
    {C : Set (Space 2)} {d : ℕ} (hd : d < 2) {φ : Space d → Space 2}
    (hφ : DMapOn S (unitCube d) φ)
    (hmap : ∀ x ∈ unitCube d, φ x ∈ C)
    (hsurj : C ⊆ φ '' unitCube d) :
    ∃ k : ℕ, ∀ y ∈ C, (preFibR A y).ncard ≤ k := by
  have hfinD : ∀ x : Space d, (preFibR (baseFiberPreimage (unitCube d) φ A) x).Finite :=
    fun x => finite_baseFiberPreimage (D := unitCube d) (fun y _ => hfin (φ y)) x
  obtain ⟨k, hk⟩ := ufLower_two (S := S) d hd (baseFiberPreimage (unitCube d) φ A)
    (definable_baseFiberPreimage (S := S) hφ hA) hfinD
  refine ⟨k, fun y hy => ?_⟩
  refine (baseFiberPreimage_card_le_iff (D := unitCube d) (C := C) hmap ?_ k).mp hk y hy
  rintro y hy
  obtain ⟨x, hx, hxeq⟩ := hsurj hy
  exact ⟨x, hx, hxeq⟩

/-- **The fibre count is bounded on every cell of index at most one in `ℝ²`.** -/
theorem cell_fibreBound_of_index_le_one {A : Set (Space 3)} (hA : S.Definable 3 A)
    (hfin : ∀ y : Space 2, (preFibR A y).Finite)
    {C : Set (Space 2)} {d : ℕ} (hC : IsCell S 2 C d) (hd : d ≤ 1) :
    ∃ k : ℕ, ∀ y ∈ C, (preFibR A y).ncard ≤ k := by
  obtain ⟨φ, hφgraph, hmap, hsurj⟩ :=
    isCell_isCubeImage_of_index_le_one (S := S) 2 d C hC hd (le_refl 2)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with hd0 | hd1
  · -- index zero: the cell is a point
    subst hd0
    obtain ⟨c, hXc⟩ := exists_singleton_of_isCubeImage_zero (S := S) ⟨φ, hφgraph, hmap, hsurj⟩
    refine ⟨(preFibR A c).ncard, fun y hy => ?_⟩
    rw [hXc, mem_singleton_iff] at hy
    rw [hy]
  · -- index one: pull back along the cube image
    subst hd1
    exact fibreBound_of_cubeImage (S := S) hA hfin (by omega)
      (definableMap_restrict S (definable_unitCube 1) (dmapOn_univ_of_graphOf hφgraph)
        (subset_univ _)) hmap hsurj

/-- **Uniform finiteness in base dimension two from a cell decomposition of `ℝ²` and a bound on
its full-dimensional cells alone.**  The lower-dimensional cells are handled by
`cell_fibreBound_of_index_le_one`. -/
theorem uf_two_of_fullDimBound {A : Set (Space 3)} (hA : S.Definable 3 A)
    (hfin : ∀ x : Space 2, (preFibR A x).Finite)
    (D : Finset (Set (Space 2)))
    (hcell : ∀ C ∈ D, ∃ d : ℕ, IsCell S 2 C d)
    (hcov : ∀ x : Space 2, ∃ C ∈ D, x ∈ C)
    (hfull : ∀ C ∈ D, (∃ d : ℕ, IsCell S 2 C d ∧ d = 2) →
      ∃ k : ℕ, ∀ x ∈ C, (preFibR A x).ncard ≤ k) :
    ∃ M : ℕ, ∀ x : Space 2, (preFibR A x).ncard ≤ M := by
  refine exists_uniformBound_of_finite_cover D hcov (fun C hC => ?_)
  obtain ⟨d, hd⟩ := hcell C hC
  by_cases hdn : d = 2
  · exact hfull C hC ⟨d, hd, hdn⟩
  · have hd1 : d ≤ 1 := by have h2 := isCell_index_le_ambient (S := S) hd; omega
    exact cell_fibreBound_of_index_le_one (S := S) hA hfin hd hd1

/-! ## 7. The full-dimensional cell case and the assembly of `UF_2`

The remaining input for `uf_two_of_fullDimBound` is a bound on the full-dimensional cells.  If the
fibre count is locally constant on a dense set `D` and a cell is adapted to `D`, a full-dimensional
cell (which is open, `isCell_isOpen_iff` in `CellDim.lean`) meets `D` and is therefore contained
in it; being preconnected, it has constant fibre count.  This section proves that, and assembles
`UF_2` from a dense locally-constant locus together with a cell decomposition adapted to it. -/

/-- **The fibre count is locally constant at `x : Space 2`**: a neighbourhood of `x` has constant
fibre cardinality. -/
def LocConstCountTwo (A : Set (Space 3)) (x : Space 2) : Prop :=
  ∃ k : ℕ, ∀ᶠ x' in 𝓝 x, (preFibR A x').ncard = k

/-- **A locally constant count is constant on a preconnected set of base points.** -/
theorem locConstCountTwo_eq_of_isPreconnected {A : Set (Space 3)} {C : Set (Space 2)}
    (hC : IsPreconnected C) (hlc : ∀ x ∈ C, LocConstCountTwo A x) {x y : Space 2}
    (hx : x ∈ C) (hy : y ∈ C) : (preFibR A x).ncard = (preFibR A y).ncard := by
  classical
  have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp hC
  have hLCl : IsLocallyConstant (fun z : C => (preFibR A (z : Space 2)).ncard) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    obtain ⟨k, hk⟩ := hlc z z.2
    have hkz : (preFibR A (z : Space 2)).ncard = k := hk.self_of_nhds
    have hpre : ∀ᶠ w : C in 𝓝 z, (preFibR A (w : Space 2)).ncard = k :=
      Filter.Tendsto.eventually
        ((continuous_subtypeVal (p := fun w : Space 2 => w ∈ C)).tendsto z) hk
    filter_upwards [hpre] with w hw
    rw [show (preFibR A (w : Space 2)).ncard = k from hw, hkz]
  exact hLCl.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

/-- **The full-dimensional cell case of `UF_2`.**  An open cell which meets a dense set of
locally-constant-count points and is adapted to it has bounded fibre count.  Openness of a
full-dimensional cell is `isCell_isOpen_iff` (`CellDim.lean`). -/
theorem fullDim_cellBound_of_dense_locConst {A : Set (Space 3)} {D : Set (Space 2)}
    (hdense : Dense D) (hlc : ∀ x ∈ D, LocConstCountTwo A x)
    {C : Set (Space 2)} (hCpre : IsPreconnected C) (hCne : C.Nonempty) (hopen : IsOpen C)
    (hadapt : C ⊆ D ∨ Disjoint C D) :
    ∃ k : ℕ, ∀ x ∈ C, (preFibR A x).ncard ≤ k := by
  obtain ⟨x, hx⟩ := hCne
  obtain ⟨y, hyC, hyD⟩ := dense_iff_inter_open.mp hdense C hopen ⟨x, hx⟩
  have hsub : C ⊆ D := by
    rcases hadapt with h | h
    · exact h
    · exact absurd hyD (Set.disjoint_left.mp h hyC)
  refine ⟨(preFibR A y).ncard, fun z hz => ?_⟩
  exact le_of_eq (locConstCountTwo_eq_of_isPreconnected hCpre (fun w hw => hlc w (hsub hw)) hz hyC)

/-- **`UF_2` from a dense definable locally-constant-count locus and a cell decomposition of `ℝ²`
adapted to it.**  Both chart-free inputs of the reference's uniform-finiteness step are isolated
here: the decomposition only has to be adapted to `D`, and the full-dimensional cells only have to
be open (supplied by `isCell_isOpen_iff`, `CellDim.lean`). -/
theorem uf_two_of_dense_locConst {A : Set (Space 3)} {D : Set (Space 2)}
    (hA : S.Definable 3 A) (hfin : ∀ x : Space 2, (preFibR A x).Finite)
    (hdense : Dense D) (hlc : ∀ x ∈ D, LocConstCountTwo A x)
    (Dc : Finset (Set (Space 2)))
    (hcell : ∀ C ∈ Dc, ∃ d : ℕ, IsCell S 2 C d)
    (hcov : ∀ x : Space 2, ∃ C ∈ Dc, x ∈ C)
    (hopen : ∀ C ∈ Dc, (∃ d : ℕ, IsCell S 2 C d ∧ d = 2) → IsOpen C)
    (hadapt : ∀ C ∈ Dc, C ⊆ D ∨ Disjoint C D) :
    ∃ M : ℕ, ∀ x : Space 2, (preFibR A x).ncard ≤ M := by
  refine uf_two_of_fullDimBound (S := S) hA hfin Dc hcell hcov (fun C hC hfull => ?_)
  obtain ⟨d, hd, hdim⟩ := hfull
  exact fullDim_cellBound_of_dense_locConst (A := A) hdense hlc
    (hdim ▸ IsCell.isPreconnected hd) (hdim ▸ IsCell.nonempty hd) (hopen C hC ⟨d, hd, hdim⟩)
    (hadapt C hC)

/-! ## 8. The remaining chart-gap input, isolated

`isCell_isCubeImage_of_index_le_one` covers indices 0 and 1.  The one missing step of the
induction is a region cell whose base has positive index (`d ≥ 1`) and whose endpoints are
`EReal`-valued functions varying over the base.  It is isolated here as
`IsCubeImageRegionStep`, and the full induction is derived from it, so that the residual
obligation is a single named proposition. -/

/-- **The region step**: a region between two definable `EReal`-valued functions over a cube image
is a cube image.  This is the only step of the cell-parametrisation induction that needs the
four-case interpolation (`ereInterpOn_bt_iff`, `_bg_iff`, `_ft_iff`, `_ff_iff`) composed with a
definable map of bases. -/
def IsCubeImageRegionStep (S : OMinStructure) : Prop :=
  ∀ (n d : ℕ) (X : Set (Space n)) (f g : Space n → EReal),
    IsCubeImage S d X →
    S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧ f (init p) = (lastCoord p : EReal)} →
    S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧ g (init p) = (lastCoord p : EReal)} →
    (∀ x ∈ X, f x < g x) →
    IsCubeImage S (d + 1) {p : Space (n + 1) | init p ∈ X ∧
      f (init p) < (lastCoord p : EReal) ∧ (lastCoord p : EReal) < g (init p)}

/-- **Every cell is a cube image, from the region step.**  The induction: points and intervals are
`isCubeImage_point`/`isCubeImage_interval`, graphs are `isCubeImage_graph`, regions are the
hypothesis.  This is the chart-free form of the reference's
`IsCylindricalCell.exists_definableSurjection` for all indices. -/
theorem isCell_isCubeImage_of_regionStep (hstep : IsCubeImageRegionStep S) :
    ∀ (n d : ℕ) (C : Set (Space n)), IsCell S n C d → IsCubeImage S d C := by
  intro n d C hC
  induction hC with
  | point r => exact isCubeImage_point S r
  | interval a b hab => exact isCubeImage_interval (S := S) hab
  | graph hX hf hdf ih => exact isCubeImage_graph (S := S) ih hdf
  | ivl hX hf hg hfd hgd hfg ih => exact hstep _ _ _ _ _ ih hfd hgd hfg


/-! ## 9. `UF_2` with no openness hypothesis

`isCell_isOpen_iff` (Part I) supplies the openness of the full-dimensional cells, so the assembly
of §7 needs no further input beyond the dense locally-constant locus and a cell decomposition
adapted to it. -/

/-- **`UF_2` from a dense locally-constant-count locus and a cell decomposition of `ℝ²` adapted to
it.**  Remaining inputs: `D` (the good locus), a decomposition adapted to `D` (general `CD_2`), and
finiteness of the fibres. -/
theorem uf_two_of_dense_locConst' {A : Set (Space 3)} {D : Set (Space 2)}
    (hA : S.Definable 3 A) (hfin : ∀ x : Space 2, (preFibR A x).Finite)
    (hdense : Dense D) (hlc : ∀ x ∈ D, LocConstCountTwo A x)
    (Dc : Finset (Set (Space 2)))
    (hcell : ∀ C ∈ Dc, ∃ d : ℕ, IsCell S 2 C d)
    (hcov : ∀ x : Space 2, ∃ C ∈ Dc, x ∈ C)
    (hadapt : ∀ C ∈ Dc, C ⊆ D ∨ Disjoint C D) :
    ∃ M : ℕ, ∀ x : Space 2, (preFibR A x).ncard ≤ M := by
  refine uf_two_of_dense_locConst (S := S) hA hfin hdense hlc Dc hcell hcov
    (fun C hC hfull => ?_) hadapt
  obtain ⟨d, hd, hdim⟩ := hfull
  exact (isCell_isOpen_iff S hd).mpr hdim

end
end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.isCell_dimension_dichotomy
#print axioms CountingOMinimal.isCell_isOpen_iff
#print axioms CountingOMinimal.dense_fullCellSet
#print axioms CountingOMinimal.exists_mem_open_of_fullCellSet
#print axioms CountingOMinimal.isCell_isCubeImage_of_index_le_one
#print axioms CountingOMinimal.isCell_isCubeImage_of_regionStep
#print axioms CountingOMinimal.u1_preFibR
#print axioms CountingOMinimal.ufLower_two
#print axioms CountingOMinimal.cell_fibreBound_of_index_le_one
#print axioms CountingOMinimal.uf_two_of_fullDimBound
#print axioms CountingOMinimal.locConstCountTwo_eq_of_isPreconnected
#print axioms CountingOMinimal.fullDim_cellBound_of_dense_locConst
#print axioms CountingOMinimal.uf_two_of_dense_locConst
#print axioms CountingOMinimal.uf_two_of_dense_locConst'
