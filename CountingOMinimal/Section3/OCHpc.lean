/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# `hpc` from the tree's cell decomposition: `OpenSubsetContinuityOC` out of `RefinedCD`

Swarm `smxd8mulu`, member `m1`, direction `d4`.

The target `dense_goodFiberLocus` of this swarm takes Coste's open-subset continuity
`hpc : OpenSubsetContinuity S m` as a hypothesis (`Section3/OpenContinuity.lean`'s
`OpenSubsetContinuityOC S m`, the reference's `OMinStructure.OpenSubsetContinuity m`).  This file
removes that hypothesis as an *assumption* by deriving it from the cell-decomposition machinery
the tree already has, in the chart-free vocabulary:

* `openSubsetContinuityOC_of_refinedCD` : `RefinedCD S m -> OpenSubsetContinuityOC S m`,
* `openSubsetContinuityOC_of_pcones`    : `PCones S m -> OpenSubsetContinuityOC S m`
  (`PCones` is `Section3/U2LowDim.lean`'s function clause of `RefinedCD`, the residual hypothesis
  of the `m = 3` step),
* `openSubsetContinuityOC_one_via_refinedCD` : the `m = 1` case, unconditionally, from the tree's
  `refinedCD_one` -- the same statement as `Section3/OpenContinuity.lean`'s
  `openSubsetContinuity_one'`, obtained by a different route (cell decomposition instead of the
  cut-point engine of `Section3/Theorem36Induction.lean`); it is the regression test for the
  wiring,
* `exists_open_continuousOn_family_of_refinedCD` : the *simultaneous* form.  The reference's
  `GoodFiberDensity` applies `OpenSubsetContinuity` four times in succession (to `beta`, `lo`,
  `hi` and the fibre indicator `chi`), shrinking the open set at each step; one cell
  decomposition of the bad locus makes *all* of them continuous on one nonempty open piece at
  once.  This is the form the density port wants, and it is a single application of `RefinedCD`.

The main step is the reference's `OMinStructure.openSubsetContinuity_of_piecewiseContinuity`
(`LeanOMIN/Chapter2/GoodFiberDensity.lean`), with the reference's `CdcdOf.dense_fullDimension`
replaced by the formulation the tree already carries: `ChartFree.lean`'s `dense_fullCellSet` and
`exists_mem_open_of_fullCellSet` (the chart-free content of `dense_fullDimension`), plus
`IsCell.isOpen_of_index_eq` for the openness of a full-index cell.

## Mapping of the reference's steps

| reference | here |
|---|---|
| `CdcdOf.dense_fullDimension` | `exists_mem_open_of_fullCellSet S D hcell hcov hU hUne` |
| `IsCylindricalCell.isOpen_iff_dimension_eq` | `IsCell.isOpen_of_index_eq` (`isCell_isOpen_iff`) |
| `OMinStructure.openSubsetContinuity_of_piecewiseContinuity` | `openSubsetContinuity_graph_of_refinedCD`, `openSubsetContinuityOC_of_refinedCD` |
| `S.DefinableMap U f` (graph over `U`) | `DRealOn S m U f` (`Section3/OpenContinuity.lean`) |
| `HasRecursivePiecewiseContinuity n` | `RefinedCD S n`, or `PCones S n` via `refinedCD_of_pcones` |

What is *not* claimed: `RefinedCD S m` (equivalently `PCones S m`) is not proved here for
`m >= 2`; that is the cell-decomposition induction, and `Section3/LevelStep.lean` and
`Section3/U2LowDim.lean` reduce it to `PCones S 2`.  So the file makes `hpc` a corollary of the
tree's residual hypothesis rather than an independent assumption.

No `sorry`, no `axiom`, no `native_decide`; nothing from the statement layer is
used beyond the interface definitions.
-/
import CountingOMinimal.Section3.OpenContinuity
import CountingOMinimal.Section3.LevelStep
import CountingOMinimal.Section3.U2LowDim
import CountingOMinimal.Section3.ChartFree
import CountingOMinimal.Section3.CellsDefinable

open Set Function

namespace CountingOMinimal

noncomputable section

variable {S : OMinStructure}

/-! ## 1. The `Fin 1`-encoding of a real-valued function -/

/-- `graphOf` of the `Fin 1`-valued encoding of `f` is the graph of `f` in the `graphOn` sense.
`RefinedCD` speaks of `S.IsDefinableMap (fun x => fun _ : Fin 1 => f x)` (a graph in
`Space (m+1)`, `Basic.lean`'s `graphOf`), while `Section3/OpenContinuity.lean`'s
`DRealOn`/`graphOn` speak of `{p | f (init p) = lastCoord p}`; the two are the same set. -/
theorem graphOf_fin1_eq_graphOn {m : Nat} (f : Space m -> Real) :
    graphOf (fun x : Space m => (fun _ : Fin 1 => f x)) = graphOn f := by
  ext p
  have h1 : fst p = init p := rfl
  have h2 : snd p = (fun _ : Fin 1 => lastCoord p) := by
    funext j
    fin_cases j
    show p (Fin.natAdd m 0) = p (Fin.last m)
    rw [show (Fin.natAdd m (0 : Fin 1) : Fin (m + 1)) = Fin.last m from by
      ext
      simp [Fin.natAdd]]
  simp only [graphOf, graphOn, mem_ofPred_eq]
  rw [h1, h2]
  exact ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩

/-- A globally definable graph of a real-valued function is an `IsDefinableMap` in the `Fin 1`
encoding that `RefinedCD` asks for. -/
theorem isDefinableMap_fin1_of_graphOn {m : Nat} {f : Space m -> Real}
    (hf : S.Definable (m + 1) (graphOn f)) :
    S.IsDefinableMap (fun x : Space m => (fun _ : Fin 1 => f x)) := by
  show S.Definable (m + 1) (graphOf (fun x : Space m => (fun _ : Fin 1 => f x)))
  rw [graphOf_fin1_eq_graphOn]
  exact hf

/-! ## 2. Open-subset continuity from a refined cell decomposition

The reference's `openSubsetContinuity_of_piecewiseContinuity`, in the graph form of
`Section3/UniformFiniteness.lean`'s `exists_open_subset_continuousOn` (the `m = 1` statement), but
at an arbitrary base dimension and with the piecewise-continuity input supplied by `RefinedCD`. -/

/-- **Open-subset continuity, graph form, from `RefinedCD`.**  A definable real-valued function
with definable graph on a nonempty open definable `U` in `Space m` is continuous on a nonempty
open definable `V` inside `U`, provided the base dimension admits the refined cell decomposition
`RefinedCD S m`. -/
theorem openSubsetContinuity_graph_of_refinedCD {m : Nat} (hR : RefinedCD S m)
    {U : Set (Space m)} {f : Space m -> Real} (hU : S.Definable m U)
    (hf : S.Definable (m + 1) (graphOn f)) (hUo : IsOpen U) (hUne : U.Nonempty) :
    exists V : Set (Space m), V ⊆ U ∧ S.Definable m V ∧ IsOpen V ∧ V.Nonempty ∧
      ContinuousOn f V := by
  classical
  -- one refined decomposition of the base, adapted to `U` and making `f` continuous on `U`
  obtain ⟨D, hcell, -, hcov, hpart, hcont⟩ :=
    hR (Fin 1) (fun _ => U) (fun _ => hU) (Fin 1) (fun _ => f)
      (fun _ => isDefinableMap_fin1_of_graphOn hf) U hU
  -- a full-dimensional cell of the decomposition meets `U`
  obtain ⟨x, hxU, C, hC, hxC, d, hd, -, hCo⟩ :=
    exists_mem_open_of_fullCellSet S D hcell hcov hUo hUne
  have hCU : C ⊆ U :=
    (hpart 0 C hC).resolve_right fun hdis => Set.disjoint_left.mp hdis hxC hxU
  exact ⟨C, hCU, IsCell.definable S hd, hCo, ⟨x, hxC⟩, hcont 0 C hC hCU⟩

/-- **Coste's open-subset continuity (`OpenSubsetContinuityOC`, lean-OMIN's
`OMinStructure.OpenSubsetContinuity`) from the refined cell decomposition `RefinedCD S m`.**

This is the form the density theorem's hypothesis `hpc` takes: `DRealOn` is the tree's rendering
of `S.DefinableMap U f`, and the `0`-extension `extendReal` turns it into the globally definable
graph that `RefinedCD` wants, exactly as in `Section3/OpenContinuity.lean`'s
`openSubsetContinuity_one'`. -/
theorem openSubsetContinuityOC_of_refinedCD {m : Nat} (hR : RefinedCD S m) :
    OpenSubsetContinuityOC S m := by
  intro U f hU hf hUo hUne
  obtain ⟨V, hVU, hVdef, hVo, hVne, hcont⟩ :=
    openSubsetContinuity_graph_of_refinedCD (S := S) hR hU
      (definable_graphOn_extendReal hU hf) hUo hUne
  exact ⟨V, hVU, hVdef, hVo, hVne,
    hcont.congr fun x hx => (extendReal_of_mem (hVU hx)).symm⟩

/-- **Open-subset continuity from piecewise continuity of finite families (`PCones`).**  This is
the sharpest form available in the tree's own vocabulary: `PCones S m` is what
`Section3/U2LowDim.lean` isolates as the residual hypothesis of the cell-decomposition induction
(`refinedCD_of_pcones`). -/
theorem openSubsetContinuityOC_of_pcones {m : Nat} (h : PCones S m) :
    OpenSubsetContinuityOC S m :=
  openSubsetContinuityOC_of_refinedCD (S := S) (refinedCD_of_pcones (S := S) h)

/-- **`m = 1`, unconditionally.**  The same statement as `Section3/OpenContinuity.lean`'s
`openSubsetContinuity_one'`, obtained from `refinedCD_one` instead of from the cut-point engine:
the regression test that `openSubsetContinuityOC_of_refinedCD` is wired to the tree. -/
theorem openSubsetContinuityOC_one_via_refinedCD (S : OMinStructure) :
    OpenSubsetContinuityOC S 1 :=
  openSubsetContinuityOC_of_refinedCD (S := S) (refinedCD_one (S := S))

/-! ## 3. The simultaneous form used by the density argument -/

/-- **Simultaneous open continuity of a finite family of definable functions.**  Given
`RefinedCD S m`, finitely many functions definable on a common nonempty open definable `U` are all
continuous on one nonempty open definable `V` inside `U`. -/
theorem exists_open_continuousOn_family_of_refinedCD {m : Nat} (hR : RefinedCD S m)
    {ι : Type} [Fintype ι] {U : Set (Space m)} (hUdef : S.Definable m U)
    (hUo : IsOpen U) (hUne : U.Nonempty) {g : ι -> Space m -> Real}
    (hg : forall i, DRealOn S m U (g i)) :
    exists V : Set (Space m), V ⊆ U ∧ S.Definable m V ∧ IsOpen V ∧ V.Nonempty ∧
      forall i, ContinuousOn (g i) V := by
  classical
  obtain ⟨D, hcell, -, hcov, hpart, hcont⟩ :=
    hR (Fin 1) (fun _ => U) (fun _ => hUdef) ι (fun i => extendReal U (g i))
      (fun i => isDefinableMap_fin1_of_graphOn
        (definable_graphOn_extendReal hUdef (hg i))) U hUdef
  obtain ⟨x, hxU, C, hC, hxC, d, hd, -, hCo⟩ :=
    exists_mem_open_of_fullCellSet S D hcell hcov hUo hUne
  have hCU : C ⊆ U :=
    (hpart 0 C hC).resolve_right fun hdis => Set.disjoint_left.mp hdis hxC hxU
  exact ⟨C, hCU, IsCell.definable S hd, hCo, ⟨x, hxC⟩,
    fun i => (hcont i C hC hCU).congr fun x hx => (extendReal_of_mem (hCU hx)).symm⟩

/-- The single-function case of `exists_open_continuousOn_family_of_refinedCD`, in the exact shape
of `OpenSubsetContinuityOC`'s conclusion: the form `hpc` is applied in. -/
theorem exists_open_subset_continuousOn_of_refinedCD {m : Nat} (hR : RefinedCD S m)
    {U : Set (Space m)} {f : Space m -> Real} (hUdef : S.Definable m U)
    (hf : DRealOn S m U f) (hUo : IsOpen U) (hUne : U.Nonempty) :
    exists V : Set (Space m), V ⊆ U ∧ S.Definable m V ∧ IsOpen V ∧ V.Nonempty ∧
      ContinuousOn f V := by
  obtain ⟨V, hVU, hVdef, hVo, hVne, hcont⟩ :=
    exists_open_continuousOn_family_of_refinedCD (S := S) (ι := Fin 1) hR hUdef hUo hUne
      (g := fun _ => f) (fun _ => hf)
  exact ⟨V, hVU, hVdef, hVo, hVne, hcont 0⟩

/-! ## 4. The weakest hypotheses: `PCsingle` and cell-level continuity

`Section3/U2LowDim.lean` isolates the `m = 3` step's residual hypothesis as `PCsingle S 2` plus
the refinement `CDRefine S 2` (`pcones_of_pcsingle_refine`).  Open-subset continuity needs only the
single-function clause, and only its conclusion on *full-dimensional* cells.  The two statements
below record that, so that `hpc` follows from the weakest available form. -/

/-- **Open-subset continuity from `PCsingle`.**  This is the sharpest hypothesis in the tree:
`PCsingle S m` is "one definable function is piecewise continuous on a cell decomposition adapted
to its domain", `Section3/U2LowDim.lean` §10. -/
theorem openSubsetContinuityOC_of_pcsingle {m : Nat} (h : PCsingle S m) :
    OpenSubsetContinuityOC S m := by
  intro U f hU hf hUo hUne
  obtain ⟨D, hcell, -, hcov, hpart, hcont⟩ :=
    h (extendReal U f) (isDefinableMap_fin1_of_graphOn (definable_graphOn_extendReal hU hf)) U hU
  obtain ⟨x, hxU, C, hC, hxC, d, hd, -, hCo⟩ :=
    exists_mem_open_of_fullCellSet S D hcell hcov hUo hUne
  have hCU : C ⊆ U :=
    (hpart C hC).resolve_right fun hdis => Set.disjoint_left.mp hdis hxC hxU
  exact ⟨C, hCU, IsCell.definable S hd, hCo, ⟨x, hxC⟩,
    (hcont C hC hCU).congr fun y hy => (extendReal_of_mem (hCU hy)).symm⟩

/-- **The `m = 2` milestone in the tree's terms**: `PCsingle S 2` gives Coste's open-subset
continuity over `Space 2`, hence the density theorem's `hpc` at base dimension two. -/
theorem openSubsetContinuityOC_two_of_pcsingle (h : PCsingle S 2) :
    OpenSubsetContinuityOC S 2 :=
  openSubsetContinuityOC_of_pcsingle (S := S) h

/-- **The cell-level form of open-subset continuity**: every definable function on a nonempty open
definable set is continuous on *some* full-dimensional cell inside that set.  This is all the
density argument consumes, and it is strictly weaker than `RefinedCD`/`PCsingle`. -/
def OCCellInput (S : OMinStructure) (m : Nat) : Prop :=
  forall {U : Set (Space m)} {f : Space m -> Real}, S.Definable m U -> DRealOn S m U f ->
    IsOpen U -> U.Nonempty ->
      exists C : Set (Space m), C ⊆ U ∧ IsCell S m C m ∧ ContinuousOn f C

/-- `OCCellInput` from `RefinedCD` (the extraction in the proof of
`openSubsetContinuityOC_of_refinedCD`, without the wrapper). -/
theorem ocCellInput_of_refinedCD {m : Nat} (hR : RefinedCD S m) : OCCellInput S m := by
  intro U f hU hf hUo hUne
  obtain ⟨V, hVU, -, hVo, hVne, hcont⟩ :=
    exists_open_subset_continuousOn_of_refinedCD (S := S) hR hU hf hUo hUne
  -- the open subset supplied above is a full-index cell, so it *is* the required cell only if we
  -- keep the decomposition; instead extract directly from the decomposition
  obtain ⟨D, hcell, -, hcov, hpart, hcontD⟩ :=
    hR (Fin 1) (fun _ => U) (fun _ => hU) (Fin 1) (fun i => extendReal U (f))
      (fun _ => isDefinableMap_fin1_of_graphOn (definable_graphOn_extendReal hU hf)) U hU
  obtain ⟨x, hxU, C, hC, hxC, d, hd, hdn, hCo⟩ :=
    exists_mem_open_of_fullCellSet S D hcell hcov hUo hUne
  have hCU : C ⊆ U :=
    (hpart 0 C hC).resolve_right fun hdis => Set.disjoint_left.mp hdis hxC hxU
  exact ⟨C, hCU, hdn ▸ hd, (hcontD 0 C hC hCU).congr fun y hy =>
    (extendReal_of_mem (hCU hy)).symm⟩

/-- `OCCellInput` gives open-subset continuity (this direction needs no cell decomposition, only
the openness and definability of a full-index cell). -/
theorem openSubsetContinuityOC_of_ocCellInput {m : Nat} (h : OCCellInput S m) :
    OpenSubsetContinuityOC S m := by
  intro U f hU hf hUo hUne
  obtain ⟨C, hCU, hC, hcont⟩ := h hU hf hUo hUne
  exact ⟨C, hCU, IsCell.definable S hC, (isCell_isOpen_iff S hC).mpr rfl,
    IsCell.nonempty hC, hcont⟩

/-! ## 5. `RefinedCD` and `PCones` are the same hypothesis; `CDRefine` at `1` -/

/-- `PCones` is `RefinedCD` with the set family dropped, so `RefinedCD` gives it. -/
theorem pcones_of_refinedCD {K : Nat} (h : RefinedCD S K) : PCones S K := by
  intro κ _ g hg P hP
  have hempty : forall _ : Fin 0, S.Definable K (Set.univ : Set (Space K)) :=
    fun i => i.elim0
  obtain ⟨D, hcell, hdisj, hcov, -, hcont⟩ :=
    h (Fin 0) (fun _ => Set.univ) (fun i => i.elim0) κ g hg P hP
  exact ⟨D, hcell, hdisj, hcov, hcont⟩

/-- **`PCones S K` and `RefinedCD S K` are equivalent**: the finite set family of `RefinedCD` is
coded by indicators (`refinedCD_of_pcones`), and dropping it is `pcones_of_refinedCD`. -/
theorem refinedCD_iff_pcones {K : Nat} : RefinedCD S K ↔ PCones S K :=
  ⟨pcones_of_refinedCD (S := S), refinedCD_of_pcones (S := S)⟩

/-- `PCones S 1`, unconditionally: the `K = 1` refined decomposition is in the tree. -/
theorem pcones_one (S : OMinStructure) : PCones S 1 :=
  pcones_of_refinedCD (S := S) (refinedCD_one (S := S))

/-- **`CDRefine S 1`**: a common refinement of two cell decompositions of `Space 1`.  The tree's
`Section3/U2LowDim.lean` §10 notes that this is "trivial" at `K = 1` (only the `K = 2` case is a
gap); this is the proof, from `theorem36_one_family` applied to the family of all cells of both
decompositions. -/
theorem cdRefine_one (S : OMinStructure) : CDRefine S 1 := by
  classical
  intro D D' hcell hdisj hcov hcell' hdisj' hcov'
  -- the family of all cells of `D` and of `D'`, as a definable family of sets
  let Fam : Sum {C // C ∈ D} {C // C ∈ D'} -> Set (Space 1) :=
    fun p => match p with
      | Sum.inl C => (C : Set (Space 1))
      | Sum.inr C => (C : Set (Space 1))
  have hFamdef : forall p, S.Definable 1 (Fam p) := by
    rintro (⟨C, hC⟩ | ⟨C, hC⟩)
    · exact IsCell.definable S (hcell C hC).choose_spec
    · exact IsCell.definable S (hcell' C hC).choose_spec
  obtain ⟨D'', hcell'', hdisj'', hcov'', hpart''⟩ := theorem36_one_family S Fam hFamdef
  have keyD : forall C, C ∈ D'' -> exists C0, C0 ∈ D ∧ C ⊆ C0 := by
    intro C hC
    obtain ⟨x, hx⟩ := IsCell.nonempty (hcell'' C hC).choose_spec
    obtain ⟨C0, hC0, hx0⟩ := hcov x
    refine ⟨C0, hC0, ?_⟩
    rcases hpart'' (Sum.inl ⟨C0, hC0⟩) C hC with h | h
    · exact h
    · exact absurd hx0 (Set.disjoint_left.mp h hx)
  have keyD' : forall C, C ∈ D'' -> exists C0, C0 ∈ D' ∧ C ⊆ C0 := by
    intro C hC
    obtain ⟨x, hx⟩ := IsCell.nonempty (hcell'' C hC).choose_spec
    obtain ⟨C0, hC0, hx0⟩ := hcov' x
    refine ⟨C0, hC0, ?_⟩
    rcases hpart'' (Sum.inr ⟨C0, hC0⟩) C hC with h | h
    · exact h
    · exact absurd hx0 (Set.disjoint_left.mp h hx)
  exact ⟨D'', hcell'', hdisj'', hcov'', keyD, keyD'⟩

end

end CountingOMinimal

#print axioms CountingOMinimal.graphOf_fin1_eq_graphOn
#print axioms CountingOMinimal.isDefinableMap_fin1_of_graphOn
#print axioms CountingOMinimal.openSubsetContinuity_graph_of_refinedCD
#print axioms CountingOMinimal.openSubsetContinuityOC_of_refinedCD
#print axioms CountingOMinimal.openSubsetContinuityOC_of_pcones
#print axioms CountingOMinimal.openSubsetContinuityOC_one_via_refinedCD
#print axioms CountingOMinimal.exists_open_continuousOn_family_of_refinedCD
#print axioms CountingOMinimal.exists_open_subset_continuousOn_of_refinedCD
#print axioms CountingOMinimal.openSubsetContinuityOC_of_pcsingle
#print axioms CountingOMinimal.openSubsetContinuityOC_two_of_pcsingle
#print axioms CountingOMinimal.ocCellInput_of_refinedCD
#print axioms CountingOMinimal.openSubsetContinuityOC_of_ocCellInput
#print axioms CountingOMinimal.pcones_of_refinedCD
#print axioms CountingOMinimal.refinedCD_iff_pcones
#print axioms CountingOMinimal.pcones_one
#print axioms CountingOMinimal.cdRefine_one
