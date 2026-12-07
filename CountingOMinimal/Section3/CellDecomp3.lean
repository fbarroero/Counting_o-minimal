/-
Copyright: TBD (the repository has no licence or copyright holder yet).

# The `m = 3` step of Theorem 3.6 (cell decomposition of `ℝ³`), chart-free

Barroero--Widmer, §3, ported from lean-OMIN `Chapter2` to the repository's index-only `IsCell`.
**No cylindrical cell structure and no cell chart is used anywhere**: the layer descriptions
(`HasLayerDescr`) are real-valued functions on the base cell, so the reference's
`homeomorph : carrier ≃ₜ Rn shape.dim`, `CdcdOf.dense_fullDimension` and
`isOpen_iff_dimension_eq` are never needed, and `Section3/Param.lean`'s `(0,1)^d`-parametrisation
does not have to replace them.

## Contents

### Part 1 — the interfaces

* `HasUniformFiniteness S m` (**`UF_m`**) — a definable `A ⊆ ℝ^{m+1}` with finite vertical fibres
  has uniformly bounded fibres.  Matches lean-OMIN `UniformFinitenessStep.lean:13`;
  `hasUniformFiniteness_iff_realFibre` proves the real-fibre form equivalent, and
  `hasUniformFiniteness_zero` gives `UF_0`.
* `CellDecomposition S m` (**`CD_m`**, single set) and `CellDecompositionFam S m` (a finite
  *family* of definable sets — lean-OMIN's `HasRecursiveCellDecomposition`).
* `PiecewiseContinuity S m` (**`PC_m`**).
* `RefinedBase S m` — **the refined base decomposition of the `m → m+1` step**: a cell partition
  of `ℝ^m` adapted to a finite family of definable sets, to a target definable set, and on whose
  cells a finite family of definable functions is continuous.
* `refinedBase_of_cdFam_pc : CellDecompositionFam m → PiecewiseContinuity m → RefinedBase m`
  (our port of lean-OMIN `CellRefinement.lean:9`), and **`refinedBase_one : RefinedBase S 1`
  unconditionally**, from the tree's `theorem36_one_family` and `piecewise_continuous_one_family`.

### Part 2 — ordered fibre enumeration over an `m`-dimensional base

`Planar.lean` §1–§5 with `Space 1 → Space m`: `countLt_gen`, `countEq_gen` (`x ↦ ncard` sublevel
sets are definable, `countLt_iff_gen`), `enumSet_gen`/`definable_enumSet_gen`, and
**`exists_enum_gen`**: definable choice gives a definable map `Space m → Space M` which strictly
increasingly enumerates the fibre wherever the fibre has exactly `M` points.

### Part 3 — the induction step at fibre dimension one

The chart-free replacement of lean-OMIN's `buildStack`
(`cellDecomposition_step_with_stack_data`).  Besides `fibCount_spec_gen` and
`subset_countEq_fibCount` (the fibre count is constant on a cell adapted to the sublevel sets),
the level functions `cellLevel`, and **`exists_layerDescr_refinement`**: over a base cell, a
refinement into cells each carrying a layer description.

### Part 4 — the payoff for finite fibres

* `cellDecomposition_succ_of_fibreBound` and `cellDecomposition_succ_of_uniformFiniteness`
  (any `m`): `RefinedBase m → UF_m → CD_{m+1}` for definable `A ⊆ ℝ^{m+1}` with finite vertical
  fibres.  At `m = 1` this re-derives `Planar.theorem36_two_of_fibre_bound`
  (`theorem36_two_of_fibreBound'`), so the generalisation is sound.
* `uniformFiniteness_of_cellDecomposition_succ` and `…'` — the converse, `CD_{m+1} → UF_m`.
* `cellDecomposition_three_of_uniformFiniteness` : **`UF_2 → RefinedBase 2 → CD_3`** (finite
  fibres), and `cellDecomposition_three_iff_uniformFiniteness` : `CD_3 ↔ UF_2` given
  `RefinedBase 2`.
* `refinedBase_two_of_cdFam_pc` : `RefinedBase 2` from `CellDecompositionFam 2 + PC_2`.

### Parts 6–7 — CD_3 for every definable `A ⊆ ℝ³` (the boundary-family route)

`exists_layerDescr_refinement_bd` builds the layer description from the ordered enumeration of
`bd (A_x)` instead of `A_x` (`bdFam`, `finite_rfib_bdFam`: the boundary family has finite fibres
by one-dimensional o-minimality, and is uniformly bounded by `UF_m`).  Graph pieces are decided by
adaptedness to `membSetOf`; gap pieces by adaptedness to the **gap locus** `gapInSet`
(lean-OMIN's `gapFamily`/`htest`) and the per-parameter dichotomy
`subset_or_disjoint_of_ordConnected`.  The gap locus has to be in the adapted family: unlike the
reference's `A`, the classification "the `j`-th gap of `A_x` is inside `A_x`" can genuinely jump
on a cell while the boundary and its cardinality stay constant (e.g. `A_x = (a₀,a₁)` for
`x < 0` and `A_x = {a₀,a₁}` for `x ≥ 0`).

* `cellDecomposition_succ_of_uniformFiniteness_all` (any `m`):
  **`RefinedBase m → UF_m → CD_{m+1}` for every definable `A ⊆ ℝ^{m+1}`**, no finiteness of
  fibres.
* **`cellDecomposition_three_all`** and **`theorem36Hypothesis_three`**:
  **`UF_2 → RefinedBase 2 → Theorem 3.6 in `ℝ³`**.

No `sorry`, no `axiom`, no `native_decide`; every `#print axioms` at the end of the file reports
`[propext, Classical.choice, Quot.sound]`.
-/
import CountingOMinimal.Section3.Step36
import CountingOMinimal.Section3.Planar
import CountingOMinimal.Section3.Corollary313

set_option linter.unusedVariables false

open Set Function
open scoped Topology

namespace CountingOMinimal
noncomputable section

variable {S : OMinStructure}

/-! ## 1. The real fibre of a family over `ℝ^m` -/

/-- The vertical fibre of `A ⊆ ℝ^{m+1}` over the parameter `x ∈ ℝ^m`, as a set of reals. -/
def rfib {m : ℕ} (A : Set (Space (m + 1))) (x : Space m) : Set ℝ :=
  {t | snocPt x t ∈ A}

theorem mem_rfib {m : ℕ} {A : Set (Space (m + 1))} {x : Space m} {t : ℝ} :
    t ∈ rfib A x ↔ snocPt x t ∈ A := Iff.rfl

theorem image_rfib {m : ℕ} (A : Set (Space (m + 1))) (x : Space m) :
    ((fun t : ℝ => (fun _ : Fin 1 => t)) '' rfib A x) = fiber A x := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [mem_fiber, pair_space_one_snoc]
    exact ht
  · intro hy
    rw [mem_fiber, pair_space_one_snoc] at hy
    exact ⟨y 0, hy, by funext i; rw [Subsingleton.elim i 0]⟩

theorem rfib_injOn {m : ℕ} (A : Set (Space (m + 1))) (x : Space m) :
    InjOn (fun t : ℝ => ((fun _ : Fin 1 => t) : Space 1)) (rfib A x) := by
  intro a _ b _ hab
  have := congrFun hab 0
  simpa using this

theorem finite_rfib_iff {m : ℕ} (A : Set (Space (m + 1))) (x : Space m) :
    (rfib A x).Finite ↔ (fiber A x).Finite := by
  rw [← image_rfib A x]
  exact ⟨fun h => h.image _, fun h => Set.Finite.of_finite_image h (rfib_injOn A x)⟩

theorem ncard_rfib_eq {m : ℕ} (A : Set (Space (m + 1))) (x : Space m) :
    (rfib A x).ncard = (fiber A x).ncard := by
  rw [← image_rfib A x]
  refine (Set.ncard_image_of_injective _ ?_).symm
  intro a b hab
  have := congrFun hab 0
  simpa using this

/-- Definability of the real fibre, from `Space 1`-fibre definability. -/
theorem definable_rfib {m : ℕ} {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A)
    (x : Space m) : S.Definable 1 {t : Space 1 | t 0 ∈ rfib A x} := by
  have h := lemma_3_1_vi_proof S (m := m) (n := 1) hA x
  have hset : {t : Space 1 | t 0 ∈ rfib A x} = fiber A x := by
    ext y
    rw [mem_fiber, pair_space_one_snoc]
    exact Iff.rfl
  rw [hset]
  exact h

/-! ## 2. `UF_m`: uniform finiteness over an `m`-dimensional base -/

/-- **`UF_m`** — lean-OMIN's `OMinStructure.HasUniformFiniteness m`: every definable family
`A ⊆ ℝ^{m+1}` with finite vertical fibres has uniformly bounded fibres. -/
def HasUniformFiniteness (S : OMinStructure) (m : ℕ) : Prop :=
  ∀ {A : Set (Space (m + 1))}, S.Definable (m + 1) A →
    (∀ x : Space m, (fiber A x).Finite) →
      ∃ M : ℕ, ∀ x : Space m, (fiber A x).ncard ≤ M

/-- `UF_m` in the real-fibre form of lean-OMIN (equivalent by `ncard_rfib_eq`). -/
theorem hasUniformFiniteness_iff_realFibre (m : ℕ) :
    HasUniformFiniteness S m ↔
      ∀ {A : Set (Space (m + 1))}, S.Definable (m + 1) A →
        (∀ x : Space m, (rfib A x).Finite) →
          ∃ M : ℕ, ∀ x : Space m, (rfib A x).ncard ≤ M := by
  constructor
  · intro h A hA hfin
    obtain ⟨M, hM⟩ := h (A := A) hA (fun x => (finite_rfib_iff A x).mp (hfin x))
    exact ⟨M, fun x => by rw [ncard_rfib_eq]; exact hM x⟩
  · intro h A hA hfin
    obtain ⟨M, hM⟩ := h (A := A) hA (fun x => (finite_rfib_iff A x).mpr (hfin x))
    exact ⟨M, fun x => by rw [← ncard_rfib_eq]; exact hM x⟩

/-- `UF_0` is trivial: `Space 0` is a point. -/
theorem hasUniformFiniteness_zero : HasUniformFiniteness S 0 := by
  intro A hA hfin
  refine ⟨(fiber A (fun i => i.elim0)).ncard, fun x => ?_⟩
  have hx : x = (fun i => i.elim0 : Space 0) := by funext i; exact i.elim0
  rw [hx]

/-! ## 3. `CD_m` and its family-adapted form -/

/-- **`CD_m`** — cell decomposition in `ℝ^m`, for a single definable set. -/
def CellDecomposition (S : OMinStructure) (m : ℕ) : Prop :=
  ∀ A : Set (Space m), S.Definable m A →
    ∃ D : Finset (Set (Space m)), IsCellPartitionAdapted S m D A

/-- **`CD_m` for finite families** — lean-OMIN's `HasRecursiveCellDecomposition` without the
cylindrical-cell clause: every finite family of definable sets has a common adapted cell
partition of `ℝ^m`.

This is *strictly stronger* than `CellDecomposition`: two adapted partitions cannot in general be
combined, because the intersection of two cells need not be a cell
(`CountingOMinimal/Section3/CellIntersect.lean`).  In lean-OMIN the family form is built into the
inductive construction (`CdcdOf.AdaptedTo`), not derived from the single-set form. -/
def CellDecompositionFam (S : OMinStructure) (m : ℕ) : Prop :=
  ∀ (As : Finset (Set (Space m))), (∀ A ∈ As, S.Definable m A) →
    ∃ D : Finset (Set (Space m)),
      (∀ C ∈ D, ∃ d : ℕ, IsCell S m C d) ∧
        (∀ C ∈ D, ∀ C' ∈ D, C ≠ C' → Disjoint C C') ∧
          (∀ p : Space m, ∃ C ∈ D, p ∈ C) ∧ (∀ A ∈ As, Partitions D A)

/-- Single-set cell decomposition from family cell decomposition. -/
theorem cd_of_cdFam (h : CellDecompositionFam S m) : CellDecomposition S m := by
  intro A hA
  obtain ⟨D, h1, h2, h3, h4⟩ := h {A} (by simpa using hA)
  exact ⟨D, h1, h2, h3, h4 A (Finset.mem_singleton_self A)⟩

/-! ## 4. `PC_m`: piecewise continuity -/

/-- **`PC_m`** — every definable real-valued function on `ℝ^m` is continuous on the cells of
some cell partition of `ℝ^m`.  (Total-map form of lean-OMIN's
`HasRecursivePiecewiseContinuity`, with definability of the graph as in
`piecewise_continuous_one`.) -/
def PiecewiseContinuity (S : OMinStructure) (m : ℕ) : Prop :=
  ∀ (f : Space m → ℝ), S.Definable (m + 1) (graphOn f) →
    ∃ D : Finset (Set (Space m)),
      (∀ C ∈ D, ∃ d : ℕ, IsCell S m C d) ∧
        (∀ C ∈ D, ∀ C' ∈ D, C ≠ C' → Disjoint C C') ∧
          (∀ p : Space m, ∃ C ∈ D, p ∈ C) ∧ ∀ C ∈ D, ContinuousOn f C

/-! ## 5. `RefinedBase m`: the refined base decomposition of the `m → m+1` step -/

/-- **The refined base decomposition consumed by the induction step.**

For a finite family of definable sets `As`, a finite family of definable functions `fs` and a
target definable set `T` (the base cell being refined), there is a cell partition `D` of `ℝ^m`
adapted to `T` and to every member of `As`, and on every cell of which every member of `fs` is
continuous.

This is the chart-free counterpart of lean-OMIN's `refineBase` argument of
`cellDecomposition_step_with_invariant` (`PlaneDecomposition.lean:269`); it is `CD_m` in its
family-adapted form together with `PC_m`. -/
def RefinedBase (S : OMinStructure) (m : ℕ) : Prop :=
  ∀ (As : Finset (Set (Space m))) (fs : Finset (Space m → ℝ)) (T : Set (Space m)),
    (∀ A ∈ As, S.Definable m A) →
      (∀ f ∈ fs, S.Definable (m + 1) (graphOn f)) → S.Definable m T →
        ∃ D : Finset (Set (Space m)),
          IsCellPartitionAdapted S m D T ∧ (∀ A ∈ As, Partitions D A) ∧
            ∀ C ∈ D, ∀ f ∈ fs, ContinuousOn f C

/-- `RefinedBase m` gives `CD_m`: take the families empty and `T` the set. -/
theorem cd_of_refinedBase (h : RefinedBase S m) : CellDecomposition S m := by
  intro A hA
  obtain ⟨D, hD, -, -⟩ := h ∅ ∅ A (by simp) (by simp) hA
  exact ⟨D, hD⟩

/-- `RefinedBase m` gives `CellDecompositionFam m` (forget the functions). -/
theorem cdFam_of_refinedBase (h : RefinedBase S m) : CellDecompositionFam S m := by
  intro As hAs
  classical
  obtain ⟨D, hD, hpart, -⟩ := h As ∅ univ hAs (by simp) (definable_univ S m)
  exact ⟨D, hD.1, hD.2.1, hD.2.2.1, hpart⟩

/-! ## 6. `RefinedBase m` from family cell decomposition and piecewise continuity -/

/-- **`CD_m` (family form) `+` `PC_m` `⟹ RefinedBase m`.**

This is our port of lean-OMIN's `cellDecomposition_refined_with_property`
(`Chapter2/CellRefinement.lean:9`): for each function take a partition on whose cells it is
continuous, add the carriers of all those cells (and the targets) to the family to which the base
partition is adapted, and then every cell of the common partition is *contained* in a cell of the
partition of the function (a cell is preconnected and meets it), so continuity restricts. -/
theorem refinedBase_of_cdFam_pc (hfam : CellDecompositionFam S m) (hpc : PiecewiseContinuity S m) :
    RefinedBase S m := by
  classical
  intro As fs T hAs hfs hT
  -- one partition per function, on whose cells that function is continuous
  choose Df hDfcell hDfdisj hDfcov hDfcont using fun f : {f // f ∈ fs} => hpc f.1 (hfs f.1 f.2)
  -- the family the base partition must be adapted to
  set carries : Finset (Set (Space m)) := fs.attach.biUnion (fun f => (Df f).image id) with hcarries
  set targets : Finset (Set (Space m)) := insert T (As ∪ carries) with htargets
  have htargetsdef : ∀ A ∈ targets, S.Definable m A := by
    intro A hA
    rw [htargets] at hA
    rcases Finset.mem_insert.mp hA with rfl | hA
    · exact hT
    rcases Finset.mem_union.mp hA with hA | hA
    · exact hAs A hA
    · rw [hcarries] at hA
      obtain ⟨f, -, hfA⟩ := Finset.mem_biUnion.mp hA
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hfA
      obtain ⟨d, hd⟩ := hDfcell f C hC
      exact IsCell.definable S hd
  obtain ⟨D, hcell, hdisj, hcov, hpart⟩ := hfam targets htargetsdef
  refine ⟨D, ⟨hcell, hdisj, hcov, hpart T (by rw [htargets]; exact Finset.mem_insert_self T _)⟩,
    fun A hA => hpart A (by
      rw [htargets]
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hA)), ?_⟩
  intro C hC f hf
  obtain ⟨d, hd⟩ := hcell C hC
  obtain ⟨x, hx⟩ := IsCell.nonempty (S := S) hd
  obtain ⟨e, he, hxe⟩ := hDfcov ⟨f, hf⟩ x
  have hemem : (e : Set (Space m)) ∈ targets := by
    rw [htargets]
    refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
    rw [hcarries]
    exact Finset.mem_biUnion.mpr
      ⟨⟨f, hf⟩, Finset.mem_attach _ _, Finset.mem_image.mpr ⟨e, he, rfl⟩⟩
  rcases hpart e hemem C hC with hsub | hdis
  · exact (hDfcont ⟨f, hf⟩ e he).mono hsub
  · exact absurd hxe (Set.disjoint_left.mp hdis hx)

/-! ## 7. Inhabitedness of the interface at `m = 1`

The tree already contains `CD_1` for finite families (`theorem36_one_family`) and `PC_1` in the
family-adapted form (`piecewise_continuous_one_family`).  Hence `RefinedBase 1` holds outright —
this is the sanity check that the interface above is the right one. -/

/-- `CD_1` in the family-adapted form. -/
theorem cellDecompositionFam_one : CellDecompositionFam S 1 := by
  classical
  intro As hAs
  obtain ⟨D, h1, h2, h3, h4⟩ :=
    theorem36_one_family S (fun A : {A // A ∈ As} => (A : Set (Space 1)))
      (fun A => hAs A.1 A.2)
  refine ⟨D, h1, h2, h3, fun A hA => ?_⟩
  exact h4 ⟨A, hA⟩

/-- `PC_1` in the total-map form. -/
theorem piecewiseContinuity_one : PiecewiseContinuity S 1 := by
  classical
  intro f hf
  obtain ⟨D, h1, h2, h3, -, h5⟩ :=
    piecewise_continuous_one_family S (fun _ : Unit => (univ : Set (Space 1)))
      (fun _ => definable_univ S 1) hf
  exact ⟨D, h1, h2, h3, h5⟩

/-- **`RefinedBase 1`, unconditionally.** -/
theorem refinedBase_one : RefinedBase S 1 :=
  refinedBase_of_cdFam_pc cellDecompositionFam_one piecewiseContinuity_one

/-! # Part 2 — fibre cardinality and ordered fibre enumeration over an `m`-dimensional base

This part generalises `CountingOMinimal/Section3/Planar.lean` §1–§5 (written there for
`A ⊆ ℝ²` over the base `ℝ¹`) to `A ⊆ ℝ^{m+1}` over the base `ℝ^m`.  The fibre is still
one-dimensional, so the ordered enumeration of a fibre is always by a tuple of reals.
-/

/-! ## 1. "At most `N` points in the fibre" is definable -/

/-- "The vertical fibre of `A` over `x` has fewer than `N` distinct points." -/
def countLt_gen {m : ℕ} (A : Set (Space (m + 1))) (N : ℕ) : Set (Space m) :=
  {x | ¬ ∃ z : Space N, (∀ i : Fin N, snocPt x (z i) ∈ A) ∧
    (∀ i j : Fin N, i ≠ j → z i ≠ z j)}

theorem definable_countLt_gen {m : ℕ} {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A)
    (N : ℕ) : S.Definable m (countLt_gen A N) := by
  classical
  have hbig := fiberBig_definable (S := S) (k := m) (N := N) (Z := A) hA
  have hproj := definable_projLast S N hbig
  have hset : {x : Space m | ¬ ∃ z : Space N, pair x z ∈
      {p : Space (m + N) |
        (∀ i : Fin N, snocPt (fst p) (snd p i) ∈ A) ∧
          (∀ i j : Fin N, i ≠ j → snd p i ≠ snd p j)}} = countLt_gen A N := by
    ext x
    simp only [Set.mem_ofPred_eq, countLt_gen, fst_pair, snd_pair, not_exists]
  have hcompl := S.definable_compl m hproj
  rw [← hset]
  exact hcompl

/-- "The vertical fibre of `A` over `x` has exactly `N` points." -/
def countEq_gen {m : ℕ} (A : Set (Space (m + 1))) (N : ℕ) : Set (Space m) :=
  countLt_gen A (N + 1) ∩ (countLt_gen A N)ᶜ

theorem definable_countEq_gen {m : ℕ} {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A)
    (N : ℕ) : S.Definable m (countEq_gen A N) :=
  lemma_3_1_i_proof S (definable_countLt_gen hA (N + 1))
    (S.definable_compl m (definable_countLt_gen hA N))

theorem countLt_iff_gen {m : ℕ} {A : Set (Space (m + 1))} {x : Space m}
    (hfin : (rfib A x).Finite) (N : ℕ) :
    x ∈ countLt_gen A N ↔ (rfib A x).ncard < N := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    obtain ⟨z, hinj, hmem⟩ := exists_inj_of_ncard_le hfin hlt
    exact h ⟨z, fun i => hmem i, fun i j hij heq => hij (hinj heq)⟩
  · rintro h ⟨z, hzm, hz⟩
    have hle : (Set.range z).ncard ≤ (rfib A x).ncard :=
      Set.ncard_le_ncard (Set.range_subset_iff.mpr hzm) hfin
    have hcard : (Set.range z).ncard = N := by
      have hrange : Set.range z = ((Finset.univ.image z : Finset ℝ) : Set ℝ) := by
        ext y; simp
      have hinj : Function.Injective z := fun i j heq => by
        by_contra hne
        exact hz i j hne heq
      rw [hrange, Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj,
        Finset.card_univ, Fintype.card_fin]
    omega

theorem countEq_iff_gen {m : ℕ} {A : Set (Space (m + 1))} {x : Space m}
    (hfin : (rfib A x).Finite) (N : ℕ) :
    x ∈ countEq_gen A N ↔ (rfib A x).ncard = N := by
  rw [countEq_gen, Set.mem_inter_iff, Set.mem_compl_iff, countLt_iff_gen hfin, countLt_iff_gen hfin]
  omega

/-! ## 2. The set of strictly increasing enumerations of the fibre -/

/-- The set of strictly increasing enumerations of the fibre of `A`, as a subset of
`ℝ^m × ℝ^M`. -/
def enumSet_gen {m : ℕ} (A : Set (Space (m + 1))) (M : ℕ) : Set (Space (m + M)) :=
  {p | StrictMono (snd p) ∧ ∀ i : Fin M, snocPt (fst p) (snd p i) ∈ A}

theorem definable_enumSet_gen {m : ℕ} {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A)
    (M : ℕ) : S.Definable (m + M) (enumSet_gen A M) := by
  classical
  have hmem : S.Definable (m + M)
      {p : Space (m + M) | ∀ i : Fin M, snocPt (fst p) (snd p i) ∈ A} := by
    have h := definable_biInter S (Finset.univ : Finset (Fin M))
      (fun i => {p : Space (m + M) | snocPt (fst p) (snd p i) ∈ A}) ?_
    · convert h using 2
      ext p
      simp
    · intro i _
      have hpre := definable_coordMap_preimage S (bigIdx m M i) hA
      convert hpre using 2
      ext p
      rw [coordMap_bigIdx]
  have hmono : S.Definable (m + M) {p : Space (m + M) | StrictMono (snd p)} := by
    have hset : {p : Space (m + M) | StrictMono (snd p)}
        = {p : Space (m + M) | ∀ i j : Fin M, i < j → snd p i < snd p j} := rfl
    rw [hset]
    have h := definable_biInter S (Finset.univ : Finset (Fin M × Fin M))
      (fun ij => {p : Space (m + M) | ij.1 < ij.2 → snd p ij.1 < snd p ij.2}) ?_
    · convert h using 2
      ext p
      simp [Set.mem_iInter]
    · intro ij _
      by_cases hlt : ij.1 < ij.2
      · have hset : {p : Space (m + M) | ij.1 < ij.2 → snd p ij.1 < snd p ij.2}
            = {p : Space (m + M) | p (Fin.natAdd m ij.1) < p (Fin.natAdd m ij.2)} := by
          ext p
          simp [hlt, snd]
        rw [hset]
        exact def_coord_lt S (Fin.natAdd m ij.1) (Fin.natAdd m ij.2)
      · have hset : {p : Space (m + M) | ij.1 < ij.2 → snd p ij.1 < snd p ij.2} = univ := by
          ext p
          simp [hlt]
        rw [hset]
        exact definable_univ S (m + M)
  exact lemma_3_1_i_proof S hmono hmem

theorem mem_projSpace_enumSet_gen {m : ℕ} {A : Set (Space (m + 1))} {M : ℕ} {x : Space m} :
    x ∈ projSpace (enumSet_gen A M) ↔
      ∃ z : Space M, StrictMono z ∧ ∀ i : Fin M, snocPt x (z i) ∈ A := by
  constructor
  · intro hx
    obtain ⟨q, hq, hfst⟩ := hx
    refine ⟨snd q, hq.1, ?_⟩
    have h := hq.2
    rw [hfst] at h
    exact h
  · rintro ⟨z, hz, hzm⟩
    exact ⟨pair x z, ⟨by simpa using hz, by simpa using hzm⟩, by simp⟩

/-! ## 3. Definable enumeration of the fibre -/

/-- **The enumeration of the fibre, uniformly in the parameter.**  For every `M` there is a
definable map `Space m → Space M` which, over each parameter whose fibre has exactly `M` points,
strictly increasingly enumerates that fibre. -/
theorem exists_enum_gen {m : ℕ} {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A)
    (M : ℕ) :
    ∃ zeta : Space m → Space M, S.IsDefinableMap zeta ∧
      ∀ x : Space m, (rfib A x).Finite → (rfib A x).ncard = M →
        StrictMono (zeta x) ∧ Set.range (zeta x) = rfib A x := by
  obtain ⟨f, hfd, hfsec⟩ := Prop314.proposition_3_14_proof S (definable_enumSet_gen hA M)
  refine ⟨f, hfd, fun x hfin hm => ?_⟩
  have hne : x ∈ projSpace (enumSet_gen A M) := by
    rw [mem_projSpace_enumSet_gen]
    obtain ⟨z, hz, hzm⟩ := exists_strictMono_enum hfin hm
    exact ⟨z, hz, hzm⟩
  have hmem := hfsec x hne
  have hmono : StrictMono (f x) := by simpa using hmem.1
  have hmemA : ∀ i : Fin M, f x i ∈ rfib A x := by
    intro i
    show snocPt x (f x i) ∈ A
    simpa only [fst_pair, snd_pair] using hmem.2 i
  exact ⟨hmono, range_eq_of_strictMono hfin hm hmono hmemA⟩

/-- The chosen enumeration map. -/
def enumFun_gen {m : ℕ} {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A) (M : ℕ) :
    Space m → Space M :=
  (exists_enum_gen (S := S) hA M).choose

theorem enumFun_gen_definable {m : ℕ} {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A)
    (M : ℕ) : S.IsDefinableMap (enumFun_gen (S := S) hA M) :=
  (exists_enum_gen (S := S) hA M).choose_spec.1

theorem enumFun_gen_spec {m : ℕ} {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A) (M : ℕ)
    {x : Space m} (hfin : (rfib A x).Finite) (hm : (rfib A x).ncard = M) :
    StrictMono (enumFun_gen (S := S) hA M x) ∧
      Set.range (enumFun_gen (S := S) hA M x) = rfib A x :=
  (exists_enum_gen (S := S) hA M).choose_spec.2 x hfin hm

/-! ## 4. The level functions -/

/-- The `j`-th level function of the enumeration of the fibre by `M` points. -/
def levelFun_gen {m : ℕ} {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A) (M : ℕ)
    (j : Fin M) (x : Space m) : ℝ :=
  enumFun_gen (S := S) hA M x j

/-- The level function indexed by `(K, j)`: the `j`-th level of the `K`-point enumeration of
the fibre, and `0` when `j ≥ K` (junk, so that all levels that can occur have a single index
type `ℕ × Fin M`). -/
def levelAny {m : ℕ} {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A) (K M : ℕ)
    (j : Fin M) (x : Space m) : ℝ :=
  if h : (j : ℕ) < K then enumFun_gen (S := S) hA K x ⟨(j : ℕ), h⟩ else 0

theorem levelAny_of_lt {m : ℕ} {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A)
    {K M : ℕ} {j : Fin M} (h : (j : ℕ) < K) (x : Space m) :
    levelAny (S := S) hA K M j x = levelFun_gen (S := S) hA K ⟨(j : ℕ), h⟩ x := by
  rw [levelAny, dite_eq_left h]
  rfl

theorem levelAny_eq_levelFun {m : ℕ} {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A)
    {K M : ℕ} (hKM : K ≤ M) (j : Fin K) (x : Space m) :
    levelAny (S := S) hA K M ⟨(j : ℕ), lt_of_lt_of_le j.isLt hKM⟩ x
      = levelFun_gen (S := S) hA K j x := by
  rw [levelAny_of_lt]

/-- The index map `Fin (m+M) → Fin ((m+1)+M)` that reads off, from a point
`(x : ℝ^{m+1}, z : ℝ^M)`, the coordinates `(init x, z)` — i.e. it drops the last coordinate
`lastCoord x` (which is inserted back by the membership condition of `definable_scalarGraph`). -/
def insLast (m M : ℕ) : Fin (m + M) → Fin ((m + 1) + M) :=
  fun i => if h : (i : ℕ) < m then ⟨(i : ℕ), by omega⟩ else ⟨(i : ℕ) + 1, by omega⟩

theorem insLast_castAdd {m M : ℕ} (i : Fin m) :
    insLast m M (Fin.castAdd M i) = Fin.castAdd M (Fin.castSucc i) := by
  simp only [insLast, Fin.val_castAdd]
  rw [dite_eq_left i.isLt]
  exact Fin.ext rfl

theorem insLast_natAdd {m M : ℕ} (i : Fin M) :
    insLast m M (Fin.natAdd m i) = Fin.natAdd (m + 1) i := by
  simp only [insLast, Fin.val_natAdd]
  rw [dite_eq_right (by omega)]
  exact Fin.ext (by simp [Fin.natAdd]; omega)

theorem coordMap_insLast {m M : ℕ} (x : Space (m + 1)) (z : Space M) :
    coordMap (insLast m M) (pair x z) = pair (init x) z := by
  funext i
  refine Fin.addCases
    (motive := fun i => coordMap (insLast m M) (pair x z) i = pair (init x) z i) ?_ ?_ i
  · intro i
    show (pair x z) (insLast m M (Fin.castAdd M i)) = pair (init x) z (Fin.castAdd M i)
    rw [insLast_castAdd]
    exact (Fin.append_left x z (Fin.castSucc i)).trans (Fin.append_left (init x) z i).symm
  · intro i
    show (pair x z) (insLast m M (Fin.natAdd m i)) = pair (init x) z (Fin.natAdd m i)
    rw [insLast_natAdd]
    exact (Fin.append_right x z i).trans (Fin.append_right (init x) z i).symm

/-- **The graph of a scalar coordinate of a definable map is definable.**  This is the
general-`m` form of `definable_coordGraph` (`Planar.lean` §5), by which the definability
obligation `hdefG` of `HasLayerDescr` is discharged. -/
theorem definable_scalarGraph {m M : ℕ} {zeta : Space m → Space M}
    (hz : S.IsDefinableMap zeta) (j : Fin M) :
    S.Definable (m + 1) {p : Space (m + 1) | lastCoord p = zeta (init p) j} := by
  classical
  have h1 : S.Definable ((m + 1) + M)
      {q : Space ((m + 1) + M) | coordMap (insLast m M) q ∈ graphOf zeta} :=
    definable_coordMap_preimage S (insLast m M) hz
  have h2 : S.Definable ((m + 1) + M)
      {q : Space ((m + 1) + M) | q (Fin.natAdd (m + 1) j) = lastCoord (fst q)} := by
    have h := S.definable_eq ((m + 1) + M) (Fin.natAdd (m + 1) j)
      (Fin.castAdd M (Fin.last m))
    have hset : {q : Space ((m + 1) + M) | q (Fin.natAdd (m + 1) j) = lastCoord (fst q)}
        = {q : Space ((m + 1) + M) |
            q (Fin.natAdd (m + 1) j) = q (Fin.castAdd M (Fin.last m))} := by
      ext q
      simp only [Set.mem_ofPred_eq, lastCoord, fst]
    rw [hset]
    exact h
  have hW : S.Definable ((m + 1) + M)
      {q : Space ((m + 1) + M) | coordMap (insLast m M) q ∈ graphOf zeta ∧
        q (Fin.natAdd (m + 1) j) = lastCoord (fst q)} :=
    lemma_3_1_i_proof S h1 h2
  have hproj := definable_projLast S M hW
  have hkey : ∀ (x : Space (m + 1)) (z : Space M),
      (pair x z ∈ {q : Space ((m + 1) + M) | coordMap (insLast m M) q ∈ graphOf zeta ∧
        q (Fin.natAdd (m + 1) j) = lastCoord (fst q)})
        ↔ (zeta (init x) = z ∧ z j = lastCoord x) := by
    intro x z
    have hstep : pair x z (Fin.natAdd (m + 1) j) = z j := by
      show Fin.append x z (Fin.natAdd (m + 1) j) = z j
      exact Fin.append_right x z j
    simp only [Set.mem_ofPred_eq, coordMap_insLast, graphOf, fst_pair, snd_pair, hstep]
  have hset : {x : Space (m + 1) | ∃ z : Space M, pair x z ∈
        {q : Space ((m + 1) + M) | coordMap (insLast m M) q ∈ graphOf zeta ∧
          q (Fin.natAdd (m + 1) j) = lastCoord (fst q)}}
      = {p : Space (m + 1) | lastCoord p = zeta (init p) j} := by
    ext p
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨h1, h2⟩ := (hkey p z).mp hz
      show lastCoord p = zeta (init p) j
      rw [← h2, ← h1]
    · intro hp
      refine ⟨zeta (init p), (hkey p _).mpr ⟨rfl, ?_⟩⟩
      exact hp.symm
  rw [hset] at hproj
  exact hproj

/-- The graph of `levelAny` is definable. -/
theorem definable_levelGraph {m : ℕ} {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A)
    (K M : ℕ) (j : Fin M) :
    S.Definable (m + 1)
      {p : Space (m + 1) | lastCoord p = levelAny (S := S) hA K M j (init p)} := by
  classical
  by_cases h : (j : ℕ) < K
  · have hpt : ∀ x : Space m,
        levelAny (S := S) hA K M j x = enumFun_gen (S := S) hA K x ⟨(j : ℕ), h⟩ := by
      intro x
      rw [levelAny, dite_eq_left h]
    have hset : {p : Space (m + 1) | lastCoord p = levelAny (S := S) hA K M j (init p)}
        = {p : Space (m + 1) | lastCoord p = enumFun_gen (S := S) hA K (init p) ⟨(j : ℕ), h⟩} := by
      ext p
      simp only [Set.mem_ofPred_eq]
      rw [hpt (init p)]
    rw [hset]
    exact definable_scalarGraph (S := S) (enumFun_gen_definable (S := S) hA K) ⟨(j : ℕ), h⟩
  · have hpt : ∀ x : Space m, levelAny (S := S) hA K M j x = 0 := by
      intro x
      rw [levelAny, dite_eq_right h]
    have hset : {p : Space (m + 1) | lastCoord p = levelAny (S := S) hA K M j (init p)}
        = {p : Space (m + 1) | lastCoord p = (0 : ℝ)} := by
      ext p
      simp only [Set.mem_ofPred_eq]
      rw [hpt (init p)]
    rw [hset]
    have h0 : S.Definable (m + 1) {p : Space (m + 1) | lastCoord p = (0 : ℝ)} := by
      have hpoly := Prop314.definable_poly_zero S
        (MvPolynomial.X (Fin.last m) : MvPolynomial (Fin (m + 1)) ℝ)
      convert hpoly using 2
      ext p
      simp [lastCoord]
    exact h0

/-- The set of parameters over which the `j`-th level of the `K`-point enumeration belongs to
`A`.  Adaptedness of the base partition to this set makes the membership decision constant on a
cell (`hdec` of `hasLayerDescr_of_levels`). -/
def membSet {m : ℕ} {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A)
    (K M : ℕ) (j : Fin M) : Set (Space m) :=
  {x | snocPt x (levelAny (S := S) hA K M j x) ∈ A}

theorem definable_membSet {m : ℕ} {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A)
    (K M : ℕ) (j : Fin M) : S.Definable m (membSet (S := S) hA K M j) := by
  classical
  have hG := definable_levelGraph (S := S) hA K M j
  have hAZ : S.Definable (m + 1) (A ∩ {p : Space (m + 1) |
      lastCoord p = levelAny (S := S) hA K M j (init p)}) :=
    lemma_3_1_i_proof S hA hG
  have hproj := definable_projLast S 1 hAZ
  have hset : {x : Space m | ∃ z : Space 1, pair x z ∈
        (A ∩ {p : Space (m + 1) | lastCoord p = levelAny (S := S) hA K M j (init p)})}
      = membSet (S := S) hA K M j := by
    ext x
    constructor
    · rintro ⟨z, hzA, hzG⟩
      have hzG' : lastCoord (pair x z) = levelAny (S := S) hA K M j (init (pair x z)) := hzG
      rw [lastCoord_pair_one, init_pair_one] at hzG'
      have hmem : snocPt x (z 0) ∈ A := by
        rw [← pair_space_one_snoc]
        exact hzA
      show snocPt x (levelAny (S := S) hA K M j x) ∈ A
      rw [← hzG']
      exact hmem
    · intro hx
      refine ⟨fun _ : Fin 1 => levelAny (S := S) hA K M j x, ?_, ?_⟩
      · show pair x (fun _ : Fin 1 => levelAny (S := S) hA K M j x) ∈ A
        rw [pair_space_one_snoc]
        exact hx
      · simp only [Set.mem_ofPred_eq]
        rw [lastCoord_pair_one, init_pair_one]
  rw [hset] at hproj
  exact hproj
/-! # Part 3 — the induction step at fibre dimension one: level functions to layer descriptions

`CountingOMinimal/Section3/Planar.lean` proves `CD_2` from a uniform bound on the vertical
fibres of `A ⊆ ℝ²` over the **one**-dimensional base, using that a definable `Space 1 → ℝ` has
only finitely many discontinuities (`finite_discontinuities`).  That last step is exactly what
fails over a two-dimensional base: there the levels are made continuous by the refined base
decomposition (`RefinedBase`), i.e. by `PC_m`.

This part therefore re-proves the extraction with the discontinuity set of the levels replaced by
the refined base decomposition, for an arbitrary base dimension `m`.
-/

/-! ## 1. The fibre count over a set of parameters -/

/-- The number of points of the fibre of `A` over a set `C` of parameters: the least `k ≤ M` with
`C ⊆ countLt A (k+1)` (well defined when the fibres over `C` have at most `M` points). -/
noncomputable def fibCount_gen {m : ℕ} (A : Set (Space (m + 1))) (M : ℕ) (C : Set (Space m)) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, k ≤ M ∧ C ⊆ countLt_gen A (k + 1) then Nat.find h else 0

theorem fibCount_spec_gen {m : ℕ} {A : Set (Space (m + 1))} {M : ℕ} {C : Set (Space m)}
    (h : ∃ k : ℕ, k ≤ M ∧ C ⊆ countLt_gen A (k + 1)) :
    fibCount_gen A M C ≤ M ∧ C ⊆ countLt_gen A (fibCount_gen A M C + 1) := by
  classical
  unfold fibCount_gen
  rw [dite_eq_left h]
  exact Nat.find_spec h

theorem fibCount_min_gen {m : ℕ} {A : Set (Space (m + 1))} {M : ℕ} {C : Set (Space m)}
    (h : ∃ k : ℕ, k ≤ M ∧ C ⊆ countLt_gen A (k + 1)) {k : ℕ} (hk : k < fibCount_gen A M C) :
    ¬ (C ⊆ countLt_gen A (k + 1)) := by
  classical
  unfold fibCount_gen at hk
  rw [dite_eq_left h] at hk
  intro hC
  exact Nat.find_min h hk ⟨by have := (Nat.find_spec h).1; omega, hC⟩

/-- `countLt A (M+1)` is everything when the fibres have at most `M` points. -/
theorem countLt_top {m : ℕ} {A : Set (Space (m + 1))} (hfin : ∀ x : Space m, (rfib A x).Finite)
    {M : ℕ} (hM : ∀ x : Space m, (rfib A x).ncard ≤ M) :
    countLt_gen A (M + 1) = univ := by
  ext x
  rw [countLt_iff_gen (hfin x) (M + 1)]
  exact iff_true_intro (Nat.lt_succ_of_le (hM x))

/-- **The fibre count is constant on a cell adapted to the sublevel sets `countLt A (k+1)`.** -/
theorem subset_countEq_fibCount {m : ℕ} {A : Set (Space (m + 1))} {M : ℕ} {C : Set (Space m)}
    (hEx : ∃ k : ℕ, k ≤ M ∧ C ⊆ countLt_gen A (k + 1))
    (hpart : ∀ k : Fin (M + 1), C ⊆ countLt_gen A ((k : ℕ) + 1) ∨
      Disjoint C (countLt_gen A ((k : ℕ) + 1))) :
    C ⊆ countEq_gen A (fibCount_gen A M C) := by
  intro x hx
  refine ⟨(fibCount_spec_gen hEx).2 hx, ?_⟩
  rcases Nat.eq_zero_or_pos (fibCount_gen A M C) with h0 | hpos
  · have hnil : countLt_gen A 0 = (∅ : Set (Space m)) := by
      ext y
      simp [countLt_gen]
    rw [h0, hnil]
    exact Set.notMem_empty x
  · obtain ⟨k, hk⟩ : ∃ k, fibCount_gen A M C = k + 1 := ⟨fibCount_gen A M C - 1, by omega⟩
    have hkM : k < M + 1 := by have := (fibCount_spec_gen hEx).1; omega
    have hpartk := hpart ⟨k, hkM⟩
    rw [show ((⟨k, hkM⟩ : Fin (M + 1)) : ℕ) + 1 = k + 1 from rfl, ← hk] at hpartk
    have hmin : ¬ (C ⊆ countLt_gen A (fibCount_gen A M C)) := by
      have h := fibCount_min_gen hEx (k := k) (by omega)
      rwa [← hk] at h
    rcases hpartk with hsub | hdis
    · exact absurd hsub hmin
    · exact fun hcon => Set.disjoint_left.mp hdis hx hcon

/-! ## 2. The refined base family of the extraction

The base partition has to be adapted to the sublevel sets of the fibre cardinality (to make the
count constant on a cell) and to the membership sets of all levels (to make the membership
decision constant on a cell), and all the level functions have to be continuous on every cell.
-/

/-- The finite family of definable subsets of the base to which the extraction needs the base
partition to be adapted. -/
def baseSetFamily {m : ℕ} (A : Set (Space (m + 1))) (hA : S.Definable (m + 1) A) (M : ℕ) :
    Finset (Set (Space m)) := by
  classical
  exact (Finset.univ : Finset (Fin (M + 1) ⊕ (Fin (M + 1) × Fin M))).image
    (fun s => match s with
      | Sum.inl k => countLt_gen A ((k : ℕ) + 1)
      | Sum.inr p => membSet (S := S) hA ((p.1 : ℕ)) M p.2)

/-- The finite family of level functions. -/
def baseFunFamily {m : ℕ} (A : Set (Space (m + 1))) (hA : S.Definable (m + 1) A) (M : ℕ) :
    Finset (Space m → ℝ) := by
  classical
  exact (Finset.univ : Finset (Fin (M + 1) × Fin M)).image
    (fun p => levelAny (S := S) hA ((p.1 : ℕ)) M p.2)

theorem countLt_mem_baseSetFamily {m : ℕ} {A : Set (Space (m + 1))} {hA : S.Definable (m + 1) A}
    {M : ℕ} {k : ℕ} (hk : k ≤ M) :
    countLt_gen A (k + 1) ∈ baseSetFamily (S := S) A hA M := by
  classical
  rw [baseSetFamily]
  exact Finset.mem_image.mpr
    ⟨Sum.inl (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (M + 1)), Finset.mem_univ _, rfl⟩

theorem membSet_mem_baseSetFamily {m : ℕ} {A : Set (Space (m + 1))}
    {hA : S.Definable (m + 1) A} {M : ℕ} {K : ℕ} (hK : K ≤ M) (j : Fin M) :
    membSet (S := S) hA K M j ∈ baseSetFamily (S := S) A hA M := by
  classical
  rw [baseSetFamily]
  exact Finset.mem_image.mpr
    ⟨Sum.inr ((⟨K, Nat.lt_succ_of_le hK⟩ : Fin (M + 1)), j), Finset.mem_univ _, rfl⟩

theorem levelAny_mem_baseFunFamily {m : ℕ} {A : Set (Space (m + 1))}
    {hA : S.Definable (m + 1) A} {M : ℕ} {K : ℕ} (hK : K ≤ M) (j : Fin M) :
    levelAny (S := S) hA K M j ∈ baseFunFamily (S := S) A hA M := by
  classical
  rw [baseFunFamily]
  exact Finset.mem_image.mpr
    ⟨((⟨K, Nat.lt_succ_of_le hK⟩ : Fin (M + 1)), j), Finset.mem_univ _, rfl⟩

theorem definable_baseSetFamily {m : ℕ} {A : Set (Space (m + 1))}
    {hA : S.Definable (m + 1) A} {M : ℕ} :
    ∀ B ∈ baseSetFamily (S := S) A hA M, S.Definable m B := by
  classical
  intro B hB
  rw [baseSetFamily] at hB
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hB
  rcases s with k | p
  · exact definable_countLt_gen hA ((k : ℕ) + 1)
  · exact definable_membSet (S := S) hA ((p.1 : ℕ)) M p.2

theorem definable_baseFunFamily {m : ℕ} {A : Set (Space (m + 1))}
    {hA : S.Definable (m + 1) A} {M : ℕ} :
    ∀ f ∈ baseFunFamily (S := S) A hA M, S.Definable (m + 1) (graphOn f) := by
  classical
  intro f hf
  rw [baseFunFamily] at hf
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hf
  have h := definable_levelGraph (S := S) hA ((p.1 : ℕ)) M p.2
  have hset : graphOn (levelAny (S := S) hA ((p.1 : ℕ)) M p.2)
      = {q : Space (m + 1) | lastCoord q = levelAny (S := S) hA ((p.1 : ℕ)) M p.2 (init q)} := by
    ext q
    simp only [graphOn, Set.mem_ofPred_eq]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  rw [hset]
  exact h

/-! ## 3. The level function of the `K`-point enumeration, for `K ≤ M` -/

/-- The `j`-th level function of the `K`-point enumeration, as a function of the parameter. -/
def cellLevel {m : ℕ} {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A) {K M : ℕ}
    (hKM : K ≤ M) (j : Fin K) : Space m → ℝ :=
  fun x => levelAny (S := S) hA K M ⟨(j : ℕ), lt_of_lt_of_le j.isLt hKM⟩ x

theorem cellLevel_eq {m : ℕ} {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A)
    {K M : ℕ} (hKM : K ≤ M) (j : Fin K) (x : Space m) :
    cellLevel (S := S) hA hKM j x = enumFun_gen (S := S) hA K x j := by
  show levelAny (S := S) hA K M ⟨(j : ℕ), lt_of_lt_of_le j.isLt hKM⟩ x
    = enumFun_gen (S := S) hA K x j
  rw [levelAny_of_lt]
  rfl

theorem cellLevel_mem_baseFunFamily {m : ℕ} {A : Set (Space (m + 1))}
    {hA : S.Definable (m + 1) A} {M : ℕ} {K : ℕ} (hK : K ≤ M) (j : Fin K) :
    cellLevel (S := S) hA hK j ∈ baseFunFamily (S := S) A hA M :=
  levelAny_mem_baseFunFamily (S := S) hK ⟨(j : ℕ), lt_of_lt_of_le j.isLt hK⟩

/-! ## 4. The extraction: a refinement of the base cell with a layer description on each piece -/

/-- **The extraction at fibre dimension one, over an arbitrary base dimension.**

Over a definable base set `C` (a cell of the base partition), and for a definable `A' ⊆ A` whose
fibres over `C` are finite and uniformly bounded by `M`, the refined base decomposition
`RefinedBase m` produces a refinement of `C` into finitely many cells, each carrying a layer
description of `A'`.

This is the chart-free replacement of lean-OMIN's `buildStack` argument in
`cellDecomposition_step_with_stack_data` (`PlaneDecomposition.lean`): the level functions are the
ordered fibre functions supplied by definable choice (`enumFun_gen`), and continuity of the
levels — which at a one-dimensional base came from `finite_discontinuities` — is supplied by
`PC_m` through `RefinedBase`. -/
theorem exists_layerDescr_refinement (hbase : RefinedBase S m)
    {A A' : Set (Space (m + 1))} (hA' : S.Definable (m + 1) A')
    (hAsub : A' ⊆ A) (hfinA : ∀ x : Space m, (rfib A x).Finite)
    {M : ℕ} (hM : ∀ x : Space m, (rfib A x).ncard ≤ M)
    {C : Set (Space m)} (hC : S.Definable m C) :
    ∃ Dc : Finset (Set (Space m)),
      (∀ C' ∈ Dc, ∃ d', IsCell S m C' d') ∧
        (∀ C' ∈ Dc, ∀ C'' ∈ Dc, C' ≠ C'' → Disjoint C' C'') ∧
          (∀ C' ∈ Dc, C' ⊆ C) ∧
            (∀ x ∈ C, ∃ C' ∈ Dc, x ∈ C') ∧
              (∀ C' ∈ Dc, HasLayerDescr S C' A') := by
  classical
  -- finiteness and the bound, transported to `A'`
  have hfinA' : ∀ x : Space m, (rfib A' x).Finite := fun x =>
    (hfinA x).subset (fun t ht => hAsub ht)
  have hMA' : ∀ x : Space m, (rfib A' x).ncard ≤ M := fun x =>
    le_trans (Set.ncard_le_ncard (fun t ht => hAsub ht) (hfinA x)) (hM x)
  -- the refined base decomposition
  obtain ⟨D, hD, hDpart, hDcont⟩ :=
    hbase (baseSetFamily (S := S) A' hA' M) (baseFunFamily (S := S) A' hA' M) C
      (definable_baseSetFamily (S := S)) (definable_baseFunFamily (S := S)) hC
  refine ⟨D.filter (fun C' => C' ⊆ C), ?_, ?_, ?_, ?_, ?_⟩
  · intro C' hC'
    exact hD.1 C' (Finset.mem_filter.mp hC').1
  · intro C' hC' C'' hC'' hne
    exact hD.2.1 C' (Finset.mem_filter.mp hC').1 C'' (Finset.mem_filter.mp hC'').1 hne
  · intro C' hC'
    exact (Finset.mem_filter.mp hC').2
  · -- the filtered cells cover `C`
    intro x hx
    obtain ⟨C', hC'D, hxC'⟩ := hD.2.2.1 x
    have hsub : C' ⊆ C := by
      rcases hD.2.2.2 C' hC'D with h | h
      · exact h
      · exact absurd hx (Set.disjoint_left.mp h hxC')
    exact ⟨C', Finset.mem_filter.mpr ⟨hC'D, hsub⟩, hxC'⟩
  · -- the layer description on each refined cell
    intro C' hC'
    obtain ⟨hC'D, hC'sub⟩ := Finset.mem_filter.mp hC'
    obtain ⟨d', hd'⟩ := hD.1 C' hC'D
    have hC'def : S.Definable m C' := IsCell.definable S hd'
    -- the fibre count on `C'`
    have hEx : ∃ k : ℕ, k ≤ M ∧ C' ⊆ countLt_gen A' (k + 1) :=
      ⟨M, le_rfl, by rw [countLt_top hfinA' hMA']; exact Set.subset_univ C'⟩
    have hkM : fibCount_gen A' M C' ≤ M := (fibCount_spec_gen hEx).1
    have hcount : C' ⊆ countEq_gen A' (fibCount_gen A' M C') :=
      subset_countEq_fibCount hEx (fun k => hDpart (countLt_gen A' ((k : ℕ) + 1))
        (countLt_mem_baseSetFamily (S := S) (A := A') (hA := hA') (M := M) (Nat.le_of_lt_succ k.isLt)) C' hC'D)
    have hncard : ∀ x ∈ C', (rfib A' x).ncard = fibCount_gen A' M C' := fun x hx =>
      (countEq_iff_gen (hfinA' x) (fibCount_gen A' M C')).mp (hcount hx)
    -- the layer description, by `hasLayerDescr_of_continuousLevels`
    refine hasLayerDescr_of_continuousLevels (S := S) (C := C') (A := A')
      (t := cellLevel (S := S) hA' hkM) ?_ ?_ ?_ ?_ ?_
    · -- continuity of the levels on `C'`, from the refined base decomposition
      intro j
      exact hDcont C' hC'D _ (cellLevel_mem_baseFunFamily (S := S) (A := A') (hA := hA') hkM j)
    · -- definability of the graph pieces
      intro j
      have hCy : S.Definable (m + 1) {p : Space (m + 1) | init p ∈ C'} :=
        definable_cylinder (S := S) hC'def
      have hG := definable_levelGraph (S := S) hA' (fibCount_gen A' M C') M
        ⟨(j : ℕ), lt_of_lt_of_le j.isLt hkM⟩
      have hset : cylGraph C' (cellLevel (S := S) hA' hkM) j
          = ({p : Space (m + 1) | init p ∈ C'} ∩
              {p : Space (m + 1) | lastCoord p = levelAny (S := S) hA' (fibCount_gen A' M C') M
                ⟨(j : ℕ), lt_of_lt_of_le j.isLt hkM⟩ (init p)}) := by
        ext p
        simp only [cylGraph, cellLevel, Set.mem_ofPred_eq, Set.mem_inter_iff]
      rw [hset]
      exact lemma_3_1_i_proof S hCy hG
    · -- the levels strictly increase at every point of `C'`
      intro x hx
      have hspec := (enumFun_gen_spec (S := S) hA' (fibCount_gen A' M C') (hfinA' x) (hncard x hx)).1
      intro i j hij
      show cellLevel (S := S) hA' hkM i x < cellLevel (S := S) hA' hkM j x
      rw [cellLevel_eq, cellLevel_eq]
      exact hspec hij
    · -- the levels cover every fibre
      intro x hx u hu
      have hu' : u 0 ∈ rfib A' x := by
        show snocPt x (u 0) ∈ A'
        rw [← pair_space_one_snoc]
        exact hu
      have hspec := (enumFun_gen_spec (S := S) hA' (fibCount_gen A' M C') (hfinA' x) (hncard x hx)).2
      rw [← hspec] at hu'
      obtain ⟨j, hj⟩ := hu'
      refine ⟨j, ?_⟩
      rw [cellLevel_eq]
      exact hj.symm
    · -- membership of each level is constant on `C'`
      intro j
      have hmem := hDpart (membSet (S := S) hA' (fibCount_gen A' M C') M
          ⟨(j : ℕ), lt_of_lt_of_le j.isLt hkM⟩)
        (membSet_mem_baseSetFamily (S := S) (A := A') (hA := hA') (M := M) hkM
          ⟨(j : ℕ), lt_of_lt_of_le j.isLt hkM⟩) C' hC'D
      rcases hmem with hsub | hdis
      · left
        intro x hx
        have hx' : x ∈ membSet (S := S) hA' (fibCount_gen A' M C') M
            ⟨(j : ℕ), lt_of_lt_of_le j.isLt hkM⟩ := hsub hx
        show pair x (fun _ : Fin 1 => cellLevel (S := S) hA' hkM j x) ∈ A'
        rw [pair_space_one_snoc]
        rw [cellLevel]
        exact hx'
      · right
        intro x hx
        have hx' : x ∉ membSet (S := S) hA' (fibCount_gen A' M C') M
            ⟨(j : ℕ), lt_of_lt_of_le j.isLt hkM⟩ :=
          fun hcon => Set.disjoint_left.mp hdis hx hcon
        show pair x (fun _ : Fin 1 => cellLevel (S := S) hA' hkM j x) ∉ A'
        rw [pair_space_one_snoc]
        rw [cellLevel]
        exact hx'

/-! ## 5. The induction step at fibre dimension one -/

/-- **`CD_{m+1}` from a uniform fibre bound and the refined base decomposition.**

For a definable `A ⊆ ℝ^{m+1}` with finite vertical fibres, uniformly bounded by `M`, the
refined base decomposition of `ℝ^m` and the ordered fibre enumeration give an adapted cell
partition of `ℝ^{m+1}`.

At `m = 1` this reproduces `Planar.theorem36_two_of_fibre_bound` (with `RefinedBase 1` supplied
unconditionally by `refinedBase_one`), so the statement is a genuine generalisation. -/
theorem cellDecomposition_succ_of_fibreBound (hbase : RefinedBase S m)
    {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A)
    (hfin : ∀ x : Space m, (rfib A x).Finite) {M : ℕ}
    (hM : ∀ x : Space m, (rfib A x).ncard ≤ M) :
    ∃ D : Finset (Set (Space (m + 1))), IsCellPartitionAdapted S (m + 1) D A := by
  refine exists_isCellPartitionAdapted_succ_refine (S := S) (n := m) ?_ hA ?_
  · intro A' hA'
    exact cd_of_refinedBase (S := S) hbase A' hA'
  · intro C d hd hproj A' hA' hsub hA'sub
    exact exists_layerDescr_refinement (S := S) hbase hA' hA'sub hfin hM (IsCell.definable S hd)

/-- **`CD_{m+1}` from `UF_m` and the refined base decomposition.**

This is the `m → m+1` step of Theorem 3.6 in our interface: with `UF_m` (`HasUniformFiniteness m`)
supplying the fibre bound and `RefinedBase m` the refined base decomposition, cell decomposition
holds in `ℝ^{m+1}` for every definable set with finite vertical fibres. -/
theorem cellDecomposition_succ_of_uniformFiniteness (hbase : RefinedBase S m)
    (hUF : HasUniformFiniteness S m) {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A)
    (hfin : ∀ x : Space m, (rfib A x).Finite) :
    ∃ D : Finset (Set (Space (m + 1))), IsCellPartitionAdapted S (m + 1) D A := by
  obtain ⟨M, hM⟩ := hUF hA (fun x => (finite_rfib_iff A x).mp (hfin x))
  exact cellDecomposition_succ_of_fibreBound (S := S) hbase hA hfin
    (fun x => by rw [ncard_rfib_eq]; exact hM x)

/-! ## 6. The converse: cell decomposition bounds the fibres -/

/-- **`CD_{m+1}` bounds the vertical fibre cardinalities** — the reverse direction of the
equivalence at the step.  This is `CellFibre.ncard_fiber_le_card_of_adapted` unwrapped. -/
theorem uniformFiniteness_of_cellDecomposition_succ
    (hCD : ∀ A : Set (Space (m + 1)), S.Definable (m + 1) A →
      ∃ D : Finset (Set (Space (m + 1))), IsCellPartitionAdapted S (m + 1) D A)
    {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A)
    (hfin : ∀ x : Space m, (rfib A x).Finite) :
    ∃ M : ℕ, ∀ x : Space m, (rfib A x).ncard ≤ M := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    refine ⟨(rfib A (fun i => i.elim0)).ncard, fun x => ?_⟩
    have hx : x = (fun i => i.elim0 : Space 0) := by funext i; exact i.elim0
    rw [hx]
  · obtain ⟨D, hcell, hdisj, hcov, hpart⟩ := hCD A hA
    refine ⟨D.card, fun x => ?_⟩
    rw [ncard_rfib_eq]
    exact ncard_fiber_le_card_of_adapted S hm
      (fun y => (finite_rfib_iff A y).mp (hfin y)) hcell hcov hpart x
/-- The same with the finiteness of the fibres required of the cell-decomposition hypothesis
(the shape of `Planar.theorem36_two_unconditional` and of `CellDecomposition` restricted to
families with finite fibres). -/
theorem uniformFiniteness_of_cellDecomposition_succ'
    (hCD : ∀ A : Set (Space (m + 1)), S.Definable (m + 1) A →
      (∀ x : Space m, (rfib A x).Finite) →
      ∃ D : Finset (Set (Space (m + 1))), IsCellPartitionAdapted S (m + 1) D A)
    {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A)
    (hfin : ∀ x : Space m, (rfib A x).Finite) :
    ∃ M : ℕ, ∀ x : Space m, (rfib A x).ncard ≤ M := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    refine ⟨(rfib A (fun i => i.elim0)).ncard, fun x => ?_⟩
    have hx : x = (fun i => i.elim0 : Space 0) := by funext i; exact i.elim0
    rw [hx]
  · obtain ⟨D, hcell, hdisj, hcov, hpart⟩ := hCD A hA hfin
    refine ⟨D.card, fun x => ?_⟩
    rw [ncard_rfib_eq]
    exact ncard_fiber_le_card_of_adapted S hm (fun y => (finite_rfib_iff A y).mp (hfin y))
      hcell hcov hpart x

/-! # Part 4 — the payoff: `CD_3` from `UF_2` and the refined base decomposition of `ℝ²` -/

/-! ## 1. `UF_1` in the interface, from the tree's `U1` -/

theorem rfib_one_eq_vfib {A : Set (Space 2)} (x : Space 1) : rfib A x = vfib A x := by
  have hx : x = fun _ : Fin 1 => x 0 := by funext i; rw [Subsingleton.elim i 0]
  rw [rfib, vfib, fibSet, hx]

/-- **`UF_1`** in the interface, from the tree's `U1` (`Section3/Core.lean:222`), which is
proved as `u1_target` (`UniformFiniteness.lean`) and `u1` (`WindowLocus.lean`). -/
theorem hasUniformFiniteness_one_of_vfibBound
    (h : ∀ A : Set (Space 2), S.Definable 2 A → (∀ x : Space 1, (vfib A x).Finite) →
      ∃ M : ℕ, ∀ x : Space 1, (vfib A x).ncard ≤ M) : HasUniformFiniteness S 1 := by
  intro A hA hfin
  obtain ⟨M, hM⟩ := h A hA
    (fun x => by rw [← rfib_one_eq_vfib]; exact (finite_rfib_iff A x).mpr (hfin x))
  exact ⟨M, fun x => by rw [← ncard_rfib_eq, rfib_one_eq_vfib]; exact hM x⟩

/-! ## 2. `CD_2` from `UF_1`, unconditionally — the sanity check at `m = 1` -/

/-- **`CD_2`** for finite vertical fibres, as an instance of the general step `m = 1`.

This is `Planar.theorem36_two_of_fibre_bound` re-derived through
`cellDecomposition_succ_of_fibreBound` with `RefinedBase 1` supplied unconditionally by
`refinedBase_one`.  It certifies that the general step specialises correctly. -/
theorem theorem36_two_of_fibreBound' {A : Set (Space 2)} (hA : S.Definable 2 A)
    (hfin : ∀ x : Space 1, (fiber (m := 1) (n := 1) A x).Finite) {M : ℕ}
    (hM : ∀ x : Space 1, (fiber (m := 1) (n := 1) A x).ncard ≤ M) :
    ∃ D : Finset (Set (Space 2)), IsCellPartitionAdapted S 2 D A :=
  cellDecomposition_succ_of_fibreBound (S := S) (m := 1) refinedBase_one hA
    (fun x => (finite_rfib_iff A x).mpr (hfin x))
    (fun x => by rw [ncard_rfib_eq]; exact hM x)

/-! ## 3. `CD_3` from `UF_2` and the refined base decomposition of `ℝ²` -/

/-- **`CD_3` from `UF_2` and `RefinedBase 2`.**

For a definable `A ⊆ ℝ³` with finite vertical fibres, uniform finiteness of definable families
over the two-dimensional base (`UF_2`) and the refined base decomposition of `ℝ²` (a cell
partition adapted to a finite family of definable sets, on whose cells a finite family of
definable functions is continuous — `CD_2` in its family-adapted form plus `PC_2`) give an adapted
cell partition of `ℝ³`.

This is the `m = 3` instance of Theorem 3.6 in our interface: the exact input of
lean-OMIN's `cellDecomposition_step_with_invariant` at `m = 2`
(`PlaneDecomposition.lean:269`), with `RefinedBase 2` playing the role of its `refineBase`
argument.  No cylindrical cell structure and no cell chart is used anywhere: the layer
descriptions `HasLayerDescr` are chart-free, and the substitution of `Param.lean`'s
`(0,1)^d`-parametrisation for the reference's `homeomorph : carrier ≃ₜ Rn shape.dim` is therefore
not needed. -/
theorem cellDecomposition_three_of_uniformFiniteness (hUF : HasUniformFiniteness S 2)
    (hbase : RefinedBase S 2) {A : Set (Space 3)} (hA : S.Definable 3 A)
    (hfin : ∀ x : Space 2, (fiber (m := 2) (n := 1) A x).Finite) :
    ∃ D : Finset (Set (Space 3)), IsCellPartitionAdapted S 3 D A :=
  cellDecomposition_succ_of_uniformFiniteness (S := S) (m := 2) hbase hUF hA
    (fun x => (finite_rfib_iff A x).mpr (hfin x))

/-- **`CD_3` from `UF_2` and `RefinedBase 2`, with the bound given explicitly.** -/
theorem theorem36_three_of_fibreBound (hbase : RefinedBase S 2) {A : Set (Space 3)}
    (hA : S.Definable 3 A) (hfin : ∀ x : Space 2, (rfib A x).Finite) {M : ℕ}
    (hM : ∀ x : Space 2, (rfib A x).ncard ≤ M) :
    ∃ D : Finset (Set (Space 3)), IsCellPartitionAdapted S 3 D A :=
  cellDecomposition_succ_of_fibreBound (S := S) (m := 2) hbase hA hfin hM

/-! ## 4. The converse: `CD_3` gives `UF_2` -/

/-- **`UF_2` from `CD_3`** — the reverse direction at the `m = 2` step. -/
theorem uniformFiniteness_two_of_cellDecomposition_three
    (hCD : ∀ A : Set (Space 3), S.Definable 3 A →
      (∀ x : Space 2, (fiber (m := 2) (n := 1) A x).Finite) →
      ∃ D : Finset (Set (Space 3)), IsCellPartitionAdapted S 3 D A) :
    ∀ {A : Set (Space 3)}, S.Definable 3 A → (∀ x : Space 2, (fiber (m := 2) (n := 1) A x).Finite) →
      ∃ M : ℕ, ∀ x : Space 2, (fiber (m := 2) (n := 1) A x).ncard ≤ M := by
  intro A hA hfin
  obtain ⟨D, hcell, hdisj, hcov, hpart⟩ := hCD A hA hfin
  refine ⟨D.card, fun x => ?_⟩
  exact ncard_fiber_le_card_of_adapted S (by omega : 0 < 2) hfin hcell hcov hpart x

/-- **The equivalence at the `m = 3` step.**  With the refined base decomposition of `ℝ²` fixed,
`CD_3` for definable sets with finite vertical fibres is equivalent to `UF_2`.  So the two
remaining inputs of Theorem 3.6 at `m = 3` are exactly `UF_2` and `RefinedBase 2`, and neither is
a consequence of the other through the induction step alone. -/
theorem cellDecomposition_three_iff_uniformFiniteness (hbase : RefinedBase S 2) :
    (∀ A : Set (Space 3), S.Definable 3 A → (∀ x : Space 2, (fiber (m := 2) (n := 1) A x).Finite) →
        ∃ D : Finset (Set (Space 3)), IsCellPartitionAdapted S 3 D A) ↔
      (∀ {A : Set (Space 3)}, S.Definable 3 A → (∀ x : Space 2, (fiber (m := 2) (n := 1) A x).Finite) →
        ∃ M : ℕ, ∀ x : Space 2, (fiber (m := 2) (n := 1) A x).ncard ≤ M) := by
  constructor
  · intro hCD A hA hfin
    exact uniformFiniteness_two_of_cellDecomposition_three (S := S) hCD hA hfin
  · intro hUF A hA hfin
    exact cellDecomposition_three_of_uniformFiniteness (S := S) hUF hbase hA hfin

/-! ## 5. `RefinedBase 2` from `CD_2` in family-adapted form and `PC_2` -/

/-- **The exact remaining goal at `m = 2`.**  `RefinedBase 2` — the refined base decomposition of
`ℝ²` — follows from family-adapted cell decomposition in `ℝ²` together with piecewise continuity
at `2`.  This is `refinedBase_of_cdFam_pc` instantiated, and it names the precise pair of inputs
the `m = 3` step consumes. -/
theorem refinedBase_two_of_cdFam_pc (hfam : CellDecompositionFam S 2)
    (hpc : PiecewiseContinuity S 2) : RefinedBase S 2 :=
  refinedBase_of_cdFam_pc hfam hpc

/-! # Part 6 — `CD_3` for *every* definable `A ⊆ ℝ³`: the boundary-family route

Part 3 assumed the vertical fibres of `A` are finite, which is the scope of the tree's `CD_2`
(`theorem36_two_unconditional`).  For an arbitrary definable `A` the layer description must be
built from the **boundary** of each fibre instead: the levels enumerate `bd (A_x)` (finite by
one-dimensional o-minimality, and uniformly bounded by `UF_m`), the graph pieces are decided by
adapting the base to the membership sets, and the *gap* pieces need no adaptation at all: an open
interval of the fibre that avoids `bd (A_x)` lies inside `A_x` or inside its complement
(`subset_or_disjoint_of_ordConnected`).

This is lean-OMIN's `fiberFrontier` mechanism, and it is chart-free for the same reason as Part 3.
-/

/-! ## 1. The boundary family -/

/-- The real fibre of the boundary family is the order-theoretic boundary of the real fibre. -/
theorem rfib_bdFam {m : ℕ} (A : Set (Space (m + 1))) (x : Space m) :
    rfib (bdFam A) x = bdSet (rfib A x) := by
  ext t
  simp only [rfib, bdFam, fibreReal, Set.mem_ofPred_eq, init_snocPt, lastCoord_snocPt]

/-- **The boundary family has finite fibres**, by one-dimensional o-minimality
(`bdSet_encard_le_of_definable`). -/
theorem finite_rfib_bdFam {m : ℕ} {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A)
    (x : Space m) : (rfib (bdFam A) x).Finite := by
  have hT : S.Definable 1 {t : Space 1 | t 0 ∈ rfib A x} := definable_rfib hA x
  obtain ⟨h, hle⟩ := bdSet_encard_le_of_definable S hT
  have hT' : {t : ℝ | (fun _ : Fin 1 => t) ∈ {t : Space 1 | t 0 ∈ rfib A x}} = rfib A x := by
    simp
  rw [hT'] at hle
  rw [rfib_bdFam]
  exact Set.finite_of_encard_le_coe hle

/-- The boundary family is definable (`Section3/Boundary.lean`, `definable_bdFam`). -/
theorem definable_bdFam' {m : ℕ} {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A) :
    S.Definable (m + 1) (bdFam A) := definable_bdFam S hA

/-- A gap between consecutive levels avoids the boundary of the fibre. -/
theorem ordConnected_gapSetBC {k : ℕ} (a : Fin k → ℝ) (i : Fin (k + 1)) :
    (gapSetBC a i).OrdConnected := by
  have h : gapSetBC a i =
      ((↑) : ℝ → EReal) ⁻¹' Set.Ioo (decompEndLeft a i) (decompEndRight a i) := rfl
  rw [h]
  exact ordConnected_Ioo.preimage_mono EReal.coe_strictMono.monotone

/-- The set of parameters over which the `j`-th level of the `K`-point enumeration *of `F`*
belongs to `A`.  The level functions come from `F` (in the application, the boundary family),
the membership test from `A`. -/
def membSetOf {m : ℕ} {F : Set (Space (m + 1))} (hF : S.Definable (m + 1) F)
    (A : Set (Space (m + 1))) (K M : ℕ) (j : Fin M) : Set (Space m) :=
  {x | snocPt x (levelAny (S := S) hF K M j x) ∈ A}

theorem definable_membSetOf {m : ℕ} {F : Set (Space (m + 1))} (hF : S.Definable (m + 1) F)
    {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A) (K M : ℕ) (j : Fin M) :
    S.Definable m (membSetOf (S := S) hF A K M j) := by
  classical
  have hG := definable_levelGraph (S := S) hF K M j
  have hAZ : S.Definable (m + 1) (A ∩ {p : Space (m + 1) |
      lastCoord p = levelAny (S := S) hF K M j (init p)}) :=
    lemma_3_1_i_proof S hA hG
  have hproj := definable_projLast S 1 hAZ
  have hset : {x : Space m | ∃ z : Space 1, pair x z ∈
        (A ∩ {p : Space (m + 1) | lastCoord p = levelAny (S := S) hF K M j (init p)})}
      = membSetOf (S := S) hF A K M j := by
    ext x
    constructor
    · rintro ⟨z, hzA, hzG⟩
      have hzG' : lastCoord (pair x z) = levelAny (S := S) hF K M j (init (pair x z)) := hzG
      rw [lastCoord_pair_one, init_pair_one] at hzG'
      have hmem : snocPt x (z 0) ∈ A := by
        rw [← pair_space_one_snoc]
        exact hzA
      show snocPt x (levelAny (S := S) hF K M j x) ∈ A
      rw [← hzG']
      exact hmem
    · intro hx
      refine ⟨fun _ : Fin 1 => levelAny (S := S) hF K M j x, ?_, ?_⟩
      · show pair x (fun _ : Fin 1 => levelAny (S := S) hF K M j x) ∈ A
        rw [pair_space_one_snoc]
        exact hx
      · simp only [Set.mem_ofPred_eq]
        rw [lastCoord_pair_one, init_pair_one]
  rw [hset] at hproj
  exact hproj

/-! ## 2. The base family of the boundary extraction -/

def bdSetFamily {m : ℕ} (A : Set (Space (m + 1))) (hA : S.Definable (m + 1) A) (M : ℕ)
    (F : Set (Space (m + 1))) (hF : S.Definable (m + 1) F) : Finset (Set (Space m)) := by
  classical
  exact (Finset.univ : Finset (Fin (M + 1) ⊕ (Fin (M + 1) × Fin M))).image
    (fun s => match s with
      | Sum.inl k => countLt_gen F ((k : ℕ) + 1)
      | Sum.inr p => membSetOf (S := S) hF A ((p.1 : ℕ)) M p.2)

def bdFunFamily {m : ℕ} (F : Set (Space (m + 1))) (hF : S.Definable (m + 1) F) (M : ℕ) :
    Finset (Space m → ℝ) := by
  classical
  exact (Finset.univ : Finset (Fin (M + 1) × Fin M)).image
    (fun p => levelAny (S := S) hF ((p.1 : ℕ)) M p.2)

theorem countLt_mem_bdSetFamily {m : ℕ} {A F : Set (Space (m + 1))}
    {hA : S.Definable (m + 1) A} {hF : S.Definable (m + 1) F} {M : ℕ} {k : ℕ} (hk : k ≤ M) :
    countLt_gen F (k + 1) ∈ bdSetFamily (S := S) A hA M F hF := by
  classical
  rw [bdSetFamily]
  exact Finset.mem_image.mpr
    ⟨Sum.inl (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (M + 1)), Finset.mem_univ _, rfl⟩

theorem membSetOf_mem_bdSetFamily {m : ℕ} {A F : Set (Space (m + 1))}
    {hA : S.Definable (m + 1) A} {hF : S.Definable (m + 1) F} {M : ℕ} {K : ℕ} (hK : K ≤ M)
    (j : Fin M) :
    membSetOf (S := S) hF A K M j ∈ bdSetFamily (S := S) A hA M F hF := by
  classical
  rw [bdSetFamily]
  exact Finset.mem_image.mpr
    ⟨Sum.inr ((⟨K, Nat.lt_succ_of_le hK⟩ : Fin (M + 1)), j), Finset.mem_univ _, rfl⟩

theorem definable_bdSetFamily {m : ℕ} {A F : Set (Space (m + 1))}
    {hA : S.Definable (m + 1) A} {hF : S.Definable (m + 1) F} {M : ℕ} :
    ∀ B ∈ bdSetFamily (S := S) A hA M F hF, S.Definable m B := by
  classical
  intro B hB
  rw [bdSetFamily] at hB
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hB
  rcases s with k | p
  · exact definable_countLt_gen hF ((k : ℕ) + 1)
  · exact definable_membSetOf (S := S) hF hA ((p.1 : ℕ)) M p.2

theorem definable_bdFunFamily {m : ℕ} {F : Set (Space (m + 1))}
    {hF : S.Definable (m + 1) F} {M : ℕ} :
    ∀ f ∈ bdFunFamily (S := S) F hF M, S.Definable (m + 1) (graphOn f) := by
  classical
  intro f hf
  rw [bdFunFamily] at hf
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hf
  have h := definable_levelGraph (S := S) hF ((p.1 : ℕ)) M p.2
  have hset : graphOn (levelAny (S := S) hF ((p.1 : ℕ)) M p.2)
      = {q : Space (m + 1) | lastCoord q = levelAny (S := S) hF ((p.1 : ℕ)) M p.2 (init q)} := by
    ext q
    simp only [graphOn, Set.mem_ofPred_eq]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  rw [hset]
  exact h

/-! ## 3. Scalar comparisons against a definable map -/

/-- The graph of a scalar coordinate of a definable map, as an **inequality**. -/
theorem definable_scalarLt {m M : ℕ} {zeta : Space m → Space M}
    (hz : S.IsDefinableMap zeta) (j : Fin M) :
    S.Definable (m + 1) {p : Space (m + 1) | zeta (init p) j < lastCoord p} := by
  classical
  have h1 : S.Definable ((m + 1) + M)
      {q : Space ((m + 1) + M) | coordMap (insLast m M) q ∈ graphOf zeta} :=
    definable_coordMap_preimage S (insLast m M) hz
  have h2 : S.Definable ((m + 1) + M)
      {q : Space ((m + 1) + M) | q (Fin.natAdd (m + 1) j) < lastCoord (fst q)} := by
    have h := def_coord_lt S (Fin.natAdd (m + 1) j) (Fin.castAdd M (Fin.last m))
    have hset : {q : Space ((m + 1) + M) | q (Fin.natAdd (m + 1) j) < lastCoord (fst q)}
        = {q : Space ((m + 1) + M) |
            q (Fin.natAdd (m + 1) j) < q (Fin.castAdd M (Fin.last m))} := by
      ext q
      simp only [Set.mem_ofPred_eq, lastCoord, fst]
    rw [hset]
    exact h
  have hW : S.Definable ((m + 1) + M)
      {q : Space ((m + 1) + M) | coordMap (insLast m M) q ∈ graphOf zeta ∧
        q (Fin.natAdd (m + 1) j) < lastCoord (fst q)} :=
    lemma_3_1_i_proof S h1 h2
  have hproj := definable_projLast S M hW
  have hkey : ∀ (x : Space (m + 1)) (z : Space M),
      (pair x z ∈ {q : Space ((m + 1) + M) | coordMap (insLast m M) q ∈ graphOf zeta ∧
        q (Fin.natAdd (m + 1) j) < lastCoord (fst q)})
        ↔ (zeta (init x) = z ∧ z j < lastCoord x) := by
    intro x z
    have hstep : pair x z (Fin.natAdd (m + 1) j) = z j := by
      show Fin.append x z (Fin.natAdd (m + 1) j) = z j
      exact Fin.append_right x z j
    simp only [Set.mem_ofPred_eq, coordMap_insLast, graphOf, fst_pair, snd_pair, hstep]
  have hset : {x : Space (m + 1) | ∃ z : Space M, pair x z ∈
        {q : Space ((m + 1) + M) | coordMap (insLast m M) q ∈ graphOf zeta ∧
          q (Fin.natAdd (m + 1) j) < lastCoord (fst q)}}
      = {p : Space (m + 1) | zeta (init p) j < lastCoord p} := by
    ext p
    constructor
    · rintro ⟨z, hz'⟩
      obtain ⟨h1', h2'⟩ := (hkey p z).mp hz'
      rw [← h1'] at h2'
      exact h2'
    · intro hp
      exact ⟨zeta (init p), (hkey p _).mpr ⟨rfl, hp⟩⟩
  rw [hset] at hproj
  exact hproj

/-- The graph of a scalar coordinate of a definable map, as the opposite inequality. -/
theorem definable_scalarGt {m M : ℕ} {zeta : Space m → Space M}
    (hz : S.IsDefinableMap zeta) (j : Fin M) :
    S.Definable (m + 1) {p : Space (m + 1) | lastCoord p < zeta (init p) j} := by
  classical
  have h1 : S.Definable ((m + 1) + M)
      {q : Space ((m + 1) + M) | coordMap (insLast m M) q ∈ graphOf zeta} :=
    definable_coordMap_preimage S (insLast m M) hz
  have h2 : S.Definable ((m + 1) + M)
      {q : Space ((m + 1) + M) | lastCoord (fst q) < q (Fin.natAdd (m + 1) j)} := by
    have h := def_coord_lt S (Fin.castAdd M (Fin.last m)) (Fin.natAdd (m + 1) j)
    have hset : {q : Space ((m + 1) + M) | lastCoord (fst q) < q (Fin.natAdd (m + 1) j)}
        = {q : Space ((m + 1) + M) |
            q (Fin.castAdd M (Fin.last m)) < q (Fin.natAdd (m + 1) j)} := by
      ext q
      simp only [Set.mem_ofPred_eq, lastCoord, fst]
    rw [hset]
    exact h
  have hW : S.Definable ((m + 1) + M)
      {q : Space ((m + 1) + M) | coordMap (insLast m M) q ∈ graphOf zeta ∧
        lastCoord (fst q) < q (Fin.natAdd (m + 1) j)} :=
    lemma_3_1_i_proof S h1 h2
  have hproj := definable_projLast S M hW
  have hkey : ∀ (x : Space (m + 1)) (z : Space M),
      (pair x z ∈ {q : Space ((m + 1) + M) | coordMap (insLast m M) q ∈ graphOf zeta ∧
        lastCoord (fst q) < q (Fin.natAdd (m + 1) j)})
        ↔ (zeta (init x) = z ∧ lastCoord x < z j) := by
    intro x z
    have hstep : pair x z (Fin.natAdd (m + 1) j) = z j := by
      show Fin.append x z (Fin.natAdd (m + 1) j) = z j
      exact Fin.append_right x z j
    simp only [Set.mem_ofPred_eq, coordMap_insLast, graphOf, fst_pair, snd_pair, hstep]
  have hset : {x : Space (m + 1) | ∃ z : Space M, pair x z ∈
        {q : Space ((m + 1) + M) | coordMap (insLast m M) q ∈ graphOf zeta ∧
          lastCoord (fst q) < q (Fin.natAdd (m + 1) j)}}
      = {p : Space (m + 1) | lastCoord p < zeta (init p) j} := by
    ext p
    constructor
    · rintro ⟨z, hz'⟩
      obtain ⟨h1', h2'⟩ := (hkey p z).mp hz'
      rw [← h1'] at h2'
      exact h2'
    · intro hp
      exact ⟨zeta (init p), (hkey p _).mpr ⟨rfl, hp⟩⟩
  rw [hset] at hproj
  exact hproj

/-- **The gap of a strictly increasing `k`-tuple is the interval between consecutive values**,
in the form used to state the gap loci. -/
theorem mem_gapSetBC_iff_lt {k : ℕ} {a : Fin k → ℝ} (ha : StrictMono a) {jj : Fin (k + 1)}
    {u : ℝ} :
    u ∈ gapSetBC a jj ↔ (∀ i : Fin k, (i : ℕ) < (jj : ℕ) → a i < u) ∧
      (∀ i : Fin k, (jj : ℕ) ≤ (i : ℕ) → u < a i) := by
  rw [mem_gapSet_iff ha]
  constructor
  · rintro ⟨hnotin, hiff⟩
    exact ⟨fun i hi => (hiff i).mpr hi, fun i hi => by
      have hlt : ¬ (a i < u) := fun hcon => absurd ((hiff i).mp hcon) (by omega)
      rcases lt_or_eq_of_le (not_lt.mp hlt) with h | h
      · exact h
      · exact absurd ⟨i, h.symm⟩ hnotin⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun i => ⟨fun hi => ?_, fun hi => h1 i hi⟩⟩
    · rintro ⟨i, hi⟩
      rcases lt_or_ge (i : ℕ) (jj : ℕ) with h | h
      · have := h1 i h
        rw [hi] at this
        exact lt_irrefl _ this
      · have := h2 i h
        rw [hi] at this
        exact lt_irrefl _ this
    · by_contra hcon
      push Not at hcon
      have := h2 i (by omega)
      linarith

/-- The gap predicate, written without `EReal`: `u` lies between the `(j-1)`-st and the `j`-th
of the `K` values (with `±∞` at the ends).  Compared with `gapSetBC`, it is unconditional:
`mem_gapSetBC_iff_gapPred` identifies the two for every `a`, not only for strictly increasing
ones. -/
def gapPred {K : ℕ} (a : Fin K → ℝ) (j : Fin (K + 1)) (u : ℝ) : Prop :=
  (if h : (j : ℕ) = 0 then True else a ⟨(j : ℕ) - 1, by omega⟩ < u) ∧
    (if h : (j : ℕ) < K then u < a ⟨(j : ℕ), h⟩ else True)

theorem gapPred_zero_lt {K : ℕ} {a : Fin K → ℝ} {j : Fin (K + 1)} (h0 : (j : ℕ) = 0)
    (hk : (j : ℕ) < K) {u : ℝ} : gapPred a j u ↔ u < a ⟨(j : ℕ), hk⟩ := by
  unfold gapPred
  rw [dite_eq_left h0, dite_eq_left hk]
  exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

theorem gapPred_zero_ge {K : ℕ} {a : Fin K → ℝ} {j : Fin (K + 1)} (h0 : (j : ℕ) = 0)
    (hk : ¬ (j : ℕ) < K) {u : ℝ} : gapPred a j u ↔ True := by
  unfold gapPred
  rw [dite_eq_left h0, dite_eq_right hk]
  simp

theorem gapPred_pos_lt {K : ℕ} {a : Fin K → ℝ} {j : Fin (K + 1)} (h0 : ¬ (j : ℕ) = 0)
    (hk : (j : ℕ) < K) {u : ℝ} :
    gapPred a j u ↔
      (a ⟨(j : ℕ) - 1, by omega⟩ < u ∧ u < a ⟨(j : ℕ), hk⟩) := by
  unfold gapPred
  rw [dite_eq_right h0, dite_eq_left hk]

theorem gapPred_pos_ge {K : ℕ} {a : Fin K → ℝ} {j : Fin (K + 1)} (h0 : ¬ (j : ℕ) = 0)
    (hk : ¬ (j : ℕ) < K) {u : ℝ} : gapPred a j u ↔ a ⟨(j : ℕ) - 1, by omega⟩ < u := by
  unfold gapPred
  rw [dite_eq_right h0, dite_eq_right hk]
  exact ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

theorem mem_gapSetBC_iff_gapPred {K : ℕ} {a : Fin K → ℝ} {j : Fin (K + 1)} {u : ℝ} :
    u ∈ gapSetBC a j ↔ gapPred a j u := by
  by_cases h0 : (j : ℕ) = 0
  · by_cases hk : (j : ℕ) < K
    · rw [gapPred_zero_lt h0 hk]
      unfold gapSetBC
      rw [decompEndLeft_eq_bot h0, decompEndRight_eq_coe hk]
      simp only [Set.mem_ofPred_eq, EReal.bot_lt_coe, true_and, EReal.coe_lt_coe_iff]
    · have hk' : (j : ℕ) = K := by have := j.isLt; omega
      rw [gapPred_zero_ge h0 hk]
      unfold gapSetBC
      rw [decompEndLeft_eq_bot h0, decompEndRight_eq_top hk']
      simp only [Set.mem_ofPred_eq, EReal.bot_lt_coe, EReal.coe_lt_top, and_true]
  · by_cases hk : (j : ℕ) < K
    · rw [gapPred_pos_lt h0 hk]
      unfold gapSetBC
      rw [decompEndLeft_eq_coe (m := (j : ℕ) - 1) (by omega), decompEndRight_eq_coe hk]
      simp only [Set.mem_ofPred_eq, EReal.coe_lt_coe_iff]
    · have hk' : (j : ℕ) = K := by have := j.isLt; omega
      rw [gapPred_pos_ge h0 hk]
      unfold gapSetBC
      rw [decompEndLeft_eq_coe (m := (j : ℕ) - 1) (by omega), decompEndRight_eq_top hk']
      simp only [Set.mem_ofPred_eq, EReal.coe_lt_top, and_true, EReal.coe_lt_coe_iff]

/-- The set of parameters over which the `j`-th gap of the `K`-point level family lies inside
`A'` — the lean-OMIN `gapFamily`/`htest` locus.  Adaptedness of the base partition to this set is
what makes a *gap piece* uniformly inside `A'` or uniformly disjoint from it; without it the
classification may genuinely jump (e.g. `A_x = (a₀,a₁)` for `x < 0` and `A_x = {a₀,a₁}` for
`x ≥ 0` have the same boundary `{a₀,a₁}` but the middle gap is inside for `x < 0` and outside
for `x ≥ 0`). -/
def gapInSet {m : ℕ} {F : Set (Space (m + 1))} (hF : S.Definable (m + 1) F)
    (A' : Set (Space (m + 1))) (K M : ℕ) (hKM : K ≤ M) (j : Fin (K + 1)) : Set (Space m) :=
  {x | ∀ u : ℝ,
    gapPred (fun i : Fin K => levelAny (S := S) hF K M ⟨(i : ℕ), lt_of_lt_of_le i.isLt hKM⟩ x)
      j u → snocPt x u ∈ A'}

theorem definable_gapInSet {m : ℕ} {F : Set (Space (m + 1))} {hF : S.Definable (m + 1) F}
    {A' : Set (Space (m + 1))} (hA' : S.Definable (m + 1) A') {K M : ℕ} (hKM : K ≤ M)
    (j : Fin (K + 1)) : S.Definable m (gapInSet (S := S) hF A' K M hKM j) := by
  classical
  -- the level functions agree with the coordinates of the enumeration map
  have hlev : ∀ (i : Fin K) (x : Space m),
      levelAny (S := S) hF K M ⟨(i : ℕ), lt_of_lt_of_le i.isLt hKM⟩ x
        = enumFun_gen (S := S) hF K x i := by
    intro i x
    rw [levelAny_of_lt]
    rfl
  -- the inequality sets
  have hL : ∀ i : Fin K, S.Definable (m + 1)
      {p : Space (m + 1) | enumFun_gen (S := S) hF K (init p) i < lastCoord p} :=
    fun i => definable_scalarLt (S := S) (enumFun_gen_definable (S := S) hF K) i
  have hR : ∀ i : Fin K, S.Definable (m + 1)
      {p : Space (m + 1) | lastCoord p < enumFun_gen (S := S) hF K (init p) i} :=
    fun i => definable_scalarGt (S := S) (enumFun_gen_definable (S := S) hF K) i
  -- the gap piece of the matrix, as a definable subset of `ℝ^{m+1}`
  have hgap : S.Definable (m + 1)
      {p : Space (m + 1) | gapPred (fun i : Fin K => levelAny (S := S) hF K M
        ⟨(i : ℕ), lt_of_lt_of_le i.isLt hKM⟩ (init p)) j (lastCoord p)} := by
    by_cases h0 : (j : ℕ) = 0
    · by_cases hk : (j : ℕ) < K
      · have hset : {p : Space (m + 1) | gapPred (fun i : Fin K => levelAny (S := S) hF K M
            ⟨(i : ℕ), lt_of_lt_of_le i.isLt hKM⟩ (init p)) j (lastCoord p)}
            = {p : Space (m + 1) | lastCoord p < enumFun_gen (S := S) hF K (init p)
              ⟨(j : ℕ), hk⟩} := by
          ext p
          simp only [Set.mem_ofPred_eq, gapPred_zero_lt h0 hk, hlev]
        rw [hset]
        exact hR ⟨(j : ℕ), hk⟩
      · have hset : {p : Space (m + 1) | gapPred (fun i : Fin K => levelAny (S := S) hF K M
            ⟨(i : ℕ), lt_of_lt_of_le i.isLt hKM⟩ (init p)) j (lastCoord p)} = univ := by
          ext p
          simp only [Set.mem_ofPred_eq, gapPred_zero_ge h0 hk, Set.mem_univ]
        rw [hset]
        exact definable_univ S (m + 1)
    · by_cases hk : (j : ℕ) < K
      · have hset : {p : Space (m + 1) | gapPred (fun i : Fin K => levelAny (S := S) hF K M
            ⟨(i : ℕ), lt_of_lt_of_le i.isLt hKM⟩ (init p)) j (lastCoord p)}
            = ({p : Space (m + 1) | enumFun_gen (S := S) hF K (init p)
                ⟨(j : ℕ) - 1, by omega⟩ < lastCoord p} ∩
              {p : Space (m + 1) | lastCoord p < enumFun_gen (S := S) hF K (init p)
                ⟨(j : ℕ), hk⟩}) := by
          ext p
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, gapPred_pos_lt h0 hk, hlev]
        rw [hset]
        exact lemma_3_1_i_proof S (hL ⟨(j : ℕ) - 1, by omega⟩) (hR ⟨(j : ℕ), hk⟩)
      · have hset : {p : Space (m + 1) | gapPred (fun i : Fin K => levelAny (S := S) hF K M
            ⟨(i : ℕ), lt_of_lt_of_le i.isLt hKM⟩ (init p)) j (lastCoord p)}
            = {p : Space (m + 1) | enumFun_gen (S := S) hF K (init p)
                ⟨(j : ℕ) - 1, by omega⟩ < lastCoord p} := by
          ext p
          simp only [Set.mem_ofPred_eq, gapPred_pos_ge h0 hk, hlev]
        rw [hset]
        exact hL ⟨(j : ℕ) - 1, by omega⟩
  -- the matrix of the `∀ u`
  have hB : S.Definable (m + 1)
      {p : Space (m + 1) | gapPred (fun i : Fin K => levelAny (S := S) hF K M
        ⟨(i : ℕ), lt_of_lt_of_le i.isLt hKM⟩ (init p)) j (lastCoord p) → p ∈ A'} := by
    have h := S.definable_union (m + 1) hA' (S.definable_compl (m + 1) hgap)
    have hset : {p : Space (m + 1) | gapPred (fun i : Fin K => levelAny (S := S) hF K M
        ⟨(i : ℕ), lt_of_lt_of_le i.isLt hKM⟩ (init p)) j (lastCoord p) → p ∈ A'}
        = A' ∪ {p : Space (m + 1) | gapPred (fun i : Fin K => levelAny (S := S) hF K M
          ⟨(i : ℕ), lt_of_lt_of_le i.isLt hKM⟩ (init p)) j (lastCoord p)}ᶜ := by
      ext p
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq]
      tauto
    rw [hset]
    exact h
  have hforall := definable_forallBlock (S := S) (j := 1) hB
  have hset2 : {x : Space m | ∀ z : Space 1, pair x z ∈
        {p : Space (m + 1) | gapPred (fun i : Fin K => levelAny (S := S) hF K M
          ⟨(i : ℕ), lt_of_lt_of_le i.isLt hKM⟩ (init p)) j (lastCoord p) → p ∈ A'}}
      = gapInSet (S := S) hF A' K M hKM j := by
    ext x
    simp only [gapInSet, Set.mem_ofPred_eq]
    constructor
    · intro h u hu
      have hz := h (fun _ : Fin 1 => u)
      have h1 : init (pair x (fun _ : Fin 1 => u)) = x := init_pair_one x _
      have h2 : lastCoord (pair x (fun _ : Fin 1 => u)) = u := by
        rw [lastCoord_pair_one]
      rw [h1, h2] at hz
      have hp : pair x (fun _ : Fin 1 => u) = snocPt x u := pair_space_one_snoc x _
      rw [← hp]
      exact hz hu
    · intro h z
      have h1 : init (pair x z) = x := init_pair_one x z
      have h2 : lastCoord (pair x z) = z 0 := lastCoord_pair_one x z
      have hrew : pair x z = snocPt x (z 0) := by rw [pair_space_one_snoc]
      rw [h1, h2, hrew]
      exact h (z 0)
  rw [hset2] at hforall
  exact hforall

/-- The finite family of base loci of the boundary extraction: the sublevel sets of the boundary
fibre cardinality, the membership loci of the graphs of the levels (in `A'`), and the gap loci. -/
def bdSetFamilyG {m : ℕ} (A A' F : Set (Space (m + 1))) (hA : S.Definable (m + 1) A)
    (hF : S.Definable (m + 1) F) (M : ℕ) : Finset (Set (Space m)) := by
  classical
  exact (Finset.univ : Finset (Fin (M + 1) ⊕ (Fin (M + 1) × Fin M) ⊕
      (Fin (M + 1) × Fin (M + 1)))).image
    (fun s => match s with
      | Sum.inl k => countLt_gen F ((k : ℕ) + 1)
      | Sum.inr (Sum.inl p) => membSetOf (S := S) hF A' ((p.1 : ℕ)) M p.2
      | Sum.inr (Sum.inr q) => if h : (q.2 : ℕ) < (q.1 : ℕ) + 1 then
          gapInSet (S := S) hF A' (q.1 : ℕ) M (Nat.le_of_lt_succ q.1.isLt) ⟨(q.2 : ℕ), h⟩
        else univ)

theorem countLt_mem_bdSetFamilyG {m : ℕ} {A A' F : Set (Space (m + 1))}
    {hA : S.Definable (m + 1) A} {hF : S.Definable (m + 1) F} {M : ℕ} {k : ℕ} (hk : k ≤ M) :
    countLt_gen F (k + 1) ∈ bdSetFamilyG (S := S) A A' F hA hF M := by
  classical
  rw [bdSetFamilyG]
  exact Finset.mem_image.mpr
    ⟨Sum.inl (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (M + 1)), Finset.mem_univ _, rfl⟩

theorem membSetOf_mem_bdSetFamilyG {m : ℕ} {A A' F : Set (Space (m + 1))}
    {hA : S.Definable (m + 1) A} {hF : S.Definable (m + 1) F} {M : ℕ} {K : ℕ} (hK : K ≤ M)
    (j : Fin M) :
    membSetOf (S := S) hF A' K M j ∈ bdSetFamilyG (S := S) A A' F hA hF M := by
  classical
  rw [bdSetFamilyG]
  exact Finset.mem_image.mpr
    ⟨Sum.inr (Sum.inl ((⟨K, Nat.lt_succ_of_le hK⟩ : Fin (M + 1)), j)), Finset.mem_univ _, rfl⟩

theorem gapInSet_mem_bdSetFamilyG {m : ℕ} {A A' F : Set (Space (m + 1))}
    {hA : S.Definable (m + 1) A} {hF : S.Definable (m + 1) F} {M K : ℕ} (hK : K ≤ M)
    (j : Fin (K + 1)) :
    gapInSet (S := S) hF A' K M hK j ∈ bdSetFamilyG (S := S) A A' F hA hF M := by
  classical
  rw [bdSetFamilyG]
  refine Finset.mem_image.mpr
    ⟨Sum.inr (Sum.inr ((⟨K, Nat.lt_succ_of_le hK⟩ : Fin (M + 1)),
      (⟨(j : ℕ), by omega⟩ : Fin (M + 1)))), Finset.mem_univ _, ?_⟩
  simp only [Fin.val_mk]
  rw [dite_eq_left (show (j : ℕ) < K + 1 from j.isLt)]

theorem definable_bdSetFamilyG {m : ℕ} {A A' F : Set (Space (m + 1))}
    {hA : S.Definable (m + 1) A} {hF : S.Definable (m + 1) F} {hA' : S.Definable (m + 1) A'}
    {M : ℕ} : ∀ B ∈ bdSetFamilyG (S := S) A A' F hA hF M, S.Definable m B := by
  classical
  intro B hB
  rw [bdSetFamilyG] at hB
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hB
  rcases s with k | p
  · exact definable_countLt_gen hF ((k : ℕ) + 1)
  rcases p with p | q
  · exact definable_membSetOf (S := S) hF hA' ((p.1 : ℕ)) M p.2
  · dsimp only
    by_cases h : (q.2 : ℕ) < (q.1 : ℕ) + 1
    · rw [dite_eq_left h]
      exact definable_gapInSet (S := S) hA' (Nat.le_of_lt_succ q.1.isLt) ⟨(q.2 : ℕ), h⟩
    · rw [dite_eq_right h]
      exact definable_univ S m

/-- **The extraction for an arbitrary definable `A`.**

Over a definable base cell `C`, with `A'` the part of `A` over `C` (so the fibres agree), the
refined base decomposition produces a refinement of `C` into finitely many cells each carrying a
layer description of `A'`, whose levels enumerate the **boundary** of each fibre of `A`. -/
theorem exists_layerDescr_refinement_bd (hbase : RefinedBase S m)
    {A A' : Set (Space (m + 1))} (hA : S.Definable (m + 1) A) (hA' : S.Definable (m + 1) A')
    (hA'sub : A' ⊆ A) {M : ℕ} (hM : ∀ x : Space m, (rfib (bdFam A) x).ncard ≤ M)
    {C : Set (Space m)} (hC : S.Definable m C)
    (hfib : ∀ x ∈ C, rfib A' x = rfib A x) :
    ∃ Dc : Finset (Set (Space m)),
      (∀ C' ∈ Dc, ∃ d', IsCell S m C' d') ∧
        (∀ C' ∈ Dc, ∀ C'' ∈ Dc, C' ≠ C'' → Disjoint C' C'') ∧
          (∀ C' ∈ Dc, C' ⊆ C) ∧
            (∀ x ∈ C, ∃ C' ∈ Dc, x ∈ C') ∧
              (∀ C' ∈ Dc, HasLayerDescr S C' A') := by
  classical
  obtain ⟨D, hD, hDpart, hDcont⟩ :=
    hbase (bdSetFamilyG (S := S) A A' (bdFam A) hA (definable_bdFam S hA) M)
      (bdFunFamily (S := S) (bdFam A) (definable_bdFam S hA) M) C
      (definable_bdSetFamilyG (S := S) (hA' := hA')) (definable_bdFunFamily (S := S)) hC
  refine ⟨D.filter (fun C' => C' ⊆ C), ?_, ?_, ?_, ?_, ?_⟩
  · intro C' hC'
    exact hD.1 C' (Finset.mem_filter.mp hC').1
  · intro C' hC' C'' hC'' hne
    exact hD.2.1 C' (Finset.mem_filter.mp hC').1 C'' (Finset.mem_filter.mp hC'').1 hne
  · intro C' hC'
    exact (Finset.mem_filter.mp hC').2
  · intro x hx
    obtain ⟨C', hC'D, hxC'⟩ := hD.2.2.1 x
    have hsub : C' ⊆ C := by
      rcases hD.2.2.2 C' hC'D with h | h
      · exact h
      · exact absurd hx (Set.disjoint_left.mp h hxC')
    exact ⟨C', Finset.mem_filter.mpr ⟨hC'D, hsub⟩, hxC'⟩
  · intro C' hC'
    obtain ⟨hC'D, hC'sub⟩ := Finset.mem_filter.mp hC'
    obtain ⟨d', hd'⟩ := hD.1 C' hC'D
    have hC'def : S.Definable m C' := IsCell.definable S hd'
    have hEx : ∃ k : ℕ, k ≤ M ∧ C' ⊆ countLt_gen (bdFam A) (k + 1) :=
      ⟨M, le_rfl,
        by rw [countLt_top (fun x => finite_rfib_bdFam hA x) hM]; exact Set.subset_univ C'⟩
    have hkM : fibCount_gen (bdFam A) M C' ≤ M := (fibCount_spec_gen hEx).1
    have hcount : C' ⊆ countEq_gen (bdFam A) (fibCount_gen (bdFam A) M C') :=
      subset_countEq_fibCount hEx (fun k => hDpart (countLt_gen (bdFam A) ((k : ℕ) + 1))
        (countLt_mem_bdSetFamilyG (S := S) (hA := hA) (hF := definable_bdFam S hA)
          (Nat.le_of_lt_succ k.isLt)) C' hC'D)
    have hncard : ∀ x ∈ C', (rfib (bdFam A) x).ncard = fibCount_gen (bdFam A) M C' := fun x hx =>
      (countEq_iff_gen (finite_rfib_bdFam hA x) (fibCount_gen (bdFam A) M C')).mp (hcount hx)
    have hstrict : ∀ x ∈ C', StrictMono fun i : Fin (fibCount_gen (bdFam A) M C') =>
        cellLevel (S := S) (definable_bdFam S hA) hkM i x := by
      intro x hx
      have hspec := (enumFun_gen_spec (S := S) (definable_bdFam S hA)
        (fibCount_gen (bdFam A) M C') (finite_rfib_bdFam hA x) (hncard x hx)).1
      intro i j' hij
      show cellLevel (S := S) (definable_bdFam S hA) hkM i x
        < cellLevel (S := S) (definable_bdFam S hA) hkM j' x
      rw [cellLevel_eq, cellLevel_eq]
      exact hspec hij
    refine ⟨fibCount_gen (bdFam A) M C', cellLevel (S := S) (definable_bdFam S hA) hkM,
      ?_, ?_, hstrict, ?_⟩
    · intro i
      exact hDcont C' hC'D _
        (cellLevel_mem_baseFunFamily (S := S) (A := bdFam A) (hA := definable_bdFam S hA) hkM i)
    · intro i
      have hCy : S.Definable (m + 1) {p : Space (m + 1) | init p ∈ C'} :=
        definable_cylinder (S := S) hC'def
      have hG := definable_levelGraph (S := S) (definable_bdFam S hA) (fibCount_gen (bdFam A) M C') M
        ⟨(i : ℕ), lt_of_lt_of_le i.isLt hkM⟩
      have hset : cylGraph C' (cellLevel (S := S) (definable_bdFam S hA) hkM) i
          = ({p : Space (m + 1) | init p ∈ C'} ∩
              {p : Space (m + 1) | lastCoord p
                = levelAny (S := S) (definable_bdFam S hA) (fibCount_gen (bdFam A) M C') M
                  ⟨(i : ℕ), lt_of_lt_of_le i.isLt hkM⟩ (init p)}) := by
        ext p
        simp only [cylGraph, cellLevel, Set.mem_ofPred_eq, Set.mem_inter_iff]
      rw [hset]
      exact lemma_3_1_i_proof S hCy hG
    · -- every piece is inside `A'` or disjoint from it
      intro Q hQ
      rcases mem_cylPieces.mp hQ with ⟨i, rfl⟩ | ⟨j', rfl⟩
      · -- a graph piece: decided by adaptedness to the membership locus
        have hmem := hDpart (membSetOf (S := S) (definable_bdFam S hA) A'
            (fibCount_gen (bdFam A) M C') M ⟨(i : ℕ), lt_of_lt_of_le i.isLt hkM⟩)
          (membSetOf_mem_bdSetFamilyG (S := S) (hA := hA) (hF := definable_bdFam S hA)
            hkM ⟨(i : ℕ), lt_of_lt_of_le i.isLt hkM⟩) C' hC'D
        rcases hmem with hsub | hdis
        · refine Or.inl ?_
          rintro p ⟨hxC, hlast⟩
          have hxin := hsub hxC
          rw [membSetOf, Set.mem_ofPred_eq] at hxin
          have hlast' := hlast
          simp only [cellLevel] at hlast'
          rw [← hlast', snocPt_init_last] at hxin
          exact hxin
        · refine Or.inr (Set.disjoint_left.mpr ?_)
          rintro p ⟨hxC, hlast⟩ hpA
          refine Set.disjoint_left.mp hdis hxC ?_
          rw [membSetOf, Set.mem_ofPred_eq]
          have hlast' := hlast
          simp only [cellLevel] at hlast'
          rw [← hlast', snocPt_init_last]
          exact hpA
      · -- a gap piece: the per-parameter dichotomy plus adaptedness to the gap locus
        have hdich : ∀ x ∈ C', (∀ u : ℝ, u ∈ gapSetBC (fun i : Fin (fibCount_gen (bdFam A) M C') =>
              cellLevel (S := S) (definable_bdFam S hA) hkM i x) j' → snocPt x u ∈ A') ∨
            Disjoint (gapSetBC (fun i : Fin (fibCount_gen (bdFam A) M C') =>
              cellLevel (S := S) (definable_bdFam S hA) hkM i x) j') (rfib A' x) := by
          intro x hx
          have hspec := (enumFun_gen_spec (S := S) (definable_bdFam S hA)
            (fibCount_gen (bdFam A) M C') (finite_rfib_bdFam hA x) (hncard x hx)).2
          have hrange : Set.range (fun i : Fin (fibCount_gen (bdFam A) M C') =>
              cellLevel (S := S) (definable_bdFam S hA) hkM i x) = bdSet (rfib A x) := by
            have hfun : (fun i : Fin (fibCount_gen (bdFam A) M C') =>
                cellLevel (S := S) (definable_bdFam S hA) hkM i x)
                = enumFun_gen (S := S) (definable_bdFam S hA)
                  (fibCount_gen (bdFam A) M C') x := by
              funext i
              rw [cellLevel_eq]
            rw [hfun, hspec, rfib_bdFam]
          have hside : ∀ t ∈ gapSetBC (fun i : Fin (fibCount_gen (bdFam A) M C') =>
              cellLevel (S := S) (definable_bdFam S hA) hkM i x) j', t ∉ bdSet (rfib A' x) := by
            intro t ht hcon
            rw [hfib x (hC'sub hx)] at hcon
            obtain ⟨i, hi⟩ := (show t ∈ Set.range (fun i : Fin (fibCount_gen (bdFam A) M C') =>
                cellLevel (S := S) (definable_bdFam S hA) hkM i x) from by rwa [hrange])
            rw [← hi] at ht
            exact gapSet_avoid_range (hstrict x hx) j' i ht
          rcases subset_or_disjoint_of_ordConnected (T := rfib A' x)
            (ordConnected_gapSetBC _ j') hside with h | h
          · left
            intro u hu
            exact h hu
          · exact Or.inr h
        have hmem := hDpart (gapInSet (S := S) (definable_bdFam S hA) A'
            (fibCount_gen (bdFam A) M C') M hkM j')
          (gapInSet_mem_bdSetFamilyG (S := S) (hA := hA) (hF := definable_bdFam S hA)
            hkM j') C' hC'D
        rcases hmem with hsub | hdis
        · refine Or.inl ?_
          rintro p ⟨hxC, hlast⟩
          have hmem := hsub hxC (lastCoord p) (mem_gapSetBC_iff_gapPred.mp hlast)
          rwa [snocPt_init_last] at hmem
        · refine Or.inr (Set.disjoint_left.mpr ?_)
          rintro p ⟨hxC, hlast⟩ hpA
          have hxin : init p ∈ gapInSet (S := S) (definable_bdFam S hA) A'
              (fibCount_gen (bdFam A) M C') M hkM j' := by
            rw [gapInSet, Set.mem_ofPred_eq]
            intro u hu
            rcases hdich (init p) hxC with h | h
            · exact h u (mem_gapSetBC_iff_gapPred.mpr hu)
            · exfalso
              have hnot : lastCoord p ∉ rfib A' (init p) :=
                Set.disjoint_left.mp h hlast
              refine hnot ?_
              rw [mem_rfib, snocPt_init_last]
              exact hpA
          exact Set.disjoint_left.mp hdis hxC hxin

/-! ## 5. The induction step for an arbitrary definable `A` -/

/-- **The `m → m+1` step of Theorem 3.6 for an arbitrary definable `A ⊆ ℝ^{m+1}`.**

This is `exists_isCellPartitionAdapted_succ_refine` with the layer descriptions taken of `A`
itself (the cylinder pieces over a refined cell `C' ⊆ C` lie over `C'`, hence over `C`, so a layer
description of `A` is one of `A ∩ (C × ℝ)`), which is what allows the boundary-family
extraction: the levels enumerate `bd (A_x)`, and for `A` itself the gap dichotomy is available. -/
theorem exists_isCellPartitionAdapted_succ_refine_all
    (hbase : ∀ (A' : Set (Space m)), S.Definable m A' →
      ∃ D : Finset (Set (Space m)), IsCellPartitionAdapted S m D A')
    {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A)
    (hlayer : ∀ (C : Set (Space m)) (d : ℕ), IsCell S m C d →
      ∃ Dc : Finset (Set (Space m)),
        (∀ C' ∈ Dc, ∃ d', IsCell S m C' d') ∧
          (∀ C' ∈ Dc, ∀ C'' ∈ Dc, C' ≠ C'' → Disjoint C' C'') ∧
            (∀ C' ∈ Dc, C' ⊆ C) ∧
              (∀ x ∈ C, ∃ C' ∈ Dc, x ∈ C') ∧
                (∀ C' ∈ Dc, HasLayerDescr S C' A)) :
    ∃ D : Finset (Set (Space (m + 1))), IsCellPartitionAdapted S (m + 1) D A := by
  classical
  obtain ⟨D, hcellD, hdisjD, hcovD, hpartD⟩ := hbase univ (definable_univ S m)
  -- the refinement of each base cell, with layer descriptions of `A`
  have hex : ∀ C : {C // C ∈ D}, ∃ Dc : Finset (Set (Space m)),
      (∀ C' ∈ Dc, ∃ d', IsCell S m C' d') ∧
      (∀ C' ∈ Dc, ∀ C'' ∈ Dc, C' ≠ C'' → Disjoint C' C'') ∧
      (∀ C' ∈ Dc, C' ⊆ (C : Set (Space m))) ∧
      (∀ x ∈ (C : Set (Space m)), ∃ C' ∈ Dc, x ∈ C') ∧
      (∀ C' ∈ Dc, HasLayerDescr S C' A) := by
    rintro ⟨C, hC⟩
    obtain ⟨d, hd⟩ := hcellD C hC
    exact hlayer C d hd
  choose Dc hcellDc hdisjDc hsubDc hcovDc hdescDc using hex
  have hex2 : ∀ p : (C : {C // C ∈ D}) × {C' // C' ∈ Dc C},
      ∃ (kk : ℕ) (t : Fin kk → Space m → ℝ),
        (∀ i, ContinuousOn (t i) (p.2 : Set (Space m))) ∧
        (∀ i, S.Definable (m + 1) (cylGraph (p.2 : Set (Space m)) t i)) ∧
        (∀ x ∈ (p.2 : Set (Space m)), StrictMono fun i => t i x) ∧
        (∀ Q ∈ cylPieces (p.2 : Set (Space m)) t, Q ⊆ A ∨ Disjoint Q A) := by
    rintro ⟨C, C'⟩
    exact hdescDc C C'.1 C'.2
  choose kk tk hcontk hdefGk hstrictk hadaptk using hex2
  have key : ∀ (C : Set (Space m)) (hC : C ∈ D) (C' : Set (Space m)) (hC' : C' ∈ Dc ⟨C, hC⟩),
      (∀ Q ∈ cylPieces C' (tk ⟨⟨C, hC⟩, ⟨C', hC'⟩⟩), ∃ d', IsCell S (m + 1) Q d') ∧
      (∀ Q ∈ cylPieces C' (tk ⟨⟨C, hC⟩, ⟨C', hC'⟩⟩),
        ∀ Q' ∈ cylPieces C' (tk ⟨⟨C, hC⟩, ⟨C', hC'⟩⟩), Q ≠ Q' → Disjoint Q Q') ∧
      (∀ p : Space (m + 1), init p ∈ C' →
        ∃ Q ∈ cylPieces C' (tk ⟨⟨C, hC⟩, ⟨C', hC'⟩⟩), p ∈ Q) := by
    intro C hC C' hC'
    obtain ⟨d', hd'⟩ := hcellDc ⟨C, hC⟩ C' hC'
    exact cylinder_cellPartition S hd' (hcontk ⟨⟨C, hC⟩, ⟨C', hC'⟩⟩) (hdefGk ⟨⟨C, hC⟩, ⟨C', hC'⟩⟩)
      (definable_lvlL (S := S) (hdefGk ⟨⟨C, hC⟩, ⟨C', hC'⟩⟩))
      (definable_lvlR (S := S) (hdefGk ⟨⟨C, hC⟩, ⟨C', hC'⟩⟩))
      (hstrictk ⟨⟨C, hC⟩, ⟨C', hC'⟩⟩)
  set P : Set (Space m) → Finset (Set (Space (m + 1))) :=
    fun C => if h : C ∈ D then
      (Dc ⟨C, h⟩).attach.biUnion (fun C' => cylPieces (C' : Set (Space m)) (tk ⟨⟨C, h⟩, C'⟩))
      else ∅ with hP
  have hPmem : ∀ (C : Set (Space m)) (hC : C ∈ D),
      P C = (Dc ⟨C, hC⟩).attach.biUnion
        (fun C' => cylPieces (C' : Set (Space m)) (tk ⟨⟨C, hC⟩, C'⟩)) := by
    intro C hC
    rw [hP]
    exact dite_eq_left hC
  refine ⟨D.attach.biUnion fun C => P (C : Set (Space m)), ?_⟩
  refine glue_cellPartitions S hcellD hdisjD hcovD ?_ ?_ ?_ ?_ ?_
  · intro C hC Q hQ
    rw [hPmem C hC] at hQ
    obtain ⟨C', hC'mem, hQC'⟩ := Finset.mem_biUnion.mp hQ
    exact (key C hC C'.1 C'.2).1 Q hQC'
  · intro C hC Q hQ Q' hQ' hne
    rw [hPmem C hC] at hQ hQ'
    obtain ⟨C', -, hQC'⟩ := Finset.mem_biUnion.mp hQ
    obtain ⟨C'', -, hQ''⟩ := Finset.mem_biUnion.mp hQ'
    rcases eq_or_ne C' C'' with heq | hne'
    · rw [heq] at hQC'
      exact (key C hC C''.1 C''.2).2.1 Q hQC' Q' hQ'' hne
    · refine Set.disjoint_left.mpr ?_
      rintro q hq hq'
      exact Set.disjoint_left.mp
        (hdisjDc ⟨C, hC⟩ C'.1 C'.2 C''.1 C''.2 (fun h => hne' (Subtype.ext h)))
        (mem_cylPieces_init hQC' hq) (mem_cylPieces_init hQ'' hq')
  · intro C hC p hp
    rw [hPmem C hC]
    obtain ⟨C', hC'mem, hpC'⟩ := hcovDc ⟨C, hC⟩ (init p) hp
    obtain ⟨Q, hQ, hpQ⟩ := (key C hC C' hC'mem).2.2 p hpC'
    exact ⟨Q, Finset.mem_biUnion.mpr ⟨⟨C', hC'mem⟩, Finset.mem_attach _ _, hQ⟩, hpQ⟩
  · intro C hC Q hQ p hp
    rw [hPmem C hC] at hQ
    obtain ⟨C', -, hQC'⟩ := Finset.mem_biUnion.mp hQ
    exact hsubDc ⟨C, hC⟩ C'.1 C'.2 (mem_cylPieces_init hQC' hp)
  · intro C hC Q hQ
    rw [hPmem C hC] at hQ
    obtain ⟨C', -, hQC'⟩ := Finset.mem_biUnion.mp hQ
    exact hadaptk ⟨⟨C, hC⟩, C'⟩ Q hQC'

/-- **`CD_{m+1}` for an arbitrary definable `A`, from `UF_m` and `RefinedBase m`.** -/
theorem cellDecomposition_succ_of_uniformFiniteness_all (hbase : RefinedBase S m)
    (hUF : HasUniformFiniteness S m) {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A) :
    ∃ D : Finset (Set (Space (m + 1))), IsCellPartitionAdapted S (m + 1) D A := by
  classical
  obtain ⟨M, hM⟩ := hUF (A := bdFam A) (definable_bdFam S hA)
    (fun x => (finite_rfib_iff (bdFam A) x).mp (finite_rfib_bdFam hA x))
  have hM' : ∀ x : Space m, (rfib (bdFam A) x).ncard ≤ M := fun x => by
    rw [ncard_rfib_eq]; exact hM x
  refine exists_isCellPartitionAdapted_succ_refine_all (S := S) (m := m) ?_ hA ?_
  · intro A' hA'
    exact cd_of_refinedBase (S := S) hbase A' hA'
  · intro C d hd
    exact exists_layerDescr_refinement_bd (S := S) hbase hA hA (fun _ hp => hp) hM'
      (IsCell.definable S hd) (fun x _ => rfl)

/-- **`CD_3` for every definable `A ⊆ ℝ³`**, from `UF_2` and the refined base decomposition of
`ℝ²`.  No finiteness assumption on the fibres of `A` is needed: the levels enumerate the
boundary of each fibre. -/
theorem cellDecomposition_three_all (hUF : HasUniformFiniteness S 2) (hbase : RefinedBase S 2)
    {A : Set (Space 3)} (hA : S.Definable 3 A) :
    ∃ D : Finset (Set (Space 3)), IsCellPartitionAdapted S 3 D A :=
  cellDecomposition_succ_of_uniformFiniteness_all (S := S) (m := 2) hbase hUF hA

/-- **Theorem 3.6 at `n = 3`** in the shape of `Theorem36Hypothesis`. -/
theorem theorem36Hypothesis_three (hUF : HasUniformFiniteness S 2) (hbase : RefinedBase S 2) :
    ∀ A : Set (Space 3), S.Definable 3 A →
      ∃ D : Finset (Set (Space 3)), IsCellPartitionAdapted S 3 D A :=
  fun A hA => cellDecomposition_three_all (S := S) hUF hbase hA

end
end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.hasUniformFiniteness_zero
#print axioms CountingOMinimal.hasUniformFiniteness_iff_realFibre
#print axioms CountingOMinimal.cd_of_cdFam
#print axioms CountingOMinimal.cd_of_refinedBase
#print axioms CountingOMinimal.cdFam_of_refinedBase
#print axioms CountingOMinimal.refinedBase_of_cdFam_pc
#print axioms CountingOMinimal.cellDecompositionFam_one
#print axioms CountingOMinimal.piecewiseContinuity_one
#print axioms CountingOMinimal.refinedBase_one
#print axioms CountingOMinimal.countLt_iff_gen
#print axioms CountingOMinimal.countEq_iff_gen
#print axioms CountingOMinimal.exists_enum_gen
#print axioms CountingOMinimal.enumFun_gen_spec
#print axioms CountingOMinimal.definable_scalarGraph
#print axioms CountingOMinimal.definable_levelGraph
#print axioms CountingOMinimal.definable_membSet
#print axioms CountingOMinimal.fibCount_spec_gen
#print axioms CountingOMinimal.subset_countEq_fibCount
#print axioms CountingOMinimal.exists_layerDescr_refinement
#print axioms CountingOMinimal.cellDecomposition_succ_of_fibreBound
#print axioms CountingOMinimal.cellDecomposition_succ_of_uniformFiniteness
#print axioms CountingOMinimal.uniformFiniteness_of_cellDecomposition_succ
#print axioms CountingOMinimal.uniformFiniteness_of_cellDecomposition_succ'
#print axioms CountingOMinimal.hasUniformFiniteness_one_of_vfibBound
#print axioms CountingOMinimal.theorem36_two_of_fibreBound'
#print axioms CountingOMinimal.cellDecomposition_three_of_uniformFiniteness
#print axioms CountingOMinimal.theorem36_three_of_fibreBound
#print axioms CountingOMinimal.uniformFiniteness_two_of_cellDecomposition_three
#print axioms CountingOMinimal.cellDecomposition_three_iff_uniformFiniteness
#print axioms CountingOMinimal.refinedBase_two_of_cdFam_pc
#print axioms CountingOMinimal.definable_scalarLt
#print axioms CountingOMinimal.definable_scalarGt
#print axioms CountingOMinimal.mem_gapSetBC_iff_lt
#print axioms CountingOMinimal.mem_gapSetBC_iff_gapPred
#print axioms CountingOMinimal.definable_gapInSet
#print axioms CountingOMinimal.rfib_bdFam
#print axioms CountingOMinimal.finite_rfib_bdFam
#print axioms CountingOMinimal.ordConnected_gapSetBC
#print axioms CountingOMinimal.definable_membSetOf
#print axioms CountingOMinimal.definable_bdSetFamily
#print axioms CountingOMinimal.definable_bdFunFamily
#print axioms CountingOMinimal.definable_bdSetFamilyG
#print axioms CountingOMinimal.gapInSet_mem_bdSetFamilyG
#print axioms CountingOMinimal.exists_layerDescr_refinement_bd
#print axioms CountingOMinimal.exists_isCellPartitionAdapted_succ_refine_all
#print axioms CountingOMinimal.cellDecomposition_succ_of_uniformFiniteness_all
#print axioms CountingOMinimal.cellDecomposition_three_all
#print axioms CountingOMinimal.theorem36Hypothesis_three
