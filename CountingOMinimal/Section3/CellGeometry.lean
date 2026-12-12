/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Chart-free geometry of cells: a definable surjection onto every cell

`IsCell.exists_dmapOn_surjection`, `exists_continuousPieces_of_chart` and the `DMapOn`
calculus around them.  Four declarations are renamed because `Regress2.lean` already carries
them (`locConstG`, `locConstG_eq_of_isPreconnected`, `fullDim_cellBound_of_dense_locConstGG`,
`preFibR_eq_rfibG`).

Follows the argument of `tonysf/lean-OMIN` (v4.30.0-rc1); the Lean code was written for this
repository: see `NOTICE`.
-/
import CountingOMinimal.Section3.ChartFree
import CountingOMinimal.Section3.CellDecomp3
import CountingOMinimal.Section3.CubeImage
import CountingOMinimal.Section3.MapCalculus
import CountingOMinimal.Section3.DimCell
import CountingOMinimal.Section3.GoodLocus2
import CountingOMinimal.Section3.OCHpc

open Set Function Filter Topology
namespace CountingOMinimal
noncomputable section

variable (S : OMinStructure)

/-! ## 1. The chart -/

/-- The point `(1/2, …, 1/2)` lies in the open cube. -/
theorem half_mem_unitCube (d : ℕ) :
    (fun _ : Fin d => (1 / 2 : ℝ)) ∈ unitCube d := by
  intro i
  constructor <;> norm_num

/-- The constant map to `c` is definable on any definable domain. -/
theorem dmapOn_const {k n : ℕ} {D : Set (Space k)} (hD : S.Definable k D) (c : Space n) :
    DMapOn S D (fun _ : Space k => c) := by
  have h := definable_prod S hD (definable_singleton S c)
  rw [DMapOn]
  convert h using 2
  ext q
  simp

/-- **The chart, chart-free.**  Every cell `C ⊆ Space n` of index `d` is the image of the whole
space `Space d` under a map that is definable on `univ`.

This is the missing ingredient named in `U2LowDim.lean` (the reference's
`DefinableCellCharts.exists_definableSurjection`), for every ambient dimension and every index. -/
theorem IsCell.exists_dmapOn_surjection {n d : ℕ} {C : Set (Space n)} (hC : IsCell S n C d) :
    ∃ φ : Space d → Space n,
      DMapOn S univ φ ∧ (∀ x, φ x ∈ C) ∧ (∀ y ∈ C, ∃ x, φ x = y) := by
  obtain ⟨φ, hφ, hmap, hsurj⟩ := isCell_isCubeImage S n d C hC
  have hu₀ : (fun _ : Fin d => (1 / 2 : ℝ)) ∈ unitCube d := half_mem_unitCube d
  refine ⟨piecewiseMap (unitCube d) φ (fun _ => φ (fun _ => (1 / 2 : ℝ))), ?_, ?_, ?_⟩
  · refine definableMap_piecewise S ?_ ?_
    · exact definableMap_restrict S (definable_unitCube (S := S) d)
        (dmapOn_univ_of_graphOf hφ) (subset_univ _)
    · exact dmapOn_const S (S.definable_compl d (definable_unitCube (S := S) d)) _
  · intro x
    by_cases hx : x ∈ unitCube d
    · rw [piecewiseMap_of_mem hx]
      exact hmap hx
    · rw [piecewiseMap_of_not_mem hx]
      exact hmap hu₀
  · intro y hy
    obtain ⟨x, hx, hxφ⟩ := hsurj hy
    exact ⟨x, by rw [piecewiseMap_of_mem hx]; exact hxφ⟩


#print axioms CountingOMinimal.IsCell.exists_dmapOn_surjection
#print axioms CountingOMinimal.dmapOn_const

/-! ## 2. The low-dimensional cell case of the uniform-finiteness step, at general `m` -/

/-- **The fibre count is bounded over a cube image of lower index** (general `m`).

This is `ChartFree.lean`'s `fibreBound_of_cubeImage` with the ambient dimension and the index
arbitrary: the only inputs are uniform finiteness in base dimensions below `m`, and a cube image
of index `d < m` onto the cell. -/
theorem fibreBound_of_cubeImageG {m : ℕ}
    (hlower : ∀ d, d < m → ∀ (B : Set (Space (d + 1))), S.Definable (d + 1) B →
      (∀ p : Space d, (preFibR B p).Finite) → ∃ k : ℕ, ∀ p : Space d, (preFibR B p).ncard ≤ k)
    {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A)
    (hfin : ∀ y : Space m, (preFibR A y).Finite)
    {C : Set (Space m)} {d : ℕ} (hd : d < m) {φ : Space d → Space m}
    (hφ : DMapOn S (unitCube d) φ)
    (hmap : ∀ x ∈ unitCube d, φ x ∈ C)
    (hsurj : C ⊆ φ '' unitCube d) :
    ∃ k : ℕ, ∀ y ∈ C, (preFibR A y).ncard ≤ k := by
  have hfinD : ∀ x : Space d, (preFibR (baseFiberPreimage (unitCube d) φ A) x).Finite :=
    fun x => finite_baseFiberPreimage (D := unitCube d) (fun y _ => hfin (φ y)) x
  obtain ⟨k, hk⟩ := hlower d hd (baseFiberPreimage (unitCube d) φ A)
    (definable_baseFiberPreimage (S := S) hφ hA) hfinD
  refine ⟨k, fun y hy => ?_⟩
  refine (baseFiberPreimage_card_le_iff (D := unitCube d) (C := C) hmap ?_ k).mp hk y hy
  rintro y hy
  obtain ⟨x, hx, hxeq⟩ := hsurj hy
  exact ⟨x, hx, hxeq⟩

/-- **A cell of index `d < m` carries a uniform bound on the fibre count.**

The low-dimensional cell case of the reference's `hasUniformFiniteness_of_lowerDimensions` at
general `m`, with the chart supplied by `IsCell.exists_dmapOn_surjection` instead of a chart
structure. -/
theorem exists_fibreBound_of_isCell_lt {m : ℕ}
    (hlower : ∀ d, d < m → ∀ (B : Set (Space (d + 1))), S.Definable (d + 1) B →
      (∀ p : Space d, (preFibR B p).Finite) → ∃ k : ℕ, ∀ p : Space d, (preFibR B p).ncard ≤ k)
    {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A)
    (hfin : ∀ y : Space m, (preFibR A y).Finite)
    {C : Set (Space m)} {d : ℕ} (hC : IsCell S m C d) (hd : d < m) :
    ∃ k : ℕ, ∀ y ∈ C, (preFibR A y).ncard ≤ k := by
  obtain ⟨φ, hφ, hmap, hsurj⟩ := hC.exists_dmapOn_surjection S
  exact exists_uniformBound_of_definableSurjection S hlower hA hd hφ hmap hsurj
    (fun y _ => hfin y)

/-- **Uniform finiteness in base dimension `m` from a bound on the full-dimensional cells
alone.**

This is `ChartFree.lean`'s `uf_two_of_fullDimBound` at general `m`: the lower-dimensional cells
are handled by `exists_fibreBound_of_isCell_lt`. -/
theorem exists_uniformBound_of_cellPartitionG {m : ℕ}
    (hlower : ∀ d, d < m → ∀ (B : Set (Space (d + 1))), S.Definable (d + 1) B →
      (∀ p : Space d, (preFibR B p).Finite) → ∃ k : ℕ, ∀ p : Space d, (preFibR B p).ncard ≤ k)
    {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A)
    (hfin : ∀ x : Space m, (preFibR A x).Finite)
    (D : Finset (Set (Space m)))
    (hcell : ∀ C ∈ D, ∃ d : ℕ, IsCell S m C d)
    (hcov : ∀ x : Space m, ∃ C ∈ D, x ∈ C)
    (hfull : ∀ C ∈ D, ∀ d : ℕ, IsCell S m C d → d = m →
      ∃ k : ℕ, ∀ x ∈ C, (preFibR A x).ncard ≤ k) :
    ∃ M : ℕ, ∀ x : Space m, (preFibR A x).ncard ≤ M := by
  refine exists_uniformBound_of_finite_cover D hcov (fun C hC => ?_)
  obtain ⟨d, hd⟩ := hcell C hC
  by_cases hdm : d = m
  · exact hfull C hC d hd hdm
  · have hdlt : d < m := by
      have hle := IsCell.index_le (S := S) hd
      omega
    exact exists_fibreBound_of_isCell_lt S hlower hA hfin hd hdlt

/-! ## 3. The locally-constant locus, at general `m` -/

/-- The fibre count is *locally constant* at `x` (the `m`-dimensional form of `LocConstCountTwo`,
`ChartFree.lean:1072`). -/
def locConstG {m : ℕ} (A : Set (Space (m + 1))) (x : Space m) : Prop :=
  ∃ k : ℕ, ∀ᶠ x' in 𝓝 x, (preFibR A x').ncard = k

/-- A locally constant count is constant on a preconnected set of base points. -/
theorem locConstG_eq_of_isPreconnected {m : ℕ} {A : Set (Space (m + 1))}
    {C : Set (Space m)} (hC : IsPreconnected C) (hlc : ∀ x ∈ C, locConstG A x)
    {x y : Space m} (hx : x ∈ C) (hy : y ∈ C) :
    (preFibR A x).ncard = (preFibR A y).ncard := by
  classical
  have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp hC
  have hLCl : IsLocallyConstant (fun z : C => (preFibR A (z : Space m)).ncard) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    obtain ⟨k, hk⟩ := hlc z z.2
    have hkz : (preFibR A (z : Space m)).ncard = k := hk.self_of_nhds
    have hpre : ∀ᶠ w : C in 𝓝 z, (preFibR A (w : Space m)).ncard = k :=
      Filter.Tendsto.eventually
        ((continuous_subtypeVal (p := fun w : Space m => w ∈ C)).tendsto z) hk
    filter_upwards [hpre] with w hw
    rw [show (preFibR A (w : Space m)).ncard = k from hw, hkz]
  exact hLCl.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

/-- **The full-dimensional cell case**: an open cell that meets a dense set of locally-constant
points, and is adapted to it, has bounded fibre count. -/
theorem fullDim_cellBound_of_dense_locConstGG {m : ℕ} {A : Set (Space (m + 1))}
    {D : Set (Space m)} (hdense : Dense D) (hlc : ∀ x ∈ D, locConstG A x)
    {C : Set (Space m)} (hCpre : IsPreconnected C) (hCne : C.Nonempty) (hopen : IsOpen C)
    (hadapt : C ⊆ D ∨ Disjoint C D) :
    ∃ k : ℕ, ∀ x ∈ C, (preFibR A x).ncard ≤ k := by
  obtain ⟨x, hx⟩ := hCne
  obtain ⟨y, hyC, hyD⟩ := dense_iff_inter_open.mp hdense C hopen ⟨x, hx⟩
  have hsub : C ⊆ D := by
    rcases hadapt with h | h
    · exact h
    · exact absurd hyD (Set.disjoint_left.mp h hyC)
  refine ⟨(preFibR A y).ncard, fun z hz => ?_⟩
  exact le_of_eq (locConstG_eq_of_isPreconnected hCpre (fun w hw => hlc w (hsub hw)) hz hyC)

/-- **The uniform-finiteness step of Chapter 2, at general `m`, chart-free.**

`lean-OMIN`'s `hasUniformFiniteness_of_lowerDimensions`: from uniform finiteness in the lower base
dimensions, a dense locus of locally-constant fibre count, and a cell partition of `Space m`
adapted to that locus, the fibre count is uniformly bounded.  The decomposition hypothesis is the
tree's **single-set** `IsCellPartitionAdapted` — the family-adapted form of the reference is not
needed, because a cell of lower index is handled by its chart. -/
theorem exists_uniformBound_of_dense_locConstG {m : ℕ}
    (hlower : ∀ d, d < m → ∀ (B : Set (Space (d + 1))), S.Definable (d + 1) B →
      (∀ p : Space d, (preFibR B p).Finite) → ∃ k : ℕ, ∀ p : Space d, (preFibR B p).ncard ≤ k)
    {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A)
    (hfin : ∀ x : Space m, (preFibR A x).Finite)
    {D : Set (Space m)} (hdense : Dense D) (hlc : ∀ x ∈ D, locConstG A x)
    (Dc : Finset (Set (Space m))) (hpart : IsCellPartitionAdapted S m Dc D) :
    ∃ M : ℕ, ∀ x : Space m, (preFibR A x).ncard ≤ M := by
  obtain ⟨hcell, -, hcov, hadapt⟩ := hpart
  refine exists_uniformBound_of_cellPartitionG S hlower hA hfin Dc hcell hcov
    (fun C hC d hCd hdm => ?_)
  have hopen : IsOpen C := (isCell_isOpen_iff (S := S) hCd).mpr hdm
  exact fullDim_cellBound_of_dense_locConstGG hdense hlc
    (hdm ▸ IsCell.isPreconnected hCd) (hdm ▸ IsCell.nonempty hCd) hopen (hadapt C hC)

/-! ## 4. The `HasUniformFiniteness` bridge -/

/-- `preFibR` is the real fibre `rfib` of `CellDecomp3.lean`. -/
theorem preFibR_eq_rfibG {m : ℕ} (A : Set (Space (m + 1))) (x : Space m) :
    preFibR A x = rfib A x := rfl

/-- **`HasUniformFiniteness S m` in the real-fibre form** used by the chart arguments. -/
theorem hasUniformFiniteness_iff_preFibR (m : ℕ) :
    HasUniformFiniteness S m ↔
      ∀ {A : Set (Space (m + 1))}, S.Definable (m + 1) A →
        (∀ x : Space m, (preFibR A x).Finite) → ∃ M : ℕ, ∀ x : Space m, (preFibR A x).ncard ≤ M := by
  constructor
  · intro h A hA hfin
    obtain ⟨M, hM⟩ := h (A := A) hA (fun x => (finite_rfib_iff A x).mp (by
      rw [← preFibR_eq_rfibG]; exact hfin x))
    exact ⟨M, fun x => by
      rw [preFibR_eq_rfibG, ncard_rfib_eq]; exact hM x⟩
  · intro h A hA hfin
    obtain ⟨M, hM⟩ := h (A := A) hA (fun x => by
      rw [preFibR_eq_rfibG]; exact (finite_rfib_iff A x).mpr (hfin x))
    exact ⟨M, fun x => by
      rw [← ncard_rfib_eq, ← preFibR_eq_rfibG]; exact hM x⟩

/-- `HasUniformFiniteness` at every level below `m`, in the real-fibre form. -/
theorem hasUniformFiniteness_lower_preFibR {m : ℕ} (hlower : ∀ d, d < m → HasUniformFiniteness S d) :
    ∀ d, d < m → ∀ (B : Set (Space (d + 1))), S.Definable (d + 1) B →
      (∀ p : Space d, (preFibR B p).Finite) → ∃ k : ℕ, ∀ p : Space d, (preFibR B p).ncard ≤ k :=
  fun d hd _B hB hfin => (hasUniformFiniteness_iff_preFibR S d).mp (hlower d hd) hB hfin

/-- **The uniform-finiteness step of Chapter 2, at general `m`, in `HasUniformFiniteness` form.**

From `HasUniformFiniteness` in all lower base dimensions, a dense locus of locally-constant fibre
count, and a single-set adapted cell partition of `Space m`, the fibre count of `A` is uniformly
bounded.  No family-adapted decomposition and no cell charts are needed: the lower-dimensional
cells are handled by `exists_fibreBound_of_isCell_lt`. -/
theorem hasUniformFiniteness_of_dense_locConstG {m : ℕ}
    (hlower : ∀ d, d < m → HasUniformFiniteness S d)
    {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A)
    (hfin : ∀ x : Space m, (fiber A x).Finite)
    {D : Set (Space m)} (hdense : Dense D) (hlc : ∀ x ∈ D, locConstG A x)
    (Dc : Finset (Set (Space m))) (hpart : IsCellPartitionAdapted S m Dc D) :
    ∃ M : ℕ, ∀ x : Space m, (fiber A x).ncard ≤ M := by
  obtain ⟨M, hM⟩ := exists_uniformBound_of_dense_locConstG S
    (hasUniformFiniteness_lower_preFibR S hlower) hA
    (fun x => by rw [preFibR_eq_rfibG]; exact (finite_rfib_iff A x).mpr (hfin x))
    hdense hlc Dc hpart
  exact ⟨M, fun x => by rw [← ncard_rfib_eq, ← preFibR_eq_rfibG]; exact hM x⟩

/-! ## 5. Application: the tree's charted `m = 2` bound, uncharted -/

/-- **The `m = 2` fibre bound from a dense good locus and a single adapted partition.**

`GoodLocus2.lean`'s `countBound_of_chartedGoodLocus` takes, besides a dense good locus `D` of
locally constant fibre count and a cell partition of `Space 2` adapted to `D`, a *chart
hypothesis*: every cell of index at most one is the image of a definable map from a strictly
lower dimension.  That hypothesis is `IsCell.exists_dmapOn_surjection`, so the bound holds
without it. -/
theorem countBound_of_goodLocus_dense {A : Set (Space 3)}
    (hA : S.Definable 3 A) (hfin : ∀ x : Space 2, (preFibR A x).Finite)
    {D : Set (Space 2)} {Dc : Finset (Set (Space 2))}
    (hdense : Dense D) (hlc : ∀ x ∈ D, LocConstCount2 A x)
    (hpart : IsCellPartitionAdapted S 2 Dc D) :
    ∃ M : ℕ, ∀ x : Space 2, (preFibR A x).ncard ≤ M := by
  refine countBound_of_chartedGoodLocus (S := S) hA hfin hdense hlc hpart ?_
  intro C _ d hC hd
  obtain ⟨φ, hφ, hmap, hsurj⟩ := hC.exists_dmapOn_surjection S
  exact ⟨d, φ, by omega, hφ, hmap, fun y hy => hsurj y hy⟩

/-! ## 6. The chart transport of piecewise continuity -/

/-- The composition `u ↦ f (φ u)` is definable (in the `graphOn` form), and its value at `φ u` is
the value of `f`. -/
theorem definable_graphOn_comp {n d : ℕ} {f : Space n → ℝ} {φ : Space d → Space n}
    (hφ : DMapOn S univ φ) (hf : S.Definable (n + 1) (graphOn f)) :
    S.Definable (d + 1) (graphOn (fun u => f (φ u))) := by
  have hψ : DMapOn S univ (fun x : Space n => (fun _ : Fin 1 => f x)) :=
    dmapOn_univ_of_graphOf (isDefinableMap_fin1_of_graphOn (S := S) hf)
  have hcomp : DMapOn S univ (fun u : Space d => (fun _ : Fin 1 => f (φ u))) :=
    definableMap_comp S hφ hψ (fun u _ => trivial)
  rw [← graphOf_fin1_eq_graphOn]
  exact graphOf_of_dmapOn_univ (S := S) hcomp

/-- **The chart transport of piecewise continuity.**

This is the reference's `exists_continuousPieces_of_chart` (`Chapter2/PiecewiseContinuityStep.lean`)
in the tree's vocabulary: given a definable surjection `φ : Space d → Space n` onto a set `C` with a
*continuous* definable right inverse `ψ` (`ψ (φ u) = u`, `φ (ψ p) = p` on `C`), piecewise
continuity of `f ∘ φ` at level `d` transfers to continuity of `f` on definable pieces covering `C`.

Note what the chart has to supply: `Continuous ψ`.  The tree's `IsCubeImage` records only the
*definability* of the parametrisation and its surjectivity onto the cell, so it does not suffice
for this transport; a continuous section is needed. -/
theorem exists_continuousPieces_of_chart {n d : ℕ} {C : Set (Space n)} {f : Space n → ℝ}
    {φ : Space d → Space n} {ψ : Space n → Space d}
    (hφ : DMapOn S univ φ) (_hψ : DMapOn S univ ψ)
    (_hφc : Continuous φ) (hψc : Continuous ψ)
    (hφmem : ∀ u, φ u ∈ C)
    (hLeft : ∀ u, ψ (φ u) = u)
    (hRight : ∀ p ∈ C, φ (ψ p) = p)
    (hf : S.Definable (n + 1) (graphOn f))
    (hlower : PiecewiseContinuity S d) :
    ∃ pieces : Finset (Set (Space n)),
      (∀ B ∈ pieces, S.Definable n B ∧ B ⊆ C ∧ ContinuousOn f B) ∧
        (∀ x ∈ C, ∃ B ∈ pieces, x ∈ B) := by
  classical
  obtain ⟨D, hDcell, -, hDcov, hDcont⟩ :=
    hlower (fun u => f (φ u)) (definable_graphOn_comp S hφ hf)
  refine ⟨D.image (fun P => φ '' P), ?_, ?_⟩
  · intro B hB
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨e, he⟩ := hDcell P hP
    have hPdef : S.Definable d P := IsCell.definable S he
    have hsub : φ '' P ⊆ C := by
      rintro _ ⟨u, _, rfl⟩
      exact hφmem u
    refine ⟨?_, hsub, ?_⟩
    · have himg := definableMap_image S hPdef hφ
      rwa [Set.inter_univ] at himg
    · have heq : EqOn f (fun z => f (φ (ψ z))) (φ '' P) := by
        intro z hz
        exact (congrArg f (hRight z (hsub hz))).symm
      refine ContinuousOn.congr ?_ heq
      refine ContinuousOn.comp (f := ψ) (g := fun u : Space d => f (φ u)) (t := P)
        (hDcont P hP) hψc.continuousOn ?_
      intro z hz
      obtain ⟨u, hu, rfl⟩ := hz
      rw [hLeft u]
      exact hu
  · intro x hx
    obtain ⟨P, hP, hPx⟩ := hDcov (ψ x)
    exact ⟨φ '' P, Finset.mem_image.mpr ⟨P, hP, rfl⟩, ψ x, hPx, hRight x hx⟩

end
end CountingOMinimal

#print axioms CountingOMinimal.half_mem_unitCube
#print axioms CountingOMinimal.IsCell.exists_dmapOn_surjection
#print axioms CountingOMinimal.exists_fibreBound_of_isCell_lt
#print axioms CountingOMinimal.exists_uniformBound_of_cellPartitionG
#print axioms CountingOMinimal.exists_uniformBound_of_dense_locConstG

#print axioms CountingOMinimal.hasUniformFiniteness_iff_preFibR
#print axioms CountingOMinimal.hasUniformFiniteness_of_dense_locConstG

#print axioms CountingOMinimal.countBound_of_goodLocus_dense

#print axioms CountingOMinimal.definable_graphOn_comp
#print axioms CountingOMinimal.exists_continuousPieces_of_chart
