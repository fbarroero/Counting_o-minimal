/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Level-2 regression for the §3 steps, and the normality-to-local-constancy bridge

Member of swarm `smxdajm59`, ported from `tonysf/lean-OMIN` (Apache 2.0) at v4.30.0-rc1;
see `docs/plan.md` §5o-bis, §5o-ter.
-/
import CountingOMinimal.Section3.Capstone
import CountingOMinimal.Section3.BaseCase36
import CountingOMinimal.Section3.OCHpc
import CountingOMinimal.Section3.GoodLocus2
import CountingOMinimal.Section3.GoodDenseMerged
import CountingOMinimal.Section3.FibreExtremaK
import CountingOMinimal.Section3.ChartFree
import CountingOMinimal.Section3.CubeImage

open Set Function
open CountingOMinimal.GFD
open scoped Topology

namespace CountingOMinimal
noncomputable section

variable {S : OMinStructure}
variable {m : ℕ}


/-! ## 6. Height normalisation at base dimension `m`

Ported from `.ultramath/smxd8mulu/m4/HeightNormM.lean` (member m4's general-`m` form of the
reference's `uniformFiniteness_of_unitFibers`), with `M5`-suffixed names.  It removes the height
bound `[-1,1]` that the density theorem needs, by squashing every height through
`t ↦ t/(1+|t|)`, an injective map, so the fibre cardinalities are unchanged.
-/
/-! ## 1. Coordinate bookkeeping

The auxiliary set lives in `Space (1 + (m+1))`, whose point we think of as `(t, x, s)`:
`t` is the *old* height (first coordinate), `x : Space m` are the base coordinates (indices
`1, …, m`), and `s` is the *new* height `t/(1+|t|)` (last coordinate).  Then

* the point of `A` read off is `(x, t) = snocPt (init w) t`,
* the point of `graphUnitMap` read off is `(t, s)`. -/

/-- The base coordinates of `(t, x, s)` lie at indices `1+j`, the old height `t` at index `0`. -/
def aIdxM5 (m : ℕ) : Fin (m + 1) → Fin (1 + (m + 1)) :=
  fun j => if (j : ℕ) < m then Fin.natAdd 1 j else ⟨0, by omega⟩

/-- The pair `(t, s)` sits at index `0` and at the last index. -/
def gIdxM5 (m : ℕ) : Fin 2 → Fin (1 + (m + 1)) :=
  fun i => if (i : ℕ) = 0 then 0 else Fin.natAdd 1 (Fin.last m)

theorem aIdxM5_of_lt {m : ℕ} {j : Fin (m + 1)} (h : (j : ℕ) < m) :
    aIdxM5 m j = Fin.natAdd 1 j := by
  simp only [aIdxM5]
  exact if_pos h

theorem aIdxM5_of_not_lt {m : ℕ} {j : Fin (m + 1)} (h : ¬ (j : ℕ) < m) :
    aIdxM5 m j = (0 : Fin (1 + (m + 1))) := by
  simp only [aIdxM5]
  exact if_neg h

theorem gIdxM5_zero {m : ℕ} : gIdxM5 m 0 = (0 : Fin (1 + (m + 1))) := by
  simp only [gIdxM5]
  exact if_pos rfl

theorem gIdxM5_one {m : ℕ} : gIdxM5 m 1 = Fin.natAdd 1 (Fin.last m) := by
  simp only [gIdxM5]
  exact if_neg (by norm_num)

/-- The `A`-point read off `(t, x, s)` is `(x, t)`. -/
theorem coordMap_aIdxM5_pair {m : ℕ} (z : Space 1) (w : Space (m + 1)) :
    coordMap (aIdxM5 m) (pair z w) = snocPt (init w) (z 0) := by
  funext j
  rw [coordMap_apply]
  by_cases h : (j : ℕ) < m
  · rw [aIdxM5_of_lt h, snocPt, dif_pos h]
    exact Fin.append_right z w j
  · rw [aIdxM5_of_not_lt h, snocPt, dif_neg h]
    exact Fin.append_left z w 0

/-- The `graphUnitMap`-point read off `(t, x, s)` is `(t, s)`. -/
theorem coordMap_gIdxM5_pair {m : ℕ} (z : Space 1) (w : Space (m + 1)) :
    coordMap (gIdxM5 m) (pair z w) = snocPt z (lastCoord w) := by
  have h0 : coordMap (gIdxM5 m) (pair z w) 0 = (snocPt z (lastCoord w)) 0 := by
    rw [coordMap_apply, gIdxM5_zero, snocPt_coord_zero]
    exact Fin.append_left z w 0
  have h1 : coordMap (gIdxM5 m) (pair z w) 1 = (snocPt z (lastCoord w)) 1 := by
    rw [coordMap_apply, gIdxM5_one, snocPt_coord_one]
    exact Fin.append_right z w (Fin.last m)
  funext i
  have hi : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by have := i.isLt; omega
  rcases hi with h | h
  · have hi0 : i = 0 := Fin.ext h
    rw [hi0]; exact h0
  · have hi1 : i = 1 := Fin.ext h
    rw [hi1]; exact h1

/-! ## 2. The auxiliary set and the height-normalised family -/

/-- `(t, x, s)` with `(x,t) ∈ A` and `s = t/(1+|t|)`. -/
def rawUnitRM5 {m : ℕ} (A : Set (Space (m + 1))) : Set (Space (1 + (m + 1))) :=
  {q | coordMap (aIdxM5 m) q ∈ A ∧ coordMap (gIdxM5 m) q ∈ graphUnitMap}

/-- **The height-normalised family**: `(x,s) ∈ unitFibRM5 A` iff some height `t` of the fibre of `A`
at `x` satisfies `s = t/(1+|t|)`. -/
def unitFibRM5 {m : ℕ} (A : Set (Space (m + 1))) : Set (Space (m + 1)) :=
  {p | ∃ z : Space 1, pair z p ∈ rawUnitRM5 A}

theorem mem_rawUnitRM5 {m : ℕ} {A : Set (Space (m + 1))} {z : Space 1} {p : Space (m + 1)} :
    pair z p ∈ rawUnitRM5 A ↔ snocPt (init p) (z 0) ∈ A ∧ lastCoord p = unitMap (z 0) := by
  rw [rawUnitRM5, mem_ofPred_eq, coordMap_aIdxM5_pair, coordMap_gIdxM5_pair,
    mem_graphUnitMap, snocPt_coord_one, snocPt_coord_zero]

theorem mem_unitFibRM5 {m : ℕ} {A : Set (Space (m + 1))} {p : Space (m + 1)} :
    p ∈ unitFibRM5 A ↔ ∃ t : ℝ, snocPt (init p) t ∈ A ∧ lastCoord p = unitMap t := by
  rw [unitFibRM5, mem_ofPred_eq]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨h1, h2⟩ := mem_rawUnitRM5.mp hz
    exact ⟨z 0, h1, h2⟩
  · rintro ⟨t, ht, hlast⟩
    exact ⟨fun _ => t, mem_rawUnitRM5.mpr ⟨ht, hlast⟩⟩

/-! ## 3. Definability -/

theorem definable_rawUnitRM5 {m : ℕ} {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A) :
    S.Definable (1 + (m + 1)) (rawUnitRM5 A) := by
  have h1 : S.Definable (1 + (m + 1)) {q : Space (1 + (m + 1)) | coordMap (aIdxM5 m) q ∈ A} :=
    definable_coordMap_preimage S _ hA
  have h2 : S.Definable (1 + (m + 1))
      {q : Space (1 + (m + 1)) | coordMap (gIdxM5 m) q ∈ graphUnitMap} :=
    definable_coordMap_preimage S _ (definable_graphUnitMap S)
  exact lemma_3_1_i_proof (S := S) h1 h2

/-- **The height-normalised family is definable**: `unitFibRM5 A` is the projection of `rawUnitRM5 A`
onto the last `m+1` coordinates. -/
theorem definable_unitFibRM5 {m : ℕ} {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A) :
    S.Definable (m + 1) (unitFibRM5 A) := by
  have hraw := definable_rawUnitRM5 (S := S) hA
  have hproj : S.Definable (m + 1)
      {p : Space (m + 1) | ∃ z : Space 1, pair z p ∈ rawUnitRM5 A} :=
    definable_projFirst (S := S) hraw
  exact hproj

/-! ## 4. The fibres of the height-normalised family -/

/-- **The fibre of the height-normalised family is the image of the fibre under `unitMap`.** -/
theorem preFibR_unitFibRM5 {m : ℕ} (A : Set (Space (m + 1))) (x : Space m) :
    preFibR (unitFibRM5 A) x = unitMap '' preFibR A x := by
  ext t
  rw [preFibR, mem_ofPred_eq, Set.mem_image]
  constructor
  · intro ht
    rw [mem_unitFibRM5] at ht
    obtain ⟨τ, hτ, hlast⟩ := ht
    rw [init_snocPt] at hτ
    rw [lastCoord_snocPt] at hlast
    exact ⟨τ, hτ, hlast.symm⟩
  · rintro ⟨τ, hτ, hτt⟩
    rw [mem_unitFibRM5]
    refine ⟨τ, ?_, ?_⟩
    · rwa [init_snocPt]
    · rw [lastCoord_snocPt]
      exact hτt.symm

theorem finite_preFibR_unitFibRM5 {m : ℕ} {A : Set (Space (m + 1))}
    (hfin : ∀ x : Space m, (preFibR A x).Finite) (x : Space m) :
    (preFibR (unitFibRM5 A) x).Finite := by
  rw [preFibR_unitFibRM5]
  exact (hfin x).image _

theorem ncard_preFibR_unitFibRM5 {m : ℕ} (A : Set (Space (m + 1))) (x : Space m) :
    (preFibR (unitFibRM5 A) x).ncard = (preFibR A x).ncard := by
  rw [preFibR_unitFibRM5, Set.ncard_image_of_injective _ unitMap_injective]

/-- **Every height of the height-normalised family lies in `(-1,1) ⊆ [-1,1]`.** -/
theorem height_unitFibRM5 {m : ℕ} {A : Set (Space (m + 1))} {p : Space (m + 1)}
    (hp : p ∈ unitFibRM5 A) : lastCoord p ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨t, -, hlast⟩ := mem_unitFibRM5.mp hp
  rw [hlast]
  exact ⟨(unitMap_mem t).1.le, (unitMap_mem t).2.le⟩

/-! ## 5. Bridge to the `fiber` form -/

theorem preFibR_eq_rfib {m : ℕ} (A : Set (Space (m + 1))) (x : Space m) :
    preFibR A x = rfib A x := rfl

theorem ncard_preFibR {m : ℕ} (A : Set (Space (m + 1))) (x : Space m) :
    (preFibR A x).ncard = (fiber A x).ncard := by
  rw [preFibR_eq_rfib, ncard_rfib_eq]

theorem finite_preFibR_iff {m : ℕ} (A : Set (Space (m + 1))) (x : Space m) :
    (preFibR A x).Finite ↔ (fiber A x).Finite := by
  rw [preFibR_eq_rfib]
  exact finite_rfib_iff A x

/-! ## 6. Uniform finiteness without a height bound -/

/-- **Height normalisation at base dimension `m`.**  If every definable family whose heights all
lie in `[-1,1]` has uniformly bounded fibres, then so does every definable family with finite
fibres.  (The reference's `OMinStructure.uniformFiniteness_of_unitFibers`.) -/
theorem ufM_of_heightBoundedM5 {m : ℕ}
    (hbdd : ∀ (B : Set (Space (m + 1))), S.Definable (m + 1) B →
      (∀ p ∈ B, lastCoord p ∈ Set.Icc (-1 : ℝ) 1) →
      (∀ x : Space m, (preFibR B x).Finite) →
      ∃ M : ℕ, ∀ x : Space m, (preFibR B x).ncard ≤ M)
    {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A)
    (hfin : ∀ x : Space m, (preFibR A x).Finite) :
    ∃ M : ℕ, ∀ x : Space m, (preFibR A x).ncard ≤ M := by
  obtain ⟨M, hM⟩ := hbdd (unitFibRM5 A) (definable_unitFibRM5 (S := S) hA)
    (fun p hp => height_unitFibRM5 hp) (fun x => finite_preFibR_unitFibRM5 hfin x)
  exact ⟨M, fun x => by rw [← ncard_preFibR_unitFibRM5]; exact hM x⟩

/-- **Height normalisation**, in the `fiber` form of the interface. -/
theorem ufM_of_heightBoundedM5_fiber {m : ℕ}
    (hbdd : ∀ (B : Set (Space (m + 1))), S.Definable (m + 1) B →
      (∀ p ∈ B, lastCoord p ∈ Set.Icc (-1 : ℝ) 1) →
      (∀ x : Space m, (fiber B x).Finite) →
      ∃ M : ℕ, ∀ x : Space m, (fiber B x).ncard ≤ M)
    {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A)
    (hfin : ∀ x : Space m, (fiber A x).Finite) :
    ∃ M : ℕ, ∀ x : Space m, (fiber A x).ncard ≤ M := by
  obtain ⟨M, hM⟩ := ufM_of_heightBoundedM5 (S := S)
    (fun B hB hb hf => by
      obtain ⟨M, hM⟩ := hbdd B hB hb (fun x => (finite_preFibR_iff B x).mp (hf x))
      exact ⟨M, fun x => by rw [ncard_preFibR]; exact hM x⟩)
    hA (fun x => (finite_preFibR_iff A x).mpr (hfin x))
  exact ⟨M, fun x => by rw [← ncard_preFibR]; exact hM x⟩
/-- The tree's step theorem, in the shape used throughout this file. -/
theorem cdSucc_of_refinedBase_uf {m : ℕ} (hrb : RefinedBase S m)
    (huf : HasUniformFiniteness S m) :
    ∀ A : Set (Space (m + 1)), S.Definable (m + 1) A →
      ∃ D : Finset (Set (Space (m + 1))), IsCellPartitionAdapted S (m + 1) D A :=
  fun _ hA => cellDecomposition_succ_of_uniformFiniteness_all hrb huf hA

/-- **`CD_2`, single-set form, unconditionally**: `UF_1` and `RefinedBase 1` are unconditional. -/
theorem cd_two : ∀ A : Set (Space 2), S.Definable 2 A →
    ∃ D : Finset (Set (Space 2)), IsCellPartitionAdapted S 2 D A :=
  cdSucc_of_refinedBase_uf (S := S) (m := 1) refinedBase_one hasUniformFiniteness_one

/-! ## 2. The interface hypotheses, as named propositions

`PCGivesRefinedBase`, `OCStep`, `PCStep`, `GoodLocusDefinableAll` are the statements of
directions S1–S4 of the swarm, verbatim.  Everything below takes them as explicit arguments, so
this file compiles now and stays a check on their shape: a wrong level shift, or a hypothesis of
the wrong strength, makes the corresponding instantiation fail to typecheck. -/

/-- **S1**: piecewise continuity at `m` gives the refined base decomposition at `m`. -/
def PCGivesRefinedBase (S : OMinStructure) : Prop :=
  ∀ m : ℕ, PiecewiseContinuity S m → RefinedBase S m

/-- **S2**: the open-subset-continuity step, from `OC_m` and single-set adapted cell
decompositions at `m+1`. -/
def OCStep (S : OMinStructure) : Prop :=
  ∀ m : ℕ, OpenSubsetContinuityOC S m →
    (∀ A : Set (Space (m + 1)), S.Definable (m + 1) A →
      ∃ D : Finset (Set (Space (m + 1))), IsCellPartitionAdapted S (m + 1) D A) →
    OpenSubsetContinuityOC S (m + 1)

/-- **S3**: the piecewise-continuity step, from `OC_{m+1}`, single-set adapted cell
decompositions at `m+1`, and `PC_m`. -/
def PCStep (S : OMinStructure) : Prop :=
  ∀ m : ℕ, OpenSubsetContinuityOC S (m + 1) →
    (∀ A : Set (Space (m + 1)), S.Definable (m + 1) A →
      ∃ D : Finset (Set (Space (m + 1))), IsCellPartitionAdapted S (m + 1) D A) →
    PiecewiseContinuity S m → PiecewiseContinuity S (m + 1)

/-- **S4**: the good locus of a definable family is definable, at every base dimension. -/
def GoodLocusDefinableAll (S : OMinStructure) : Prop :=
  ∀ (m : ℕ) (A : Set (Space (m + 1))), S.Definable (m + 1) A →
    S.Definable m {x : Space m | ∀ t ∈ Set.Icc (-1 : ℝ) 1, GFD.NormalHeightG A x t}

/-! ## 3. The chain at level 2: `OC_2`, `PC_2`, `RefinedBase 2`, `CellDecompositionFam 2` -/

/-- **`OC_2`** from `S2` at `m = 1`, the tree's `OC_1` and the unconditional `CD_2`. -/
theorem oc_two_of_steps (hS2 : OCStep S) : OpenSubsetContinuityOC S 2 :=
  hS2 1 (openSubsetContinuityOC_one_via_refinedCD S) (cd_two (S := S))

/-- **`PC_2`** from `S3` at `m = 1`. -/
theorem pc_two_of_steps (hS2 : OCStep S) (hS3 : PCStep S) : PiecewiseContinuity S 2 :=
  hS3 1 (oc_two_of_steps hS2) (cd_two (S := S)) (piecewiseContinuity_one (S := S))

/-- **`RefinedBase 2`** from `S1` at `m = 2`. -/
theorem rb_two_of_steps (hS1 : PCGivesRefinedBase S) (hS2 : OCStep S) (hS3 : PCStep S) :
    RefinedBase S 2 :=
  hS1 2 (pc_two_of_steps hS2 hS3)

/-- **`CellDecompositionFam 2`**: forget the functions in `RefinedBase 2`. -/
theorem cdFam_two_of_steps (hS1 : PCGivesRefinedBase S) (hS2 : OCStep S) (hS3 : PCStep S) :
    CellDecompositionFam S 2 :=
  cdFam_of_refinedBase (rb_two_of_steps hS1 hS2 hS3)

/-- `CD_2`, single-set form, obtained a second way (through the family form of §3): it must agree
with the unconditional `cd_two` — both are `IsCellPartitionAdapted S 2 D A` for a finite `D`, and
the tree's `exists_isCellPartitionAdapted_succ_refine_all` makes them interchangeable. -/
theorem cd_two_of_steps (hS1 : PCGivesRefinedBase S) (hS2 : OCStep S) (hS3 : PCStep S) :
    ∀ A : Set (Space 2), S.Definable 2 A →
      ∃ D : Finset (Set (Space 2)), IsCellPartitionAdapted S 2 D A :=
  cd_of_cdFam (cdFam_two_of_steps hS1 hS2 hS3)

/-! ## 4. Consistency of the interface where the tree knows the answer

Each hypothesis, instantiated at the lowest level where the tree has an unconditional answer, must
reproduce that answer.  The level-1 inputs are unconditional in the tree: `refinedBase_one`,
`piecewiseContinuity_one`, `theorem36_one` (CD_1), `openSubsetContinuityOC_one_via_refinedCD`.

The *uses* of S1–S3 in §3 are already of this kind at `m = 1`: `oc_two_of_steps` applies S2 to the
tree's `OC_1`, and `pc_two_of_steps` applies S3 to the tree's `PC_1`.  The two lemmas below make
the `m = 0` instances explicit, which fixes the level shift in the other direction: S2 at `m = 0`
*concludes* `OC_1` and *consumes* `CD_1`, S3 at `m = 0` *concludes* `PC_1` and consumes `PC_0`. -/

/-- `CD_1`, single-set form, from the tree's `theorem36_one`. -/
theorem cd_one : ∀ A : Set (Space 1), S.Definable 1 A →
    ∃ D : Finset (Set (Space 1)), IsCellPartitionAdapted S 1 D A :=
  fun _ hA => theorem36_one S hA

/-- `S1` at `m = 1` reproduces the tree's `RefinedBase 1`. -/
theorem rb_one_via_hS1 (hS1 : PCGivesRefinedBase S) : RefinedBase S 1 :=
  hS1 1 (piecewiseContinuity_one (S := S))

/-- `S2` at `m = 0` concludes `OC_1` from `OC_0` and `CD_1`: the level shift is the right one. -/
theorem oc_one_via_hS2 (hOC0 : OpenSubsetContinuityOC S 0) (hS2 : OCStep S) :
    OpenSubsetContinuityOC S 1 :=
  hS2 0 hOC0 (cd_one (S := S))

/-- `S3` at `m = 0` concludes `PC_1` from `OC_1`, `CD_1` and `PC_0`. -/
theorem pc_one_via_hS3 (hOC1 : OpenSubsetContinuityOC S 1) (hPC0 : PiecewiseContinuity S 0)
    (hS3 : PCStep S) : PiecewiseContinuity S 1 :=
  hS3 0 hOC1 (cd_one (S := S)) hPC0

/-! ## 5. Density of the good locus at level 2, and height normalisation

`GFD.dense_goodFiberLocus` (§0) is stated for families whose heights lie in `[-1,1]` and with
the `fiber` form of finiteness; the `preFibR` spelling used by the level-2 consumer
(`ChartFree.uf_two_of_dense_locConst'`) is the same set (`preFibR A x = rfib A x`), and the height
bound is transported along `pair y (mk1 t) = snocPt y t`. -/

/-- **The density at level 2, in the `preFibR`/`lastCoord` spelling** of the level-2 consumer. -/
theorem dense_goodLocus_two (hpc : OpenSubsetContinuityOC S 2)
    {A : Set (Space 3)} (hA : S.Definable 3 A)
    (hfin : ∀ y : Space 2, (preFibR A y).Finite)
    (hbdd : ∀ p ∈ A, lastCoord p ∈ Set.Icc (-1 : ℝ) 1) :
    Dense {x : Space 2 | ∀ t ∈ Set.Icc (-1 : ℝ) 1, GFD.NormalHeightG A x t} := by
  refine GFD.dense_goodFiberLocus (S := S) 2 hpc hA (fun y => ?_) ?_
  · exact (finite_rfib_iff A y).mp (hfin y)
  · rintro y t h
    have h' : snocPt y t ∈ A := by
      rw [← pair_one_snocPt]
      exact h
    rw [← lastCoord_snocPt y t]
    exact hbdd _ h'

/-! ## 8. The normality bridge at base dimension 2

If every height in the compact window `[-1,1]` is a normal point of a height-bounded definable
family `A ⊆ ℝ³` over the base point `x`, then the fibre count of `A` is locally constant at `x`.

The argument is the reference's `exists_local_fiberGraphs_of_normal` (`Chapter2/NormalFibers.lean`),
in this tree's chart-free vocabulary:

* at a height `t` of the fibre of `x` the normal point is a `GraphSlab` (the empty alternative is
  contradicted by `snocPt x t ∈ A`), which gives a base ball `d t`, a window radius `r t`, the
  *inner* radius `s t < r t` in which the unique fibre point must lie, and the ε-δ continuity
  clause;
* off the fibre, a normal point is an `EmptySlab`, which gives a base ball and a height window on
  which `A` is empty;
* the windows of the fibre heights cover a neighbourhood of the fibre, and the compact remainder
  `[-1,1] \ ⋃ windows` is covered by finitely many empty windows;
* hence near `x` the fibre of `y` is exactly the range of the sections `t ↦ u t y`, `t` in the
  fibre of `x`; the sections are injective near `x` by the ε-δ clause, so the counts agree. -/

/-- Reading a coordinate ball in `Space (n+1)` through `snocPt`. -/
theorem inBall_snocPt_iff {n : ℕ} (y x : Space n) (u t e : ℝ) :
    inBall (snocPt y u) (snocPt x t) e ↔ inBall y x e ∧ |u - t| < e := by
  constructor
  · intro h
    refine ⟨fun j => ?_, ?_⟩
    · have hh : |init (snocPt y u) j - init (snocPt x t) j| < e := h (Fin.castSucc j)
      rwa [init_snocPt, init_snocPt] at hh
    · have hh : |lastCoord (snocPt y u) - lastCoord (snocPt x t)| < e := h (Fin.last n)
      rwa [lastCoord_snocPt, lastCoord_snocPt] at hh
  · rintro ⟨h1, h2⟩ i
    refine Fin.lastCases ?_ ?_ i
    · show |lastCoord (snocPt y u) - lastCoord (snocPt x t)| < e
      simpa using h2
    · intro j
      show |init (snocPt y u) j - init (snocPt x t) j| < e
      simpa using h1 j

/-- **The compactness bridge at general base dimension `m`.** -/
theorem eventually_ncard_preFibR_eq_of_normalHeightG {m : ℕ} {A : Set (Space (m + 1))} {x : Space m}
    (hfin : ∀ y : Space m, (preFibR A y).Finite)
    (hbdd : ∀ p ∈ A, lastCoord p ∈ Set.Icc (-1 : ℝ) 1)
    (hnorm : ∀ t ∈ Set.Icc (-1 : ℝ) 1, GFD.NormalHeightG A x t) :
    ∀ᶠ y in 𝓝 x, (preFibR A y).ncard = (preFibR A x).ncard := by
  classical
  have hfinx : (preFibR A x).Finite := hfin x
  set F : Finset ℝ := hfinx.toFinset with hF
  have hFmem : ∀ s : ℝ, s ∈ F ↔ s ∈ preFibR A x := fun s => hfinx.mem_toFinset
  have hFIcc : ∀ s ∈ F, s ∈ Set.Icc (-1 : ℝ) 1 := by
    intro s hs
    have h := hbdd (snocPt x s) ((hFmem s).mp hs)
    rwa [lastCoord_snocPt] at h
  -- (1) graph data at every height of the fibre of `x`
  have hex : ∀ t : ↥F, ∃ (r s d : ℝ), 0 < d ∧ 0 < s ∧ s < r ∧
      (∀ y : Space m, inBall y x d → ∃! u : ℝ, |u - (t : ℝ)| < r ∧ snocPt y u ∈ A) ∧
      (∀ y : Space m, inBall y x d → ∀ u : ℝ, |u - (t : ℝ)| < r →
        snocPt y u ∈ A → |u - (t : ℝ)| < s) ∧
      (∀ y : Space m, inBall y x d → ∀ u : ℝ, |u - (t : ℝ)| < s →
        snocPt y u ∈ A → ∀ e : ℝ, 0 < e → ∃ dd : ℝ, 0 < dd ∧
          ∀ y' : Space m, inBall y' x d → inBall y' y dd → ∀ u' : ℝ,
            |u' - (t : ℝ)| < s → snocPt y' u' ∈ A → |u' - u| < e) := by
    rintro ⟨t, htF⟩
    have htmem : snocPt x t ∈ A := (hFmem t).mp htF
    have hnt := hnorm t (hFIcc t htF)
    rw [GFD.normalHeightG_iff] at hnt
    rcases hnt with ⟨e, he, hempty⟩ | ⟨-, r, s, d, hd, hs, hsr, huniq, hinner, hcont⟩
    · exfalso
      exact hempty (snocPt x t) (inBall.self _ he) htmem
    · refine ⟨r, s, d, hd, hs, hsr, ?_, ?_, ?_⟩
      · intro y hy
        have hy' : inBall y (init (snocPt x t)) d := by rwa [init_snocPt]
        simpa only [lastCoord_snocPt] using huniq y hy'
      · intro y hy u hu hAu
        have hy' : inBall y (init (snocPt x t)) d := by rwa [init_snocPt]
        have hu' : |u - lastCoord (snocPt x t)| < r := by
          rw [lastCoord_snocPt]; exact hu
        have h1 := hinner y hy' u hu' hAu
        rwa [lastCoord_snocPt] at h1
      · intro y hy u hu hAu e he
        have hy' : inBall y (init (snocPt x t)) d := by rwa [init_snocPt]
        have hu' : |u - lastCoord (snocPt x t)| < s := by
          rw [lastCoord_snocPt]; exact hu
        have h1 := hcont y hy' u hu' hAu e he
        simpa only [init_snocPt, lastCoord_snocPt] using h1
  choose r s d hd hs hsr huniq hinner hcont using hex
  -- (2) the section through a fibre height, defined on the base ball of radius `d t`
  set u : ↥F → Space m → ℝ := fun t y =>
    if h : inBall y x (d t) then Classical.choose (huniq t y h) else 0 with hu
  have hu_mem : ∀ (t : ↥F) (y : Space m) (h : inBall y x (d t)),
      |u t y - (t : ℝ)| < r t ∧ snocPt y (u t y) ∈ A := by
    intro t y h
    have hc := Classical.choose_spec (huniq t y h)
    rw [hu]
    simp only
    rw [dif_pos h]
    exact hc.1
  -- (3) the compact remainder of the height window
  set C : Set ℝ := Set.Icc (-1 : ℝ) 1 \ ⋃ t : ↥F, Metric.ball ((t : ℝ)) (r t) with hCdef
  have hCcompact : IsCompact C := isCompact_Icc.diff (isOpen_iUnion fun t => Metric.isOpen_ball)
  have hCmem : ∀ t ∈ C, t ∈ Set.Icc (-1 : ℝ) 1 := fun t ht => (hCdef ▸ ht).1
  have hCnotfib : ∀ t ∈ C, t ∉ preFibR A x := by
    intro t ht hmem
    have htF : t ∈ F := (hFmem t).mpr hmem
    have hout : t ∉ ⋃ t : ↥F, Metric.ball ((t : ℝ)) (r t) := (hCdef ▸ ht).2
    refine hout (Set.mem_iUnion.mpr ⟨⟨t, htF⟩, ?_⟩)
    rw [Metric.mem_ball, Real.dist_eq, sub_self, abs_zero]
    exact lt_trans (hs ⟨t, htF⟩) (hsr ⟨t, htF⟩)
  -- (4) empty slab data on the remainder
  have hex2 : ∀ t : C, ∃ ρ : ℝ, 0 < ρ ∧ ∀ y : Space m, inBall y x ρ → ∀ u : ℝ,
      |u - (t : ℝ)| < ρ → snocPt y u ∉ A := by
    rintro ⟨t, htC⟩
    have hnt := hnorm t (hCmem t htC)
    rw [GFD.normalHeightG_iff] at hnt
    rcases hnt with ⟨e, he, hempty⟩ | ⟨hpA, -⟩
    · refine ⟨e, he, fun y hy u hu hAu => hempty (snocPt y u) ?_ hAu⟩
      exact (inBall_snocPt_iff y x u t e).mpr ⟨hy, hu⟩
    · exact absurd hpA (hCnotfib t htC)
  choose ρ hρpos hρempty using hex2
  have hcover : C ⊆ ⋃ t : C, Metric.ball ((t : ℝ)) (ρ t) := by
    intro t ht
    refine Set.mem_iUnion.mpr ⟨⟨t, ht⟩, ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_self, abs_zero]
    exact hρpos ⟨t, ht⟩
  obtain ⟨T, hT⟩ := hCcompact.elim_finite_subcover
    (fun t : C => Metric.ball ((t : ℝ)) (ρ t)) (fun _ => Metric.isOpen_ball) hcover
  -- (5) the eventual statements
  have h_ev_U : ∀ᶠ y in 𝓝 x, ∀ t : ↥F, inBall y x (d t) :=
    Filter.eventually_all.mpr
      (fun t => (isOpen_inBall x (hd t)).mem_nhds (inBall.self x (hd t)))
  have h_ev_close : ∀ᶠ y in 𝓝 x, ∀ t : ↥F, |u t y - (t : ℝ)| < s t := by
    rw [Filter.eventually_all]
    intro t
    filter_upwards [h_ev_U] with y hy
    exact hinner t y (hy t) (u t y) (hu_mem t y (hy t)).1 (hu_mem t y (hy t)).2
  have h_ev_eps : ∀ (t : ↥F) (eps : ℝ), 0 < eps → ∀ᶠ y in 𝓝 x, |u t y - (t : ℝ)| < eps := by
    intro t eps heps
    have htmem : snocPt x t ∈ A := (hFmem t).mp t.2
    have hzero : |(t : ℝ) - (t : ℝ)| < s t := by
      rw [sub_self, abs_zero]; exact hs t
    obtain ⟨dd, hdd, hkey⟩ := hcont t x (inBall.self x (hd t)) t hzero htmem eps heps
    have hdd' : 0 < min (d t) dd := lt_min (hd t) hdd
    filter_upwards [(isOpen_inBall x hdd').mem_nhds (inBall.self x hdd')] with y hy
    exact hkey y (hy.mono (min_le_left _ _)) (hy.mono (min_le_right _ _)) (u t y)
      (hinner t y (hy.mono (min_le_left _ _)) (u t y)
        (hu_mem t y (hy.mono (min_le_left _ _))).1
        (hu_mem t y (hy.mono (min_le_left _ _))).2)
      (hu_mem t y (hy.mono (min_le_left _ _))).2
  have h_ev_distinct : ∀ᶠ y in 𝓝 x, ∀ p : ↥F × ↥F, p.1 ≠ p.2 → u p.1 y ≠ u p.2 y := by
    rw [Filter.eventually_all]
    rintro ⟨t, t'⟩
    by_cases h : t = t'
    · subst h
      filter_upwards with y
      simp
    · have htne : (t : ℝ) ≠ (t' : ℝ) := fun hh => h (Subtype.ext hh)
      have hpos : 0 < |(t : ℝ) - (t' : ℝ)| / 4 := by
        have h0 : 0 < |(t : ℝ) - (t' : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr htne)
        linarith
      filter_upwards [h_ev_eps t _ hpos, h_ev_eps t' _ hpos] with y h1 h2 hne heq
      exact hne (by
        have h3 : |(t : ℝ) - (t' : ℝ)| ≤ |(t : ℝ) - u t y| + |u t y - (t' : ℝ)| :=
          GFD.abs_sub_le_add _ _ _
        rw [abs_sub_comm (u t y) (t : ℝ)] at h1
        rw [← heq] at h2
        linarith)
  have h_ev_empty : ∀ᶠ y in 𝓝 x, ∀ t ∈ T, ∀ s : ℝ, |s - (t : ℝ)| < ρ t → snocPt y s ∉ A :=
    eventually_finset_all (fun t _ => Filter.mem_of_superset
      ((isOpen_inBall x (hρpos t)).mem_nhds (inBall.self x (hρpos t)))
      (fun y hy => hρempty t y hy))
  -- (6) the fibre of `y` is the range of the sections
  filter_upwards [h_ev_U, h_ev_close, h_ev_distinct, h_ev_empty] with y hyU hyclose hydist hyempty
  have hsub : preFibR A y ⊆ Set.range (fun t : ↥F => u t y) := by
    intro s hs
    have hsI : s ∈ Set.Icc (-1 : ℝ) 1 := by
      have h := hbdd (snocPt y s) hs
      rwa [lastCoord_snocPt] at h
    by_cases hcov : ∃ t : ↥F, |s - (t : ℝ)| < r t
    · obtain ⟨t, ht⟩ := hcov
      have heq : s = u t y :=
        ((huniq t y (hyU t)).unique ⟨(hu_mem t y (hyU t)).1, (hu_mem t y (hyU t)).2⟩
          ⟨ht, hs⟩).symm
      exact ⟨t, heq.symm⟩
    · exfalso
      have hsC : s ∈ C := by
        refine ⟨hsI, ?_⟩
        intro hmem
        obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hmem
        refine hcov ⟨t, ?_⟩
        rw [Metric.mem_ball, Real.dist_eq] at ht
        exact ht
      obtain ⟨t0, ht0T, ht0⟩ := Set.mem_iUnion₂.mp (hT hsC)
      have hlt : |s - (t0 : ℝ)| < ρ t0 := by
        rw [Metric.mem_ball, Real.dist_eq] at ht0
        simpa only [abs_sub_comm] using ht0
      exact hyempty t0 ht0T s hlt hs
  have hsup : Set.range (fun t : ↥F => u t y) ⊆ preFibR A y := by
    rintro s ⟨t, rfl⟩
    exact (hu_mem t y (hyU t)).2
  have hinj : Function.Injective (fun t : ↥F => u t y) := by
    intro a b hab
    by_contra hne
    exact hydist (a, b) hne hab
  have hset : preFibR A y = Set.range (fun t : ↥F => u t y) := Set.Subset.antisymm hsub hsup
  rw [hset, Set.ncard_range_of_injective hinj]
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact (Set.ncard_eq_toFinset_card (preFibR A x) hfinx).symm


/-- **The compactness bridge at base dimension two**, the `m = 2` instance. -/
theorem eventually_ncard_preFibR_eq_of_normalHeight {A : Set (Space 3)} {x : Space 2}
    (hfin : ∀ y : Space 2, (preFibR A y).Finite)
    (hbdd : ∀ p ∈ A, lastCoord p ∈ Set.Icc (-1 : ℝ) 1)
    (hnorm : ∀ t ∈ Set.Icc (-1 : ℝ) 1, GFD.NormalHeightG A x t) :
    ∀ᶠ y in 𝓝 x, (preFibR A y).ncard = (preFibR A x).ncard :=
  eventually_ncard_preFibR_eq_of_normalHeightG (m := 2) hfin hbdd hnorm

/-- **The normality bridge at every base dimension**, in locally-constant-count form. -/
theorem locConstCountFib_of_normalHeight {m : ℕ} {A : Set (Space (m + 1))} {x : Space m}
    (hfin : ∀ y : Space m, (preFibR A y).Finite)
    (hbdd : ∀ p ∈ A, lastCoord p ∈ Set.Icc (-1 : ℝ) 1)
    (hnorm : ∀ t ∈ Set.Icc (-1 : ℝ) 1, GFD.NormalHeightG A x t) :
    ∃ k : ℕ, ∀ᶠ y in 𝓝 x, (preFibR A y).ncard = k :=
  ⟨(preFibR A x).ncard, eventually_ncard_preFibR_eq_of_normalHeightG hfin hbdd hnorm⟩

/-- **The normality bridge at base dimension two**, in the `LocConstCountTwo` form consumed by
`ChartFree.uf_two_of_dense_locConst'`. -/
theorem locConstCountTwo_of_normalHeight {A : Set (Space 3)} {x : Space 2}
    (hfin : ∀ y : Space 2, (preFibR A y).Finite)
    (hbdd : ∀ p ∈ A, lastCoord p ∈ Set.Icc (-1 : ℝ) 1)
    (hnorm : ∀ t ∈ Set.Icc (-1 : ℝ) 1, GFD.NormalHeightG A x t) :
    LocConstCountTwo A x :=
  ⟨(preFibR A x).ncard, eventually_ncard_preFibR_eq_of_normalHeight hfin hbdd hnorm⟩

/-! ## 9. The general-`m` consumer of the density chain — the piece the level-2 regression shows is
missing at level 3

The regression of §3–§7 stops at `m = 2` for one reason only: uniform finiteness at base dimension
`m` needs a consumer *at that `m`* of the pattern

  (dense set of locally-constant fibre count) + (cell cover of `Space m` adapted to it) ⇒ `UF_m`,

and the tree has that consumer only at `m = 1` and `m = 2`.  The material below is that consumer at
every `m`, ported from `.ultramath/smxd8mulu/m4/UFm.lean` (member m4 of swarm `smxd8mulu`) into
this tree's vocabulary; the only change is the hypothesis on the geometric side, which is a
*single-set* adapted cell cover (`AdaptedCellCover`) rather than m4's `RefinedCD`, and the
normality-to-local-constancy bridge, which is §8 above.  Lower-dimensional cells are parametrised
by the tree's own `isCell_isCubeImage` (`Section3/CubeImage.lean`), so m4's region step is not
needed.

Names carried over from m4 are suffixed with `G` where this file also needs a `m = 2` instance
under the tree's own name (`ChartFree.LocConstCountTwo`). -/

def LocConstCountG {m : ℕ} (A : Set (Space (m + 1))) (x : Space m) : Prop :=
  ∃ k : ℕ, ∀ᶠ x' in 𝓝 x, (preFibR A x').ncard = k

/-- **A locally constant count is constant on a preconnected set of base points.** -/
theorem locConstCountG_eq_of_isPreconnected {m : ℕ} {A : Set (Space (m + 1))}
    {C : Set (Space m)} (hC : IsPreconnected C) (hlc : ∀ x ∈ C, LocConstCountG A x)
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

/-! ## 2. A full-dimensional cell adapted to `D` carries a constant count -/

/-- **The full-dimensional cell case.**  An open preconnected cell which meets a dense set of
locally-constant-count points and is adapted to it has bounded fibre count.  `IsOpen` comes from
`isCell_isOpen_iff` at a cell of full index, so no parametrisation of the cell is needed. -/
theorem fullDim_cellBound_of_dense_locConstG {m : ℕ} {A : Set (Space (m + 1))}
    {D : Set (Space m)} (hdense : Dense D) (hlc : ∀ x ∈ D, LocConstCountG A x)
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
  exact le_of_eq (locConstCountG_eq_of_isPreconnected hCpre (fun w hw => hlc w (hsub hw)) hz hyC)

/-! ## 3. A lower-dimensional cell, by pullback along its cube parametrisation -/

/-- **The fibre count is bounded over a cube image of lower dimension.**  The general-`m` form of
`ChartFree.fibreBound_of_cubeImage`: pull the family back along `φ : (0,1)^d → C` and use uniform
finiteness at the strictly lower base dimension `d`. -/
theorem uniformBound_of_cubeSurjection {m : ℕ}
    (hlower : ∀ d, d < m → ∀ (B : Set (Space (d + 1))), S.Definable (d + 1) B →
      (∀ p : Space d, (preFibR B p).Finite) → ∃ k : ℕ, ∀ p : Space d, (preFibR B p).ncard ≤ k)
    {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A)
    {C : Set (Space m)} {d : ℕ} (hd : d < m) {φ : Space d → Space m}
    (hφ : DMapOn S (unitCube d) φ) (hmap : ∀ x ∈ unitCube d, φ x ∈ C)
    (hsurj : C ⊆ φ '' unitCube d)
    (hmsg : ∀ y ∈ C, (preFibR A y).Finite) :
    ∃ k : ℕ, ∀ y ∈ C, (preFibR A y).ncard ≤ k := by
  have hfinD : ∀ x : Space d, (preFibR (baseFiberPreimage (unitCube d) φ A) x).Finite :=
    fun x => finite_baseFiberPreimage (D := unitCube d) (fun y hy => hmsg (φ y) (hmap y hy)) x
  obtain ⟨k, hk⟩ := hlower d hd (baseFiberPreimage (unitCube d) φ A)
    (definable_baseFiberPreimage (S := S) hφ hA) hfinD
  refine ⟨k, fun y hy => ?_⟩
  refine (baseFiberPreimage_card_le_iff (D := unitCube d) (C := C) hmap ?_ k).mp hk y hy
  rintro y hy
  obtain ⟨x, hx, hxeq⟩ := hsurj hy
  exact ⟨x, hx, hxeq⟩

/-- **The fibre count is bounded on every cell of index `< m`**, from `UF_d` at the lower base
dimensions (the reference's `hasUniformFiniteness_of_lowerDimensions`).  The parametrisation is
`isCell_isCubeImage_of_regionStep`, which is where `IsCubeImageRegionStep` is used. -/
theorem cell_fibreBound_of_index_lt (hstep : IsCubeImageRegionStep S) {m : ℕ}
    (hlower : ∀ d, d < m → ∀ (B : Set (Space (d + 1))), S.Definable (d + 1) B →
      (∀ p : Space d, (preFibR B p).Finite) → ∃ k : ℕ, ∀ p : Space d, (preFibR B p).ncard ≤ k)
    {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A)
    (hfin : ∀ x : Space m, (preFibR A x).Finite)
    {C : Set (Space m)} {d : ℕ} (hC : IsCell S m C d) (hd : d < m) :
    ∃ k : ℕ, ∀ y ∈ C, (preFibR A y).ncard ≤ k := by
  obtain ⟨φ, hφgraph, hmap, hsurj⟩ :=
    isCell_isCubeImage_of_regionStep (S := S) hstep m d C hC
  exact uniformBound_of_cubeSurjection hlower hA hd
    (definableMap_restrict S (definable_unitCube d) (dmapOn_univ_of_graphOf hφgraph)
      (subset_univ _)) hmap hsurj (fun y _ => hfin y)

/-! ## 4. The assembly -/

/-- **`UF_m` from a finite cell cover of `Space m` and a bound on its full-dimensional cells
alone.**  The lower-dimensional cells are handled by `cell_fibreBound_of_index_lt`, i.e. by uniform
finiteness at the strictly lower base dimensions.  This is the general-`m` form of
`ChartFree.uf_two_of_fullDimBound`. -/
theorem ufM_of_fullDimBound (hstep : IsCubeImageRegionStep S) {m : ℕ}
    (hlower : ∀ d, d < m → ∀ (B : Set (Space (d + 1))), S.Definable (d + 1) B →
      (∀ p : Space d, (preFibR B p).Finite) → ∃ k : ℕ, ∀ p : Space d, (preFibR B p).ncard ≤ k)
    {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A)
    (hfin : ∀ x : Space m, (preFibR A x).Finite)
    (Dc : Finset (Set (Space m)))
    (hcell : ∀ C ∈ Dc, ∃ d : ℕ, IsCell S m C d)
    (hcov : ∀ x : Space m, ∃ C ∈ Dc, x ∈ C)
    (hfull : ∀ C ∈ Dc, (∃ d : ℕ, IsCell S m C d ∧ d = m) →
      ∃ k : ℕ, ∀ x ∈ C, (preFibR A x).ncard ≤ k) :
    ∃ M : ℕ, ∀ x : Space m, (preFibR A x).ncard ≤ M := by
  refine exists_uniformBound_of_finite_cover (A := A) Dc hcov (fun C hC => ?_)
  obtain ⟨d, hd⟩ := hcell C hC
  by_cases hdm : d = m
  · exact hfull C hC ⟨d, hd, hdm⟩
  · have hdlt : d < m := by have h2 := isCell_index_le (S := S) hd; omega
    exact cell_fibreBound_of_index_lt hstep hlower hA hfin hd hdlt

/-- **`UF_m` from a dense set of locally-constant-count base points and a cell decomposition of
`Space m` adapted to it.**  Both chart-free inputs of the reference's uniform-finiteness step are
isolated here: the decomposition only has to be adapted to `D`, and the full-dimensional cells
only have to be open (supplied by `isCell_isOpen_iff`).

In the application `D` is the good locus `{x | ∀ t ∈ Icc (-1) 1, normalFiberPoint A x t}` of
`dense_goodFiberLocus`, and `hlc` is the compactness bridge from normality at every height of the
window to local constancy of the count. -/
theorem ufM_of_dense_locConstG (hstep : IsCubeImageRegionStep S) {m : ℕ}
    (hlower : ∀ d, d < m → ∀ (B : Set (Space (d + 1))), S.Definable (d + 1) B →
      (∀ p : Space d, (preFibR B p).Finite) → ∃ k : ℕ, ∀ p : Space d, (preFibR B p).ncard ≤ k)
    {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A)
    (hfin : ∀ x : Space m, (preFibR A x).Finite)
    {D : Set (Space m)} (hdense : Dense D) (hlc : ∀ x ∈ D, LocConstCountG A x)
    (Dc : Finset (Set (Space m)))
    (hcell : ∀ C ∈ Dc, ∃ d : ℕ, IsCell S m C d)
    (hcov : ∀ x : Space m, ∃ C ∈ Dc, x ∈ C)
    (hadapt : ∀ C ∈ Dc, C ⊆ D ∨ Disjoint C D) :
    ∃ M : ℕ, ∀ x : Space m, (preFibR A x).ncard ≤ M := by
  refine ufM_of_fullDimBound hstep hlower hA hfin Dc hcell hcov (fun C hC hfull => ?_)
  obtain ⟨d, hd, hdim⟩ := hfull
  exact fullDim_cellBound_of_dense_locConstG (A := A) hdense hlc
    (hdim ▸ IsCell.isPreconnected hd) (hdim ▸ IsCell.nonempty hd)
    ((isCell_isOpen_iff S hd).mpr hdim) (hadapt C hC)

/-! ## 5. From `UF_d` at the lower dimensions to the hypothesis `hlower` -/

/-- `UF_d` (`HasUniformFiniteness`, the `fiber` form) at every `d < m` gives the `preFibR` form
that the pullback step consumes. -/
theorem ufLower_preFibR {m : ℕ} (hlower : ∀ d, d < m → HasUniformFiniteness S d) :
    ∀ d, d < m → ∀ (B : Set (Space (d + 1))), S.Definable (d + 1) B →
      (∀ p : Space d, (preFibR B p).Finite) → ∃ k : ℕ, ∀ p : Space d, (preFibR B p).ncard ≤ k := by
  intro d hd B hB hfin
  obtain ⟨k, hk⟩ := hlower d hd (A := B) hB (fun p => (finite_preFibR_iff B p).mp (hfin p))
  exact ⟨k, fun p => by rw [ncard_preFibR]; exact hk p⟩

/-- **`UF_m` in the `fiber` form of the interface**, from the density chain at base dimension `m`:
a dense set `D` of locally-constant-count points and a cell decomposition of `Space m` adapted to
it, with `UF_d` for every `d < m`. -/
theorem ufM_fiber_of_dense_locConstG (hstep : IsCubeImageRegionStep S) {m : ℕ}
    (hlower : ∀ d, d < m → HasUniformFiniteness S d)
    {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A)
    (hfin : ∀ x : Space m, (fiber A x).Finite)
    {D : Set (Space m)} (hdense : Dense D) (hlc : ∀ x ∈ D, LocConstCountG A x)
    (Dc : Finset (Set (Space m)))
    (hcell : ∀ C ∈ Dc, ∃ d : ℕ, IsCell S m C d)
    (hcov : ∀ x : Space m, ∃ C ∈ Dc, x ∈ C)
    (hadapt : ∀ C ∈ Dc, C ⊆ D ∨ Disjoint C D) :
    ∃ M : ℕ, ∀ x : Space m, (fiber A x).ncard ≤ M := by
  obtain ⟨M, hM⟩ := ufM_of_dense_locConstG (S := S) hstep (ufLower_preFibR hlower) hA
    (fun x => (finite_preFibR_iff A x).mpr (hfin x)) hdense hlc Dc hcell hcov hadapt
  exact ⟨M, fun x => by rw [← ncard_preFibR]; exact hM x⟩

/-! ## 1. Coordinate bookkeeping

The auxiliary set lives in `Space (1 + (m+1))`, whose point we think of as `(t, x, s)`:
`t` is the *old* height (first coordinate), `x : Space m` are the base coordinates (indices

normality-to-local-constancy bridge jointly provide. -/
def DenseLocConstChain (S : OMinStructure) (m : ℕ) : Prop :=
  ∀ {B : Set (Space (m + 1))}, S.Definable (m + 1) B →
    (∀ x : Space m, (fiber B x).Finite) →
    (∀ p ∈ B, lastCoord p ∈ Set.Icc (-1 : ℝ) 1) →
    ∃ D : Set (Space m), Dense D ∧ (∀ x ∈ D, LocConstCountG B x) ∧
      ∃ Dc : Finset (Set (Space m)),
        (∀ C ∈ Dc, ∃ d : ℕ, IsCell S m C d) ∧
          (∀ x : Space m, ∃ C ∈ Dc, x ∈ C) ∧ (∀ C ∈ Dc, C ⊆ D ∨ Disjoint C D)

/-- **`UF_m` from the density chain**, unconditionally on the family: an arbitrary definable `A`
with finite fibres is first height-normalised (`unitFibR A` has all heights in `(-1,1)`), the
chain bounds the normalised family, and the counts are the same. -/
theorem hasUniformFiniteness_of_denseLocConstChain (hstep : IsCubeImageRegionStep S) {m : ℕ}
    (hchain : DenseLocConstChain S m) (hlower : ∀ d, d < m → HasUniformFiniteness S d) :
    HasUniformFiniteness S m := by
  intro A hA hfin
  have hfinR : ∀ x : Space m, (preFibR A x).Finite := fun x => (finite_preFibR_iff A x).mpr (hfin x)
  obtain ⟨D, hdense, hlc, Dc, hcell, hcov, hadapt⟩ :=
    hchain (definable_unitFibRM5 (S := S) hA)
      (fun x => (finite_preFibR_iff _ x).mp (finite_preFibR_unitFibRM5 hfinR x))
      (fun p hp => height_unitFibRM5 hp)
  obtain ⟨M, hM⟩ := ufM_of_dense_locConstG (S := S) hstep (ufLower_preFibR hlower)
    (definable_unitFibRM5 (S := S) hA)
    (fun x => finite_preFibR_unitFibRM5 hfinR x)
    hdense hlc Dc hcell hcov hadapt
  refine ⟨M, fun x => ?_⟩
  rw [← ncard_preFibR, ← ncard_preFibR_unitFibRM5]
  exact hM x

/-- **Uniform finiteness at every base dimension**, from the density chain at every base
dimension.  This is the form in which `h313` consumes it. -/
theorem hasUniformFiniteness_all_of_denseLocConstChain (hstep : IsCubeImageRegionStep S)
    (hchain : ∀ m, DenseLocConstChain S m) : ∀ m, HasUniformFiniteness S m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    exact hasUniformFiniteness_of_denseLocConstChain hstep (hchain m) (fun d hd => ih d hd)


/-! # Part IV. The cell-decomposition half of the chain is `RefinedCD S m`

The chain asks for a finite cell cover of `Space m` adapted to the dense set `D`.  That is exactly
what the tree's refined base decomposition `RefinedCD S m` (`Section3/LevelStep.lean`) supplies; we
only need to instantiate it at the singleton family `{D}` and the empty function family. -/

/-! ## 12. Adapted cell covers -/

/-- A finite cell cover of `Space m` adapted to a single definable set `D`. -/
def AdaptedCellCover (S : OMinStructure) (m : ℕ) (D : Set (Space m)) : Prop :=
  ∃ Dc : Finset (Set (Space m)),
    (∀ C ∈ Dc, ∃ d : ℕ, IsCell S m C d) ∧
      (∀ x : Space m, ∃ C ∈ Dc, x ∈ C) ∧ (∀ C ∈ Dc, C ⊆ D ∨ Disjoint C D)

/-- **`RefinedCD S m` gives an adapted cell cover of any single definable set.** -/
theorem adaptedCellCover_of_refinedCD (hCD : RefinedCD S m) {D : Set (Space m)}
    (hD : S.Definable m D) : AdaptedCellCover S m D := by
  classical
  obtain ⟨Dc, hcell, -, hcov, hadapt, -⟩ :=
    hCD Unit (fun _ => D) (fun _ => hD) Empty (fun i => i.elim)
      (fun i => i.elim) univ (definable_univ S m)
  exact ⟨Dc, hcell, hcov, fun C hC => hadapt () C hC⟩


/-! ## 10. The chain from the tree's density, the bridge, and a single-set adapted decomposition -/

/-- **The general-`m` density**, in the `preFibR`/`lastCoord` spelling the consumer uses. -/
theorem dense_goodLocusG (m : ℕ) (hpc : OpenSubsetContinuityOC S m)
    {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A)
    (hfin : ∀ y : Space m, (preFibR A y).Finite)
    (hbdd : ∀ p ∈ A, lastCoord p ∈ Set.Icc (-1 : ℝ) 1) :
    Dense {x : Space m | ∀ t ∈ Set.Icc (-1 : ℝ) 1, GFD.NormalHeightG A x t} := by
  refine GFD.dense_goodFiberLocus (S := S) m hpc hA (fun y => ?_) ?_
  · exact (finite_rfib_iff A y).mp (hfin y)
  · rintro y t h
    have h' : snocPt y t ∈ A := by
      rw [← pair_one_snocPt]
      exact h
    rw [← lastCoord_snocPt y t]
    exact hbdd _ h'

/-- A single-set adapted cell partition is an `AdaptedCellCover`. -/
theorem adaptedCellCover_of_isCellPartitionAdapted {m : ℕ} {D : Set (Space m)}
    {Dc : Finset (Set (Space m))} (h : IsCellPartitionAdapted S m Dc D) :
    AdaptedCellCover S m D := by
  obtain ⟨hcell, -, hcov, hpart⟩ := h
  exact ⟨Dc, hcell, hcov, hpart⟩

/-- **The density chain at `m`** from `OC_m`, definability of the good locus, and a single-set
adapted cell decomposition of `Space m`.  This is the exact hypothesis list the level-2 regression
uses at `m = 2`, with `CD_2` supplied unconditionally. -/
theorem denseLocConstChain_of (m : ℕ)
    (hpc : OpenSubsetContinuityOC S m)
    (hdef : ∀ {B : Set (Space (m + 1))}, S.Definable (m + 1) B →
      S.Definable m {x : Space m | ∀ t ∈ Set.Icc (-1 : ℝ) 1, GFD.NormalHeightG B x t})
    (hCD1 : ∀ (A : Set (Space m)), S.Definable m A →
      ∃ Dc : Finset (Set (Space m)), IsCellPartitionAdapted S m Dc A) :
    DenseLocConstChain S m := by
  intro B hB hfin hbdd
  have hfinR : ∀ y : Space m, (preFibR B y).Finite :=
    fun y => (finite_rfib_iff B y).mpr (hfin y)
  refine ⟨{x : Space m | ∀ t ∈ Set.Icc (-1 : ℝ) 1, GFD.NormalHeightG B x t},
    dense_goodLocusG (S := S) m hpc hB hfinR hbdd, ?_, ?_⟩
  · intro x hx
    exact locConstCountFib_of_normalHeight hfinR hbdd hx
  · obtain ⟨Dc, hDc⟩ := hCD1 _ (hdef hB)
    exact adaptedCellCover_of_isCellPartitionAdapted hDc

/-- **Uniform finiteness at every base dimension** from: open-subset continuity at every `m`,
definability of the good locus at every `m`, and single-set adapted cell decompositions at every
`m`.  No family-adapted decomposition (`RefinedCD`) and no cell chart is used. -/
theorem hasUniformFiniteness_all_of_dense_normal1
    (hpc : ∀ m : ℕ, OpenSubsetContinuityOC S m)
    (hdef : ∀ (m : ℕ) {B : Set (Space (m + 1))}, S.Definable (m + 1) B →
      S.Definable m {x : Space m | ∀ t ∈ Set.Icc (-1 : ℝ) 1, GFD.NormalHeightG B x t})
    (hCD1 : ∀ (m : ℕ) (A : Set (Space m)), S.Definable m A →
      ∃ Dc : Finset (Set (Space m)), IsCellPartitionAdapted S m Dc A) :
    ∀ m, HasUniformFiniteness S m :=
  hasUniformFiniteness_all_of_denseLocConstChain (isCubeImageRegionStep S)
    (fun m => denseLocConstChain_of (S := S) m (hpc m) (hdef m) (hCD1 m))

/-- **The `RefinedCD` form recovered**: with `RefinedCD` at every level (m4's hypothesis) the chain
still goes through, so nothing is lost. -/
theorem hasUniformFiniteness_all_of_dense_normal_refinedCD
    (hpc : ∀ m : ℕ, OpenSubsetContinuityOC S m)
    (hdef : ∀ (m : ℕ) {B : Set (Space (m + 1))}, S.Definable (m + 1) B →
      S.Definable m {x : Space m | ∀ t ∈ Set.Icc (-1 : ℝ) 1, GFD.NormalHeightG B x t})
    (hCD : ∀ m : ℕ, RefinedCD S m) :
    ∀ m, HasUniformFiniteness S m :=
  hasUniformFiniteness_all_of_dense_normal1 (S := S) hpc hdef
    (fun m A hA => cd_of_refinedBase (refinedBase_of_refinedCD (hCD m)) A hA)

/-- The same with the density hypothesis *exposed* instead of derived from `OC`: m4's
`hasUniformFiniteness_all_of_dense_normal`, with `NormalPtG` replaced by the tree's
`GFD.NormalHeightG` and the bridge supplied by §8. -/
theorem hasUniformFiniteness_all_of_dense_normalG
    (hdens : ∀ (m : ℕ) {B : Set (Space (m + 1))}, S.Definable (m + 1) B →
      (∀ x : Space m, (fiber B x).Finite) →
      (∀ p ∈ B, lastCoord p ∈ Set.Icc (-1 : ℝ) 1) →
      Dense {x : Space m | ∀ t ∈ Set.Icc (-1 : ℝ) 1, GFD.NormalHeightG B x t})
    (hdef : ∀ (m : ℕ) {B : Set (Space (m + 1))}, S.Definable (m + 1) B →
      S.Definable m {x : Space m | ∀ t ∈ Set.Icc (-1 : ℝ) 1, GFD.NormalHeightG B x t})
    (hCD1 : ∀ (m : ℕ) (A : Set (Space m)), S.Definable m A →
      ∃ Dc : Finset (Set (Space m)), IsCellPartitionAdapted S m Dc A) :
    ∀ m, HasUniformFiniteness S m := by
  refine hasUniformFiniteness_all_of_denseLocConstChain (isCubeImageRegionStep S) (fun m => ?_)
  intro B hB hfin hbdd
  have hfinR : ∀ y : Space m, (preFibR B y).Finite :=
    fun y => (finite_rfib_iff B y).mpr (hfin y)
  refine ⟨{x : Space m | ∀ t ∈ Set.Icc (-1 : ℝ) 1, GFD.NormalHeightG B x t},
    hdens m hB hfin hbdd, ?_, ?_⟩
  · intro x hx
    exact locConstCountFib_of_normalHeight hfinR hbdd hx
  · obtain ⟨Dc, hDc⟩ := hCD1 m _ (hdef m hB)
    exact adaptedCellCover_of_isCellPartitionAdapted hDc

/-! ## 7. `UF_2` from the level-2 chain

The inputs of the level-2 uniform-finiteness step are then all in place:

* `OC_2` from `S2` (§3) — feeds the density of the good locus,
* definability of the good locus from `S4`,
* the cell decomposition of `Space 2` adapted to that locus: `cd_two`, unconditional,
* the bridge "normal at every height of `[-1,1]` ⇒ fibre count locally constant", proved in §8.

The height bound `[-1,1]` that the density theorem needs is removed by `ufM_of_heightBoundedM5`
(§6). -/

/-- **The height-bounded case of `UF_2`** from the level-2 chain and the normality bridge. -/
theorem uf_two_heightBounded (hS2 : OCStep S) (hS4 : GoodLocusDefinableAll S) :
    ∀ (B : Set (Space 3)), S.Definable 3 B →
      (∀ p ∈ B, lastCoord p ∈ Set.Icc (-1 : ℝ) 1) →
      (∀ x : Space 2, (preFibR B x).Finite) →
      ∃ M : ℕ, ∀ x : Space 2, (preFibR B x).ncard ≤ M := by
  intro B hB hbdd hfinB
  have hpc : OpenSubsetContinuityOC S 2 := oc_two_of_steps hS2
  have hdens : Dense {x : Space 2 | ∀ t ∈ Set.Icc (-1 : ℝ) 1, GFD.NormalHeightG B x t} :=
    dense_goodLocus_two (S := S) hpc hB hfinB hbdd
  obtain ⟨Dc, hcell, -, hcov, hpart⟩ :=
    cd_two (S := S) {x : Space 2 | ∀ t ∈ Set.Icc (-1 : ℝ) 1, GFD.NormalHeightG B x t}
      (hS4 2 B hB)
  exact uf_two_of_dense_locConst' (S := S) (A := B)
    (D := {x : Space 2 | ∀ t ∈ Set.Icc (-1 : ℝ) 1, GFD.NormalHeightG B x t})
    hB hfinB hdens (fun x hx => locConstCountTwo_of_normalHeight hfinB hbdd hx) Dc hcell hcov (fun C hC => hpart C hC)

/-- **`UF_2`** from the level-2 chain; the height bound is removed by the ported height
normalisation (§6) and the normality bridge is §8. -/
theorem uf_two_of_steps (hS2 : OCStep S) (hS4 : GoodLocusDefinableAll S) :
    HasUniformFiniteness S 2 := by
  intro A hA hfin
  have hpre : ∀ x : Space 2, (preFibR A x).Finite :=
    fun x => (finite_rfib_iff A x).mpr (hfin x)
  obtain ⟨M, hM⟩ := ufM_of_heightBoundedM5 (S := S) (m := 2)
    (fun B hB hb hf => uf_two_heightBounded hS2 hS4 B hB hb hf) hA hpre
  exact ⟨M, fun x => by rw [← ncard_rfib_eq]; exact hM x⟩

/-! ## 9. The consumers at level 2: Theorem 3.6 at `n = 3` and Corollary 3.13 at `n = 3` -/

/-- **Theorem 3.6 at `n = 3`** from the level-2 chain, in the tree's own shape
(`theorem36Hypothesis_three`): the level-2 chain feeds the existing downstream machinery
unchanged. -/
theorem theorem36_three_of_steps (hS1 : PCGivesRefinedBase S) (hS2 : OCStep S) (hS3 : PCStep S)
    (hUF2 : HasUniformFiniteness S 2) :
    ∀ A : Set (Space 3), S.Definable 3 A →
      ∃ D : Finset (Set (Space 3)), IsCellPartitionAdapted S 3 D A :=
  theorem36Hypothesis_three (S := S) hUF2 (rb_two_of_steps hS1 hS2 hS3)

/-- **Corollary 3.13 at `n = 3`**: the number of connected components of the fibres of a definable
family over `Space 2` is uniformly bounded, from `CD_3` alone. -/
theorem h313_two_of_steps (hS1 : PCGivesRefinedBase S) (hS2 : OCStep S) (hS3 : PCStep S)
    (hUF2 : HasUniformFiniteness S 2) {W : Set (Space (2 + 1))}
    (hW : S.Definable (2 + 1) W) :
    ∃ M : ℕ, ∀ a : Space 2, ENat.card (ConnectedComponents ↥(fiber W a)) ≤ M := by
  obtain ⟨D, hcell, -, hcov, hpart⟩ :=
    theorem36Hypothesis_three (S := S) hUF2 (rb_two_of_steps hS1 hS2 hS3) W hW
  exact ⟨D.card,
    uniform_component_bound_of_cellFamily (S := S) D hcell (fun p _ => hcov p) hpart⟩

/-! ## 11. The single step, and the regression continued to level 3

`hasUniformFiniteness_of_chainStep` is the step the strong induction of the swarm's assembly
(direction S5) needs, in the hypothesis list that §10 justifies: `OC_m`, definability of the good
locus at `m`, a *single-set* adapted cell decomposition of `Space m`, and uniform finiteness at all
smaller base dimensions.

Level 3 then runs the whole interface once more, which is the regression's point: at level 3 there
is no unconditional `CD_3` in the tree, so `CD_3` must come out of the step theorem
`RefinedBase 2 → UF_2 → CD_3`, and the general consumer of §10 has to take over from the tree's
`m = 2` one.  Everything typechecks, so S1–S4's level shift survives the second level. -/

/-- **The uniform-finiteness step** in the form consumed by a strong induction on the base
dimension. -/
theorem hasUniformFiniteness_of_chainStep (m : ℕ)
    (hpc : OpenSubsetContinuityOC S m)
    (hdef : ∀ {B : Set (Space (m + 1))}, S.Definable (m + 1) B →
      S.Definable m {x : Space m | ∀ t ∈ Set.Icc (-1 : ℝ) 1, GFD.NormalHeightG B x t})
    (hCD1 : ∀ (A : Set (Space m)), S.Definable m A →
      ∃ Dc : Finset (Set (Space m)), IsCellPartitionAdapted S m Dc A)
    (hlower : ∀ d, d < m → HasUniformFiniteness S d) :
    HasUniformFiniteness S m :=
  hasUniformFiniteness_of_denseLocConstChain (S := S) (isCubeImageRegionStep S)
    (denseLocConstChain_of (S := S) m hpc hdef hCD1) hlower

/-- **`CD_3`** from the level-2 chain: `RefinedBase 2` and `UF_2` through the tree's step
theorem. -/
theorem cd_three (hS1 : PCGivesRefinedBase S) (hS2 : OCStep S) (hS3 : PCStep S)
    (hS4 : GoodLocusDefinableAll S) :
    ∀ A : Set (Space 3), S.Definable 3 A →
      ∃ D : Finset (Set (Space 3)), IsCellPartitionAdapted S 3 D A :=
  cdSucc_of_refinedBase_uf (S := S) (m := 2) (rb_two_of_steps hS1 hS2 hS3)
    (uf_two_of_steps hS2 hS4)

/-- **`OC_3`** from `S2` at `m = 2` and `CD_3`. -/
theorem oc_three_of_steps (hS2 : OCStep S)
    (hcd3 : ∀ A : Set (Space 3), S.Definable 3 A →
      ∃ D : Finset (Set (Space 3)), IsCellPartitionAdapted S 3 D A) :
    OpenSubsetContinuityOC S 3 :=
  hS2 2 (oc_two_of_steps hS2) hcd3

/-- **`PC_3`** from `S3` at `m = 2`. -/
theorem pc_three_of_steps (hS1 : PCGivesRefinedBase S) (hS2 : OCStep S) (hS3 : PCStep S)
    (hS4 : GoodLocusDefinableAll S) :
    PiecewiseContinuity S 3 :=
  hS3 2 (oc_three_of_steps hS2 (cd_three hS1 hS2 hS3 hS4)) (cd_three hS1 hS2 hS3 hS4)
    (pc_two_of_steps hS2 hS3)

/-- **`UF_3`** from the interface — the first level at which the tree has no unconditional cell
decomposition and the general consumer of §10 is needed. -/
theorem uf_three_of_steps (hS1 : PCGivesRefinedBase S) (hS2 : OCStep S) (hS3 : PCStep S)
    (hS4 : GoodLocusDefinableAll S) :
    HasUniformFiniteness S 3 :=
  hasUniformFiniteness_of_chainStep (S := S) 3 (oc_three_of_steps hS2 (cd_three hS1 hS2 hS3 hS4))
    (fun {B} hB => hS4 3 B hB) (cd_three hS1 hS2 hS3 hS4)
    (fun d hd => by
      interval_cases d
      · exact hasUniformFiniteness_zero (S := S)
      · exact hasUniformFiniteness_one (S := S)
      · exact uf_two_of_steps hS2 hS4)

/-- **`RefinedBase 3`** from `S1` at `m = 3`. -/
theorem rb_three_of_steps (hS1 : PCGivesRefinedBase S) (hS2 : OCStep S) (hS3 : PCStep S)
    (hS4 : GoodLocusDefinableAll S) :
    RefinedBase S 3 :=
  hS1 3 (pc_three_of_steps hS1 hS2 hS3 hS4)

/-- **`CellDecompositionFam 3`**. -/
theorem cdFam_three_of_steps (hS1 : PCGivesRefinedBase S) (hS2 : OCStep S) (hS3 : PCStep S)
    (hS4 : GoodLocusDefinableAll S) :
    CellDecompositionFam S 3 :=
  cdFam_of_refinedBase (rb_three_of_steps hS1 hS2 hS3 hS4)

/-- **Theorem 3.6 at `n = 4`** from the interface. -/
theorem theorem36_four_of_steps (hS1 : PCGivesRefinedBase S) (hS2 : OCStep S) (hS3 : PCStep S)
    (hS4 : GoodLocusDefinableAll S) :
    ∀ A : Set (Space 4), S.Definable 4 A →
      ∃ D : Finset (Set (Space 4)), IsCellPartitionAdapted S 4 D A :=
  cdSucc_of_refinedBase_uf (S := S) (m := 3) (rb_three_of_steps hS1 hS2 hS3 hS4)
    (uf_three_of_steps hS1 hS2 hS3 hS4)

/-- **Corollary 3.13 at `n = 4`**: uniform component bound for definable families over `Space 3`. -/
theorem h313_three_of_steps (hS1 : PCGivesRefinedBase S) (hS2 : OCStep S) (hS3 : PCStep S)
    (hS4 : GoodLocusDefinableAll S) {W : Set (Space (3 + 1))} (hW : S.Definable (3 + 1) W) :
    ∃ M : ℕ, ∀ a : Space 3, ENat.card (ConnectedComponents ↥(fiber W a)) ≤ M := by
  obtain ⟨D, hcell, -, hcov, hpart⟩ := theorem36_four_of_steps hS1 hS2 hS3 hS4 W hW
  exact ⟨D.card,
    uniform_component_bound_of_cellFamily (S := S) D hcell (fun p _ => hcov p) hpart⟩

/-! ## 12. The level-2 result again, through the general consumer — the agreement check

`uf_two_of_steps` (§7) uses the tree's own `m = 2` consumer `ChartFree.uf_two_of_dense_locConst'`;
`uf_two_via_general` below uses the general-`m` consumer of §10 instead.  Both prove
`HasUniformFiniteness S 2` from the same interface hypotheses, so the general port and the tree's
`m = 2` material agree; no interface error. -/

/-- **`UF_2` from the general consumer**, independently of `ChartFree.uf_two_of_dense_locConst'`. -/
theorem uf_two_via_general (hS2 : OCStep S) (hS4 : GoodLocusDefinableAll S) :
    HasUniformFiniteness S 2 :=
  hasUniformFiniteness_of_chainStep (S := S) 2 (oc_two_of_steps hS2)
    (fun {B} hB => hS4 2 B hB) (cd_two (S := S))
    (fun d hd => by
      interval_cases d
      · exact hasUniformFiniteness_zero (S := S)
      · exact hasUniformFiniteness_one (S := S))

end
end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.ufM_of_heightBoundedM5
#print axioms CountingOMinimal.ufM_of_heightBoundedM5_fiber
#print axioms CountingOMinimal.cdSucc_of_refinedBase_uf
#print axioms CountingOMinimal.cd_two
#print axioms CountingOMinimal.cd_one
#print axioms CountingOMinimal.oc_two_of_steps
#print axioms CountingOMinimal.pc_two_of_steps
#print axioms CountingOMinimal.rb_two_of_steps
#print axioms CountingOMinimal.cdFam_two_of_steps
#print axioms CountingOMinimal.cd_two_of_steps
#print axioms CountingOMinimal.rb_one_via_hS1
#print axioms CountingOMinimal.oc_one_via_hS2
#print axioms CountingOMinimal.pc_one_via_hS3
#print axioms CountingOMinimal.dense_goodLocus_two
#print axioms CountingOMinimal.inBall_snocPt_iff
#print axioms CountingOMinimal.eventually_ncard_preFibR_eq_of_normalHeightG
#print axioms CountingOMinimal.locConstCountFib_of_normalHeight
#print axioms CountingOMinimal.eventually_ncard_preFibR_eq_of_normalHeight
#print axioms CountingOMinimal.locConstCountTwo_of_normalHeight
#print axioms CountingOMinimal.uf_two_heightBounded
#print axioms CountingOMinimal.uf_two_of_steps
#print axioms CountingOMinimal.locConstCountG_eq_of_isPreconnected
#print axioms CountingOMinimal.uniformBound_of_cubeSurjection
#print axioms CountingOMinimal.cell_fibreBound_of_index_lt
#print axioms CountingOMinimal.ufM_of_dense_locConstG
#print axioms CountingOMinimal.ufM_fiber_of_dense_locConstG
#print axioms CountingOMinimal.hasUniformFiniteness_of_denseLocConstChain
#print axioms CountingOMinimal.hasUniformFiniteness_all_of_denseLocConstChain
#print axioms CountingOMinimal.dense_goodLocusG
#print axioms CountingOMinimal.denseLocConstChain_of
#print axioms CountingOMinimal.hasUniformFiniteness_all_of_dense_normal1
#print axioms CountingOMinimal.hasUniformFiniteness_all_of_dense_normal_refinedCD
#print axioms CountingOMinimal.hasUniformFiniteness_all_of_dense_normalG
#print axioms CountingOMinimal.hasUniformFiniteness_of_chainStep
#print axioms CountingOMinimal.cd_three
#print axioms CountingOMinimal.oc_three_of_steps
#print axioms CountingOMinimal.pc_three_of_steps
#print axioms CountingOMinimal.uf_three_of_steps
#print axioms CountingOMinimal.rb_three_of_steps
#print axioms CountingOMinimal.cdFam_three_of_steps
#print axioms CountingOMinimal.theorem36_four_of_steps
#print axioms CountingOMinimal.h313_three_of_steps
#print axioms CountingOMinimal.uf_two_via_general
#print axioms CountingOMinimal.theorem36_three_of_steps
#print axioms CountingOMinimal.h313_two_of_steps
