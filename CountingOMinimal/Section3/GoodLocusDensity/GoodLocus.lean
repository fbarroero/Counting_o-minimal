/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# The good locus is dense at every base dimension: `dense_goodFiberLocus`

Follows the argument of `tonysf/lean-OMIN` (v4.30.0-rc1); the Lean code was written for this
repository: see `NOTICE`.
-/
import CountingOMinimal.Section3.GoodLocusDensity.Main

open Set Function
open Classical
open scoped Topology

namespace CountingOMinimal
namespace GFD

noncomputable section

variable {m : ℕ}
variable {S : OMinStructure}

/-! ## 1. `β` is globally definable

Outside the bad locus the set of non-normal heights is empty, so `β = sInf ∅ = 0` there; hence
the *unrestricted* graph of `β` is definable.  This is the hypothesis shape that
`definableFiberNeighborsK` (`Section3/FibreExtremaK.lean`) asks for. -/

theorem beta_of_not_bad {A : Set (Space (m + 1))} {x : Space m} (hx : x ∉ badLocus A) :
    beta A x = 0 := by
  have hempty : nonNormalHeights A x = ∅ := by
    ext t
    simp only [mem_nonNormalHeights, mem_empty_iff_false, iff_false, not_and]
    intro ht hn
    refine hx (mem_badLocus.mpr ⟨t, ?_, hn⟩)
    simpa [heightIcc] using ht
  rw [beta, hempty, Real.sInf_empty]

theorem definable_beta_global (S : OMinStructure) {A : Set (Space (m + 1))}
    (hA : S.Definable (m + 1) A) :
    S.Definable (m + 1) {p : Space (m + 1) | lastCoord p = beta A (init p)} := by
  have hbad : S.Definable (m + 1) {p : Space (m + 1) | init p ∈ badLocus A} :=
    S.definable_cons m (definable_badLocus (S := S) (m := m) hA)
  have h1 : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∈ badLocus A ∧ lastCoord p = beta A (init p)} := by
    have h := definable_betaGraph (S := S) (m := m) hA
    rw [betaGraph_eq] at h
    convert h using 1
    ext p
    simp only [mem_ofPred_eq]
    tauto
  have hzero : S.Definable (m + 1) {p : Space (m + 1) | lastCoord p = 0} := by
    have hlt1 : S.Definable (m + 1) {p : Space (m + 1) | lastCoord p < 0} := by
      have h := def_coord_lt_const (S := S) (Fin.last m) (0 : ℝ)
      simpa [lastCoord] using h
    have hlt2 : S.Definable (m + 1) {p : Space (m + 1) | 0 < lastCoord p} := by
      have h := definable_lt_coord_const (S := S) (0 : ℝ) (Fin.last m)
      simpa [lastCoord] using h
    have hset : {p : Space (m + 1) | lastCoord p = 0}
        = ({p : Space (m + 1) | lastCoord p < 0})ᶜ ∩
          ({p : Space (m + 1) | 0 < lastCoord p})ᶜ := by
      ext p
      simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, not_lt]
      constructor
      · intro h; constructor <;> linarith
      · rintro ⟨h1, h2⟩; linarith
    rw [hset]
    exact lemma_3_1_i_proof S (S.definable_compl _ hlt1) (S.definable_compl _ hlt2)
  have h2 : S.Definable (m + 1) {p : Space (m + 1) |
      init p ∉ badLocus A ∧ lastCoord p = 0} :=
    lemma_3_1_i_proof S (S.definable_compl _ hbad) hzero
  have hunion : S.Definable (m + 1)
      ({p : Space (m + 1) | init p ∈ badLocus A ∧ lastCoord p = beta A (init p)} ∪
        {p : Space (m + 1) | init p ∉ badLocus A ∧ lastCoord p = 0}) :=
    S.definable_union _ h1 h2
  have hset : ({p : Space (m + 1) | init p ∈ badLocus A ∧ lastCoord p = beta A (init p)} ∪
        {p : Space (m + 1) | init p ∉ badLocus A ∧ lastCoord p = 0})
      = {p : Space (m + 1) | lastCoord p = beta A (init p)} := by
    ext p
    simp only [mem_ofPred_eq, mem_union]
    constructor
    · rintro (⟨hb, he⟩ | ⟨hnb, hz⟩)
      · exact he
      · rw [hz, beta_of_not_bad hnb]
    · intro h
      by_cases hb : init p ∈ badLocus A
      · exact Or.inl ⟨hb, h⟩
      · exact Or.inr ⟨hb, by rw [h, beta_of_not_bad hb]⟩
  rw [← hset]
  exact hunion

/-! ## 2. The vertical fibres of `vfibK` are finite -/

theorem finite_vfibK {A : Set (Space (m + 1))} (hfin : ∀ y : Space m, (fiber A y).Finite)
    (x : Space m) : (vfibK A x).Finite := by
  haveI : Finite (fiber A x) := hfin x
  have hpair : ∀ t : ℝ, pair x (mk1 t) = snocPt x t := by
    intro t
    simpa [mk1] using pair_one_snocPt x t
  have hinj : Function.Injective (fun (t : vfibK A x) =>
      (⟨mk1 (t : ℝ), by rw [mem_fiber, hpair]; exact t.2⟩ : fiber A x)) := by
    intro a b hab
    exact Subtype.ext (by simpa [mk1] using congrFun (congrArg Subtype.val hab) 0)
  exact Finite.of_injective _ hinj

/-! ## 3. The target -/

/-- **The good locus is dense at general base dimension `m`** — lean-OMIN's
`OMinStructure.dense_goodFiberLocus` (`LeanOMIN/Chapter2/GoodFiberDensity.lean`), at this tree's
interface.

The composite: `dense_normalHeight` (`Main.lean`, this directory) supplies the whole density
argument with the fibre neighbours as hypotheses; `definableFiberNeighborsK` (`Section3/FibreExtremaK.lean`) supplies the
neighbours `lo`, `hi` and their gap property at general `m`. -/
theorem dense_goodFiberLocus (S : OMinStructure) (m : ℕ)
    (hpc : OpenSubsetContinuityOC S m)
    {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A)
    (hfin : ∀ y : Space m, (fiber A y).Finite)
    (hbounded : ∀ ⦃y : Space m⦄ ⦃t : ℝ⦄, pair y (mk1 t) ∈ A → t ∈ Set.Icc (-1 : ℝ) 1) :
    Dense {x : Space m | ∀ t ∈ Set.Icc (-1 : ℝ) 1, NormalHeightG A x t} := by
  obtain ⟨lo, hi, hlodef, hhidef, hgap⟩ :=
    definableFiberNeighborsK (S := S) (K := m) hA (definable_badLocus (S := S) (m := m) hA)
      (definable_beta_global (S := S) (m := m) hA) (finite_vfibK hfin)
  have hlodef' : DRealOn S m (badLocus A) lo := by
    rw [dRealOn_iff]
    have h := hlodef
    rw [graphOnB] at h
    exact h
  have hhidef' : DRealOn S m (badLocus A) hi := by
    rw [dRealOn_iff]
    have h := hhidef
    rw [graphOnB] at h
    exact h
  exact dense_normalHeight (S := S) (m := m) hA hpc hlodef' hhidef' hgap

end
end GFD
end CountingOMinimal
