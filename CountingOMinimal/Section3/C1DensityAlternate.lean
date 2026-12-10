/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §3: an independent proof that the C¹ locus is dense in dimension two

Paper context: §5, Proposition 5.6.  The primary proof is `Section3/C1Density.lean`
(`openSubsetContDiffOC_all`, every dimension).  This file is a **second, independent** proof of the
dimension-two case, kept for cross-validation the way the two Minkowski proofs are kept:

* `denseDifferentiableOC_two` — the partial-differentiability locus of a definable `f : Space 2 → ℝ`
  meets every nonempty definable open set;
* `denseContDiffOC_two`, `openSubsetContDiffOC_two` — the C¹ locus is dense, hence
  `OpenSubsetContDiffOC S 2`;
* `piecewiseContDiff_two_proved` — the dimension-two C¹ cell decomposition.

Route: definable coordinate slices (`dmapOn_updateSlice`, `definable_graphOn_updateSlice`), the
definability and density of each coordinate partial's differentiability locus
(`definable_differentiableAtCoord_locus`, `dense_differentiableAtCoord`), definability of the
partial derivatives' graphs, an open piece on which all partials are regular
(`exists_open_subset_partialDeriv_regular`), and `differentiableAt_two_of_partialDeriv_regular` to
pass from regular partials to a total derivative.

Provenance: swarm `smxek4d9l`, member m8; declarations are in the namespace `C1DensityAlt` to avoid
clashing with the primary proof.  Every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section3.FDerivDefinable
import CountingOMinimal.Section3.CR.Main
import Mathlib.Analysis.Calculus.FDeriv.Partial

open Set Function Filter Topology
open scoped BigOperators

namespace CountingOMinimal
namespace C1DensityAlt

open CountingOMinimal.DefinableFDeriv

noncomputable section

variable {S : OMinStructure}

/-- The line through `x` parallel to coordinate `i`, parametrized by `Space 1`. -/
def updateSlice {n : ℕ} (x : Space n) (i : Fin n) (t : Space 1) : Space n :=
  Function.update x i (t 0)

/-- Fixed coordinate lines are definable maps. -/
theorem dmapOn_updateSlice (S : OMinStructure) {n : ℕ} (x : Space n) (i : Fin n) :
    DMapOn S univ (updateSlice x i) := by
  classical
  apply dmapOn_univ_of_graphOf
  let out : Fin n → Fin (1 + n) := fun j => Fin.natAdd 1 j
  let input : Fin (1 + n) := Fin.castAdd n (0 : Fin 1)
  let atom : Fin n → Set (Space (1 + n)) := fun j =>
    if j = i then {q | q (out j) = q input} else {q | q (out j) = x j}
  have hset : graphOf (updateSlice x i) = ⋂ j, atom j := by
    ext q
    simp only [graphOf, Set.mem_iInter, mem_ofPred_eq]
    constructor
    · intro hq j
      by_cases hji : j = i
      · subst j
        simp only [atom, if_pos rfl]
        have h := congrFun hq i
        simpa [updateSlice, out, input, fst, snd] using h.symm
      · simp only [atom, if_neg hji]
        have h := congrFun hq j
        simpa [updateSlice, Function.update, hji, out, fst, snd] using h.symm
    · intro hq
      funext j
      have h := hq j
      by_cases hji : j = i
      · subst j
        simp only [atom, if_pos rfl] at h
        simpa [updateSlice, out, input, fst, snd] using h.symm
      · simp only [atom, if_neg hji] at h
        simpa [updateSlice, Function.update, hji, out, fst, snd] using h.symm
  rw [hset]
  apply definable_setOf_forall S
  intro j
  by_cases hji : j = i
  · subst j
    simp only [atom, if_pos rfl]
    exact S.definable_eq _ (out i) input
  · simp only [atom, if_neg hji]
    exact definable_coord_eq_constPC (S := S) (out j) (x j)

/-- Definability of the scalar function read along a fixed coordinate line. -/
theorem definable_graphOn_updateSlice {n : ℕ} {f : Space n → ℝ}
    (hf : S.Definable (n + 1) (graphOn f)) (x : Space n) (i : Fin n) :
    S.Definable 2 (graphOn (fun t : Space 1 => f (updateSlice x i t))) := by
  exact definable_graphOn_comp' (dmapOn_updateSlice S x i) hf

/-- Fixed coordinate lines are continuous. -/
theorem continuous_updateSlice {n : ℕ} (x : Space n) (i : Fin n) :
    Continuous (updateSlice x i) := by
  apply continuous_pi
  intro j
  by_cases hji : j = i
  · subst j
    simpa [updateSlice] using (continuous_apply (0 : Fin 1) :
      Continuous (fun t : Space 1 => t 0))
  · simpa [updateSlice, Function.update, hji] using
      (continuous_const : Continuous (fun _ : Space 1 => x j))

/-- Ordinary differentiability along one coordinate line. -/
def DifferentiableAtCoord {n : ℕ} (f : Space n → ℝ) (x : Space n) (i : Fin n) : Prop :=
  DifferentiableAt ℝ (fun t : ℝ => f (Function.update x i t)) (x i)

/-- Every coordinate-differentiability locus is definable. -/
theorem definable_differentiableAtCoord_locus {n : ℕ} {f : Space n → ℝ}
    (hf : S.Definable (n + 1) (graphOn f)) (i : Fin n) :
    S.Definable n {x : Space n | DifferentiableAtCoord f x i} := by
  have hp := definable_projLast S (m := n) 1 (definable_hasDerivAt_update_graph S hf i)
  have hset : {x : Space n | ∃ z : Space 1, pair x z ∈ {u : Space (n + 1) |
      HasDerivAt (fun t => f (Function.update (init u) i t)) (lastCoord u) (init u i)}} =
      {x : Space n | DifferentiableAtCoord f x i} := by
    ext x
    constructor
    · rintro ⟨z, hz⟩
      have hz' : HasDerivAt (fun t => f (Function.update x i t)) (z 0) (x i) := by
        simpa using hz
      exact hz'.differentiableAt
    · intro hx
      refine ⟨fun _ => deriv (fun t : ℝ => f (Function.update x i t)) (x i), ?_⟩
      simpa using hx.hasDerivAt
  rw [← hset]
  exact hp

/-- One-variable C¹ density implies dense differentiability on every fixed
coordinate line, hence density of each coordinate-differentiability locus. -/
theorem dense_differentiableAtCoord {n : ℕ} {f : Space n → ℝ}
    (hf : S.Definable (n + 1) (graphOn f)) (i : Fin n) :
    Dense {x : Space n | DifferentiableAtCoord f x i} := by
  rw [dense_iff_inter_open]
  intro U hUopen hUne
  obtain ⟨x, hxU⟩ := hUne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUopen x hxU
  let B : Set (Space n) := Metric.ball x r
  let V : Set (Space 1) := updateSlice x i ⁻¹' B
  have hBdef : S.Definable n B := definable_ball (S := S) x hr
  have hVdef0 := definableMap_preimage S (dmapOn_updateSlice S x i) hBdef
  have hVdef : S.Definable 1 V := by
    convert hVdef0 using 2
    ext t
    simp [V, updateSlice]
  have hVopen : IsOpen V := (Metric.isOpen_ball).preimage (continuous_updateSlice x i)
  let t0 : Space 1 := fun _ => x i
  have ht0 : t0 ∈ V := by
    change updateSlice x i t0 ∈ B
    rw [show updateSlice x i t0 = x by simp [updateSlice, t0]]
    exact Metric.mem_ball_self hr
  have hVne : V.Nonempty := ⟨t0, ht0⟩
  obtain ⟨t, htV, htC1⟩ := denseContDiffOC_one S
    (fun t : Space 1 => f (updateSlice x i t))
    (definable_graphOn_updateSlice hf x i) V hVdef hVopen hVne
  let y : Space n := updateSlice x i t
  have hyB : y ∈ B := htV
  refine ⟨y, hball hyB, ?_⟩
  have hκ : ContDiffAt ℝ 1 (fun a : ℝ => (fun _ : Fin 1 => a)) (t 0) :=
    (contDiff_pi.mpr (fun _ => contDiff_id)).contDiffAt
  have ht_eq : (fun _ : Fin 1 => t 0) = t := (space1_eq t).symm
  have htC1' : ContDiffAt ℝ 1 (fun t : Space 1 => f (updateSlice x i t))
      (fun _ : Fin 1 => t 0) := by
    rw [ht_eq]
    exact htC1
  have hcomp := htC1'.comp (t 0) hκ
  have hd := hcomp.differentiableAt (by norm_num)
  change DifferentiableAtCoord f y i
  unfold DifferentiableAtCoord
  simpa [DifferentiableAtCoord, realFun, Function.comp_def, y, updateSlice,
    Function.update_idem] using hd


/-- Totalized ordinary derivative in coordinate `i`. -/
def partialDeriv {n : ℕ} (f : Space n → ℝ) (x : Space n) (i : Fin n) : ℝ :=
  deriv (fun t : ℝ => f (Function.update x i t)) (x i)

/-- The totalized coordinate derivative has a definable graph. -/
theorem definable_partialDeriv_graph {n : ℕ} {f : Space n → ℝ}
    (hf : S.Definable (n + 1) (graphOn f)) (i : Fin n) :
    S.Definable (n + 1) (graphOn (fun x => partialDeriv f x i)) := by
  classical
  let D : Set (Space n) := {x : Space n | DifferentiableAtCoord f x i}
  let R : Set (Space (n + 1)) := {u : Space (n + 1) |
    HasDerivAt (fun t => f (Function.update (init u) i t)) (lastCoord u) (init u i)}
  have hDdef : S.Definable n D := definable_differentiableAtCoord_locus hf i
  have hRdef : S.Definable (n + 1) R := definable_hasDerivAt_update_graph S hf i
  have hbad : S.Definable (n + 1) {u : Space (n + 1) | init u ∈ Dᶜ} :=
    S.definable_cons n (S.definable_compl n hDdef)
  have hzero : S.Definable (n + 1) {u : Space (n + 1) | lastCoord u = 0} := by
    exact definable_coord_eq_constPC (S := S) (Fin.natAdd n (0 : Fin 1)) 0
  have hset : graphOn (fun x => partialDeriv f x i) =
      R ∪ ({u : Space (n + 1) | init u ∈ Dᶜ} ∩
        {u : Space (n + 1) | lastCoord u = 0}) := by
    ext u
    by_cases hd : DifferentiableAtCoord f (init u) i
    · constructor
      · intro hu
        apply Or.inl
        change HasDerivAt (fun t => f (Function.update (init u) i t))
          (lastCoord u) (init u i)
        change partialDeriv f (init u) i = lastCoord u at hu
        rw [← hu]
        exact hd.hasDerivAt
      · intro hu
        rcases hu with hu | hu
        · change partialDeriv f (init u) i = lastCoord u
          exact hu.deriv
        · exact (hu.1 hd).elim
    · have hd0 : partialDeriv f (init u) i = 0 := by
        exact deriv_zero_of_not_differentiableAt hd
      constructor
      · intro hu
        apply Or.inr
        refine ⟨hd, ?_⟩
        change partialDeriv f (init u) i = lastCoord u at hu
        change lastCoord u = 0
        rw [← hu]
        exact hd0
      · intro hu
        rcases hu with hu | hu
        · exact (hd hu.differentiableAt).elim
        · change partialDeriv f (init u) i = lastCoord u
          rw [hd0]
          exact hu.2.symm
  rw [hset]
  exact S.definable_union _ hRdef (lemma_3_1_i_proof S hbad hzero)

/-- A dense definable set contains an open piece inside any prescribed
nonempty definable open set, after cell decomposition. -/
theorem exists_open_subset_of_dense_definable
    (hcd : CellDecomposition S n) {A U : Set (Space n)}
    (hAdef : S.Definable n A) (hdense : Dense A)
    (hUdef : S.Definable n U) (hUopen : IsOpen U) (hUne : U.Nonempty) :
    ∃ V : Set (Space n), V ⊆ U ∧ V ⊆ A ∧ S.Definable n V ∧ IsOpen V ∧ V.Nonempty := by
  classical
  obtain ⟨D, hcell, _hdisj, hcov, hpart⟩ := hcd A hAdef
  obtain ⟨x, hxU, C, hC, hxC, d, hd, _hdn, hCopen⟩ :=
    exists_mem_open_of_fullCellSet S D hcell hcov hUopen hUne
  have hUCopen : IsOpen (U ∩ C) := hUopen.inter hCopen
  have hUCne : (U ∩ C).Nonempty := ⟨x, hxU, hxC⟩
  obtain ⟨y, hyUC, hyA⟩ := (dense_iff_inter_open.mp hdense) (U ∩ C) hUCopen hUCne
  have hCA : C ⊆ A := (hpart C hC).resolve_right fun hdisjoint =>
    Set.disjoint_left.mp hdisjoint hyUC.2 hyA
  exact ⟨U ∩ C, Set.inter_subset_left, fun z hz => hCA hz.2,
    lemma_3_1_i_proof S hUdef (IsCell.definable S hd), hUCopen, hUCne⟩

/-- Finitely many dense definable sets have one nonempty open piece on which
all of them hold. -/
theorem exists_open_subset_mem_finset_of_dense
    (hcd : CellDecomposition S n) {U : Set (Space n)}
    (hUdef : S.Definable n U) (hUopen : IsOpen U) (hUne : U.Nonempty) :
    ∀ (As : Finset (Set (Space n))), (∀ A ∈ As, S.Definable n A) →
      (∀ A ∈ As, Dense A) →
      ∃ V : Set (Space n), V ⊆ U ∧ S.Definable n V ∧ IsOpen V ∧ V.Nonempty ∧
        ∀ A ∈ As, V ⊆ A := by
  classical
  intro As
  induction As using Finset.induction with
  | empty =>
      intro _ _
      exact ⟨U, subset_rfl, hUdef, hUopen, hUne, by simp⟩
  | @insert A As hA ih =>
      intro hdef hdense
      have hAsdef : ∀ B ∈ As, S.Definable n B := by
        intro B hB
        exact hdef B (Finset.mem_insert_of_mem hB)
      have hAsdense : ∀ B ∈ As, Dense B := by
        intro B hB
        exact hdense B (Finset.mem_insert_of_mem hB)
      obtain ⟨V, hVU, hVdef, hVopen, hVne, hVsub⟩ := ih hAsdef hAsdense
      obtain ⟨W, hWV, hWA, hWdef, hWopen, hWne⟩ :=
        exists_open_subset_of_dense_definable hcd
          (hdef A (Finset.mem_insert_self A As))
          (hdense A (Finset.mem_insert_self A As)) hVdef hVopen hVne
      refine ⟨W, hWV.trans hVU, hWdef, hWopen, hWne, ?_⟩
      intro B hB
      rw [Finset.mem_insert] at hB
      rcases hB with rfl | hB
      · exact hWA
      · exact hWV.trans (hVsub B hB)

/-- Open-subset continuity applies simultaneously to any finite family. -/
theorem exists_open_subset_continuousOn_finset_OC
    (hoc : OpenSubsetContinuityOC S n) {U : Set (Space n)}
    (hUdef : S.Definable n U) (hUopen : IsOpen U) (hUne : U.Nonempty) :
    ∀ (gs : Finset (Space n → ℝ)),
      (∀ g ∈ gs, S.Definable (n + 1) (graphOn g)) →
      ∃ V : Set (Space n), V ⊆ U ∧ S.Definable n V ∧ IsOpen V ∧ V.Nonempty ∧
        ∀ g ∈ gs, ContinuousOn g V := by
  classical
  intro gs
  induction gs using Finset.induction with
  | empty =>
      intro _
      exact ⟨U, subset_rfl, hUdef, hUopen, hUne, by simp⟩
  | @insert g gs hg ih =>
      intro hdef
      have hgs : ∀ h ∈ gs, S.Definable (n + 1) (graphOn h) := by
        intro h hh
        exact hdef h (Finset.mem_insert_of_mem hh)
      obtain ⟨V, hVU, hVdef, hVopen, hVne, hVcont⟩ := ih hgs
      have hgdef : S.Definable (n + 1) (graphOn g) :=
        hdef g (Finset.mem_insert_self g gs)
      obtain ⟨W, hWV, hWdef, hWopen, hWne, hgW⟩ :=
        hoc hVdef (DRealOn.of_graphOn hVdef hgdef) hVopen hVne
      refine ⟨W, hWV.trans hVU, hWdef, hWopen, hWne, ?_⟩
      intro h hh
      rw [Finset.mem_insert] at hh
      rcases hh with rfl | hh
      · exact hgW
      · exact (hVcont h hh).mono hWV

/-- On a nonempty definable open piece, all coordinate derivatives exist and all
of their totalizations are continuous. -/
theorem exists_open_subset_partialDeriv_regular
    (hcd : CellDecomposition S n) (hoc : OpenSubsetContinuityOC S n)
    {f : Space n → ℝ} (hf : S.Definable (n + 1) (graphOn f))
    {U : Set (Space n)} (hUdef : S.Definable n U)
    (hUopen : IsOpen U) (hUne : U.Nonempty) :
    ∃ V : Set (Space n), V ⊆ U ∧ S.Definable n V ∧ IsOpen V ∧ V.Nonempty ∧
      (∀ x ∈ V, ∀ i, DifferentiableAtCoord f x i) ∧
      ∀ i, ContinuousOn (fun x => partialDeriv f x i) V := by
  classical
  let As : Finset (Set (Space n)) :=
    Finset.univ.image (fun i : Fin n => {x : Space n | DifferentiableAtCoord f x i})
  have hAdef : ∀ A ∈ As, S.Definable n A := by
    intro A hA
    obtain ⟨i, _hi, rfl⟩ := Finset.mem_image.mp hA
    exact definable_differentiableAtCoord_locus hf i
  have hAdense : ∀ A ∈ As, Dense A := by
    intro A hA
    obtain ⟨i, _hi, rfl⟩ := Finset.mem_image.mp hA
    exact dense_differentiableAtCoord hf i
  obtain ⟨V, hVU, hVdef, hVopen, hVne, hVsub⟩ :=
    exists_open_subset_mem_finset_of_dense hcd hUdef hUopen hUne As hAdef hAdense
  have hVdiff : ∀ x ∈ V, ∀ i, DifferentiableAtCoord f x i := by
    intro x hx i
    have hi : {x : Space n | DifferentiableAtCoord f x i} ∈ As :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    exact hVsub _ hi hx
  let gs : Finset (Space n → ℝ) :=
    Finset.univ.image (fun i : Fin n => fun x => partialDeriv f x i)
  have hgsdef : ∀ g ∈ gs, S.Definable (n + 1) (graphOn g) := by
    intro g hg
    obtain ⟨i, _hi, rfl⟩ := Finset.mem_image.mp hg
    exact definable_partialDeriv_graph hf i
  obtain ⟨W, hWV, hWdef, hWopen, hWne, hWcont⟩ :=
    exists_open_subset_continuousOn_finset_OC hoc hVdef hVopen hVne gs hgsdef
  refine ⟨W, hWV.trans hVU, hWdef, hWopen, hWne, ?_, ?_⟩
  · intro x hx i
    exact hVdiff x (hWV hx) i
  · intro i
    have hi : (fun x => partialDeriv f x i) ∈ gs :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    exact hWcont _ hi


set_option maxHeartbeats 800000 in
/-- **Continuous coordinate partials imply ordinary differentiability in
dimension two.** -/
theorem differentiableAt_two_of_partialDeriv_regular
    {f : Space 2 → ℝ} {V : Set (Space 2)} (hVopen : IsOpen V) {x : Space 2}
    (hxV : x ∈ V) (hdiff : ∀ y ∈ V, ∀ i, DifferentiableAtCoord f y i)
    (hcont : ∀ i, ContinuousOn (fun y => partialDeriv f y i) V) :
    DifferentiableAt ℝ f x := by
  classical
  let e : Space 2 ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let F : ℝ → ℝ → ℝ := fun a b => f (e.symm (a, b))
  let L : Fin 2 → ℝ → ℝ → (ℝ →L[ℝ] ℝ) := fun i a b =>
    ContinuousLinearMap.toSpanSingleton ℝ (partialDeriv f (e.symm (a, b)) i)
  have hxV' : e.symm (e x) ∈ V := by simpa using hxV
  have hmem : ∀ᶠ v : ℝ × ℝ in 𝓝 (e x), e.symm v ∈ V := by
    have hev := e.symm.continuous.continuousAt.eventually (hVopen.mem_nhds hxV')
    simpa using hev
  have hupdate (i : Fin 2) (v : ℝ × ℝ) (t : ℝ) :
      Function.update (e.symm v) i t =
        if i = 0 then e.symm (t, v.2) else e.symm (v.1, t) := by
    fin_cases i
    · simp only [if_pos rfl]
      funext j
      fin_cases j <;> rfl
    · simp only [if_neg (by omega : (1 : Fin 2) ≠ 0)]
      funext j
      fin_cases j <;> rfl
  have hdf0 : ∀ᶠ v : ℝ × ℝ in 𝓝 (e x),
      HasFDerivAt (fun a => F a v.2) (↿(L 0) v) v.1 := by
    filter_upwards [hmem] with v hv
    have hd := (hdiff (e.symm v) hv 0).hasDerivAt.hasFDerivAt
    have hfun : (fun a => F a v.2) =
        (fun t : ℝ => f (Function.update (e.symm v) 0 t)) := by
      funext t
      change f (e.symm (t, v.2)) = f (Function.update (e.symm v) 0 t)
      rw [hupdate 0 v t]
      simp
    have he0 : (e.symm v) 0 = v.1 := by simp [e]
    rw [← he0, hfun]
    exact hd
  have hdf1 : ∀ᶠ v : ℝ × ℝ in 𝓝 (e x),
      HasFDerivAt (fun b => F v.1 b) (↿(L 1) v) v.2 := by
    filter_upwards [hmem] with v hv
    have hd := (hdiff (e.symm v) hv 1).hasDerivAt.hasFDerivAt
    have hfun : (fun b => F v.1 b) =
        (fun t : ℝ => f (Function.update (e.symm v) 1 t)) := by
      funext t
      change f (e.symm (v.1, t)) = f (Function.update (e.symm v) 1 t)
      rw [hupdate 1 v t]
      simp [show (1 : Fin 2) ≠ 0 by omega]
    have he1 : (e.symm v) 1 = v.2 := by simp [e]
    rw [← he1, hfun]
    exact hd
  have hc (i : Fin 2) : ContinuousAt ↿(L i) (e x) := by
    have hp : ContinuousAt (fun y => partialDeriv f y i) x :=
      ((hcont i) x hxV).continuousAt (hVopen.mem_nhds hxV)
    have hpcomp : ContinuousAt (fun v : ℝ × ℝ => partialDeriv f (e.symm v) i) (e x) := by
      have hc' := hp.comp_of_eq e.symm.continuous.continuousAt (e.symm_apply_apply x)
      simpa [Function.comp_def] using hc'
    have hcmap : Continuous (fun a : ℝ => ContinuousLinearMap.toSpanSingleton ℝ a) := by
      exact ContinuousLinearMap.toSpanSingletonCLE.continuous
    have hh := hcmap.continuousAt.comp hpcomp
    change ContinuousAt (fun v : ℝ × ℝ =>
      ContinuousLinearMap.toSpanSingleton ℝ (partialDeriv f (e.symm v) i)) (e x)
    exact hh
  have hmain := hasStrictFDerivAt_uncurry_coprod
    (f := F) (f₁ := L 0) (f₂ := L 1) hdf0 hdf1 (hc 0) (hc 1)
  have hcomp := hmain.hasFDerivAt.comp x e.hasFDerivAt
  have heq : (Function.uncurry F) ∘ (e : Space 2 → (ℝ × ℝ)) = f := by
    funext y
    change f (e.symm (e y)) = f y
    rw [e.symm_apply_apply]
  have hd : DifferentiableAt ℝ ((Function.uncurry F) ∘ (e : Space 2 → (ℝ × ℝ))) x :=
    hcomp.differentiableAt
  rw [heq] at hd
  exact hd


/-- Density of ordinary Fréchet differentiability, with no derivative continuity
condition. -/
def DenseDifferentiableOC (S : OMinStructure) (n : ℕ) : Prop :=
  ∀ (f : Space n → ℝ), S.Definable (n + 1) (graphOn f) →
    Dense {x : Space n | DifferentiableAt ℝ f x}

/-- The coordinate-partial argument proves dense ordinary differentiability in
dimension two. -/
theorem denseDifferentiableOC_two_aux
    (hcd : CellDecomposition S 2) (hoc : OpenSubsetContinuityOC S 2) :
    DenseDifferentiableOC S 2 := by
  intro f hf
  rw [dense_iff_inter_open]
  intro U hUopen hUne
  obtain ⟨x, hxU⟩ := hUne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUopen x hxU
  let B : Set (Space 2) := Metric.ball x r
  have hBdef : S.Definable 2 B := definable_ball (S := S) x hr
  have hBne : B.Nonempty := ⟨x, Metric.mem_ball_self hr⟩
  obtain ⟨V, hVB, _hVdef, hVopen, hVne, hVdiff, hVcont⟩ :=
    exists_open_subset_partialDeriv_regular hcd hoc hf hBdef Metric.isOpen_ball hBne
  obtain ⟨y, hyV⟩ := hVne
  exact ⟨y, hball (hVB hyV),
    differentiableAt_two_of_partialDeriv_regular hVopen hyV hVdiff hVcont⟩

/-- In dimension two, the differentiability-locus density input is
unconditional. -/
theorem denseDifferentiableOC_two : DenseDifferentiableOC S 2 :=
  denseDifferentiableOC_two_aux
    (cellDecomposition_pos_unconditional (S := S) 2 (by omega))
    (openSubsetContinuityOC_pos_unconditional (S := S) 2 (by omega))

/-- Ordinary differentiability density gives C¹ density. This is the
cell-decomposition/open-subset-continuity reduction specialized to dimension
two. -/
theorem denseContDiffOC_two_of_denseDifferentiable
    (hdiff : DenseDifferentiableOC S 2) : DenseContDiffOC S 2 := by
  classical
  have hcd : CellDecomposition S 2 :=
    cellDecomposition_pos_unconditional (S := S) 2 (by omega)
  have hoc : OpenSubsetContinuityOC S 2 :=
    openSubsetContinuityOC_pos_unconditional (S := S) 2 (by omega)
  intro f hf U hUdef hUopen hUne
  obtain ⟨V, hVU, hVdiff, hVdef, hVopen, hVne⟩ :=
    exists_open_subset_of_dense_definable hcd
      (definable_differentiableAt_locusN S hf) (hdiff f hf) hUdef hUopen hUne
  let gs : Finset (Space 2 → ℝ) :=
    Finset.univ.image (fun i : Fin 2 => fun x => fderivCoord f x i)
  have hgsdef : ∀ g ∈ gs, S.Definable 3 (graphOn g) := by
    intro g hg
    obtain ⟨i, _hi, rfl⟩ := Finset.mem_image.mp hg
    exact definable_fderivCoord_apply_graph S hf i
  obtain ⟨W, hWV, _hWdef, hWopen, hWne, hWcont⟩ :=
    exists_open_subset_continuousOn_finset_OC hoc hVdef hVopen hVne gs hgsdef
  obtain ⟨x, hxW⟩ := hWne
  refine ⟨x, hVU (hWV hxW),
    (contDiffAt_one_iff_mem_interior_contDiffOneGoodLocus f x).2 ?_⟩
  rw [mem_interior_iff_mem_nhds]
  apply Filter.mem_of_superset (hWopen.mem_nhds hxW)
  intro y hyW
  refine ⟨hVdiff (hWV hyW), mem_fderivCoordContinuousLocus_iff.2 ?_⟩
  rw [continuousAt_pi]
  intro i
  have hi : (fun x => fderivCoord f x i) ∈ gs :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  exact ((hWcont _ hi) y hyW).continuousAt (hWopen.mem_nhds hyW)

/-- **The open C¹-locus density input in dimension two.** -/
theorem denseContDiffOC_two : DenseContDiffOC S 2 :=
  denseContDiffOC_two_of_denseDifferentiable (denseDifferentiableOC_two (S := S))

/-- The full open-subset C¹ theorem in dimension two. -/
theorem openSubsetContDiffOC_two : OpenSubsetContDiffOC S 2 :=
  openSubsetContDiffOC_of_dense S (denseContDiffOC_two (S := S))

/-- The full C¹ piecewise cell decomposition in dimension two, via the landed
reduction `piecewiseContDiff_two_of_openSubset`. -/
theorem piecewiseContDiff_two_proved : PiecewiseContDiff S 2 :=
  piecewiseContDiff_two_of_openSubset (openSubsetContDiffOC_two (S := S))

end
end C1DensityAlt
end CountingOMinimal

#print axioms CountingOMinimal.C1DensityAlt.dmapOn_updateSlice
#print axioms CountingOMinimal.C1DensityAlt.definable_graphOn_updateSlice
#print axioms CountingOMinimal.C1DensityAlt.definable_differentiableAtCoord_locus
#print axioms CountingOMinimal.C1DensityAlt.dense_differentiableAtCoord

#print axioms CountingOMinimal.C1DensityAlt.definable_partialDeriv_graph
#print axioms CountingOMinimal.C1DensityAlt.exists_open_subset_partialDeriv_regular
#print axioms CountingOMinimal.C1DensityAlt.differentiableAt_two_of_partialDeriv_regular
#print axioms CountingOMinimal.C1DensityAlt.denseDifferentiableOC_two
#print axioms CountingOMinimal.C1DensityAlt.denseContDiffOC_two
#print axioms CountingOMinimal.C1DensityAlt.openSubsetContDiffOC_two
#print axioms CountingOMinimal.C1DensityAlt.piecewiseContDiff_two_proved
