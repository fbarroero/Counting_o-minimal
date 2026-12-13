/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: the singular locus is `H²`-null — an independent proof of the crux of the `d = 2` theorem

Paper: Barroero–Widmer, IMRN 2014, §5, Proposition 5.6.  In
`Section5/CompleteFinitenessTwo.lean` the proof of `d = 2` splits into the maximal-rank locus
(finitely many finite-sheeted charts) and the singular locus, whose image must be `H²`-null.  This file
gives a **second, independent** proof of that nullity, by a different route (explicit inverse charts and
vertical independence rather than the rank theorem), so the crux of the `d = 2` theorem is now
machine-checked twice.

* `H_two_eq_zero_of_rankLeOne` — for `2 ≤ m`, a definable open `B ⊆ Space 2` and a `C¹` map
  `G : Space 2 → Space m` with globally definable graph, if **every raw `2×2` minor vanishes** on `B`
  (i.e. `rank DG ≤ 1`), then `H m 2 (G '' B) = 0`;
* its ingredients: `H_two_eq_zero_of_rankOneFirst` / `_rankOneSecond` (a non-zero partial gives an
  explicit inverse height chart in which the transformed vertical derivative is
  `minor / non-zero-partial`, hence zero, so the image is a graph of a function constant in the
  vertical direction — `H_two_eq_zero_of_vertical_fderiv_eq_zero`,
  `eq_of_vertical_fderiv_eq_zero_on_ball`); `H_two_eq_zero_of_zero_minors_heightFirst`;
  `H_two_eq_zero_of_rankZero`; `definable_fderivCoord_ne_zero`; `injOn_heightFirst_of_separatelyMonotone`;
  `H_two_eq_zero_of_isCell_index_le_one` (lower-index cells are planar curves, `H²`-null); and the
  curve-family machinery `definable_planarCurveFamily`,
  `H_two_eq_zero_of_coordinateIndependent`, `H_two_eq_zero_of_subset_definable_image_spaceOne`.

Provenance: swarm `smxg3lrvs`, member m5 (its run ended before submitting; verified and landed here).
Every declaration prints only [propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.GeneralGraphFiniteness
import CountingOMinimal.Section5.TwoDimAssembly
import Extras.Supplements.Section3.MonotoneCells
import Extras.Supplements.Section5.MeasureTransport

namespace CountingOMinimal.RankDeficient

open MeasureTheory Set Function Filter Topology
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- A total definable map out of `Space 1` has one-rectifiable image modulo a
null set.  No global continuity is assumed: a finite global C1 refinement is
used, and index-zero cells are singletons. -/
theorem isJRectifiableModuloNull_definable_image_spaceOne
    (S : OMinStructure) {m : ℕ} (Q : Space 1 → Space m)
    (hQ : S.Definable (1 + m) (graphOf Q)) :
    IsJRectifiableModuloNull (Q '' (Set.univ : Set (Space 1))) 1 := by
  classical
  let fs : Finset (Space 1 → ℝ) :=
    Finset.univ.image (fun i : Fin m => fun u => Q u i)
  have hfs : ∀ f ∈ fs, S.Definable (1 + 1) (graphOn f) := by
    intro f hf
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hf
    exact definable_graphOn_coordinate S hQ i
  obtain ⟨D, ⟨hDcell, hDdisj, hDcover, -⟩, -, hDcont⟩ :=
    (BandStep.c1RefinedBase_pos_all_proved S 1 (by omega)) ∅ fs
      (Set.univ : Set (Space 1)) (by simp) hfs (definable_univ S 1)
  let E : Finset (Set (Space m)) := D.image (fun B => Q '' B)
  have hErect : ∀ A ∈ E, IsJRectifiableModuloNull A 1 := by
    intro A hA
    obtain ⟨B, hBD, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨e, hB⟩ := hDcell B hBD
    by_cases he : e = 1
    · subst e
      apply CountableJRectification.isJRectifiableModuloNull
      apply countableJRectification_image_of_contDiffOn
        (IsCell.isOpen_of_index_eq hB rfl)
      apply contDiffOn_pi.mpr
      intro i
      exact hDcont B hBD (fun u => Q u i) (Finset.mem_image.mpr
        ⟨i, Finset.mem_univ i, rfl⟩)
    · have he0 : e = 0 := by
        have hle := hB.index_le
        omega
      subst e
      obtain ⟨x, hx⟩ := IsCell.nonempty hB
      have hBx : B = {x} := by
        ext y
        simp only [mem_singleton_iff]
        exact ⟨fun hy => IsCell.subsingleton_of_index_zero hB hy hx,
          fun hy => hy ▸ hx⟩
      rw [hBx, image_singleton]
      apply isJRectifiableModuloNull_of_measure_eq_zero
      exact (isHJRctifiable_singleton_zero (Q x)).isJRectifiableModuloNull.higher_measure_eq_zero
        (by omega)
  have hQU : Q '' (Set.univ : Set (Space 1)) = ⋃₀ (E : Set (Set (Space m))) := by
    ext y
    constructor
    · rintro ⟨x, -, rfl⟩
      obtain ⟨B, hBD, hxB⟩ := hDcover x
      exact ⟨Q '' B, Finset.mem_image.mpr ⟨B, hBD, rfl⟩, x, hxB, rfl⟩
    · intro hy
      obtain ⟨A, hA, hyA⟩ := hy
      obtain ⟨B, hBD, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨x, hx, rfl⟩ := hyA
      exact ⟨x, Set.mem_univ _, rfl⟩
  rw [hQU]
  exact isJRectifiableModuloNull_sUnion_finset E hErect

#print axioms isJRectifiableModuloNull_definable_image_spaceOne

/-- Any subset of a total definable image of `Space 1` is `H²`-null when the
ambient dimension is at least two. -/
theorem H_two_eq_zero_of_subset_definable_image_spaceOne
    (S : OMinStructure) {m : ℕ} (hm : 2 ≤ m) (Q : Space 1 → Space m)
    (hQ : S.Definable (1 + m) (graphOf Q)) {A : Set (Space m)}
    (hA : A ⊆ Q '' (Set.univ : Set (Space 1))) : H m 2 A = 0 := by
  have hrect := isJRectifiableModuloNull_definable_image_spaceOne S Q hQ
  have hnull : H m 2 (Q '' (Set.univ : Set (Space 1))) = 0 :=
    hrect.higher_measure_eq_zero (by omega)
  exact measure_mono_null hA hnull

#print axioms H_two_eq_zero_of_subset_definable_image_spaceOne

/-- Coordinates of the `(q, (t,y))` block that select `(q,y)`. -/
def curveFamilyIndices (m : ℕ) : Fin (2 + m) → Fin (2 + (1 + m)) :=
  Fin.addCases (fun i : Fin 2 => Fin.castAdd (1 + m) i)
    (fun j : Fin m => Fin.natAdd 2 (Fin.natAdd 1 j))

lemma coordMap_curveFamilyIndices {m : ℕ} (r : Space (2 + (1 + m))) :
    coordMap (curveFamilyIndices m) r = pair (fst r) (snd (snd r)) := by
  funext i
  refine Fin.addCases (m := 2) (n := m) (fun j => ?_) (fun j => ?_) i
  · show r (curveFamilyIndices m (Fin.castAdd m j)) =
      pair (fst r) (snd (snd r)) (Fin.castAdd m j)
    have hidx : curveFamilyIndices m (Fin.castAdd m j) =
        (Fin.castAdd (1 + m) j : Fin (2 + (1 + m))) := by
      simp [curveFamilyIndices]
    rw [hidx]
    have hr : r = pair (fst r) (snd r) := (pair_fst_snd r).symm
    conv_lhs => rw [hr]
    simp [pair, Fin.append_left]
  · show r (curveFamilyIndices m (Fin.natAdd 2 j)) =
      pair (fst r) (snd (snd r)) (Fin.natAdd 2 j)
    have hidx : curveFamilyIndices m (Fin.natAdd 2 j) =
        (Fin.natAdd 2 (Fin.natAdd 1 j) : Fin (2 + (1 + m))) := by
      simp [curveFamilyIndices]
    rw [hidx]
    have hr : r = pair (fst r) (snd r) := (pair_fst_snd r).symm
    conv_lhs => rw [hr]
    simp [pair, Fin.append_right]
    have hs : snd r = pair (fst (snd r)) (snd (snd r)) := (pair_fst_snd (snd r)).symm
    conv_lhs => rw [hs]
    simp [pair, Fin.append_right]

/-- The scalar coordinate of `(t,y)` and the first scalar coordinate of `q`. -/
def curveTimeIdx (m : ℕ) : Fin (2 + (1 + m)) :=
  Fin.natAdd 2 (Fin.castAdd m (0 : Fin 1))
def curveZeroIdx (m : ℕ) : Fin (2 + (1 + m)) := Fin.castAdd (1 + m) (0 : Fin 2)

/-- A body whose projection is the curve relation `{(q₀,H q) | q ∈ V}`. -/
def planarCurveBody {m : ℕ} (V : Set (Space 2)) (H : Space 2 → Space m) :
    Set (Space (2 + (1 + m))) :=
  {r | fst r ∈ V ∧ coordMap (curveFamilyIndices m) r ∈ graphOf H ∧
    r (curveTimeIdx m) = r (curveZeroIdx m)}

def planarCurveFamily {m : ℕ} (V : Set (Space 2)) (H : Space 2 → Space m) :
    Set (Space (1 + m)) :=
  {p | ∃ q : Space 2, pair q p ∈ planarCurveBody V H}

lemma definable_planarCurveFamily (S : OMinStructure) {m : ℕ}
    {V : Set (Space 2)} {H : Space 2 → Space m}
    (hV : S.Definable 2 V) (hH : S.Definable (2 + m) (graphOf H)) :
    S.Definable (1 + m) (planarCurveFamily V H) := by
  have hV' : S.Definable (2 + (1 + m)) {r : Space (2 + (1 + m)) | fst r ∈ V} :=
    definable_cylFst S (1 + m) hV
  have hH' := definable_coordMap_preimage S (curveFamilyIndices m) hH
  have heq := S.definable_eq (2 + (1 + m)) (curveTimeIdx m) (curveZeroIdx m)
  have hbody : S.Definable (2 + (1 + m)) (planarCurveBody V H) := by
    rw [show planarCurveBody V H =
      ({r : Space (2 + (1 + m)) | fst r ∈ V} ∩
        {r : Space (2 + (1 + m)) | coordMap (curveFamilyIndices m) r ∈ graphOf H} ∩
        {r : Space (2 + (1 + m)) | r (curveTimeIdx m) = r (curveZeroIdx m)}) from by
      ext r
      simp only [planarCurveBody, mem_ofPred_eq, mem_inter_iff]
      constructor
      · rintro ⟨h₁, h₂, h₃⟩
        exact ⟨⟨h₁, h₂⟩, h₃⟩
      · rintro ⟨⟨h₁, h₂⟩, h₃⟩
        exact ⟨h₁, h₂, h₃⟩]
    exact lemma_3_1_i_proof S (lemma_3_1_i_proof S hV' hH') heq
  exact definable_projFirst S hbody

lemma mem_planarCurveFamily_iff {m : ℕ} {V : Set (Space 2)} {H : Space 2 → Space m}
    (p : Space (1 + m)) :
    p ∈ planarCurveFamily V H ↔ ∃ q ∈ V, q 0 = fst p 0 ∧ H q = snd p := by
  constructor
  · rintro ⟨q, hqV, hqH, hqt⟩
    simp only [fst_pair] at hqV
    rw [coordMap_curveFamilyIndices] at hqH
    simp only [graphOf, mem_ofPred_eq, fst_pair, snd_pair] at hqH
    refine ⟨q, hqV, ?_, hqH⟩
    simpa [fst, curveTimeIdx, curveZeroIdx, pair, Fin.append_left, Fin.append_right] using hqt.symm
  · rintro ⟨q, hqV, hqt, hqH⟩
    refine ⟨q, ?_, ?_, ?_⟩
    · simpa using hqV
    · rw [coordMap_curveFamilyIndices]
      simp only [graphOf, mem_ofPred_eq, fst_pair, snd_pair]
      exact hqH
    · simpa [fst, curveTimeIdx, curveZeroIdx, pair, Fin.append_left, Fin.append_right] using hqt.symm

#print axioms definable_planarCurveFamily
#print axioms mem_planarCurveFamily_iff

/-- A definable map on a planar set which depends only on the first coordinate
has `H²`-null image. -/
theorem H_two_eq_zero_of_coordinateIndependent
    (S : OMinStructure) {m : ℕ} (hm : 2 ≤ m)
    {V : Set (Space 2)} {H : Space 2 → Space m}
    (hV : S.Definable 2 V) (hH : S.Definable (2 + m) (graphOf H))
    (hindep : ∀ q ∈ V, ∀ r ∈ V, q 0 = r 0 → H q = H r) :
    CountingOMinimal.H m 2 (H '' V) = 0 := by
  obtain ⟨Q, hQ, hQsec⟩ := Prop314.proposition_3_14_proof S
    (definable_planarCurveFamily S hV hH)
  apply H_two_eq_zero_of_subset_definable_image_spaceOne S hm Q hQ
  intro y hy
  obtain ⟨q, hqV, rfl⟩ := hy
  let t : Space 1 := fun _ => q 0
  have ht : t ∈ projSpace (planarCurveFamily V H) := by
    refine ⟨pair t (H q), ?_, by simp only [fst_pair]⟩
    apply (mem_planarCurveFamily_iff _).2
    exact ⟨q, hqV, rfl, by simp only [snd_pair]⟩
  have hsec := hQsec t ht
  obtain ⟨r, hrV, hrt, hrQ⟩ := (mem_planarCurveFamily_iff _).1 hsec
  simp only [fst_pair, snd_pair] at hrt hrQ
  refine ⟨t, Set.mem_univ _, ?_⟩
  have hqr : H q = H r := hindep q hqV r hrV hrt.symm
  exact (hqr.trans hrQ).symm

#print axioms H_two_eq_zero_of_coordinateIndependent

/-- Inside a ball contained in the domain, a function with zero derivative in
the second coordinate is independent of that coordinate. -/
lemma eq_of_vertical_fderiv_eq_zero_on_ball
    {m : ℕ} {V : Set (Space 2)} {F : Space 2 → Space m}
    (hV : IsOpen V) (hF : DifferentiableOn ℝ F V)
    (hder : ∀ p ∈ V, (fderiv ℝ F p) ![0, 1] = 0)
    {c q r : Space 2} {ε : ℝ} (hball : Metric.ball c ε ⊆ V)
    (hq : q ∈ Metric.ball c ε) (hr : r ∈ Metric.ball c ε)
    (hq0 : q 0 = r 0) : F q = F r := by
  let g : ℝ → Space 2 := AffineMap.lineMap q r
  have hmaps : MapsTo g (Icc (0 : ℝ) 1) (Metric.ball c ε) :=
    (convex_ball c ε).mapsTo_lineMap hq hr
  have hchain (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (F ∘ g) 0 t := by
    have hp : g t ∈ V := hball (hmaps ht)
    have hFd : HasFDerivAt F (fderiv ℝ F (g t)) (g t) :=
      ((hF (g t) hp).differentiableAt (hV.mem_nhds hp)).hasFDerivAt
    have hc := hFd.comp_hasDerivAt t AffineMap.hasDerivAt_lineMap
    have hz : r - q = (r 1 - q 1) • (![0, 1] : Space 2) := by
      funext i
      fin_cases i <;> simp [hq0]
    have hzero : (fderiv ℝ F (g t)) (r - q) = 0 := by
      rw [hz, map_smul, hder (g t) hp, smul_zero]
    rw [hzero] at hc
    exact hc
  have hcont : ContinuousOn (F ∘ g) (Icc (0 : ℝ) 1) := by
    intro t ht
    exact (hchain t ht).continuousAt.continuousWithinAt
  have heq := constant_of_has_deriv_right_zero hcont
    (fun t ht => (hchain t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (1 : ℝ) (right_mem_Icc.2 zero_le_one)
  simpa [g, Function.comp_def] using heq.symm

/-- A C1 map on an open planar set with everywhere zero derivative in the
second coordinate has `H²`-null image. -/
theorem H_two_eq_zero_of_vertical_fderiv_eq_zero
    (S : OMinStructure) {m : ℕ} (hm : 2 ≤ m)
    {V : Set (Space 2)} {F : Space 2 → Space m}
    (hVdef : S.Definable 2 V) (hV : IsOpen V)
    (hF : DifferentiableOn ℝ F V) (hFdef : S.Definable (2 + m) (graphOf F))
    (hder : ∀ p ∈ V, (fderiv ℝ F p) ![0, 1] = 0) :
    CountingOMinimal.H m 2 (F '' V) = 0 := by
  choose rad hrad hradsub using fun q : V => Metric.isOpen_iff.mp hV q.1 q.2
  let U : V → Set (Space 2) := fun q => Metric.ball q.1 (rad q)
  have hUopen : ∀ q, IsOpen (U q) := fun q => Metric.isOpen_ball
  have hUsub : ∀ q, U q ⊆ V := hradsub
  have hUdef : ∀ q, S.Definable 2 (U q) := fun q => definable_ball (S := S) q.1 (hrad q)
  have hcover : (⋃ q, U q) = V := by
    apply Subset.antisymm
    · exact iUnion_subset hUsub
    · intro p hp
      exact mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hrad ⟨p, hp⟩)⟩
  obtain ⟨T, hTc, hTunion⟩ := TopologicalSpace.isOpen_iUnion_countable U hUopen
  have hnull (q : V) : CountingOMinimal.H m 2 (F '' U q) = 0 := by
    apply H_two_eq_zero_of_coordinateIndependent S hm (hUdef q) hFdef
    intro a ha b hb hab
    exact eq_of_vertical_fderiv_eq_zero_on_ball hV hF hder (hUsub q) ha hb hab
  have hsub : F '' V ⊆ ⋃ q ∈ T, F '' U q := by
    rintro y ⟨p, hp, rfl⟩
    have hp' : p ∈ ⋃ q ∈ T, U q := by
      rw [hTunion, hcover]
      exact hp
    obtain ⟨q, hqT, hpU⟩ := mem_iUnion₂.mp hp'
    exact mem_iUnion₂.mpr ⟨q, hqT, p, hpU, rfl⟩
  apply measure_mono_null hsub
  exact (measure_biUnion_null_iff hTc).2 (fun q hq => hnull q)

#print axioms eq_of_vertical_fderiv_eq_zero_on_ball
#print axioms H_two_eq_zero_of_vertical_fderiv_eq_zero

/-- Definable maps may be changed by values that agree on their domain. -/
lemma dmapOn_congr_on {S : OMinStructure} {d n : ℕ} {D : Set (Space d)}
    {f g : Space d → Space n} (hf : DMapOn S D f)
    (hfg : ∀ x ∈ D, f x = g x) : DMapOn S D g := by
  change S.Definable (d + n) {q : Space (d + n) | fst q ∈ D ∧ snd q = g (fst q)}
  change S.Definable (d + n) {q : Space (d + n) | fst q ∈ D ∧ snd q = f (fst q)} at hf
  convert hf using 1
  ext q
  by_cases hq : fst q ∈ D
  · simp only [mem_ofPred_eq, hq, true_and]
    rw [hfg _ hq]
  · simp only [mem_ofPred_eq, hq, false_and]

/-- On-base definability form of the zero-vertical-derivative nullity theorem. -/
theorem H_two_eq_zero_of_vertical_fderiv_eq_zero_of_dmapOn
    (S : OMinStructure) {m : ℕ} (hm : 2 ≤ m)
    {V : Set (Space 2)} {F : Space 2 → Space m}
    (hVdef : S.Definable 2 V) (hV : IsOpen V)
    (hF : DifferentiableOn ℝ F V) (hFdef : DMapOn S V F)
    (hder : ∀ p ∈ V, (fderiv ℝ F p) ![0, 1] = 0) :
    CountingOMinimal.H m 2 (F '' V) = 0 := by
  let F₀ : Space 2 → Space m := piecewiseMap V F 0
  have hF₀def : S.Definable (2 + m) (graphOf F₀) := graphOf_of_dmapOn_univ
    (definableMap_piecewise S hFdef (dmapOn_const S (S.definable_compl 2 hVdef) 0))
  have hF₀ : DifferentiableOn ℝ F₀ V := by
    intro p hp
    have heq : F₀ =ᶠ[nhds p] F := by
      filter_upwards [hV.mem_nhds hp] with q hq
      exact piecewiseMap_of_mem hq
    exact (hF p hp).differentiableAt (hV.mem_nhds hp) |>.congr_of_eventuallyEq heq |>.differentiableWithinAt
  have himage : F₀ '' V = F '' V := by
    apply image_congr
    intro p hp
    exact piecewiseMap_of_mem hp
  rw [← himage]
  apply H_two_eq_zero_of_vertical_fderiv_eq_zero S hm hVdef hV hF₀ hF₀def
  intro p hp
  have heq : F₀ =ᶠ[nhds p] F := by
    filter_upwards [hV.mem_nhds hp] with q hq
    exact piecewiseMap_of_mem hq
  rw [heq.fderiv_eq]
  exact hder p hp

#print axioms H_two_eq_zero_of_vertical_fderiv_eq_zero_of_dmapOn

open FinitenessTwo

/-- A planar map whose minors against a selected output all vanish is `H²`-null
on an open height-chart with injective height-first projection. -/
theorem H_two_eq_zero_of_zero_minors_heightFirst
    (S : OMinStructure) {m : ℕ} (hm : 2 ≤ m)
    {G : Space 2 → Space m} {C : Set (Space 2)} {a : Fin m}
    (hCdef : S.Definable 2 C) (hC : IsOpen C)
    (hG : ContDiffOn ℝ 1 G C) (hGdef : S.Definable (2 + m) (graphOf G))
    (hinj : InjOn (heightFirst (fun p => G p a)) C)
    (hfx : ∀ p ∈ C, (fderiv ℝ (fun r => G r a) p) ![1, 0] ≠ 0)
    (hminor : ∀ p ∈ C, ∀ k : Fin m,
      (fderiv ℝ (fun r => G r a) p) ![1, 0] *
          (fderiv ℝ (fun r => G r k) p) ![0, 1] -
        (fderiv ℝ (fun r => G r a) p) ![0, 1] *
          (fderiv ℝ (fun r => G r k) p) ![1, 0] = 0) :
    CountingOMinimal.H m 2 (G '' C) = 0 := by
  let f : Space 2 → ℝ := fun p => G p a
  let P : Space 2 → Space 2 := heightFirst f
  let V : Set (Space 2) := P '' C
  let g : Space 2 → Space 2 := preimageOn P C
  let H : Space 2 → Space m := fun q => G (g q)
  have hf : ContDiffOn ℝ 1 f C := contDiffOn_pi.mp hG a
  have hV : IsOpen V := by
    exact isOpen_image_heightFirst hC hf hfx
  have hfd (k : Fin m) (p : Space 2) (hp : p ∈ C) :
      DifferentiableAt ℝ (fun r => G r k) p :=
    ((contDiffOn_pi.mp hG k).contDiffAt (hC.mem_nhds hp)).differentiableAt one_ne_zero
  have hGdiff (k : Fin m) (p : Space 2) (hp : p ∈ C) :
      HasFDerivAt (fun r => G r k) (fderiv ℝ (fun r => G r k) p) p :=
    (hfd k p hp).hasFDerivAt
  have hgp (p : Space 2) (hp : p ∈ C) : g (P p) = p := by
    exact preimageOn_image hinj hp
  have hHder (p : Space 2) (hp : p ∈ C) :
      HasFDerivAt H
        (ContinuousLinearMap.pi (fun k : Fin m =>
          (fderiv ℝ (fun r => G r k) p) ∘L
            ((floorEquiv ((fderiv ℝ (fun r => G r a) p) ![1, 0])
              ((fderiv ℝ (fun r => G r a) p) ![0, 1]) (hfx p hp)).symm :
              Space 2 →L[ℝ] Space 2))) (P p) := by
    apply hasFDerivAt_pi.mpr
    intro k
    have hk := hGdiff k p hp
    rw [← hgp p hp] at hk
    have hg : HasFDerivAt g
        ((floorEquiv ((fderiv ℝ (fun r => G r a) p) ![1, 0])
          ((fderiv ℝ (fun r => G r a) p) ![0, 1]) (hfx p hp)).symm :
          Space 2 →L[ℝ] Space 2) (P p) := by
      exact hasFDerivAt_preimageOn_heightFirst hC hf hinj hp (hfx p hp)
    have hc := hk.comp (P p) hg
    simpa only [hgp p hp, Function.comp_def] using hc
  have hHdiff : DifferentiableOn ℝ H V := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact (hHder p hp).differentiableAt.differentiableWithinAt
  have hder : ∀ q ∈ V, (fderiv ℝ H q) ![0, 1] = 0 := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := hq
    rw [(hHder p hp).fderiv]
    funext k
    simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply]
    let E := ((floorEquiv ((fderiv ℝ (fun r => G r a) p) ![1, 0])
      ((fderiv ℝ (fun r => G r a) p) ![0, 1]) (hfx p hp)).symm :
      Space 2 ≃L[ℝ] Space 2)
    have hEv : (E : Space 2 →L[ℝ] Space 2) ![0, 1] =
        ![ -((fderiv ℝ (fun r => G r a) p) ![0, 1]) /
          ((fderiv ℝ (fun r => G r a) p) ![1, 0]), 1] := by
      simp [E, floorEquiv_symm_apply]
    change (fderiv ℝ (fun r => G r k) p)
      ((E : Space 2 →L[ℝ] Space 2) ![0, 1]) = 0
    rw [hEv, show fderiv ℝ (fun r => G r k) p =
      row ((fderiv ℝ (fun r => G r k) p) ![1, 0])
        ((fderiv ℝ (fun r => G r k) p) ![0, 1]) from eq_row_partials _]
    simp only [row_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    have hm' := hminor p hp k
    field_simp [hfx p hp]
    nlinarith [hm']
  have hfdef : S.Definable (2 + 1) (graphOn f) := definable_graphOn_coordinate S hGdef a
  have hPgraph : S.Definable (2 + 2) (graphOf P) := by
    have hsecond : S.Definable (2 + 1) (graphOn (fun p : Space 2 => p 1)) :=
      graphOn_of_dmapOn (dmapOn_coord S 1)
    have hp := definable_graphOf_pair hfdef hsecond
    convert hp using 2
    ext p i
    fin_cases i <;> rfl
  have hPdef : DMapOn S Set.univ P := dmapOn_univ_of_graphOf hPgraph
  have hVdef : S.Definable 2 V := by
    have h := definableMap_image S hCdef hPdef
    simpa only [Set.inter_univ] using h
  have hPdefC : DMapOn S C P := definableMap_restrict S hCdef hPdef (Set.subset_univ C)
  have hbij : BijOn P C V := by
    refine ⟨?_, hinj, ?_⟩
    · intro p hp
      exact ⟨p, hp, rfl⟩
    · intro q hq
      exact hq
  have hinv : DMapOn S V (Function.invFunOn P C) := lemma_3_8_iii_invFunOn S hPdefC hbij
  have hpre (q : Space 2) (hq : q ∈ V) : Function.invFunOn P C q = g q := by
    apply hinj (Function.invFunOn_mem hq) (preimageOn_mem hq)
    have h₁ : P (Function.invFunOn P C q) = q := Function.invFunOn_eq hq
    have h₂ : P (preimageOn P C q) = q := preimageOn_apply hq
    exact h₁.trans h₂.symm
  have hGdefC : DMapOn S C G := definableMap_restrict S hCdef
    (dmapOn_univ_of_graphOf hGdef) (Set.subset_univ C)
  have hHdef : DMapOn S V H := by
    have hcomp := definableMap_comp S hinv hGdefC (fun q hq => Function.invFunOn_mem hq)
    apply dmapOn_congr_on hcomp
    intro q hq
    exact congrArg G (hpre q hq)
  have himage : H '' V = G '' C := by
    ext y
    constructor
    · rintro ⟨q, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p, hp, by rw [show H (P p) = G p from by simp [H, hgp p hp]]⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨P p, ⟨p, hp, rfl⟩, ?_⟩
      simp [H, hgp p hp]
  rw [← himage]
  exact H_two_eq_zero_of_vertical_fderiv_eq_zero_of_dmapOn
    S hm hVdef hV hHdiff hHdef hder

#print axioms H_two_eq_zero_of_zero_minors_heightFirst

open MonotoneCells

/-- Equal values on a separately monotone coordinate slice force a zero
partial at the lower endpoint. -/
lemma coordPartial_eq_zero_of_separatelyMonotone_eq_of_lt
    {f : Space 2 → ℝ} {C : Set (Space 2)} {p : Space 2} {b : ℝ}
    (hconn : {t : ℝ | Function.update p 0 t ∈ C}.OrdConnected)
    (hmono : MonotoneOn (fun t => f (Function.update p 0 t))
        {t : ℝ | Function.update p 0 t ∈ C} ∨
      AntitoneOn (fun t => f (Function.update p 0 t))
        {t : ℝ | Function.update p 0 t ∈ C})
    (hp : Function.update p 0 (p 0) ∈ C) (hb : Function.update p 0 b ∈ C)
    (hab : p 0 < b) (heq : f (Function.update p 0 (p 0)) = f (Function.update p 0 b))
    (hfd : DifferentiableAt ℝ f (Function.update p 0 (p 0))) :
    MCellGeneral.coordPartial f (Function.update p 0 (p 0)) 0 = 0 := by
  have hd := MCellGeneral.hasDerivAt_update_coord_at p 0 (p 0) hfd
  rcases hmono with hm | hm
  · exact FinitenessTwo.eq_zero_of_monotoneOn_eq_of_lt hconn hm hp hb hab heq hd
  · have hneg : MonotoneOn (fun t => -f (Function.update p 0 t))
        {t : ℝ | Function.update p 0 t ∈ C} := by
      intro a ha c hc hac
      exact neg_le_neg (hm ha hc hac)
    have heqneg : -f (Function.update p 0 (p 0)) = -f (Function.update p 0 b) :=
      congrArg Neg.neg heq
    have hz := FinitenessTwo.eq_zero_of_monotoneOn_eq_of_lt hconn hneg hp hb hab heqneg hd.neg
    linarith

/-- A nonzero first partial makes `heightFirst` injective on any open,
coordinate-connected, separately monotone base. -/
lemma injOn_heightFirst_of_separatelyMonotone
    {f : Space 2 → ℝ} {C : Set (Space 2)}
    (hC : IsOpen C) (hf : ContDiffOn ℝ 1 f C)
    (hconn : CoordinateSlicesOrdConnected C) (hmono : SeparatelyMonotoneOn f C)
    (hne : ∀ p ∈ C, (fderiv ℝ f p) ![1, 0] ≠ 0) :
    InjOn (heightFirst f) C := by
  intro p hp q hq heq
  have hy : p 1 = q 1 := by
    simpa only [heightFirst, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero] using
      congrArg (fun r : Space 2 => r 1) heq
  have hff : f p = f q := by
    simpa only [heightFirst, Matrix.cons_val_zero] using
      congrArg (fun r : Space 2 => r 0) heq
  have hupdatePQ : Function.update p 0 (q 0) = q := by
    funext i
    fin_cases i
    · simp
    · simp [hy]
  have hupdateQP : Function.update q 0 (p 0) = p := by
    funext i
    fin_cases i
    · simp
    · simp [hy]
  have hfd (r : Space 2) (hr : r ∈ C) : DifferentiableAt ℝ f r :=
    (hf.contDiffAt (hC.mem_nhds hr)).differentiableAt one_ne_zero
  rcases lt_trichotomy (p 0) (q 0) with hlt | heq0 | hgt
  · have hz := coordPartial_eq_zero_of_separatelyMonotone_eq_of_lt
      (hconn p 0) (hmono p 0) (by simpa using hp) (by simpa [hupdatePQ] using hq)
      hlt (by simpa [hupdatePQ] using hff) (by simpa using hfd p hp)
    have hdir : MCellGeneral.coordDir (0 : Fin 2) = ![1, 0] := by
      funext i
      fin_cases i <;> simp [MCellGeneral.coordDir, Pi.single_apply]
    rw [MCellGeneral.coordPartial, hdir] at hz
    exact False.elim (hne p hp (by simpa only [Function.update_eq_self] using hz))
  · funext i
    fin_cases i
    · exact heq0
    · exact hy
  · have hz := coordPartial_eq_zero_of_separatelyMonotone_eq_of_lt
      (hconn q 0) (hmono q 0) (by simpa using hq) (by simpa [hupdateQP] using hp)
      hgt (by simpa [hupdateQP] using hff.symm) (by simpa using hfd q hq)
    have hdir : MCellGeneral.coordDir (0 : Fin 2) = ![1, 0] := by
      funext i
      fin_cases i <;> simp [MCellGeneral.coordDir, Pi.single_apply]
    rw [MCellGeneral.coordPartial, hdir] at hz
    exact False.elim (hne q hq (by simpa only [Function.update_eq_self] using hz))

#print axioms injOn_heightFirst_of_separatelyMonotone

/-- A definable image of a cell of index at most one in the plane is `H²`-null. -/
theorem H_two_eq_zero_of_isCell_index_le_one
    (S : OMinStructure) {m : ℕ} (hm : 2 ≤ m)
    {G : Space 2 → Space m} (hGdef : S.Definable (2 + m) (graphOf G))
    {C : Set (Space 2)} {e : ℕ} (hC : IsCell S 2 C e) (he : e ≤ 1) :
    CountingOMinimal.H m 2 (G '' C) = 0 := by
  by_cases he0 : e = 0
  · subst e
    obtain ⟨x, hx⟩ := IsCell.nonempty hC
    have hCx : C = {x} := by
      ext y
      simp only [mem_singleton_iff]
      exact ⟨fun hy => IsCell.subsingleton_of_index_zero hC hy hx, fun hy => hy ▸ hx⟩
    rw [hCx, image_singleton]
    exact (isHJRctifiable_singleton_zero (G x)).isJRectifiableModuloNull.higher_measure_eq_zero
      (by omega)
  · have he1 : e = 1 := by omega
    subst e
    obtain ⟨c, hcdef⟩ := IsCell.exists_definableCellChart (S := S) hC
    let Q : Space 1 → Space m := G ∘ c.φ
    have hQdef : S.Definable (1 + m) (graphOf Q) := by
      apply graphOf_of_dmapOn_univ
      exact definableMap_comp (S := S) (D := Set.univ) (E := Set.univ)
        (φ := c.φ) (ψ := G) (dmapOn_univ_of_graphOf hcdef)
        (dmapOn_univ_of_graphOf hGdef) (fun _ _ => Set.mem_univ _)
    have himage : Q '' (Set.univ : Set (Space 1)) = G '' C := by
      ext y
      constructor
      · rintro ⟨u, -, rfl⟩
        exact ⟨c.φ u, c.mapsTo (Set.mem_univ _), rfl⟩
      · intro hy
        obtain ⟨x, hxC, rfl⟩ := hy
        obtain ⟨u, hu⟩ := c.surjOn x hxC
        exact ⟨u, Set.mem_univ _, congrArg G hu⟩
    rw [← himage]
    exact H_two_eq_zero_of_subset_definable_image_spaceOne S hm Q hQdef (Set.Subset.rfl)

#print axioms H_two_eq_zero_of_isCell_index_le_one

/-- The nonzero locus of a coordinate of a totalized Fréchet derivative is
 definable. -/
lemma definable_fderivCoord_ne_zero (S : OMinStructure) {d : ℕ}
    {f : Space d → ℝ} (hf : S.Definable (d + 1) (graphOn f)) (i : Fin d) :
    S.Definable d {p | DefinableFDeriv.fderivCoord f p i ≠ 0} := by
  have hd := DefinableFDeriv.definable_fderivCoord_apply_graph S hf i
  have hpos : S.Definable d {p | 0 < DefinableFDeriv.fderivCoord f p i} :=
    PlanarGraphAssembly.definable_zero_lt_of_graphOn hd
  have hneg : S.Definable d {p | DefinableFDeriv.fderivCoord f p i < 0} :=
    PlanarGraphAssembly.definable_lt_zero_of_graphOn hd
  have hu := S.definable_union d hpos hneg
  convert hu using 2
  ext p
  simp only [mem_ofPred_eq, mem_union, ne_eq]
  constructor
  · intro h
    rcases lt_trichotomy (DefinableFDeriv.fderivCoord f p i) 0 with hlt | heq | hgt
    · exact Or.inr hlt
    · exact False.elim (h heq)
    · exact Or.inl hgt
  · rintro (h | h)
    · exact ne_of_gt h
    · exact ne_of_lt h

#print axioms definable_fderivCoord_ne_zero

/-- Planar rank-one case in which every point has a nonzero first-coordinate
 partial of some output. All pairwise minors vanish. -/
theorem H_two_eq_zero_of_rankOneFirst
    (S : OMinStructure) {m : ℕ} (hm : 2 ≤ m)
    {G : Space 2 → Space m} {B : Set (Space 2)}
    (hBdef : S.Definable 2 B) (hB : IsOpen B)
    (hG : ContDiffOn ℝ 1 G B) (hGdef : S.Definable (2 + m) (graphOf G))
    (hminor : ∀ p ∈ B, ∀ a k : Fin m,
      (fderiv ℝ (fun r => G r a) p) ![1, 0] *
          (fderiv ℝ (fun r => G r k) p) ![0, 1] -
        (fderiv ℝ (fun r => G r a) p) ![0, 1] *
          (fderiv ℝ (fun r => G r k) p) ![1, 0] = 0)
    (hrank : ∀ p ∈ B, ∃ a : Fin m, (fderiv ℝ (fun r => G r a) p) ![1, 0] ≠ 0) :
    CountingOMinimal.H m 2 (G '' B) = 0 := by
  classical
  let dl : Fin m → Space 2 → ℝ := fun a p =>
    DefinableFDeriv.fderivCoord (fun r => G r a) p 0
  let D : Fin m → Set (Space 2) := fun a => B ∩ {p | dl a p ≠ 0}
  have hDdef (a : Fin m) : S.Definable 2 (D a) := by
    apply lemma_3_1_i_proof S hBdef
    exact definable_fderivCoord_ne_zero S (definable_graphOn_coordinate S hGdef a) 0
  have hDopen (a : Fin m) : IsOpen (D a) := by
    have hcont : ContinuousOn (dl a) B := by
      have h := (contDiffOn_pi.mp hG a).continuousOn_fderiv_of_isOpen hB le_rfl
      have hvec : ContinuousOn (fun _ : Space 2 => (![1, 0] : Space 2)) B := continuousOn_const
      have h' : ContinuousOn (fun p => (fderiv ℝ (fun r => G r a) p) ![1, 0]) B :=
        h.clm_apply hvec
      simpa only [dl, PlanarGraphAssembly.fderivCoord_plane_zero] using h'
    exact hcont.isOpen_inter_preimage hB isOpen_ne
  have hmain (a : Fin m) : CountingOMinimal.H m 2 (G '' D a) = 0 := by
    let fs : Finset (Space 2 → ℝ) :=
      Finset.univ.image (fun k : Fin m => fun p => G p k)
    have hfs : ∀ f ∈ fs, S.Definable (2 + 1) (graphOn f) := by
      intro f hf
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hf
      exact definable_graphOn_coordinate S hGdef k
    obtain ⟨P, hPpart, hPprop⟩ :=
      MonotoneCells.exists_separatelyMonotoneFamily_subcellPartition S (by omega)
        (D a) (hDdef a) fs hfs
    have hnull : CountingOMinimal.H m 2 (⋃ C ∈ (P : Set (Set (Space 2))), G '' C) = 0 := by
      apply (measure_biUnion_null_iff P.countable_toSet).2
      intro C hCD
      obtain ⟨e, hC, hCsub⟩ := hPpart.1 C hCD
      have hconn := (hPprop C hCD).1
      have hmono := (hPprop C hCD).2
      by_cases he : e = 2
      · subst e
        apply H_two_eq_zero_of_zero_minors_heightFirst S hm (a := a) (IsCell.definable S hC)
          (IsCell.isOpen_of_index_eq hC rfl)
          (hG.mono (fun p hp => (hCsub hp).1)) hGdef
        · apply injOn_heightFirst_of_separatelyMonotone
            (IsCell.isOpen_of_index_eq hC rfl)
            ((contDiffOn_pi.mp hG a).mono (fun p hp => (hCsub hp).1)) hconn
          · exact hmono (fun p => G p a) (Finset.mem_image.mpr
              ⟨a, Finset.mem_univ a, rfl⟩)
          · intro p hp
            simpa only [dl, mem_ofPred_eq, PlanarGraphAssembly.fderivCoord_plane_zero] using
              (hCsub hp).2
        · intro p hp
          simpa only [dl, mem_ofPred_eq, PlanarGraphAssembly.fderivCoord_plane_zero] using
            (hCsub hp).2
        · intro p hp k
          exact hminor p (hCsub hp).1 a k
      · have hele : e ≤ 1 := by
          have hle := hC.index_le
          omega
        exact H_two_eq_zero_of_isCell_index_le_one S hm hGdef hC hele
    apply measure_mono_null ?_ hnull
    rintro y ⟨p, hp, rfl⟩
    obtain ⟨C, hCD, hpC⟩ := hPpart.2.2 p hp
    exact mem_iUnion₂.mpr ⟨C, hCD, p, hpC, rfl⟩
  have hnull : CountingOMinimal.H m 2 (⋃ a, G '' D a) = 0 :=
    measure_iUnion_null hmain
  apply measure_mono_null ?_ hnull
  rintro y ⟨p, hp, rfl⟩
  obtain ⟨a, ha⟩ := hrank p hp
  have ha' : dl a p ≠ 0 := by
    simpa only [dl, PlanarGraphAssembly.fderivCoord_plane_zero] using ha
  exact mem_iUnion.mpr ⟨a, p, ⟨hp, ha'⟩, rfl⟩

#print axioms H_two_eq_zero_of_rankOneFirst

/-- The second-coordinate counterpart of `rankOneFirst`, transported through the
involutive planar coordinate swap. -/
theorem H_two_eq_zero_of_rankOneSecond
    (S : OMinStructure) {m : ℕ} (hm : 2 ≤ m)
    {G : Space 2 → Space m} {B : Set (Space 2)}
    (hBdef : S.Definable 2 B) (hB : IsOpen B)
    (hG : ContDiffOn ℝ 1 G B) (hGdef : S.Definable (2 + m) (graphOf G))
    (hminor : ∀ p ∈ B, ∀ a k : Fin m,
      (fderiv ℝ (fun r => G r a) p) ![1, 0] *
          (fderiv ℝ (fun r => G r k) p) ![0, 1] -
        (fderiv ℝ (fun r => G r a) p) ![0, 1] *
          (fderiv ℝ (fun r => G r k) p) ![1, 0] = 0)
    (hrank : ∀ p ∈ B, ∃ a : Fin m, (fderiv ℝ (fun r => G r a) p) ![0, 1] ≠ 0) :
    CountingOMinimal.H m 2 (G '' B) = 0 := by
  classical
  let τ : Space 2 ≃ₗᵢ[ℝ] Space 2 := permSpaceLinear FinitenessTwo.swapPlane
  let B' : Set (Space 2) := τ '' B
  let G' : Space 2 → Space m := fun p => G (τ p)
  have hτpoint (p : Space 2) : τ p = ![p 1, p 0] := by
    exact FinitenessTwo.permSpaceLinear_swapPlane_apply p
  have hτinvol (p : Space 2) : τ (τ p) = p := by
    exact FinitenessTwo.permSpaceLinear_swapPlane_invol p
  have hτdef : DMapOn S Set.univ τ := by
    apply dmapOn_univ_of_graphOf
    have h₁ : S.Definable (2 + 1) (graphOn (fun p : Space 2 => p 1)) :=
      graphOn_of_dmapOn (dmapOn_coord S 1)
    have h₀ : S.Definable (2 + 1) (graphOn (fun p : Space 2 => p 0)) :=
      graphOn_of_dmapOn (dmapOn_coord S 0)
    have hp := definable_graphOf_pair h₁ h₀
    convert hp using 2
    ext p i
    fin_cases i <;> exact hτpoint p ▸ rfl
  have hB'def : S.Definable 2 B' := by
    have h := definableMap_image S hBdef hτdef
    simpa only [Set.inter_univ] using h
  have hB'open : IsOpen B' := by
    exact τ.toContinuousLinearEquiv.toHomeomorph.isOpenMap B hB
  have hG'def : S.Definable (2 + m) (graphOf G') := by
    apply graphOf_of_dmapOn_univ
    exact definableMap_comp (S := S) (D := Set.univ) (E := Set.univ)
      (φ := τ) (ψ := G) hτdef (dmapOn_univ_of_graphOf hGdef) (fun _ _ => Set.mem_univ _)
  have hG' : ContDiffOn ℝ 1 G' B' := by
    apply hG.comp τ.toContinuousLinearEquiv.contDiff.contDiffOn
    intro p hp
    obtain ⟨x, hx, rfl⟩ := hp
    exact (hτinvol x).symm ▸ hx
  have hfd (k : Fin m) (p : Space 2) (hp : p ∈ B') :
      DifferentiableAt ℝ (fun r => G r k) (τ p) := by
    obtain ⟨x, hx, hpx⟩ := hp
    rw [← hpx, hτinvol]
    exact ((contDiffOn_pi.mp hG k).contDiffAt (hB.mem_nhds hx)).differentiableAt one_ne_zero
  have hzero (a k : Fin m) (p : Space 2) (hp : p ∈ B') :
      (fderiv ℝ (fun r => G' r a) p) ![1, 0] *
          (fderiv ℝ (fun r => G' r k) p) ![0, 1] -
        (fderiv ℝ (fun r => G' r a) p) ![0, 1] *
          (fderiv ℝ (fun r => G' r k) p) ![1, 0] = 0 := by
    obtain ⟨x, hx, rfl⟩ := hp
    have hax : DifferentiableAt ℝ (fun r => G r a) (τ (τ x)) := by
      simpa only [hτinvol] using hfd a (τ x) ⟨x, hx, rfl⟩
    have hkx : DifferentiableAt ℝ (fun r => G r k) (τ (τ x)) := by
      simpa only [hτinvol] using hfd k (τ x) ⟨x, hx, rfl⟩
    have ha0 := FinitenessTwo.fderiv_swappedFun_apply_e0 (f := fun r => G r a) hax
    have ha1 := FinitenessTwo.fderiv_swappedFun_apply_e1 (f := fun r => G r a) hax
    have hk0 := FinitenessTwo.fderiv_swappedFun_apply_e0 (f := fun r => G r k) hkx
    have hk1 := FinitenessTwo.fderiv_swappedFun_apply_e1 (f := fun r => G r k) hkx
    change (fderiv ℝ (fun r => G (τ r) a) (τ x)) ![1, 0] *
        (fderiv ℝ (fun r => G (τ r) k) (τ x)) ![0, 1] -
      (fderiv ℝ (fun r => G (τ r) a) (τ x)) ![0, 1] *
        (fderiv ℝ (fun r => G (τ r) k) (τ x)) ![1, 0] = 0
    change (fderiv ℝ (FinitenessTwo.swappedFun (fun r => G r a)) (τ x)) ![1, 0] *
        (fderiv ℝ (FinitenessTwo.swappedFun (fun r => G r k)) (τ x)) ![0, 1] -
      (fderiv ℝ (FinitenessTwo.swappedFun (fun r => G r a)) (τ x)) ![0, 1] *
        (fderiv ℝ (FinitenessTwo.swappedFun (fun r => G r k)) (τ x)) ![1, 0] = 0
    rw [ha0, ha1, hk0, hk1, hτinvol]
    have hm' := hminor x hx a k
    nlinarith
  have hnull : CountingOMinimal.H m 2 (G' '' B') = 0 := by
    apply H_two_eq_zero_of_rankOneFirst S hm hB'def hB'open hG' hG'def
      (fun p hp a k => hzero a k p hp)
    intro p hp
    obtain ⟨x, hx, rfl⟩ := hp
    obtain ⟨a, ha⟩ := hrank x hx
    refine ⟨a, ?_⟩
    have hax : DifferentiableAt ℝ (fun r => G r a) (τ (τ x)) := by
      simpa only [hτinvol] using hfd a (τ x) ⟨x, hx, rfl⟩
    have ha0 := FinitenessTwo.fderiv_swappedFun_apply_e0 (f := fun r => G r a) hax
    change (fderiv ℝ (FinitenessTwo.swappedFun (fun r => G r a)) (τ x)) ![1, 0] ≠ 0
    rw [ha0, hτinvol]
    exact ha
  have himage : G' '' B' = G '' B := by
    ext y
    constructor
    · rintro ⟨p, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by simp only [G', hτinvol]⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨τ x, ⟨x, hx, rfl⟩, ?_⟩
      simp only [G', hτinvol]
  rwa [himage] at hnull

#print axioms H_two_eq_zero_of_rankOneSecond

/-- Rank-zero case, allowing a non-open parameter set by cell decomposition. -/
theorem H_two_eq_zero_of_rankZero
    (S : OMinStructure) {m : ℕ} (hm : 2 ≤ m)
    {G : Space 2 → Space m} {B : Set (Space 2)}
    (hBdef : S.Definable 2 B) (hG : ContDiffOn ℝ 1 G B)
    (hGdef : S.Definable (2 + m) (graphOf G))
    (hzeroX : ∀ p ∈ B, ∀ a : Fin m,
      (fderiv ℝ (fun r => G r a) p) ![1, 0] = 0)
    (hzeroY : ∀ p ∈ B, ∀ a : Fin m,
      (fderiv ℝ (fun r => G r a) p) ![0, 1] = 0) :
    CountingOMinimal.H m 2 (G '' B) = 0 := by
  classical
  obtain ⟨D, hDcell, -, hDcover, hDpart⟩ :=
    theorem36Hypothesis_unconditional (S := S) 2 (by omega) B hBdef
  let E : Finset (Set (Space 2)) := D.filter (fun C => decide (C ⊆ B))
  have hnull : CountingOMinimal.H m 2 (⋃ C ∈ (E : Set (Set (Space 2))), G '' C) = 0 := by
    apply (measure_biUnion_null_iff E.countable_toSet).2
    intro C hCE
    have hdata := Finset.mem_filter.mp hCE
    have hCD : C ∈ D := hdata.1
    have hCB : C ⊆ B := of_decide_eq_true hdata.2
    obtain ⟨e, hC⟩ := hDcell C hCD
    by_cases he : e = 2
    · subst e
      apply H_two_eq_zero_of_vertical_fderiv_eq_zero S hm (F := G)
        (IsCell.definable S hC) (IsCell.isOpen_of_index_eq hC rfl)
        (hG.mono hCB).differentiableOn_one hGdef
      intro p hp
      funext a
      have hfd : ∀ k : Fin m, DifferentiableAt ℝ (fun r => G r k) p := by
        intro k
        exact ((contDiffOn_pi.mp (hG.mono hCB) k).contDiffAt
          ((IsCell.isOpen_of_index_eq hC rfl).mem_nhds hp)).differentiableAt one_ne_zero
      rw [fderiv_pi hfd, ContinuousLinearMap.pi_apply]
      exact hzeroY p (hCB hp) a
    · have hele : e ≤ 1 := by
        have hle := hC.index_le
        omega
      exact H_two_eq_zero_of_isCell_index_le_one S hm hGdef hC hele
  apply measure_mono_null ?_ hnull
  rintro y ⟨p, hp, rfl⟩
  obtain ⟨C, hCD, hpC⟩ := hDcover p
  have hCB : C ⊆ B := by
    rcases hDpart C hCD with hsub | hdisj
    · exact hsub
    · exact False.elim (Set.disjoint_left.mp hdisj hpC hp)
  exact mem_iUnion₂.mpr ⟨C, Finset.mem_filter.mpr ⟨hCD, decide_eq_true hCB⟩, p, hpC, rfl⟩

#print axioms H_two_eq_zero_of_rankZero

/-- A C1 planar map all of whose output-coordinate `2×2` minors vanish has
`H²`-null image on its definable open domain. -/
theorem H_two_eq_zero_of_rankLeOne
    (S : OMinStructure) {m : ℕ} (hm : 2 ≤ m)
    {G : Space 2 → Space m} {B : Set (Space 2)}
    (hBdef : S.Definable 2 B) (hB : IsOpen B)
    (hG : ContDiffOn ℝ 1 G B) (hGdef : S.Definable (2 + m) (graphOf G))
    (hminor : ∀ p ∈ B, ∀ a k : Fin m,
      (fderiv ℝ (fun r => G r a) p) ![1, 0] *
          (fderiv ℝ (fun r => G r k) p) ![0, 1] -
        (fderiv ℝ (fun r => G r a) p) ![0, 1] *
          (fderiv ℝ (fun r => G r k) p) ![1, 0] = 0) :
    CountingOMinimal.H m 2 (G '' B) = 0 := by
  classical
  let D0 : Fin m → Set (Space 2) := fun a => B ∩
    {p | DefinableFDeriv.fderivCoord (fun r => G r a) p 0 ≠ 0}
  let D1 : Fin m → Set (Space 2) := fun a => B ∩
    {p | DefinableFDeriv.fderivCoord (fun r => G r a) p 1 ≠ 0}
  have hD0def (a : Fin m) : S.Definable 2 (D0 a) :=
    lemma_3_1_i_proof S hBdef
      (definable_fderivCoord_ne_zero S (definable_graphOn_coordinate S hGdef a) 0)
  have hD1def (a : Fin m) : S.Definable 2 (D1 a) :=
    lemma_3_1_i_proof S hBdef
      (definable_fderivCoord_ne_zero S (definable_graphOn_coordinate S hGdef a) 1)
  have hD0open (a : Fin m) : IsOpen (D0 a) := by
    have hcont : ContinuousOn (fun p => (fderiv ℝ (fun r => G r a) p) ![1, 0]) B := by
      have h := (contDiffOn_pi.mp hG a).continuousOn_fderiv_of_isOpen hB le_rfl
      exact h.clm_apply (continuousOn_const : ContinuousOn (fun _ : Space 2 => (![1, 0] : Space 2)) B)
    have hopen := hcont.isOpen_inter_preimage hB (isOpen_ne : IsOpen {y : ℝ | y ≠ 0})
    convert hopen using 1
    · ext p
      simp only [D0, PlanarGraphAssembly.fderivCoord_plane_zero]
      rfl
  have hD1open (a : Fin m) : IsOpen (D1 a) := by
    have hcont : ContinuousOn (fun p => (fderiv ℝ (fun r => G r a) p) ![0, 1]) B := by
      have h := (contDiffOn_pi.mp hG a).continuousOn_fderiv_of_isOpen hB le_rfl
      exact h.clm_apply (continuousOn_const : ContinuousOn (fun _ : Space 2 => (![0, 1] : Space 2)) B)
    have hopen := hcont.isOpen_inter_preimage hB (isOpen_ne : IsOpen {y : ℝ | y ≠ 0})
    convert hopen using 1
    · ext p
      simp only [D1, PlanarGraphAssembly.fderivCoord_plane_one]
      rfl
  let B1 : Set (Space 2) := ⋃ a, D0 a
  let B2 : Set (Space 2) := ⋃ a, D1 a
  have hB1def : S.Definable 2 B1 := definable_iUnion_fintype S hD0def
  have hB2def : S.Definable 2 B2 := definable_iUnion_fintype S hD1def
  have hB1open : IsOpen B1 := isOpen_iUnion hD0open
  have hB2open : IsOpen B2 := isOpen_iUnion hD1open
  have hB1sub : B1 ⊆ B := by
    apply iUnion_subset
    intro a
    exact inter_subset_left
  have hB2sub : B2 ⊆ B := by
    apply iUnion_subset
    intro a
    exact inter_subset_left
  have hnull1 : CountingOMinimal.H m 2 (G '' B1) = 0 := by
    apply H_two_eq_zero_of_rankOneFirst S hm hB1def hB1open (hG.mono hB1sub) hGdef
      (fun p hp a k => hminor p (hB1sub hp) a k)
    intro p hp
    obtain ⟨a, ha⟩ := mem_iUnion.mp hp
    exact ⟨a, by simpa only [D0, mem_ofPred_eq, PlanarGraphAssembly.fderivCoord_plane_zero] using ha.2⟩
  have hnull2 : CountingOMinimal.H m 2 (G '' B2) = 0 := by
    apply H_two_eq_zero_of_rankOneSecond S hm hB2def hB2open (hG.mono hB2sub) hGdef
      (fun p hp a k => hminor p (hB2sub hp) a k)
    intro p hp
    obtain ⟨a, ha⟩ := mem_iUnion.mp hp
    exact ⟨a, by simpa only [D1, mem_ofPred_eq, PlanarGraphAssembly.fderivCoord_plane_one] using ha.2⟩
  let Z : Set (Space 2) := B \ (B1 ∪ B2)
  have hZdef : S.Definable 2 Z := by
    change S.Definable 2 (B ∩ (B1 ∪ B2)ᶜ)
    apply lemma_3_1_i_proof S hBdef
    exact S.definable_compl 2 (S.definable_union 2 hB1def hB2def)
  have hnullZ : CountingOMinimal.H m 2 (G '' Z) = 0 := by
    apply H_two_eq_zero_of_rankZero S hm hZdef (hG.mono (sdiff_subset)) hGdef
    · intro p hp a
      have hpB : p ∈ B := hp.1
      by_contra hne
      apply hp.2
      left
      apply mem_iUnion.mpr
      refine ⟨a, hpB, ?_⟩
      simpa only [D0, mem_ofPred_eq, PlanarGraphAssembly.fderivCoord_plane_zero] using hne
    · intro p hp a
      have hpB : p ∈ B := hp.1
      by_contra hne
      apply hp.2
      right
      apply mem_iUnion.mpr
      refine ⟨a, hpB, ?_⟩
      simpa only [D1, mem_ofPred_eq, PlanarGraphAssembly.fderivCoord_plane_one] using hne
  have hsub : G '' B ⊆ (G '' B1 ∪ G '' B2) ∪ G '' Z := by
    rintro y ⟨p, hp, rfl⟩
    by_cases hp1 : p ∈ B1
    · exact Or.inl (Or.inl ⟨p, hp1, rfl⟩)
    by_cases hp2 : p ∈ B2
    · exact Or.inl (Or.inr ⟨p, hp2, rfl⟩)
    · exact Or.inr ⟨p, ⟨hp, by simp [hp1, hp2]⟩, rfl⟩
  apply measure_mono_null hsub
  exact measure_union_null (measure_union_null hnull1 hnull2) hnullZ

#print axioms H_two_eq_zero_of_rankLeOne

end
end CountingOMinimal.RankDeficient
