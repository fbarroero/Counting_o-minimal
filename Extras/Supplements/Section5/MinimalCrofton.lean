/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: the minimal Crofton fragments that actually imply `d = 2` — definability is essential

Paper context: §5, Proposition 5.6.  `Extras/Counterexamples/Section5/CroftonCounterexample.lean` proves that the
unrestricted `CoordinateComponentProjectionBound` of `Section5/CroftonFiniteness.lean` is **false**
(a Vitali selector is rectifiable modulo null sets at 2, has positive `H²`, and has vanishing
coordinate-multiplicity integrals).  This file records the repaired statements and shows they suffice:

* `BoundedDefinableDimLeTwoCoordinateComponentProjectionBound S` — the inequality for bounded
  definable `A` of dimension `≤ 2`, with **no** separate rectifiability premise (that premise is
  *proved* from `dim ≤ 2`: `isJRectifiableModuloNull_definable_of_dim_le_two`, via the general cell
  rectification at indices 1 and 2 — so `IsJRectifiableModuloNull` is not an input at dimension two
  for definable sets);
* `BoundedDefinableCoordinateComponentProjectionBound S` — the bounded definable form;
* `BoundedGraphCellTwoCoordinateComponentProjectionBound S` — the **minimal** form: only bounded
  definable scalar graphs over two-cells;
* and the chain `boundedGraphCellTwoExactMeasureFinite_of_graphCellCrofton`,
  `proposition_5_6_dimension_two_of_graphCellCrofton`,
  `proposition_5_6_dimension_two_of_boundedDefinableCrofton` — **Proposition 5.6 at `d = 2`** from
  the minimal form;
* `exists_uniform_coordinateProjection_area_bound_of_boundedDefinableCrofton` and the parameterized
  multiplicity lemmas — the shape a proof of the fragment would give, along with the uniform
  multiplicity bound it consumes.

So the live target at `d = 2` is: the coordinate Crofton inequality **for bounded definable sets**
(or even just for scalar graphs over two-cells).  Provenance: swarm `smxfw6llt`, member m6; every
declaration prints only [propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section5.CroftonFiniteness

namespace CountingOMinimal.CroftonFiniteness

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory

noncomputable section

/-- The bounded-definable, positive-ambient-dimensional part of the coordinate
Crofton inequality. Unlike `CoordinateComponentProjectionBound`, this makes no
claim about non-definable rectifiable-modulo-null sets. -/
def BoundedDefinableCoordinateComponentProjectionBound (S : OMinStructure) : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ {A : Set (Space n)}, S.Definable n A →
    IsBounded A → IsJRectifiableModuloNull A 2 →
      H n 2 A ≤ ∑ I : Fin 2 ↪ Fin n, ∫⁻ y, componentMultiplicity A I y

/-- The full coordinate inequality implies its bounded definable part. -/
theorem boundedDefinableCoordinateComponentProjectionBound_of_full
    (hcrofton : CoordinateComponentProjectionBound) (S : OMinStructure) :
    BoundedDefinableCoordinateComponentProjectionBound S := by
  intro n hn A hA hbdd hrect
  exact hcrofton A hrect

/-- Finiteness needs only the bounded definable part of Crofton. -/
theorem H_ne_top_of_boundedDefinableCoordinateComponentProjectionBound
    (hcrofton : BoundedDefinableCoordinateComponentProjectionBound S)
    {n : ℕ} (hn : 0 < n) {A : Set (Space n)} (hA : S.Definable n A)
    (hbdd : IsBounded A) (hrect : IsJRectifiableModuloNull A 2) : H n 2 A ≠ ⊤ := by
  exact ne_top_of_le_ne_top (coordinateMultiplicitySum_ne_top S hn hA hbdd)
    (hcrofton hn hA hbdd hrect)

/-- The precise graph-cell fragment of coordinate Crofton used by the `d = 2`
assembly. Its only sets are bounded definable scalar graphs over 2-cells. -/
def BoundedGraphCellTwoCoordinateComponentProjectionBound (S : OMinStructure) : Prop :=
  ∀ {n : ℕ} {X : Set (Space n)} {F : Space n → ℝ}, IsCell S n X 2 →
    ContinuousOn F X →
    S.Definable (n + 1) {q | init q ∈ X ∧ lastCoord q = F (init q)} →
    IsBounded {q | init q ∈ X ∧ lastCoord q = F (init q)} →
      H (n + 1) 2 {q | init q ∈ X ∧ lastCoord q = F (init q)} ≤
        ∑ I : Fin 2 ↪ Fin (n + 1),
          ∫⁻ y, componentMultiplicity
            {q | init q ∈ X ∧ lastCoord q = F (init q)} I y

/-- The bounded definable Crofton fragment includes the graph-cell fragment. -/
theorem boundedGraphCellTwoCoordinateComponentProjectionBound_of_boundedDefinable
    (hcrofton : BoundedDefinableCoordinateComponentProjectionBound S) :
    BoundedGraphCellTwoCoordinateComponentProjectionBound S := by
  intro n X F hX hFc hFd hbdd
  exact hcrofton (by omega) hFd hbdd
    (isJRectifiableModuloNull_cell_two S (IsCell.graph hX hFc hFd))

/-- The graph-cell Crofton fragment suffices for the exact minimal finiteness
input of the existing `d = 2` assembly. -/
theorem boundedGraphCellTwoExactMeasureFinite_of_graphCellCrofton
    (hcrofton : BoundedGraphCellTwoCoordinateComponentProjectionBound S) :
    BoundedGraphCellTwoExactMeasureFinite S := by
  intro n X F hX hFc hFd hbdd
  exact ne_top_of_le_ne_top (coordinateMultiplicitySum_ne_top S (by omega) hFd hbdd)
    (hcrofton hX hFc hFd hbdd)

/-- Proposition 5.6 at `d = 2` needs only the graph-cell Crofton fragment,
not the inequality for arbitrary rectifiable-modulo-null sets. -/
theorem proposition_5_6_dimension_two_of_graphCellCrofton
    (hcrofton : BoundedGraphCellTwoCoordinateComponentProjectionBound S)
    {n : ℕ} {A : Set (Space n)} (hdef : S.IsDefinable n A)
    (hbdd : IsBounded A) (hdim : dim S n A = (2 : WithBot ℕ)) :
    ∀ j : ℕ, 2 ≤ j → j ≤ n → IsHJRctifiable A j :=
  proposition_5_6_dimension_two_of_graphMeasureFinite S
    (boundedGraphCellTwoExactMeasureFinite_of_graphCellCrofton hcrofton)
    hdef hbdd hdim

/-- The bounded definable Crofton fragment also suffices for the whole capstone. -/
theorem proposition_5_6_dimension_two_of_boundedDefinableCrofton
    (hcrofton : BoundedDefinableCoordinateComponentProjectionBound S)
    {n : ℕ} {A : Set (Space n)} (hdef : S.IsDefinable n A)
    (hbdd : IsBounded A) (hdim : dim S n A = (2 : WithBot ℕ)) :
    ∀ j : ℕ, 2 ≤ j → j ≤ n → IsHJRctifiable A j :=
  proposition_5_6_dimension_two_of_graphCellCrofton
    (boundedGraphCellTwoCoordinateComponentProjectionBound_of_boundedDefinable hcrofton)
    hdef hbdd hdim

/-- Every cell of index at most two is `H²`-rectifiable modulo null sets.
No boundedness or `H²`-finiteness is needed. -/
lemma isJRectifiableModuloNull_cell_at_two (S : OMinStructure)
    {n d : ℕ} {C : Set (Space n)} (hC : IsCell S n C d) (hd : d ≤ 2) :
    IsJRectifiableModuloNull C 2 := by
  have hreg : ∀ k : ℕ, 1 ≤ k → k ≤ d → C1RefinedBase S k := by
    intro k hk hkd
    have hk2 : k ≤ 2 := hkd.trans hd
    have hk' : k = 1 ∨ k = 2 := by omega
    rcases hk' with rfl | rfl
    · exact c1RefinedBase_one
    · exact DefinableFDeriv.c1RefinedBase_two_proved S
  have hrect := isJRectifiableModuloNull_cell S hreg hC
  by_cases hd2 : d = 2
  · simpa [hd2] using hrect
  · exact isJRectifiableModuloNull_of_measure_eq_zero
      (hrect.higher_measure_eq_zero (by omega))

/-- Every definable set of dimension at most two is `H²`-rectifiable modulo
null sets. This removes rectifiability as a separate geometric hypothesis. -/
lemma isJRectifiableModuloNull_definable_of_dim_le_two (S : OMinStructure)
    {n : ℕ} (hn : 0 < n) {A : Set (Space n)} (hA : S.Definable n A)
    (hdim : dim S n A ≤ (2 : WithBot ℕ)) : IsJRectifiableModuloNull A 2 := by
  classical
  obtain ⟨D, hDcell, hDdisj, hDcover, hDadapted⟩ :=
    theorem36Hypothesis_unconditional (S := S) n hn A hA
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
  apply isJRectifiableModuloNull_sUnion_finset
  intro C hCE
  have hdata : C ∈ D ∧ C ⊆ A := Finset.mem_filter.1 hCE
  obtain ⟨d, hC⟩ := hDcell C hdata.1
  have hd : d ≤ 2 := by
    exact_mod_cast (le_dim_of_cell hC hdata.2).trans hdim
  exact isJRectifiableModuloNull_cell_at_two S hC hd

/-- Crofton gives the projected-area form for one bounded definable set. -/
theorem exists_coordinateProjection_area_bound_of_boundedDefinableCrofton
    (hcrofton : BoundedDefinableCoordinateComponentProjectionBound S)
    {n : ℕ} (hn : 0 < n) {A : Set (Space n)} (hA : S.Definable n A)
    (hbdd : IsBounded A) (hrect : IsJRectifiableModuloNull A 2) :
    ∃ M : (Fin 2 ↪ Fin n) → ℕ,
      H n 2 A ≤ ∑ I, (M I : ℝ≥0∞) * volume (coordinateProjection I '' A) := by
  classical
  have hchoice : ∀ I : Fin 2 ↪ Fin n, ∃ M : ℕ,
      (∫⁻ y, componentMultiplicity A I y) ≤
        M * volume (coordinateProjection I '' A) := fun I =>
    lintegral_componentMultiplicity_le S hn hA I
  choose M hM using hchoice
  refine ⟨M, (hcrofton hn hA hbdd hrect).trans ?_⟩
  exact Finset.sum_le_sum fun I _ => hM I

/-- Indices selecting `(T,x)` from a point `(T,y,x)`, where `y : Space 2`. -/
def familySliceZIndices (m n : ℕ) : Fin (m + n) → Fin ((m + 2) + n) :=
  Fin.addCases
    (fun j : Fin m => Fin.castAdd n (Fin.castAdd 2 j))
    (fun j : Fin n => Fin.natAdd (m + 2) j)

@[simp] lemma coordMap_familySliceZIndices (m n : ℕ) (p : Space ((m + 2) + n)) :
    coordMap (familySliceZIndices m n) p =
      pair (fst (m := m) (n := 2) (fst (m := m + 2) (n := n) p)) (snd p) := by
  funext k
  refine Fin.addCases (motive := fun k => coordMap (familySliceZIndices m n) p k =
      pair (fst (m := m) (n := 2) (fst (m := m + 2) (n := n) p)) (snd p) k)
    (fun l => ?_) (fun r => ?_) k
  · simp [coordMap, pair, familySliceZIndices, fst]
  · simp [coordMap, pair, familySliceZIndices, snd]

/-- One definable family whose fibre at `(T,y)` is the `y`-coordinate slice
of `Z_T`.  Applying Corollary 3.13 to this family gives constants uniform in
both `T` and `y`, rather than merely a constant for each fixed `T`. -/
def parameterizedCoordinateSliceFamily {m n : ℕ} (Z : Set (Space (m + n)))
    (I : Fin 2 ↪ Fin n) : Set (Space ((m + 2) + n)) :=
  {p : Space ((m + 2) + n) |
    pair (fst (m := m) (n := 2) (fst (m := m + 2) (n := n) p)) (snd p) ∈ Z ∧
      coordinateProjection I (snd p) =
        snd (m := m) (n := 2) (fst (m := m + 2) (n := n) p)}

lemma definable_parameterizedCoordinateSliceFamily (S : OMinStructure) {m n : ℕ}
    (Z : Set (Space (m + n))) (hZ : S.IsDefinableFamily Z) (I : Fin 2 ↪ Fin n) :
    S.Definable ((m + 2) + n) (parameterizedCoordinateSliceFamily Z I) := by
  classical
  have hZ' : S.Definable ((m + 2) + n)
      {p : Space ((m + 2) + n) | coordMap (familySliceZIndices m n) p ∈ Z} :=
    definable_coordMap_preimage S (familySliceZIndices m n) hZ
  let E : Fin 2 → Set (Space ((m + 2) + n)) := fun k =>
    {p | p (Fin.natAdd (m + 2) (I k)) = p (Fin.castAdd n (Fin.natAdd m k))}
  have hE : S.Definable ((m + 2) + n) (⋂ k, E k) := by
    simpa using definable_biInter S (Finset.univ : Finset (Fin 2)) E
      (fun k _ => S.definable_eq ((m + 2) + n)
        (Fin.natAdd (m + 2) (I k)) (Fin.castAdd n (Fin.natAdd m k)))
  have hE' : S.Definable ((m + 2) + n)
      {p : Space ((m + 2) + n) | coordinateProjection I (snd p) =
        snd (m := m) (n := 2) (fst (m := m + 2) (n := n) p)} := by
    convert hE using 1
    ext p
    simp [E, coordinateProjection, snd, fst, funext_iff]
  have h := S.definable_inter hZ' hE'
  convert h using 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  rw [coordMap_familySliceZIndices]
  simp only [parameterizedCoordinateSliceFamily, Set.mem_ofPred_eq]

@[simp] lemma fiber_parameterizedCoordinateSliceFamily {m n : ℕ}
    (Z : Set (Space (m + n))) (I : Fin 2 ↪ Fin n) (a : Space (m + 2)) :
    fiber (parameterizedCoordinateSliceFamily Z I) a =
      coordinateSlice (fiber Z (fst a)) I (snd a) := by
  ext x
  simp [parameterizedCoordinateSliceFamily, coordinateSlice, fiber]

/-- Uniform component multiplicities for all fibres of a definable family. -/
lemma exists_componentMultiplicity_bound_parameterized (S : OMinStructure)
    {m n : ℕ} (hn : 0 < n) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (I : Fin 2 ↪ Fin n) :
    ∃ M : ℕ, ∀ (T : Space m) (y : Space 2),
      componentMultiplicity (fiber Z T) I y ≤ M := by
  obtain ⟨M, hM⟩ := corollary_3_13_gen (S := S)
    theorem36Hypothesis_unconditional (m := m + 2) (n := n) hn
      (definable_parameterizedCoordinateSliceFamily S Z hZ I)
  refine ⟨M, fun T y => ?_⟩
  have hbound := ENat.toENNReal_mono (hM (pair T y)).2
  rw [fiber_parameterizedCoordinateSliceFamily] at hbound
  rw [fst_pair T y, snd_pair T y] at hbound
  simpa [componentMultiplicity] using hbound

/-- The uniform multiplicity bound gives a uniform projected-area bound. -/
lemma lintegral_componentMultiplicity_le_parameterized (S : OMinStructure)
    {m n : ℕ} (hn : 0 < n) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (I : Fin 2 ↪ Fin n) :
    ∃ M : ℕ, ∀ T : Space m, (∫⁻ y, componentMultiplicity (fiber Z T) I y) ≤
      M * volume (coordinateProjection I '' fiber Z T) := by
  obtain ⟨M, hM⟩ := exists_componentMultiplicity_bound_parameterized S hn Z hZ I
  refine ⟨M, fun T => ?_⟩
  calc
    (∫⁻ y, componentMultiplicity (fiber Z T) I y) ≤
        ∫⁻ y, (coordinateProjection I '' fiber Z T).indicator
          (fun _ => (M : ℝ≥0∞)) y := by
      apply lintegral_mono
      intro y
      by_cases hy : y ∈ coordinateProjection I '' fiber Z T
      · simpa [Set.indicator_of_mem hy] using hM T y
      · simp [Set.indicator_of_notMem hy, componentMultiplicity_eq_zero_of_notMem I hy]
    _ ≤ M * volume (coordinateProjection I '' fiber Z T) :=
      lintegral_indicator_const_le _ _

/-- At `j = 2`, bounded definable Crofton yields the projected-area inequality
with constants uniform over a definable family.  Rectifiability modulo null is
kept as an explicit fibre-wise premise; no dimension-to-rectifiability theorem
is silently assumed. -/
theorem exists_uniform_coordinateProjection_area_bound_of_boundedDefinableCrofton
    (hcrofton : BoundedDefinableCoordinateComponentProjectionBound S)
    {m n : ℕ} (hn : 0 < n) (Z : Set (Space (m + n))) (hZ : S.IsDefinableFamily Z)
    (hbdd : ∀ T : Space m, IsBounded (fiber Z T))
    (hrect : ∀ T : Space m, IsJRectifiableModuloNull (fiber Z T) 2) :
    ∃ M : (Fin 2 ↪ Fin n) → ℕ, ∀ T : Space m,
      H n 2 (fiber Z T) ≤
        ∑ I, (M I : ℝ≥0∞) * volume (coordinateProjection I '' fiber Z T) := by
  classical
  have hchoice : ∀ I : Fin 2 ↪ Fin n, ∃ M : ℕ, ∀ T : Space m,
      (∫⁻ y, componentMultiplicity (fiber Z T) I y) ≤
        M * volume (coordinateProjection I '' fiber Z T) := fun I =>
    lintegral_componentMultiplicity_le_parameterized S hn Z hZ I
  choose M hM using hchoice
  refine ⟨M, fun T => ?_⟩
  calc
    H n 2 (fiber Z T) ≤ ∑ I, ∫⁻ y, componentMultiplicity (fiber Z T) I y :=
      hcrofton hn (lemma_3_1_vi_proof S hZ T) (hbdd T) (hrect T)
    _ ≤ ∑ I, (M I : ℝ≥0∞) * volume (coordinateProjection I '' fiber Z T) :=
      Finset.sum_le_sum fun I _ => hM I T

/-- The weakest definable Crofton fragment needed below: only bounded sets of
dimension at most two occur, and rectifiability modulo null is a theorem for
those sets rather than an extra premise. -/
def BoundedDefinableDimLeTwoCoordinateComponentProjectionBound
    (S : OMinStructure) : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ {A : Set (Space n)}, S.Definable n A →
    IsBounded A → dim S n A ≤ (2 : WithBot ℕ) →
      H n 2 A ≤ ∑ I : Fin 2 ↪ Fin n, ∫⁻ y, componentMultiplicity A I y

/-- The bounded rectifiable-definable fragment includes the dimension-two
fragment, by the unconditional dimension bridge above. -/
theorem boundedDefinableDimLeTwoCrofton_of_boundedDefinable
    (hcrofton : BoundedDefinableCoordinateComponentProjectionBound S) :
    BoundedDefinableDimLeTwoCoordinateComponentProjectionBound S := by
  intro n hn A hA hbdd hdim
  exact hcrofton hn hA hbdd (isJRectifiableModuloNull_definable_of_dim_le_two S hn hA hdim)

/-- The full coordinate inequality includes the dimension-two fragment. -/
theorem boundedDefinableDimLeTwoCrofton_of_full
    (hcrofton : CoordinateComponentProjectionBound) (S : OMinStructure) :
    BoundedDefinableDimLeTwoCoordinateComponentProjectionBound S :=
  boundedDefinableDimLeTwoCrofton_of_boundedDefinable
    (boundedDefinableCoordinateComponentProjectionBound_of_full hcrofton S)

/-- The dimension-two fragment includes every graph-cell instance. -/
theorem boundedGraphCellTwoCrofton_of_dimLeTwo
    (hcrofton : BoundedDefinableDimLeTwoCoordinateComponentProjectionBound S) :
    BoundedGraphCellTwoCoordinateComponentProjectionBound S := by
  intro n X F hX hFc hFd hbdd
  apply hcrofton (by omega) hFd hbdd
  rw [dim_cell (IsCell.graph hX hFc hFd)]
  norm_num

/-- Proposition 5.6 at `d = 2` from Crofton only on bounded definable sets of
dimension at most two. -/
theorem proposition_5_6_dimension_two_of_dimLeTwoCrofton
    (hcrofton : BoundedDefinableDimLeTwoCoordinateComponentProjectionBound S)
    {n : ℕ} {A : Set (Space n)} (hdef : S.IsDefinable n A)
    (hbdd : IsBounded A) (hdim : dim S n A = (2 : WithBot ℕ)) :
    ∀ j : ℕ, 2 ≤ j → j ≤ n → IsHJRctifiable A j :=
  proposition_5_6_dimension_two_of_graphCellCrofton
    (boundedGraphCellTwoCrofton_of_dimLeTwo hcrofton) hdef hbdd hdim

/-- The `j = 2`, uniform-family projected-area consequence of Crofton, now
with precisely boundedness and `dim ≤ 2` as the fibre hypotheses. -/
theorem exists_uniform_coordinateProjection_area_bound_of_dimLeTwoCrofton
    (hcrofton : BoundedDefinableDimLeTwoCoordinateComponentProjectionBound S)
    {m n : ℕ} (hn : 0 < n) (Z : Set (Space (m + n))) (hZ : S.IsDefinableFamily Z)
    (hbdd : ∀ T : Space m, IsBounded (fiber Z T))
    (hdim : ∀ T : Space m, dim S n (fiber Z T) ≤ (2 : WithBot ℕ)) :
    ∃ M : (Fin 2 ↪ Fin n) → ℕ, ∀ T : Space m,
      H n 2 (fiber Z T) ≤
        ∑ I, (M I : ℝ≥0∞) * volume (coordinateProjection I '' fiber Z T) := by
  classical
  have hchoice : ∀ I : Fin 2 ↪ Fin n, ∃ M : ℕ, ∀ T : Space m,
      (∫⁻ y, componentMultiplicity (fiber Z T) I y) ≤
        M * volume (coordinateProjection I '' fiber Z T) := fun I =>
    lintegral_componentMultiplicity_le_parameterized S hn Z hZ I
  choose M hM using hchoice
  refine ⟨M, fun T => ?_⟩
  calc
    H n 2 (fiber Z T) ≤ ∑ I, ∫⁻ y, componentMultiplicity (fiber Z T) I y :=
      hcrofton hn (lemma_3_1_vi_proof S hZ T) (hbdd T) (hdim T)
    _ ≤ ∑ I, (M I : ℝ≥0∞) * volume (coordinateProjection I '' fiber Z T) :=
      Finset.sum_le_sum fun I _ => hM I T

#print axioms isJRectifiableModuloNull_cell_at_two
#print axioms isJRectifiableModuloNull_definable_of_dim_le_two
#print axioms BoundedDefinableDimLeTwoCoordinateComponentProjectionBound
#print axioms boundedDefinableDimLeTwoCrofton_of_boundedDefinable
#print axioms boundedDefinableDimLeTwoCrofton_of_full
#print axioms boundedGraphCellTwoCrofton_of_dimLeTwo
#print axioms proposition_5_6_dimension_two_of_dimLeTwoCrofton
#print axioms exists_uniform_coordinateProjection_area_bound_of_dimLeTwoCrofton
#print axioms exists_coordinateProjection_area_bound_of_boundedDefinableCrofton
#print axioms definable_parameterizedCoordinateSliceFamily
#print axioms exists_componentMultiplicity_bound_parameterized
#print axioms lintegral_componentMultiplicity_le_parameterized
#print axioms exists_uniform_coordinateProjection_area_bound_of_boundedDefinableCrofton
#print axioms BoundedDefinableCoordinateComponentProjectionBound
#print axioms boundedDefinableCoordinateComponentProjectionBound_of_full
#print axioms H_ne_top_of_boundedDefinableCoordinateComponentProjectionBound
#print axioms BoundedGraphCellTwoCoordinateComponentProjectionBound
#print axioms boundedGraphCellTwoCoordinateComponentProjectionBound_of_boundedDefinable
#print axioms boundedGraphCellTwoExactMeasureFinite_of_graphCellCrofton
#print axioms proposition_5_6_dimension_two_of_graphCellCrofton
#print axioms proposition_5_6_dimension_two_of_boundedDefinableCrofton

end

end CountingOMinimal.CroftonFiniteness
