/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §5: Federer 3.2.27 upper half — the corrected statement, and Lemma 5.8 at `j = 2`

Paper: Barroero–Widmer, IMRN 2014, §5, Theorem 5.7 (Federer, *Geometric Measure Theory*,
3.2.27) and Lemma 5.8.

## The statement needs measurability

`Section5/Equation52.lean` states the upper half as

  `RectifiablePointCroftonUpper : (H n j).real A ≤ ∑_{|I| = j} fiberIntegral I A`
  for `IsHJRctifiable A j`,

following the paper's Definition 5.5, which does **not** ask `A` to be measurable.  As stated this is
**false**: Lean's `∫⁻` of a non-measurable function is its *inner* integral, so for a set with zero
inner measure the right-hand side vanishes.  Concretely, let `V ⊆ ℝ` be a Vitali set (every
measurable subset is null, outer measure positive) and `A = {(t,t) : t ∈ V} ⊆ ℝ²`.  Then `A` is
`IsJRectifiable` (the diagonal map is Lipschitz on the bounded set `V`), `H^1(A) = √2 · H^1(V) > 0`,
while both coordinate multiplicities `N(π_I | A, ·)` are the indicator of a set of zero inner
measure, so both integrals are `0`.  The inequality fails.  Federer's own 3.2.14 includes
`H^j`-measurability; the paper's paraphrase dropped it.  (The same repair is already in the tree for
the `d = 2` component Crofton: `Section5/DefinableMeasurable.lean`'s
`MeasurableCoordinateComponentProjectionBound`, whose docstring names a Vitali example.)

* `PointCroftonUpperENNConst C j A` — the corrected inequality, in untruncated `ℝ≥0∞` form and with a
  constant `C` (the sharp constant `1` of Federer's statement is not needed: Lemma 5.8 absorbs any
  constant into its `E_I`);
* `MeasurableRectifiablePointCroftonUpperENNConst C` — the same for every **measurable**
  `(H^j,j)`-rectifiable set; this is the true target of the upper half;
* `lemma_5_8_two_of_pointCroftonUpperENNConst` — **Lemma 5.8 at `j = 2` in every ambient
  dimension**, from the constant form only for bounded definable sets of dimension `≤ 2`.  This
  strictly shrinks Lemma 5.8: its remaining cases are `1 < j < n` with `j ≠ 2`, and at `j = 2` the
  only input left is the point-Crofton inequality for definable sets.

The paper's Lemma 5.8 at `j = 2` is therefore reduced to a single inequality about bounded definable
planar sets; Proposition 5.6 at `d ≤ 2` (`proposition_5_6_dimension_two`) is no longer an input.
-/
import CountingOMinimal.Section5.CellPointCrofton
import CountingOMinimal.Section5.CompleteFinitenessTwo
import CountingOMinimal.Section5.CompleteFinitenessGeneral

namespace CountingOMinimal
namespace CroftonFiniteness

open MeasureTheory Set Function Bornology
open scoped ENNReal NNReal MeasureTheory BigOperators

noncomputable section

/-- The constant form of the upper point-Crofton inequality in one ambient dimension. -/
def PointCroftonUpperENNConst (C : ℝ≥0∞) {n : ℕ} (j : ℕ) (A : Set (Space n)) : Prop :=
  H n j A ≤ C * ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
    ∫⁻ y : I → ℝ, (fiberCount I A y : ℝ≥0∞)

/-- The corrected upper half of Theorem 5.7: constant form, measurability explicit. -/
def MeasurableRectifiablePointCroftonUpperENNConst (C : ℝ≥0∞) : Prop :=
  ∀ {n : ℕ} (j : ℕ) (_hj : 1 ≤ j) (_hjn : j ≤ n) {A : Set (Space n)},
    MeasurableSet A → IsHJRctifiable A j → PointCroftonUpperENNConst C j A

/-- **Lemma 5.8 at `j = 2`, every ambient dimension**, from the constant form of the
point-Crofton inequality for bounded definable sets of dimension at most two. -/
theorem lemma_5_8_two_of_pointCroftonUpperENNConst
    (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hcrofton : ∀ (S : OMinStructure) {n : ℕ} (A : Set (Space n)),
      S.IsDefinable n A → Bornology.IsBounded A → dim S n A ≤ (2 : WithBot ℕ) →
        PointCroftonUpperENNConst C 2 A)
    {m n : ℕ} (S : OMinStructure) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (hbdd : ∀ T : Space m, Bornology.IsBounded (fiber Z T))
    (hdim : ∀ T : Space m, dim S n (fiber Z T) ≤ (2 : WithBot ℕ)) :
    ∃ E : Finset (Fin n) → ℝ, ∀ T : Space m, (H n 2).real (fiber Z T) ≤
      ∑ I ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin n)),
        E I * volume.real (I.restrict '' fiber Z T) := by
  classical
  by_cases hn2 : n ≤ 2
  · exact lemma_5_8_of_le S Z hZ (by norm_num) hbdd hdim hn2
  push Not at hn2
  have hn : 0 < n := by omega
  set P := Finset.powersetCard 2 (Finset.univ : Finset (Fin n)) with hP
  have h52 : ∀ I ∈ P, ∃ E : ℝ, ∀ T : Space m,
      fiberIntegral I (fiber Z T) ≤ E * volume.real (I.restrict '' fiber Z T) := by
    intro I hI
    exact eq_5_2_proved S Z hZ 2 (by norm_num) hbdd hdim I hI
  let E : Finset (Fin n) → ℝ := fun I => if hI : I ∈ P then Classical.choose (h52 I hI) else 0
  have hE : ∀ I ∈ P, ∀ T : Space m,
      fiberIntegral I (fiber Z T) ≤ E I * volume.real (I.restrict '' fiber Z T) := by
    intro I hI T
    simp only [E, dite_eq_left hI]
    exact Classical.choose_spec (h52 I hI) T
  refine ⟨fun I => C.toReal * E I, fun T => ?_⟩
  have hdefT : S.IsDefinable n (fiber Z T) := lemma_3_1_vi_proof S hZ T
  have hupper : PointCroftonUpperENNConst C 2 (fiber Z T) :=
    hcrofton S (fiber Z T) hdefT (hbdd T) (hdim T)
  have hfin : ∀ I ∈ P, (∫⁻ y : I → ℝ, (fiberCount I (fiber Z T) y : ℝ≥0∞)) ≠ ⊤ := by
    intro I hI
    have hcard : I.card = 2 := (Finset.mem_powersetCard.1 hI).2
    exact fiberLintegral_ne_top_of_bounded_dim_le S hn Z hZ I hbdd
      (fun U => by rw [hcard]; exact hdim U) T
  have hsumfin : (∑ I ∈ P, ∫⁻ y : I → ℝ,
      (fiberCount I (fiber Z T) y : ℝ≥0∞)) ≠ ⊤ := ENNReal.sum_ne_top.mpr hfin
  show (H n 2 (fiber Z T)).toReal ≤ _
  calc (H n 2 (fiber Z T)).toReal
      ≤ (C * ∑ I ∈ P, ∫⁻ y : I → ℝ,
          (fiberCount I (fiber Z T) y : ℝ≥0∞)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hC hsumfin) hupper
    _ = C.toReal * (∑ I ∈ P, ∫⁻ y : I → ℝ,
          (fiberCount I (fiber Z T) y : ℝ≥0∞)).toReal := ENNReal.toReal_mul
    _ = C.toReal * ∑ I ∈ P, fiberIntegral I (fiber Z T) := by
        rw [ENNReal.toReal_sum (fun I hI => hfin I hI)]
        rfl
    _ ≤ C.toReal * ∑ I ∈ P, E I * volume.real (I.restrict '' fiber Z T) := by
        gcongr with I hI
        exact hE I hI T
    _ = ∑ I ∈ P, (C.toReal * E I) * volume.real (I.restrict '' fiber Z T) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun I _ => by ring


/-- **Lemma 5.8 in full**, from the constant form of the point-Crofton inequality for measurable
rectifiable sets and Proposition 5.6.  The constants `E I` are independent of the parameter. -/
theorem lemma_5_8_of_pointCroftonUpperENNConst
    (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hcrofton : ∀ {n j : ℕ}, 1 ≤ j → j ≤ n → ∀ {A : Set (Space n)},
      MeasurableSet A → IsHJRctifiable A j → PointCroftonUpperENNConst C j A)
    {m n : ℕ} (S : OMinStructure) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (j : ℕ) (hj : 1 ≤ j)
    (hbdd : ∀ T : Space m, Bornology.IsBounded (fiber Z T))
    (hdim : ∀ T : Space m, dim S n (fiber Z T) ≤ (j : WithBot ℕ)) :
    ∃ E : Finset (Fin n) → ℝ, ∀ T : Space m, (H n j).real (fiber Z T) ≤
      ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        E I * volume.real (I.restrict '' fiber Z T) := by
  classical
  by_cases hnj : n ≤ j
  · exact lemma_5_8_of_le S Z hZ hj hbdd hdim hnj
  push Not at hnj
  have hn : 0 < n := by omega
  have hjn : j ≤ n := le_of_lt hnj
  set P := Finset.powersetCard j (Finset.univ : Finset (Fin n)) with hP
  have h52 : ∀ I ∈ P, ∃ E : ℝ, ∀ T : Space m,
      fiberIntegral I (fiber Z T) ≤ E * volume.real (I.restrict '' fiber Z T) := by
    intro I hI
    exact eq_5_2_proved S Z hZ j hj hbdd hdim I hI
  let E : Finset (Fin n) → ℝ := fun I => if hI : I ∈ P then Classical.choose (h52 I hI) else 0
  have hE : ∀ I ∈ P, ∀ T : Space m,
      fiberIntegral I (fiber Z T) ≤ E I * volume.real (I.restrict '' fiber Z T) := by
    intro I hI T
    simp only [E, dite_eq_left hI]
    exact Classical.choose_spec (h52 I hI) T
  refine ⟨fun I => C.toReal * E I, fun T => ?_⟩
  have hdefT : S.IsDefinable n (fiber Z T) := lemma_3_1_vi_proof S hZ T
  have hmeasT : MeasurableSet (fiber Z T) := S.measurableSet_of_definable hdefT
  have hupper : PointCroftonUpperENNConst C j (fiber Z T) := by
    rcases eq_or_ne (dim S n (fiber Z T)) ⊥ with hbot | hbot
    · have hzero : H n j (fiber Z T) = 0 :=
        H_eq_zero_of_dim_lt S hdefT hj hjn (by rw [hbot]; exact WithBot.bot_lt_coe j)
      simp only [PointCroftonUpperENNConst, hzero]
      exact bot_le
    · obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.1 hbot
      have hdj : d ≤ j := by
        have h := hdim T
        rw [← hd] at h
        exact WithBot.coe_le_coe.1 h
      exact hcrofton hj hjn hmeasT
        (MaximalRank.proposition_5_6_unconditional S hdefT (hbdd T) hd.symm j hdj hjn)
  have hfin : ∀ I ∈ P, (∫⁻ y : I → ℝ, (fiberCount I (fiber Z T) y : ℝ≥0∞)) ≠ ⊤ := by
    intro I hI
    exact fiberLintegral_ne_top_of_bounded_dim_le S hn Z hZ I hbdd
      (fun U => by rw [(Finset.mem_powersetCard.1 hI).2]; exact hdim U) T
  have hsumfin : (∑ I ∈ P, ∫⁻ y : I → ℝ,
      (fiberCount I (fiber Z T) y : ℝ≥0∞)) ≠ ⊤ := ENNReal.sum_ne_top.mpr hfin
  show (H n j (fiber Z T)).toReal ≤ _
  calc (H n j (fiber Z T)).toReal
      ≤ (C * ∑ I ∈ P, ∫⁻ y : I → ℝ,
          (fiberCount I (fiber Z T) y : ℝ≥0∞)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hC hsumfin) hupper
    _ = C.toReal * (∑ I ∈ P, ∫⁻ y : I → ℝ,
          (fiberCount I (fiber Z T) y : ℝ≥0∞)).toReal := ENNReal.toReal_mul
    _ = C.toReal * ∑ I ∈ P, fiberIntegral I (fiber Z T) := by
        rw [ENNReal.toReal_sum (fun I hI => hfin I hI)]
        rfl
    _ ≤ C.toReal * ∑ I ∈ P, E I * volume.real (I.restrict '' fiber Z T) := by
        gcongr with I hI
        exact hE I hI T
    _ = ∑ I ∈ P, (C.toReal * E I) * volume.real (I.restrict '' fiber Z T) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun I _ => by ring

#print axioms lemma_5_8_of_pointCroftonUpperENNConst

#print axioms lemma_5_8_two_of_pointCroftonUpperENNConst

end
end CroftonFiniteness
end CountingOMinimal
