/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section5.FedererSharp
import CountingOMinimal.Section5.FedererLowerHalf

/-!
# §5: Theorem 5.7 (Federer 3.2.27), the real-valued form

The statement `Section5Area.lean` records as `theorem_5_7` is the conjunction of the two Federer
inequalities for a measurable `(H^j, j)`-rectifiable set `A ⊆ ℝⁿ`:

  `(∑_{|I|=j} a_I(A)²)^{1/2} ≤ H^j(A) ≤ ∑_{|I|=j} a_I(A)`.

Both halves are proved elsewhere in this directory, in different worlds — the lower half in `ℝ`
(`Federer.measurable_rectifiable_sqrt_sum_sq_fiberIntegral_le`, assembled in
`Section5/FedererLowerHalf.lean` from the sharp chart-level area inequality, the multiplicity
identity, Cauchy–Binet and the countable `ℓ²` Minkowski inequality), the upper half in `ℝ≥0∞` with
the sharp constant one (`Federer.measurable_rectifiable_pointCroftonUpperENN_one`, assembled in
`Section5/FedererSharp.lean`).  What was missing is the passage from the second to `ℝ`, and that
needs `∑_I a_I(A) < ⊤`: `Measure.real` of `⊤` is `0`, so `toReal` cannot be applied to an infinite
sum without losing the inequality.

That finiteness is supplied here by the lower half itself, in the quantitative form in which the
proof produces it: on each chart `a_I ≤ (∑_J a_J²)^{1/2} ≤ H^j`, and the charts exhaust `A` up to
an `H^j`-null remainder with `∑_q H^j(D_q) = H^j(⋃_q D_q) < ⊤`.  Hence every `a_I` is finite, the
sum of the `a_I` is finite, and `toReal` turns `H^j(A) ≤ ∑_I a_I` into the real inequality.  No
measurability beyond `MeasurableSet A` is needed: `IsHJRctifiable` carries `H^j(A) < ⊤`, and the
sharp chart-level bound is available for measurable parameter domains.
-/

namespace CountingOMinimal.Federer

open MeasureTheory Measure Set Function Filter Topology Bornology
open scoped ENNReal NNReal MeasureTheory BigOperators RealInnerProductSpace

noncomputable section

/-- In `ℝ≥0∞`, a member of a finite family is bounded by the `ℓ²` norm of the family. -/
theorem le_rpow_half_sum_sq {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞) {i : ι}
    (hi : i ∈ s) :
    a i ≤ (∑ j ∈ s, a j ^ 2) ^ (1 / 2 : ℝ) := by
  have hsq : a i ^ 2 ≤ ∑ j ∈ s, a j ^ 2 :=
    Finset.single_le_sum (f := fun j => a j ^ 2) (fun j _ => zero_le) hi
  calc a i = (a i ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
        norm_num
    _ ≤ (∑ j ∈ s, a j ^ 2) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hsq (by norm_num)

/-- Each coordinate multiplicity integral of a measurable rectifiable set is finite.  This is
Federer's a.e.-finiteness of the multiplicity, in the quantitative form supplied by the sharp
chart-level lower bound: on each chart `a_I ≤ (∑_J a_J²)^{1/2} ≤ H^j`, and the charts exhaust the
set up to a null remainder with `∑_q H^j(D_q) = H^j(⋃ D_q) < ⊤`. -/
theorem fiberIntegralENNReal_ne_top_of_isHJRctifiable
    {n j : ℕ} (hj : 1 ≤ j) {A : Set (Space n)}
    (hA : MeasurableSet A) (hrect : IsHJRctifiable A j) :
    ∀ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
      Lower.fiberIntegralENNReal I A ≠ ⊤ := by
  classical
  have hHfinA : H n j A ≠ ⊤ := by
    rcases hrect with ⟨T, hTc, hTr, hAnull, hUnull, hfin⟩
    exact hfin
  obtain ⟨D, F, K, Q, hDmeas, hDdisj, hQmeas, hFQ, hFinj, hDA, hF, hQreg, hnull⟩ :=
    exists_disjoint_regular_chart_cover_of_isHJRctifiable hA hrect
  let g : ℕ → EuclideanSpace ℝ (Fin j) → EuclideanSpace ℝ (Fin n) :=
    fun q z => WithLp.toLp 2 (F q (WithLp.ofLp z))
  let B : ℕ → Set (EuclideanSpace ℝ (Fin j)) :=
    fun q => WithLp.toLp 2 '' Q q
  have hBmeas : ∀ q, MeasurableSet (B q) := fun q =>
    (MeasurableEquiv.toLp 2 (Space j)).measurableSet_image.2 (hQmeas q)
  have hsrcimage (q : ℕ) : g q '' B q = WithLp.toLp 2 '' D q := by
    rw [← hFQ q]
    simp [g, B, Set.image_image]
  have himage (q : ℕ) : WithLp.ofLp '' (g q '' B q) = D q := by
    rw [hsrcimage q, Set.image_image]
    simp
  have hgreg (q : ℕ) : ∀ x ∈ B q, DifferentiableAt ℝ (g q) x ∧
      Injective (fderiv ℝ (g q) x) := by
    rintro _ ⟨x, hx, rfl⟩
    exact hQreg q x hx
  have hginj (q : ℕ) : InjOn (g q) (B q) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    have hxy' : F q x = F q y := by
      have h := congrArg (fun z : EuclideanSpace ℝ (Fin n) => WithLp.ofLp z) hxy
      simpa only [g, WithLp.ofLp_toLp] using h
    exact congrArg (fun z => WithLp.toLp 2 z) (hFinj q hx hy hxy')
  have hHfinD (q : ℕ) : H n j (D q) ≠ ⊤ :=
    ne_top_of_le_ne_top hHfinA (measure_mono (hDA q))
  have hHfinSrc (q : ℕ) : μHE[j] (g q '' B q) ≠ ⊤ := by
    rw [← H_ofLp_image (g q '' B q), himage q]
    exact hHfinD q
  have hchart : ∀ (I : Finset (Fin n)), I.card = j → ∀ q,
      Lower.fiberIntegralENNReal I (D q) ≤ H n j (D q) := by
    intro I hIcard q
    have hraw := rpow_sum_sq_fiberIntegralENNReal_ofLp_image_le hj
      (hBmeas q) (fun x hx => (hgreg q x hx).1) (fun x hx => (hgreg q x hx).2)
      (hginj q) (hHfinSrc q)
    rw [himage q] at hraw
    have hraw' : (∑ J : Set.powersetCard (Fin n) j,
        (Lower.fiberIntegralENNReal (J : Finset (Fin n)) (D q)) ^ 2) ^ (1 / 2 : ℝ) ≤
        μHE[j] (g q '' B q) := by
      simpa only [Lower.fiberIntegralENNReal] using hraw
    have hle := le_rpow_half_sum_sq (Finset.univ : Finset (Set.powersetCard (Fin n) j))
      (fun J : Set.powersetCard (Fin n) j =>
        Lower.fiberIntegralENNReal (J : Finset (Fin n)) (D q))
      (Finset.mem_univ (⟨I, hIcard⟩ : Set.powersetCard (Fin n) j))
    have hle' : Lower.fiberIntegralENNReal I (D q) ≤
        (∑ J : Set.powersetCard (Fin n) j,
          (Lower.fiberIntegralENNReal (J : Finset (Fin n)) (D q)) ^ 2) ^ (1 / 2 : ℝ) := by
      simpa using hle
    refine hle'.trans (hraw'.trans ?_)
    rw [← himage q, H_ofLp_image]
  intro I hI
  have hIcard : I.card = j := (Finset.mem_powersetCard.mp hI).2
  have hmeas : ∀ q, AEMeasurable (fun y : I → ℝ => (fiberCount I (D q) y : ℝ≥0∞)) := by
    intro q
    have hm₀ := aemeasurable_orderedCoordProj_image_fiber hj (hBmeas q)
      (fun x hx => (hgreg q x hx).1) (hginj q) (⟨I, hIcard⟩ : Set.powersetCard (Fin n) j)
    have hm := aemeasurable_fiberCount_ofLp_image_of_ordered
      (⟨I, hIcard⟩ : Set.powersetCard (Fin n) j) (g q '' B q) hm₀
    rwa [himage q] at hm
  have htsum : Lower.fiberIntegralENNReal I A = ∑' q, Lower.fiberIntegralENNReal I (D q) := by
    have h := lintegral_fiberCount_eq_tsum_of_countable_disjoint_exhaustion
      D hDdisj hDA hnull I hIcard hmeas
    simpa only [Lower.fiberIntegralENNReal] using h
  have hfin : (∑' q, H n j (D q)) ≠ ⊤ := by
    rw [← measure_iUnion hDdisj hDmeas]
    exact ne_top_of_le_ne_top hHfinA (measure_mono (iUnion_subset hDA))
  rw [htsum]
  exact ne_top_of_le_ne_top hfin (tsum_le_tsum fun q => hchart I hIcard q)

/-- The finite sum of the `a_I`'s raw `ℝ≥0∞` values is finite on a measurable rectifiable set. -/
theorem sum_fiberIntegralENNReal_ne_top_of_isHJRctifiable
    {n j : ℕ} (hj : 1 ≤ j) {A : Set (Space n)}
    (hA : MeasurableSet A) (hrect : IsHJRctifiable A j) :
    (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
      Lower.fiberIntegralENNReal I A) ≠ ⊤ :=
  ENNReal.sum_ne_top.mpr fun I hI =>
    fiberIntegralENNReal_ne_top_of_isHJRctifiable hj hA hrect I hI

/-- **Theorem 5.7** ([14, 3.2.27 Theorem]), real-valued form: both Federer inequalities for a
measurable `(H^j, j)`-rectifiable set.  This is the statement `Section5Area.lean`'s `theorem_5_7`
records.  The lower half is `measurable_rectifiable_sqrt_sum_sq_fiberIntegral_le`; the upper half is
the sharp constant-one `ℝ≥0∞` bound, pushed through `toReal` against the finiteness of `∑_I a_I`
proved above. -/
theorem theorem_5_7_proved {n : ℕ} (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) {A : Set (Space n)}
    (hAmeas : MeasurableSet A) (hA : IsHJRctifiable A j) :
    Real.sqrt (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        (fiberIntegral I A) ^ 2) ≤ (H n j).real A ∧
      (H n j).real A ≤
        ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), fiberIntegral I A := by
  refine ⟨measurable_rectifiable_sqrt_sum_sq_fiberIntegral_le hj hAmeas hA, ?_⟩
  have hupper : H n j A ≤ ∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
      Lower.fiberIntegralENNReal I A := by
    have h := CroftonFiniteness.pointCroftonUpperENNConst_of_isHJRctifiable (C := 1)
      (fun {j' n'} _hj' _hjn' {F} {K} {s} hs _hsbdd hF =>
        pointCroftonUpperENNConst_one_of_lipschitzWith _hj' hs hF) hj hjn hAmeas hA
    simpa only [CroftonFiniteness.PointCroftonUpperENNConst, Lower.fiberIntegralENNReal,
      ENNReal.coe_one, one_mul] using h
  have hreal : (H n j).real A ≤ (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
      Lower.fiberIntegralENNReal I A).toReal :=
    ENNReal.toReal_mono (sum_fiberIntegralENNReal_ne_top_of_isHJRctifiable hj hAmeas hA) hupper
  rw [ENNReal.toReal_sum] at hreal
  · simpa only [← Lower.fiberIntegral_eq_toReal] using hreal
  · exact fun I hI => fiberIntegralENNReal_ne_top_of_isHJRctifiable hj hAmeas hA I hI

end

end CountingOMinimal.Federer

#print axioms CountingOMinimal.Federer.le_rpow_half_sum_sq
#print axioms CountingOMinimal.Federer.fiberIntegralENNReal_ne_top_of_isHJRctifiable
#print axioms CountingOMinimal.Federer.sum_fiberIntegralENNReal_ne_top_of_isHJRctifiable
#print axioms CountingOMinimal.Federer.theorem_5_7_proved
