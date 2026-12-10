/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import CountingOMinimal.Section6.Core

/-!
# Lemma 6.2 in the form §6 uses: with `BoundedFibers Z`, the four clauses (definability, (6.1), (6.2), (6.3)) hold for `Z'` the twisted Skolem graph, from the two residuals of `Core.lean` and Lemma 5.8.  The finiteness and boundedness the paper's (6.3) needs are *derived* here from
boundedness of `Z_T`, not assumed.

The statement layer's `lemma_6_2` has no boundedness hypothesis; that version is false for this
construction — see `Counterexample.lean`.
-/

namespace CountingOMinimal

open MeasureTheory Set Function
open scoped ENNReal

noncomputable section

/-- **Bounded Lemma 6.2.**  The paper's construction gives the exact leading
`∃ Z'` conclusion once bounded fibres are available.  The two remaining
mathematical inputs are orthogonal dimension reflection and lower-dimensional
Hausdorff finiteness for bounded definable sets.  Lemma 5.8 supplies the
uniform bound needed for the real supremum; there is no quantification over
all Skolem functions in either of those inputs. -/
theorem lemma_6_2_bounded
    (S : OMinStructure) (m n j : ℕ) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) (hb : BoundedFibers Z)
    (hj : 1 ≤ j) (hjn : j ≤ n - 1)
    (h_iso : OrthogonalDimensionReflection S n j)
    (h58 : ∀ {p q : ℕ} (W : Set (Space (p + q))), S.IsDefinableFamily W →
      ∀ (k : ℕ), 1 ≤ k → (∀ T : Space p, Bornology.IsBounded (fiber W T)) →
      (∀ T : Space p, dim S q (fiber W T) ≤ (k : WithBot ℕ)) →
      ∃ E : Finset (Fin q) → ℝ, ∀ T : Space p,
        (H q k).real (fiber W T) ≤
          ∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin q)),
            E I * volume.real (I.restrict '' fiber W T))
    (hH : BoundedDefinableHFinite S) :
    ∃ Z' : Set (Space (n * n + m + n)),
      S.Definable (n * n + m + n) Z' ∧
      (∀ (φ : End n) (T : Space m), dim S n (fiber Z' (pair φ T)) ≤ (j : WithBot ℕ)) ∧
      (∀ (φ : End n) (T : Space m), fiber Z' (pair φ T) ⊆ fiber Z T) ∧
      (∀ T : Space m, V' n (fiber Z T) j ≤ orthSupH Z' j T) := by
  let hle : j ≤ n := Section6Coord.j_le_n_of_le_pred hj hjn
  let h : n = j + (n - j) := Section6Coord.lastBlockSplit hle
  obtain ⟨f, hdef, hsub⟩ :=
    Section6Construction.exists_section6_twisted S hle hZ
  have hb' : BoundedFibers (section6Twisted (Section6Construction.originalSkolemGraph h f
      (Section6Coord.skolemProjection h (section6Rotated Z)))) :=
    boundedFibers_section6_of_subset hb hsub
  have hdim : ∀ (φ : End n) (T : Space m),
      dim S n (fiber (section6Twisted (Section6Construction.originalSkolemGraph h f
        (Section6Coord.skolemProjection h (section6Rotated Z)))) (pair φ T)) ≤
          (j : WithBot ℕ) := by
    intro φ T
    by_cases hφ : φ ∈ orthogonalGroup n
    · apply h_iso _ φ hφ
      rw [image_fiber_section6Twisted _ _ _ hφ]
      exact dim_fiber_originalSkolemGraph_le S h hj f _ (pair φ T)
    · rw [fiber_section6Twisted_of_not_mem _ φ T hφ, dim_empty]
      exact bot_le
  have hdim' : ∀ q : Space (n * n + m),
      dim S n (fiber (section6Twisted (Section6Construction.originalSkolemGraph h f
        (Section6Coord.skolemProjection h (section6Rotated Z)))) q) ≤ (j : WithBot ℕ) := by
    intro q
    rw [← pair_fst_snd (p := q)]
    exact hdim (fst q) (snd q)
  refine ⟨_, hdef, hdim, hsub, ?_⟩
  intro T
  have hfin : ∀ φ : End n, φ ∈ orthogonalGroup n →
      H n j (fiber (section6Twisted (Section6Construction.originalSkolemGraph h f
        (Section6Coord.skolemProjection h (section6Rotated Z)))) (pair φ T)) ≠ ⊤ := by
    intro φ _hφ
    exact hH _ (lemma_3_1_vi_proof S hdef (pair φ T)) (hb' (pair φ T)) (hdim φ T)
  have hbdd : BddAbove {t : ℝ | ∃ φ : End n, φ ∈ orthogonalGroup n ∧
      t = (H n j (fiber (section6Twisted (Section6Construction.originalSkolemGraph h f
        (Section6Coord.skolemProjection h (section6Rotated Z)))) (pair φ T))).toReal} := by
    obtain ⟨E, hE⟩ := h58 _ hdef j hj hb' hdim'
    let B : ℝ := (∑ I ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)), max (E I) 0) *
      V n (fiber Z T) j
    refine ⟨B, ?_⟩
    rintro t ⟨φ, _hφ, rfl⟩
    exact (hE (pair φ T)).trans (prop61_weighted_sum_le hj (hsub φ T) (hb T) E)
  exact Section6Geometry.V'_le_orthSupH_of_projection_bound _ _ _ hj hle
    (fun φ hφ => Section6Construction.firstCoords_twisted_cover h hle Z f φ T hφ)
    hfin hbdd

end

end CountingOMinimal

#print axioms CountingOMinimal.lemma_6_2_bounded
