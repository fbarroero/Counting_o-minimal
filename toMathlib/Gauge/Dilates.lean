/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import Mathlib.Analysis.Convex.Gauge

/-!
# Gauges, strict sublevels and linear equivalences

The inclusion from a strict sublevel into the corresponding dilate
does not require the convex set to be closed.
-/

open Set
open scoped Pointwise

namespace CountingOMinimal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A set containing `0` in its interior is absorbent. -/
theorem absorbent_of_zero_mem_interior {K : Set E} (hK : (0 : E) ∈ interior K) :
    Absorbent ℝ K :=
  absorbent_nhds_zero (mem_interior_iff_mem_nhds.1 hK)

/-- **The strict gauge sublevel lies in the dilate.**  For a convex `K` containing `0` and any `t > 0`,
`gauge K v < t` gives `v ∈ t • K`. -/
theorem mem_smul_of_gauge_lt {K : Set E} (hK : Convex ℝ K) (h0K : (0 : E) ∈ K)
    (habs : Absorbent ℝ K) {t : ℝ} (ht : 0 < t) {v : E} (hv : gauge K v < t) :
    v ∈ t • K := by
  have hv' : v ∈ {x : E | gauge K x < t} := hv
  rw [setOfPred_gauge_lt_eq habs t] at hv'
  obtain ⟨r, hv'⟩ := Set.mem_iUnion.1 hv'
  obtain ⟨hr, hv'⟩ := Set.mem_iUnion.1 hv'
  obtain ⟨hr0, hrt⟩ := hr
  obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.1 hv'
  refine Set.mem_smul_set.2 ⟨(r / t) • y, hK.smul_mem_of_zero_mem h0K hy ?_, ?_⟩
  · exact ⟨by positivity, (div_le_one ht).2 hrt.le⟩
  · rw [smul_smul, mul_div_cancel₀ r ht.ne']

/-- **The gauge is positive off `0`** for a bounded set with `0` in its interior. -/
theorem gauge_pos_of_ne {K : Set E} (hK0 : (0 : E) ∈ interior K)
    (hKb : Bornology.IsBounded K) {v : E} (hv : v ≠ 0) : 0 < gauge K v := by
  have hb : Bornology.IsVonNBounded ℝ K := NormedSpace.isVonNBounded_iff ℝ |>.2 hKb
  exact (gauge_pos (absorbent_nhds_zero (mem_interior_iff_mem_nhds.1 hK0)) hb).2 hv

/-- The gauge vanishes only at `0` for a bounded set with `0` in its interior. -/
theorem gauge_eq_zero_iff {K : Set E} (hK0 : (0 : E) ∈ interior K)
    (hKb : Bornology.IsBounded K) {v : E} : gauge K v = 0 ↔ v = 0 := by
  have hb : Bornology.IsVonNBounded ℝ K := NormedSpace.isVonNBounded_iff ℝ |>.2 hKb
  exact gauge_eq_zero (absorbent_nhds_zero (mem_interior_iff_mem_nhds.1 hK0)) hb

/-- Gauges are carried along linear equivalences. -/
theorem gauge_image_linearEquiv {E : Type*} [AddCommGroup E] [Module ℝ E]
    {F : Type*} [AddCommGroup F] [Module ℝ F] (e : E ≃ₗ[ℝ] F) (s : Set E) (x : E) :
    gauge (e '' s) (e x) = gauge s x := by
  have hpre : e '' s = e.symm ⁻¹' s := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩; simpa using hw
    · intro hy; exact ⟨e.symm y, hy, by simp⟩
  rw [gauge_def', gauge_def', hpre]
  congr 1
  ext r
  simp only [Set.mem_sep_iff]
  rw [Set.mem_preimage, map_smul, LinearEquiv.symm_apply_apply]

end CountingOMinimal
