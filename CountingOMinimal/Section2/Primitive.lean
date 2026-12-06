/-
# Primitive vectors of a `ℤ`-lattice extend to `ℤ`-bases

Let `L` be a `ℤ`-lattice in a finite-dimensional real inner product space `E`, and let `y ∈ L` be
primitive, i.e. `L ∩ ℝ ∙ y = ℤ • y`. Then `y` is the first element of some `ℤ`-basis of `L`.

The proof is the quotient argument: `M = L ⧸ ℤ • y` is a finitely generated torsion-free
`ℤ`-module (torsion-freeness is exactly primitivity), hence free of rank `N - 1`, where
`N = finrank ℝ E = finrank ℤ L`. Choosing a `ℤ`-basis `c` of `M` and lifts `z i ∈ L` of the
`c i`, the family `(y, z 0, …)` is a `ℤ`-basis of `L`: it generates because the remainder
`x - ∑ m i • z i` lies in the kernel `ℤ • y` of the quotient map, and it is independent because a
`ℤ`-relation projects to a relation between the `c i`.
-/
import Mathlib

set_option linter.style.haveILetI false

open Submodule Module

namespace CountingOMinimal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A primitive vector extends to a `ℤ`-basis.** If `y ∈ L` is primitive in the lattice `L`,
meaning `L ∩ ℝ ∙ y = ℤ • y`, then there is a `ℤ`-basis `b` of `L` (indexed by
`Fin (finrank ℝ E)`) whose first element is `y`.

The `NeZero (finrank ℝ E)` instance argument is forced by the elaboration of `b 0`: the `0` of
`Fin (finrank ℝ E)` exists only when that `Fin` type is nonempty.  It is implied by the other
hypotheses (`0 ≠ y ∈ E` makes `E` nontrivial), and `exists_zbasis_cons'` below states the same
result without it. -/
theorem exists_zbasis_cons [NeZero (finrank ℝ E)] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {y : E} (hy : y ∈ L) (hy0 : y ≠ 0)
    (hprim : ∀ z ∈ L, ∀ c : ℝ, z = c • y → ∃ m : ℤ, c = m) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℤ L, (b 0 : E) = y := by
  classical
  -- The line `ℤ • y` inside `L`, and the quotient `M = L ⧸ ℤ • y`.
  set Zy : Submodule ℤ L := Submodule.span ℤ ({⟨y, hy⟩} : Set L) with hZy
  set M := L ⧸ Zy with hM
  -- `⟨y, hy⟩` is killed by the quotient map.
  have hyker : Zy.mkQ (⟨y, hy⟩ : L) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span (Set.mem_singleton _)
  have hLfin : Module.Finite ℤ L := inferInstance
  have hMfin : Module.Finite ℤ M :=
    Module.Finite.of_surjective (Submodule.mkQ Zy) (Submodule.mkQ_surjective Zy)
  haveI := hMfin
  -- ## `M` is torsion-free, because `y` is primitive
  have hMtors : Module.IsTorsionFree ℤ M := by
    refine Module.IsTorsionFree.of_smul_eq_zero ?_
    intro r x hrx
    obtain ⟨x', rfl⟩ := Zy.mkQ_surjective x
    rw [← map_zsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hZy,
      Submodule.mem_span_singleton] at hrx
    obtain ⟨k, hk⟩ := hrx
    rcases eq_or_ne r 0 with hr | hr
    · exact Or.inl hr
    refine Or.inr ?_
    have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr
    -- In `E`: `k • y = r • x'`.
    have hkE : (k : ℝ) • y = (r : ℝ) • (x' : E) := by
      have h := congrArg (Subtype.val) hk
      simp only [SetLike.val_smul] at h
      rw [Int.cast_smul_eq_zsmul ℝ k y, Int.cast_smul_eq_zsmul ℝ r (x' : E)]
      exact h
    -- Hence `x' = (k / r) • y` over `ℝ`.
    have hx'E : (x' : E) = ((k : ℝ) / (r : ℝ)) • y := by
      have h3 := congrArg (fun w : E => (r : ℝ)⁻¹ • w) hkE
      rw [smul_smul, smul_smul, inv_mul_cancel₀ hrR, one_smul] at h3
      rw [← h3, div_eq_mul_inv, mul_comm]
    -- Primitivity makes the coefficient an integer.
    obtain ⟨m, hm⟩ := hprim (x' : E) x'.2 ((k : ℝ) / (r : ℝ)) hx'E
    have hx'm : (x' : L) = m • (⟨y, hy⟩ : L) := by
      refine Subtype.ext ?_
      show (x' : E) = (m : ℤ) • y
      rw [hx'E, hm, Int.cast_smul_eq_zsmul ℝ m y]
    rw [hx'm, map_zsmul, hyker, smul_zero]
  haveI := hMtors
  -- ## A `ℤ`-basis of `M`, and lifts of its vectors to `L`
  obtain ⟨n, c⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := M)
  choose z hz using fun i : Fin n => Zy.mkQ_surjective (c i)
  -- ## The candidate family `(y, z 0, …)` in `L`
  set v : Fin (n + 1) → L := Fin.cons ⟨y, hy⟩ z with hv
  have hv_zero : v 0 = (⟨y, hy⟩ : L) := by simp [hv]
  have hv_succ : ∀ i : Fin n, v i.succ = z i := fun i => by simp [hv]
  -- `⟨y, hy⟩` lies in the span of the family.
  have hyspan : (⟨y, hy⟩ : L) ∈ Submodule.span ℤ (Set.range v) :=
    Submodule.subset_span ⟨0, hv_zero.symm⟩
  -- ## The family spans `L`
  have hspan : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    intro x _
    have hzy : Zy ≤ Submodule.span ℤ (Set.range v) := by
      rw [hZy, Submodule.span_le]
      intro w hw
      rw [Set.mem_singleton_iff] at hw
      exact hw ▸ hyspan
    have hker : (x - ∑ i, c.repr (Zy.mkQ x) i • z i) ∈ Zy := by
      have h : Zy.mkQ (x - ∑ i, c.repr (Zy.mkQ x) i • z i) = 0 := by
        simp only [map_sub, map_sum, map_zsmul, hz, c.sum_repr, sub_self]
      rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
    have h1 : (x - ∑ i, c.repr (Zy.mkQ x) i • z i) ∈ Submodule.span ℤ (Set.range v) :=
      hzy hker
    have h2 : (∑ i, c.repr (Zy.mkQ x) i • z i) ∈ Submodule.span ℤ (Set.range v) := by
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨i.succ, (hv_succ i).symm⟩
    simpa using Submodule.add_mem _ h1 h2
  -- ## The family is `ℤ`-independent
  have hli : LinearIndependent ℤ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    -- project a relation to the free module `M`
    have hsum : ∑ i : Fin n, g i.succ • c i = 0 := by
      have h0 : Zy.mkQ (∑ j : Fin (n + 1), g j • v j) = 0 := by rw [hg, map_zero]
      rw [map_sum] at h0
      simp only [map_zsmul] at h0
      rw [Fin.sum_univ_succ] at h0
      have hz0 : Zy.mkQ (v 0) = 0 := by rw [hv_zero]; exact hyker
      have hzs : ∀ i : Fin n, Zy.mkQ (v i.succ) = c i := fun i => by
        rw [hv_succ]; exact hz i
      simp only [hz0, smul_zero, zero_add] at h0
      rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => by rw [hzs i])] at h0
      exact h0
    have hc : ∀ i : Fin n, g i.succ = 0 :=
      (Fintype.linearIndependent_iff.mp c.linearIndependent) (fun i => g i.succ) hsum
    -- the remaining coefficient is killed by torsion-freeness of `E`
    have hg0 : g 0 = 0 := by
      have hz0 : g 0 • v 0 = 0 := by
        have h := hg
        rw [Fin.sum_univ_succ] at h
        rw [Finset.sum_eq_zero (fun i (_ : i ∈ Finset.univ) => by
          rw [hc i, zero_smul])] at h
        simpa using h
      have hcast : ((g 0 : ℤ) : ℝ) • (v 0 : E) = 0 := by
        have h := congrArg (Subtype.val) hz0
        simp only [SetLike.val_smul] at h
        rw [Int.cast_smul_eq_zsmul ℝ (g 0) (v 0 : E)]
        exact h
      rcases NoZeroSMulDivisors.eq_zero_or_eq_zero_of_smul_eq_zero hcast with h | h
      · exact Int.cast_eq_zero.mp h
      · exact absurd h (by rw [hv_zero]; exact hy0)
    intro j
    match j with
    | ⟨0, _⟩ => exact hg0
    | ⟨k + 1, hk⟩ => exact hc ⟨k, by omega⟩
  -- ## The basis of `L` and its index type
  set b : Basis (Fin (n + 1)) ℤ L := Basis.mk hli hspan with hb
  have hbcoe : ∀ i, b i = v i := fun i => by rw [hb, Basis.coe_mk]
  have hb0 : (b 0 : E) = y := by rw [hbcoe 0, hv_zero]
  have hcard : n + 1 = finrank ℝ E := by
    have h1 : finrank ℤ L = Fintype.card (Fin (n + 1)) := Module.finrank_eq_card_basis b
    have h2 : finrank ℤ L = finrank ℝ E := ZLattice.rank ℝ L
    simpa using h1.symm.trans h2
  refine ⟨b.reindex (finCongr hcard), ?_⟩
  have h0 : (finCongr hcard).symm (0 : Fin (finrank ℝ E)) = (0 : Fin (n + 1)) := by
    simp [finCongr]
  simp only [Basis.coe_reindex, Function.comp_apply, h0]
  exact hb0

/-- **A primitive vector extends to a `ℤ`-basis**, statement without the `NeZero` instance
argument (which is implied by the other hypotheses): the first basis vector is `y`. -/
theorem exists_zbasis_cons' (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {y : E} (hy : y ∈ L) (hy0 : y ≠ 0)
    (hprim : ∀ z ∈ L, ∀ c : ℝ, z = c • y → ∃ m : ℤ, c = m) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℤ L, ∀ h : 0 < finrank ℝ E, ((b ⟨0, h⟩ : L) : E) = y := by
  haveI : Nontrivial E := ⟨⟨y, 0, hy0⟩⟩
  have hpos : 0 < finrank ℝ E := Module.finrank_pos
  haveI : NeZero (finrank ℝ E) := ⟨hpos.ne'⟩
  obtain ⟨b, hb⟩ := exists_zbasis_cons L hy hy0 hprim
  exact ⟨b, fun _ => hb⟩

/-- **A primitive vector extends to a `ℤ`-basis**, with the first basis vector regarded as an
element of `L`. -/
theorem exists_zbasis_cons_subtype [NeZero (finrank ℝ E)] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {y : E} (hy : y ∈ L) (hy0 : y ≠ 0)
    (hprim : ∀ z ∈ L, ∀ c : ℝ, z = c • y → ∃ m : ℤ, c = m) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℤ L, b 0 = ⟨y, hy⟩ := by
  obtain ⟨b, hb⟩ := exists_zbasis_cons L hy hy0 hprim
  exact ⟨b, Subtype.ext hb⟩

/-- **A primitive vector extends to a `ℤ`-basis**, with index type `Fin (finrank ℝ yᗮ + 1)`
(the shape used by the covolume computation, `finrank ℝ yᗮ + 1 = finrank ℝ E`).
No `NeZero` instance argument is needed here, since `Fin (m + 1)` is inhabited. -/
theorem exists_zbasis_cons_orthLat (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {y : E} (hy : y ∈ L) (hy0 : y ≠ 0)
    (hprim : ∀ z ∈ L, ∀ c : ℝ, z = c • y → ∃ m : ℤ, c = m) :
    ∃ b : Basis (Fin (finrank ℝ ↥((ℝ ∙ y)ᗮ) + 1)) ℤ L, (b 0 : E) = y := by
  have hfr : finrank ℝ ↥((ℝ ∙ y)ᗮ) + 1 = finrank ℝ E := by
    have h := Submodule.finrank_add_finrank_orthogonal (K := ℝ ∙ y) (𝕜 := ℝ)
    rw [finrank_span_singleton hy0] at h
    omega
  haveI : Nontrivial E := ⟨⟨y, 0, hy0⟩⟩
  haveI : NeZero (finrank ℝ E) := ⟨Module.finrank_pos.ne'⟩
  obtain ⟨b, hb⟩ := exists_zbasis_cons L hy hy0 hprim
  refine ⟨b.reindex (finCongr hfr.symm), ?_⟩
  have h0 : (finCongr hfr.symm).symm (0 : Fin (finrank ℝ ↥((ℝ ∙ y)ᗮ) + 1))
      = (0 : Fin (finrank ℝ E)) := by simp [finCongr]
  simp only [Basis.coe_reindex, Function.comp_apply, h0]
  exact hb

end CountingOMinimal
