/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import Mathlib
import CountingOMinimal.Basic
import CountingOMinimal.Section2.Foundation
import toMathlib.Cassels.Basis

/-!
# Transport of Cassels' basis theorem to the paper's lattices

The abstract theorem lives in `toMathlib.Cassels.Basis`. The linear equivalence
`eucLE` identifies the explicit Euclidean length in the paper with the norm in
Mathlib's `EuclideanSpace`. This identifies the two definitions of successive minima.
-/

open Module Submodule

namespace CountingOMinimal

noncomputable section

namespace Cassels

/-! ## Transport to the paper's `Space n = Fin n → ℝ` and the main theorem -/

section Transport

/-- `EuclideanSpace ℝ (Fin n)`, the Euclidean model space. -/
abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The linear equivalence `ℝⁿ → EuclideanSpace ℝ (Fin n)` (the identity on coordinates). -/
def eucLE (n : ℕ) : Space n ≃ₗ[ℝ] Euc n := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm

theorem eucLE_apply (n : ℕ) (x : Space n) : eucLE n x = WithLp.toLp 2 x := rfl

theorem norm_eucLE (n : ℕ) (x : Space n) : ‖eucLE n x‖ = eucNorm x := by
  rw [eucLE_apply, EuclideanSpace.norm_eq]
  simp only [eucNorm, Real.norm_eq_abs, sq_abs]

theorem norm_eucLE_symm (n : ℕ) (y : Euc n) : eucNorm ((eucLE n).symm y) = ‖y‖ := by
  conv_rhs => rw [← LinearEquiv.apply_symm_apply (eucLE n) y]
  exact (norm_eucLE n ((eucLE n).symm y)).symm

theorem finrank_euc (n : ℕ) : Module.finrank ℝ (Euc n) = n := by
  have h : Module.finrank ℝ (Euc n) = Module.finrank ℝ (Fin n → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).finrank_eq
  rw [h]
  simp

/-- The transport of a lattice to the Euclidean model space. -/
def transL (n : ℕ) (Λ : Lattice n) : Submodule ℤ (Euc n) :=
  Λ.toSubmodule.map ((eucLE n : Space n →ₗ[ℝ] Euc n).restrictScalars ℤ)

theorem mem_transL {n : ℕ} {Λ : Lattice n} {y : Euc n} :
    y ∈ transL n Λ ↔ (eucLE n).symm y ∈ Λ.toSubmodule := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro hy
    exact ⟨(eucLE n).symm y, hy, by simp⟩

theorem transL_discrete (n : ℕ) (Λ : Lattice n) : DiscreteTopology (transL n Λ) := by
  haveI hd := Λ.discrete
  -- the inverse map `transL → Λ` is continuous and injective, and `Λ` is discrete
  have hmem : ∀ y : transL n Λ, (eucLE n).symm (y : Euc n) ∈ Λ.toSubmodule := by
    intro y
    rw [← mem_transL]
    exact y.2
  have hf : Continuous fun y : transL n Λ =>
      (⟨(eucLE n).symm (y : Euc n), hmem y⟩ : Λ.toSubmodule) :=
    Continuous.subtype_mk
      ((eucLE n).symm.continuous_of_finiteDimensional.comp continuous_subtypeVal) hmem
  have hinj : Function.Injective
      fun y : transL n Λ => (⟨(eucLE n).symm (y : Euc n), hmem y⟩ : Λ.toSubmodule) := by
    intro a b hab
    have h := congrArg Subtype.val hab
    simp only at h
    exact Subtype.ext ((eucLE n).symm.injective h)
  exact DiscreteTopology.of_continuous_injective
    (f := fun y : transL n Λ => (⟨(eucLE n).symm (y : Euc n), hmem y⟩ : Λ.toSubmodule)) hf hinj

theorem transL_span (n : ℕ) (Λ : Lattice n) :
    Submodule.span ℝ (transL n Λ : Set (Euc n)) = ⊤ := by
  have h1 : (transL n Λ : Set (Euc n)) = eucLE n '' (Λ.toSubmodule : Set (Space n)) := rfl
  rw [h1]
  have h2 : Submodule.span ℝ (⇑(eucLE n) '' (Λ.toSubmodule : Set (Space n)))
      = (Submodule.span ℝ (Λ.toSubmodule : Set (Space n))).map (eucLE n).toLinearMap :=
    (Submodule.map_span (eucLE n).toLinearMap (Λ.toSubmodule : Set (Space n))).symm
  rw [h2, Λ.span_top, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (eucLE n).surjective

theorem sMinSetA_transL_eq (n : ℕ) (Λ : Lattice n) (i : Fin n) :
    sMinSetA (transL n Λ) (i.val + 1) = successiveMinSet Λ i := by
  ext lam
  constructor
  · rintro ⟨v, hv, hli, hb⟩
    exact ⟨fun k => (eucLE n).symm (v k), fun k => mem_transL.mp (hv k),
      hli.map' (eucLE n).symm.toLinearMap (LinearMap.ker_eq_bot.mpr (eucLE n).symm.injective),
      fun k => by rw [norm_eucLE_symm]; exact hb k⟩
  · rintro ⟨v, hv, hli, hb⟩
    exact ⟨fun k => eucLE n (v k), fun k => mem_transL.mpr (by simpa using hv k),
      hli.map' (eucLE n).toLinearMap (LinearMap.ker_eq_bot.mpr (eucLE n).injective),
      fun k => by rw [norm_eucLE]; exact hb k⟩

theorem sMinA_transL (n : ℕ) (Λ : Lattice n) (i : Fin n) :
    sMinA (transL n Λ) (i.val + 1) = Λ.successiveMin i := by
  rw [sMinA, sMinSetA_transL_eq]
  rfl

theorem hne_transL (n : ℕ) (Λ : Lattice n) :
    ∀ j < finrank ℝ (Euc n), (sMinSetA (transL n Λ) (j + 1)).Nonempty := by
  intro j hj
  have hj' : j + 1 ≤ n := by rw [finrank_euc] at hj; omega
  refine ⟨∑ k : Fin (j + 1), ‖eucLE n (latticeBasis Λ ⟨k.val, lt_of_lt_of_le k.isLt hj'⟩)‖,
    fun k => eucLE n (latticeBasis Λ ⟨k.val, lt_of_lt_of_le k.isLt hj'⟩), ?_, ?_, ?_⟩
  · intro k
    exact mem_transL.mpr (by
      simpa using latticeBasis_mem Λ (⟨k.val, lt_of_lt_of_le k.isLt hj'⟩ : Fin n))
  · exact ((latticeBasis Λ).linearIndependent.comp
      (fun k : Fin (j + 1) => (⟨k.val, lt_of_lt_of_le k.isLt hj'⟩ : Fin n))
      (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))).map'
      (eucLE n).toLinearMap (LinearMap.ker_eq_bot.mpr (eucLE n).injective)
  · exact fun k => Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ k)

/-- The transport step shared by `exists_cassels_basis_relaxed` and `exists_cassels_basis`: a
`ℤ`-basis of `transL n Λ` whose `i`-th vector has length at most `c i · λ_{i+1}` yields a basis of
`Space n` with the same `ℤ`-span and the same length bound. -/
private theorem exists_cassels_basis_of_bound {n : ℕ} (Λ : Lattice n) (c : ℕ → ℝ)
    (hspan : Submodule.span ℝ (transL n Λ : Set (Euc n)) = ⊤)
    (bs : Basis (Fin (finrank ℝ (Euc n))) ℤ (transL n Λ))
    (hbs : ∀ i : Fin (finrank ℝ (Euc n)),
      ‖(bs i : Euc n)‖ ≤ c i.val * sMinA (transL n Λ) (i.val + 1)) :
    ∃ b : Basis (Fin n) ℝ (Space n),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) ∧
      ∀ i : Fin n, eucNorm (b i) ≤ c i.val * Λ.successiveMin i := by
  classical
  haveI hdisc : DiscreteTopology (transL n Λ) := transL_discrete n Λ
  haveI hZL : IsZLattice ℝ (transL n Λ) := ⟨hspan⟩
  set bb : Basis (Fin (finrank ℝ (Euc n))) ℝ (Euc n) := bs.ofZLatticeBasis ℝ (transL n Λ) with hbb
  have hbb_coe : ∀ i, (bb i : Euc n) = (bs i : Euc n) := fun i =>
    Module.Basis.ofZLatticeBasis_apply ℝ (transL n Λ) bs i
  set e : Fin (finrank ℝ (Euc n)) ≃ Fin n := finCongr (finrank_euc n) with he
  set b : Basis (Fin n) ℝ (Space n) := (bb.reindex e).map (eucLE n).symm with hb
  have hb_apply : ∀ i : Fin n, b i = (eucLE n).symm (bs (e.symm i)) := by
    intro i
    rw [hb]
    simp only [Module.Basis.map_apply, Module.Basis.reindex_apply, hbb_coe]
  have he_val : ∀ i : Fin n, (e.symm i).val = i.val := by
    intro i
    simp only [he]
    simp
  refine ⟨b, ?_, ?_⟩
  · -- the `ℤ`-span of `b` is exactly `Λ`
    have hspan_bs : Submodule.span ℤ (Set.range fun i : Fin (finrank ℝ (Euc n)) => (bs i : Euc n))
        = transL n Λ := by
      refine le_antisymm ?_ ?_
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact (bs i).2
      · intro y hy
        have hsum := (bs.sum_repr (⟨y, hy⟩ : transL n Λ))
        have hcoe : ((∑ i, bs.repr ⟨y, hy⟩ i • bs i : transL n Λ) : Euc n) = y := by rw [hsum]
        rw [← hcoe]
        rw [Submodule.coe_sum]
        simp only [Submodule.coe_smul]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem (Submodule.span ℤ (Set.range fun j : Fin (finrank ℝ (Euc n)) => (bs j : Euc n)))
            (bs.repr ⟨y, hy⟩ i)
            (Submodule.subset_span (Set.mem_range.mpr ⟨i, rfl⟩))
    have hrange : Set.range b = (eucLE n).symm ''
        Set.range (fun i : Fin (finrank ℝ (Euc n)) => (bs i : Euc n)) := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        have hm : ((bs (e.symm i) : Euc n)) ∈
            Set.range (fun j : Fin (finrank ℝ (Euc n)) => (bs j : Euc n)) :=
          Set.mem_range.mpr ⟨e.symm i, rfl⟩
        have h := Set.mem_image_of_mem (eucLE n).symm hm
        rw [hb_apply i]
        exact h
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨j, rfl⟩ := hx
        exact ⟨e j, by rw [hb_apply (e j), Equiv.symm_apply_apply]⟩
    rw [hrange]
    refine le_antisymm ?_ ?_
    · -- every lattice point is a `ℤ`-combination
      intro y hy
      have hy' : eucLE n y ∈ Submodule.span ℤ
          (Set.range fun i : Fin (finrank ℝ (Euc n)) => (bs i : Euc n)) := by
        rw [hspan_bs]
        rwa [mem_transL]
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hy'
      have hcoe : y = ∑ i, c i • ((eucLE n).symm ((bs i : Euc n))) := by
        have h2 := congrArg (eucLE n).symm hc
        simp only [map_sum, LinearEquiv.symm_apply_apply] at h2
        exact h2.symm
      rw [hcoe]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span
        (Set.mem_image_of_mem (eucLE n).symm (Set.mem_range.mpr ⟨i, rfl⟩))
    · -- each `eucLE.symm (bs i)` lies in the lattice
      rw [Submodule.span_le]
      rintro y ⟨x, hx, rfl⟩
      have hx' : x ∈ Submodule.span ℤ (Set.range fun i : Fin (finrank ℝ (Euc n)) => (bs i : Euc n)) :=
        Submodule.subset_span hx
      rw [hspan_bs] at hx'
      rw [mem_transL] at hx'
      simpa using hx'
  · -- the length bound
    intro i
    have h3 := hbs (e.symm i)
    rw [he_val i] at h3
    rw [hb_apply i, norm_eucLE_symm, ← sMinA_transL n Λ i]
    exact h3

/-- **Cassels' basis lemma**, in the relaxed form consumed by §2: every lattice `Λ ⊆ ℝⁿ` has a
basis `b` of `ℝⁿ` whose `ℤ`-span is `Λ` and whose `i`-th vector satisfies
`|b i| ≤ Ccoef i · λ_{i+1}`, with `Ccoef i = 1 + (1/2) ∑_{l<i} Ccoef l` depending only on `i`. -/
theorem exists_cassels_basis_relaxed {n : ℕ} (Λ : Lattice n) :
    ∃ b : Basis (Fin n) ℝ (Space n),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) ∧
      ∀ i : Fin n, eucNorm (b i) ≤ Ccoef i.val * Λ.successiveMin i := by
  haveI hdisc : DiscreteTopology (transL n Λ) := transL_discrete n Λ
  have hspan : Submodule.span ℝ (transL n Λ : Set (Euc n)) = ⊤ := transL_span n Λ
  obtain ⟨bs, hbs⟩ := exists_zbasis_norm_le (transL n Λ) hspan (hne_transL n Λ)
  exact exists_cassels_basis_of_bound Λ Ccoef hspan bs hbs

/-- **Cassels, *An Introduction to the Geometry of Numbers*, Lemma 8 (p. 135)**: every lattice
`Λ ⊆ ℝⁿ` has a basis `b` of `ℝⁿ` whose `ℤ`-span is `Λ` and whose `i`-th vector satisfies
`|b i| ≤ (i+1) λ_{i+1}`.  This is the exact form consumed by §2 of Barroero--Widmer. -/
theorem exists_cassels_basis {n : ℕ} (Λ : Lattice n) :
    ∃ b : Basis (Fin n) ℝ (Space n),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) ∧
      ∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i := by
  haveI hdisc : DiscreteTopology (transL n Λ) := transL_discrete n Λ
  have hspan : Submodule.span ℝ (transL n Λ : Set (Euc n)) = ⊤ := transL_span n Λ
  obtain ⟨bs, hbs⟩ := exists_zbasis_sharp (transL n Λ) hspan (hne_transL n Λ)
  simpa using exists_cassels_basis_of_bound Λ (fun i : ℕ => (i : ℝ) + 1) hspan bs hbs

end Transport

end Cassels

end

end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.Cassels.exists_cassels_basis
#print axioms CountingOMinimal.Cassels.exists_cassels_basis_relaxed
#print axioms CountingOMinimal.Cassels.exists_zbasis_sharp
#print axioms CountingOMinimal.Cassels.exists_zbasis_norm_le
#print axioms CountingOMinimal.Cassels.saturation
