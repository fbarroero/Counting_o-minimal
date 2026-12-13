/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

Portions of this file are adapted from the Tau Ceti library
(https://github.com/TauCetiProject/TauCeti, commit fe8dc1699e1f6211a389ed63ec82ce109065427c,
2026-12-06), released under the Apache License, Version 2.0. The upstream files carry the notice

  Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: The Tau Ceti contributors

From `TauCeti/Algebra/Module/ZLattice/AdaptedBasis.lean`: `exists_repr_generator`,
`le_span_of_triangular`, `exists_basis_triangular`, `exists_basis_span_image_eq_flag` and
`equivFun_apply_eq_zero` (`equivFun_ofZLatticeBasis_apply_eq_zero`).
These declarations were modified for this repository: they were placed in its namespaces, renamed
where an upstream name is given in parentheses, and edited, to a degree that varies from one
declaration to the next. See NOTICE.

# A `ℤ`-basis of a lattice adapted to a real flag

Let `L ≤ ℝⁿ` be a discrete `ℤ`-submodule (a lattice) and let `e` be an `ℝ`-basis of `ℝⁿ` all of
whose vectors lie in `L`.  The `e i` need not form a `ℤ`-basis of `L`: they span a sublattice of
finite index.  This file proves that `L` nevertheless has a `ℤ`-basis `b` with the *same real
flag* as `e`:

`span ℝ {b 0, …, b (k-1)} = span ℝ {e 0, …, e (k-1)}` for every `k ≤ n`.

Equivalently, in the coordinates of the basis `b` (an `ℝ`-basis of `ℝⁿ` made of lattice
vectors), every `v` in the span of the first `k` vectors of `e` has vanishing coordinates from
`k` on (`equivFun_apply_eq_zero` below).  That is precisely the input the successive-minima
bridge needs: the successive minima of `L` are realized inside the flag of `e`, hence inside the
coordinate flag.

## The argument

The proof is Davenport's, following the classical sources (Cassels, *An Introduction to the
Geometry of Numbers*, Ch. I Thm. I; Horesh–Karasik, Prop. B.4):

* `exists_repr_generator`: for every `j` there is a lattice vector `y` whose coordinates above
  `j` vanish, with `e.repr y j ∈ (0, 1]`, and whose `j`-th coordinate generates the `j`-th
  coordinates of all lattice vectors that vanish above `j`.  The candidate set is finite because
  it is the image under a coordinate functional of `fundamentalDomain e ∩ L`, and a bounded
  subset of a closed discrete subgroup is finite.
* `le_span_of_triangular`: a family of lattice vectors that is triangular with respect to `e`
  and whose diagonal coordinates generate those of all lattice vectors generates `L` over `ℤ`.
* `exists_basis_triangular`: those two produce a triangular `ℤ`-basis (indeed a `ℤ`-basis, as it
  is a generating triangular family of `n` `ℝ`-independent vectors).
* `flag_eq_of_triangular`: a basis that is triangular with respect to another basis defines the
  same flag — proved by dimension count (`finrank_flag`).

## Main results

* `exists_basis_span_image_eq_flag`, `exists_basis_span_image_eq`: the adapted basis.
* `flag_eq_of_triangular`: same flag from triangularity.
* `exists_adapted_basis_of_lattice`, `exists_adapted_basis_span_image_eq`: the same for the
  paper's bundled `Lattice n`, adapted to `latticeBasis Λ`; the basis is a `ℤ`-basis of `Λ`,
  and `Λ.covol` is the absolute determinant of its vectors (`covol_eq_abs_det_zBasis`).
* `equivFun_apply_eq_zero`: coordinates past an adapted flag vanish, in the `ℝ`-basis of `ℝⁿ`
  obtained from the `ℤ`-basis.
-/
import CountingOMinimal.Section2.Foundation

noncomputable section

namespace CountingOMinimal

open Module Submodule ZSpan Set

namespace AdaptedBasis

variable {n : ℕ}

/-! ## A finite cardinality -/

/-- The set of indices below `k` in `Fin n` has cardinality `k`. -/
def finLtEquiv (n : ℕ) (k : Fin (n + 1)) : {j : Fin n // j.castSucc < k} ≃ Fin k.val where
  toFun j := ⟨j.val.val, j.property⟩
  invFun i := ⟨⟨i.val, by omega⟩, by show i.val < k.val; exact i.isLt⟩
  left_inv j := rfl
  right_inv i := rfl

theorem card_finLt (n : ℕ) (k : Fin (n + 1)) :
    Fintype.card {j : Fin n // j.castSucc < k} = k.val := by
  rw [Fintype.card_congr (finLtEquiv n k), Fintype.card_fin]

/-! ## Coordinates of integer multiples and differences -/

/-- The `i`-th coordinate of an integer multiple of a vector. -/
theorem repr_zsmul_apply (e : Basis (Fin n) ℝ (Space n)) (m : ℤ) (x : Space n) (i : Fin n) :
    e.repr (m • x) i = (m : ℝ) * e.repr x i := by
  have h : (m • x : Space n) = (m : ℝ) • x := by
    funext l
    simp [zsmul_eq_mul]
  rw [h, map_smul]
  simp [smul_eq_mul]

/-- The `i`-th coordinate of a difference of vectors. -/
theorem repr_sub_apply (e : Basis (Fin n) ℝ (Space n)) (x y : Space n) (i : Fin n) :
    e.repr (x - y) i = e.repr x i - e.repr y i := by
  simp

/-! ## Generating a lattice by a triangular family -/

/-- A family of lattice vectors triangular with respect to `e`, whose diagonal coordinates
generate the corresponding coordinates of every lattice vector, spans the lattice over `ℤ`. -/
theorem le_span_of_triangular (e : Basis (Fin n) ℝ (Space n)) {L : Submodule ℤ (Space n)}
    {v : Fin n → Space n} (hv : ∀ j, v j ∈ L) (htri : ∀ j i, j < i → e.repr (v j) i = 0)
    (hgen : ∀ j, ∀ x ∈ L, (∀ i, j < i → e.repr x i = 0) →
      ∃ m : ℤ, e.repr x j = m * e.repr (v j) j) :
    L ≤ span ℤ (Set.range v) := by
  -- Induct on the number `k` of leading coordinates that may be nonzero.
  suffices h : ∀ k ≤ n, ∀ x ∈ L, (∀ i : Fin n, k ≤ i.val → e.repr x i = 0) →
      x ∈ span ℤ (Set.range v) from
    fun x hx => h n le_rfl x hx fun i hi => absurd i.isLt (by omega)
  intro k
  induction k with
  | zero =>
    intro _ x _ hx
    rw [e.repr.map_eq_zero_iff.1 (Finsupp.ext fun i => hx i (Nat.zero_le _))]
    exact zero_mem _
  | succ k ih =>
    intro hk x hx hxk
    obtain ⟨m, hm⟩ := hgen ⟨k, hk⟩ x hx fun i hi => hxk i hi
    have hx' : x - m • v ⟨k, hk⟩ ∈ span ℤ (Set.range v) := by
      refine ih (by omega) _ (L.sub_mem hx (zsmul_mem (hv _) m)) fun i hi => ?_
      rw [repr_sub_apply, repr_zsmul_apply]
      rcases eq_or_lt_of_le hi with hi | hi
      · -- `i` is the `k`-th coordinate
        have hik : i.val = k := by omega
        rw [show i = ⟨k, hk⟩ from Fin.ext hik, hm]
        ring
      · -- the coordinate is above `k`
        have hki : (⟨k, hk⟩ : Fin n) < i := by
          show k + 1 ≤ i.val
          omega
        rw [hxk i (by omega), htri ⟨k, hk⟩ i hki]
        ring
    simpa using add_mem hx' (zsmul_mem (subset_span (Set.mem_range_self ⟨k, hk⟩)) m)

/-! ## A coordinate generator among the lattice vectors -/

/-- Among the lattice vectors whose coordinates above `j` vanish, some vector `y` has positive
`j`-th coordinate at most `1`, and the `j`-th coordinate of every such lattice vector is an
integer multiple of `e.repr y j`. -/
theorem exists_repr_generator (e : Basis (Fin n) ℝ (Space n)) {L : Submodule ℤ (Space n)}
    [DiscreteTopology L] (he : ∀ i, e i ∈ L) (j : Fin n) :
    ∃ y ∈ L, (∀ i, j < i → e.repr y i = 0) ∧
      (∀ x ∈ L, (∀ i, j < i → e.repr x i = 0) → ∃ m : ℤ, e.repr x j = m * e.repr y j) := by
  have hspan : span ℤ (Set.range e) ≤ L := span_le.2 (Set.range_subset_iff.2 he)
  -- A bounded subset of the closed discrete subgroup `L` is finite.
  have hclosed : IsClosed (L : Set (Space n)) :=
    AddSubgroup.isClosed_of_discreteTopology (U := L.toAddSubgroup)
  have hfin : (fundamentalDomain e ∩ (L : Set (Space n))).Finite :=
    Metric.finite_isBounded_inter_isClosed (K := fundamentalDomain e) (s := (L : Set (Space n)))
      (isDiscrete_iff_discreteTopology.mpr inferInstance) (fundamentalDomain_isBounded e) hclosed
  -- So the attained coordinates in `(0, 1]` form a finite set, which contains `1`.
  set T : Set ℝ :=
    {t | t ∈ Set.Ioc 0 1 ∧ ∃ x ∈ L, (∀ i, j < i → e.repr x i = 0) ∧ e.repr x j = t}
  have hT : T.Finite := by
    refine ((hfin.image fun x => e.repr x j).insert 1).subset ?_
    rintro t ⟨⟨ht0, ht1⟩, x, hx, -, rfl⟩
    rcases ht1.eq_or_lt with h | h
    · exact Or.inl h
    · refine Or.inr ⟨fract e x, ⟨fract_mem_fundamentalDomain e x, ?_⟩, ?_⟩
      · exact L.sub_mem hx (hspan (floor e x).property)
      · dsimp only
        rw [repr_fract_apply, Int.fract_eq_self.2 ⟨ht0.le, h⟩]
  have h1 : (1 : ℝ) ∈ T :=
    ⟨⟨one_pos, le_rfl⟩, e j, he j, fun i hi => by simp [hi.ne], by simp⟩
  obtain ⟨_, ⟨⟨hd0, hd1⟩, y, hy, hyj, rfl⟩, hmin⟩ := Set.exists_min_image T id hT ⟨1, h1⟩
  refine ⟨y, hy, hyj, fun x hx hxj => ⟨⌊e.repr x j / e.repr y j⌋, ?_⟩⟩
  -- Subtracting the right multiple of `y` leaves a coordinate in `[0, e.repr y j)`.
  set m := ⌊e.repr x j / e.repr y j⌋
  have hlo : m * e.repr y j ≤ e.repr x j := (le_div_iff₀ hd0).1 (Int.floor_le _)
  have hhi : e.repr x j < (m + 1) * e.repr y j := (div_lt_iff₀ hd0).1 (Int.lt_floor_add_one _)
  by_contra hne
  have hz : e.repr x j - m * e.repr y j ∈ T := by
    refine ⟨⟨?_, by linarith⟩, x - m • y, L.sub_mem hx (zsmul_mem hy m), ?_, ?_⟩
    · have : (m : ℝ) * e.repr y j < e.repr x j := lt_of_le_of_ne hlo (Ne.symm hne)
      linarith
    · intro i hi
      rw [repr_sub_apply, repr_zsmul_apply, hxj i hi, hyj i hi]
      ring
    · rw [repr_sub_apply, repr_zsmul_apply]
  have := hmin _ hz
  simp only [id] at this
  linarith

/-! ## A triangular `ℤ`-basis -/

/-- **Triangular lattice basis.** Let `e` be an `ℝ`-basis of `ℝⁿ` consisting of vectors of a
discrete `ℤ`-submodule `L`.  Then `L` has a `ℤ`-basis `b` that is triangular with respect to `e`:
`b i ∈ span ℝ {e 0, …, e i}`, i.e. `e.repr (b i) l = 0` for `i < l`. -/
theorem exists_basis_triangular (e : Basis (Fin n) ℝ (Space n)) {L : Submodule ℤ (Space n)}
    [DiscreteTopology L] (he : ∀ i, e i ∈ L) :
    ∃ b : Basis (Fin n) ℤ L, ∀ j i, j < i → e.repr (b j : Space n) i = 0 := by
  choose v hvL htri hgen using exists_repr_generator e he
  have hspan : span ℤ (Set.range v) = L :=
    le_antisymm (span_le.2 (Set.range_subset_iff.2 hvL)) (le_span_of_triangular e hvL htri hgen)
  have hli : LinearIndependent ℝ v := by
    have : ⊤ ≤ span ℝ (Set.range v) := by
      rw [← e.span_eq]
      exact span_le.2 (Set.range_subset_iff.2 fun i =>
        span_le_restrictScalars ℤ ℝ _ (hspan ▸ he i))
    refine linearIndependent_of_top_le_span_of_card_eq_finrank this ?_
    simp
  refine ⟨(Basis.span (hli.restrict_scalars' ℤ)).map (LinearEquiv.ofEq _ _ hspan), fun j i hij => ?_⟩
  have hb : (((Basis.span (hli.restrict_scalars' ℤ)).map (LinearEquiv.ofEq _ _ hspan) j :
      L) : Space n) = v j := by simp
  rw [hb]
  exact htri j i hij

/-! ## The same flag from triangularity -/

/-- The dimension of the `k`-th flag of a basis of `ℝⁿ` is `k`. -/
theorem finrank_flag (e : Basis (Fin n) ℝ (Space n)) (k : Fin (n + 1)) :
    finrank ℝ (e.flag k) = k.val := by
  have hset : Set.range (fun j : {j : Fin n // j.castSucc < k} => e j)
      = e '' {j : Fin n | j.castSucc < k} := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j.val, j.property, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, hj⟩, rfl⟩
  rw [Basis.flag, ← hset,
    finrank_span_eq_card (b := fun j : {j : Fin n // j.castSucc < k} => e j)
      (e.linearIndependent.comp _ Subtype.val_injective),
    card_finLt]

/-- **Triangular bases define the same flag.** If the coordinates of `b j` in the basis `b'`
vanish above `j`, then `b` and `b'` have the same flag. -/
theorem flag_eq_of_triangular {b b' : Basis (Fin n) ℝ (Space n)}
    (htri : ∀ j i : Fin n, j < i → b'.repr (b j) i = 0) (k : Fin (n + 1)) :
    b.flag k = b'.flag k := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [Basis.flag_le_iff]
    intro i hi
    have hsupp : ((b'.repr (b i)).support : Set (Fin n)) ⊆ {l : Fin n | l ≤ i} := by
      intro l hl
      by_contra hcon
      have hcon' : i < l := by simpa using hcon
      exact (Finsupp.mem_support_iff.mp hl) (htri i l hcon')
    refine Submodule.span_mono ?_ ((Basis.mem_span_image b').2 hsupp)
    intro x hx
    obtain ⟨l, hl, rfl⟩ := hx
    refine Set.mem_image_of_mem b' ?_
    show l.val < k.val
    exact lt_of_le_of_lt (show l.val ≤ i.val from hl) (show i.val < k.val from hi)
  · rw [finrank_flag b k, finrank_flag b' k]

/-! ## The adapted basis -/

set_option linter.style.haveILetI false in
/-- **Adapted basis.** Let `e` be an `ℝ`-basis of `ℝⁿ` consisting of vectors of a discrete
`ℤ`-submodule `L`.  Then `L` has a `ℤ`-basis `b` whose flag over `ℝ` agrees with the flag of `e`:
for every `k`, the first `k` vectors of `b` span over `ℝ` the same subspace as the first `k`
vectors of `e`. -/
theorem exists_basis_span_image_eq_flag (e : Basis (Fin n) ℝ (Space n))
    {L : Submodule ℤ (Space n)} [DiscreteTopology L] (he : ∀ i, e i ∈ L) :
    ∃ b : Basis (Fin n) ℤ L, ∀ k : Fin (n + 1),
      span ℝ ((fun j => (b j : Space n)) '' {j : Fin n | j.castSucc < k}) = e.flag k := by
  have hZL : IsZLattice ℝ L :=
    ⟨eq_top_iff.2 (e.span_eq ▸ span_mono (Set.range_subset_iff.2 he))⟩
  obtain ⟨b, htri⟩ := exists_basis_triangular e he
  haveI := hZL
  refine ⟨b, fun k => ?_⟩
  have hcoe : ⇑(b.ofZLatticeBasis ℝ L) = (fun j => (b j : Space n)) := by
    funext j
    simp
  rw [← hcoe]
  refine flag_eq_of_triangular (b := b.ofZLatticeBasis ℝ L) (b' := e) (fun j i hij => ?_) k
  rw [Basis.ofZLatticeBasis_apply]
  exact htri j i hij

/-- The adapted basis, in the form in which the flag is written out on both sides. -/
theorem exists_basis_span_image_eq (e : Basis (Fin n) ℝ (Space n)) {L : Submodule ℤ (Space n)}
    [DiscreteTopology L] (he : ∀ i, e i ∈ L) :
    ∃ b : Basis (Fin n) ℤ L, ∀ k : ℕ, k ≤ n →
      span ℝ ((fun j => (b j : Space n)) '' {j : Fin n | j.val < k})
        = span ℝ (e '' {j : Fin n | j.val < k}) := by
  obtain ⟨b, hb⟩ := exists_basis_span_image_eq_flag e he
  refine ⟨b, fun k hk => ?_⟩
  have hset : {j : Fin n | j.castSucc < (⟨k, by omega⟩ : Fin (n + 1))}
      = {j : Fin n | j.val < k} := by
    ext j
    simp [Fin.lt_def]
  have h := hb ⟨k, by omega⟩
  rw [Basis.flag, hset] at h
  exact h

/-- In the coordinates of a lattice basis adapted to the flag of `e`, the `j`-th coordinate
vanishes on the span of the first `j` basis vectors of `e`. -/
theorem equivFun_apply_eq_zero {e : Basis (Fin n) ℝ (Space n)} {L : Submodule ℤ (Space n)}
    [DiscreteTopology L] [IsZLattice ℝ L] {b : Basis (Fin n) ℤ L}
    (hb : ∀ k : Fin (n + 1),
      span ℝ ((fun j => (b j : Space n)) '' {j : Fin n | j.castSucc < k}) = e.flag k)
    (j : Fin n) {v : Space n} (hv : v ∈ span ℝ (e '' Set.Iio j)) :
    (b.ofZLatticeBasis ℝ L).equivFun v j = 0 := by
  refine (b.ofZLatticeBasis ℝ L).mem_flag_iff_repr_eq_zero.1 ?_ j le_rfl
  simp only [Basis.flag, Basis.ofZLatticeBasis_apply]
  rw [hb, Basis.flag]
  simp only [Fin.castSucc_lt_castSucc_iff]
  exact hv

/-! ## The adapted basis of a bundled lattice -/

variable (Λ : Lattice n)

/-- **An adapted basis of the paper's lattice.** For `Λ : Lattice n` there is a `ℤ`-basis `b` of
`Λ` whose flag agrees with the flag of the `ℝ`-basis `latticeBasis Λ` of lattice vectors: the
first `k` vectors of `b` span over `ℝ` the same space as the first `k` vectors of
`latticeBasis Λ`. -/
theorem exists_adapted_basis_of_lattice :
    ∃ b : Basis (Fin n) ℤ Λ.toSubmodule, ∀ k : Fin (n + 1),
      span ℝ ((fun j => (b j : Space n)) '' {j : Fin n | j.castSucc < k})
        = span ℝ (latticeBasis Λ '' {j : Fin n | j.castSucc < k}) := by
  obtain ⟨b, hb⟩ :=
    exists_basis_span_image_eq_flag (latticeBasis Λ) (latticeBasis_mem Λ)
  exact ⟨b, fun k => by rw [hb k, Basis.flag]⟩

/-- The same, with the flag written out over `ℕ`: for every `k ≤ n` the first `k` vectors of `b`
span over `ℝ` the same space as the first `k` vectors of `latticeBasis Λ`. -/
theorem exists_adapted_basis_span_image_eq :
    ∃ b : Basis (Fin n) ℤ Λ.toSubmodule, ∀ k : ℕ, k ≤ n →
      span ℝ ((fun j => (b j : Space n)) '' {j : Fin n | j.val < k})
        = span ℝ (latticeBasis Λ '' {j : Fin n | j.val < k}) :=
  exists_basis_span_image_eq (latticeBasis Λ) (latticeBasis_mem Λ)

/-- **The covolume is the determinant of an adapted basis**: `det Λ = |det(b 0, …, b (n-1))|`
for any `ℤ`-basis `b` of `Λ`. -/
theorem covol_eq_abs_det_zBasis (b : Basis (Fin n) ℤ Λ.toSubmodule) :
    Λ.covol = |(Matrix.of (fun i => (b i : Space n))).det| := by
  rw [Lattice.covol]
  have h : (Subtype.val ∘ ⇑b) = (fun i => (b i : Space n)) := rfl
  rw [ZLattice.covolume_eq_det Λ.toSubmodule b, h]

end AdaptedBasis

end CountingOMinimal

#print axioms CountingOMinimal.AdaptedBasis.le_span_of_triangular
#print axioms CountingOMinimal.AdaptedBasis.exists_repr_generator
#print axioms CountingOMinimal.AdaptedBasis.exists_basis_triangular
#print axioms CountingOMinimal.AdaptedBasis.finrank_flag
#print axioms CountingOMinimal.AdaptedBasis.flag_eq_of_triangular
#print axioms CountingOMinimal.AdaptedBasis.exists_basis_span_image_eq_flag
#print axioms CountingOMinimal.AdaptedBasis.exists_basis_span_image_eq
#print axioms CountingOMinimal.AdaptedBasis.equivFun_apply_eq_zero
#print axioms CountingOMinimal.AdaptedBasis.exists_adapted_basis_of_lattice
#print axioms CountingOMinimal.AdaptedBasis.exists_adapted_basis_span_image_eq
#print axioms CountingOMinimal.AdaptedBasis.covol_eq_abs_det_zBasis
