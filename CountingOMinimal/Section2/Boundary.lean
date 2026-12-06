/-
Copyright: TBD (the repository has no licence or copyright holder yet).

# Boundary and necessity for `exists_zbasis_cons`

The target lemma ("a primitive vector of a `ℤ`-lattice extends to a `ℤ`-basis")

  `∃ b : Basis (Fin (finrank ℝ E)) ℤ L, (b 0 : E) = y`

cannot be *written* in Lean 4 with the literal index `0 : Fin (finrank ℝ E)`: `OfNat (Fin n) 0`
needs `NeZero n`, and `finrank ℝ E` is a variable.  Nothing is lost, because `0 < finrank ℝ E`
follows from the hypotheses `y ∈ L` and `y ≠ 0` (`finrank_pos_of_mem_of_ne_zero` below): writing
the index as `⟨0, finrank_pos_of_mem_of_ne_zero L hy hy0⟩` reproduces the intended statement with
no extra hypothesis, and `exists_zbasis_cons_iff` shows this is the same statement as the version
carrying a `[NeZero (finrank ℝ E)]` binder (any route holder may use whichever is convenient).

Also proved here:

* `hprim_of_basis` — the **converse**: a `ℤ`-basis of `L` whose `i₀`-th vector is the non-zero
  `y : E` forces `y` to be primitive.  Hence primitivity is not merely sufficient but necessary,
  i.e. the hypothesis `hprim` of the target lemma is exactly right, and the target lemma is an
  `iff` statement.
* `basis_coe_eq_iff` — the two formulations `(b i : E) = y` and `b i = ⟨y, hy⟩` are equivalent
  (`Submodule` coe is injective), so a proof of either discharges the other; the audit warning
  that these are "different statements" is not a mathematical difference.
-/
import Mathlib
import CountingOMinimal.Section2.Primitive

open Module

namespace CountingOMinimal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## `0 < finrank ℝ E` from the data -/

/-- A `ℤ`-lattice containing a non-zero vector lives in a non-zero space, so `finrank ℝ E > 0`.
This is what makes the index `0 : Fin (finrank ℝ E)` of the target statement well typed; it uses
only `y ∈ L` and `y ≠ 0`, which are hypotheses of the target statement. -/
theorem finrank_pos_of_mem_of_ne_zero (L : Submodule ℤ E) {y : E} (hy : y ∈ L) (hy0 : y ≠ 0) :
    0 < finrank ℝ E := by
  haveI : Nontrivial E := ⟨⟨y, 0, hy0⟩⟩
  exact Module.finrank_pos

/-- The same, in the form of the type class instance `NeZero (finrank ℝ E)`, which is what the
numeral `0 : Fin (finrank ℝ E)` needs.  Use as `haveI := neZero_finrank_of_mem_of_ne_zero L hy hy0`. -/
theorem neZero_finrank_of_mem_of_ne_zero (L : Submodule ℤ E) {y : E} (hy : y ∈ L) (hy0 : y ≠ 0) :
    NeZero (finrank ℝ E) :=
  ⟨(finrank_pos_of_mem_of_ne_zero L hy hy0).ne'⟩

/-- With `NeZero (finrank ℝ E)` in scope, the explicit index `⟨0, h⟩` and the numeral `0` agree. -/
theorem fin_mk_zero_eq (n : ℕ) [NeZero n] (h : 0 < n) : (⟨0, h⟩ : Fin n) = 0 :=
  Fin.ext rfl

/-! ## The target statement, written so that it elaborates -/

/-- **The target lemma, as a proposition.**  Same binders, same hypothesis `hprim`, same
conclusion as the text; the only change is that the index `0` is given explicitly as
`⟨0, finrank_pos_of_mem_of_ne_zero L hy hy0⟩`, which is what `b 0` means.  This `def` is here to
record the exact well-typed shape of the statement (it carries no proof). -/
def ExistsZBasisConsStatement : Prop :=
  ∀ (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {y : E} (hy : y ∈ L) (hy0 : y ≠ 0),
    (∀ z ∈ L, ∀ c : ℝ, z = c • y → ∃ m : ℤ, c = m) →
    ∃ b : Basis (Fin (finrank ℝ E)) ℤ L,
      (b ⟨0, finrank_pos_of_mem_of_ne_zero L hy hy0⟩ : E) = y

/-- The same statement with a `[NeZero (finrank ℝ E)]` instance instead of the explicit index,
i.e. literally `∃ b : Basis (Fin (finrank ℝ E)) ℤ L, (b 0 : E) = y`. -/
def ExistsZBasisConsStatement' : Prop :=
  ∀ (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] [NeZero (finrank ℝ E)] {y : E}
    (hy : y ∈ L) (hy0 : y ≠ 0),
    (∀ z ∈ L, ∀ c : ℝ, z = c • y → ∃ m : ℤ, c = m) →
    ∃ b : Basis (Fin (finrank ℝ E)) ℤ L, (b 0 : E) = y

/-- The two well-typed readings of the target statement agree: the numeral `0 : Fin (finrank ℝ E)`
(available under `[NeZero (finrank ℝ E)]`) and the explicit index `⟨0, h⟩` pick the same index. -/
theorem exists_zbasis_cons_iff (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    [NeZero (finrank ℝ E)] {y : E} (hy : y ∈ L) (hy0 : y ≠ 0) :
    (∃ b : Basis (Fin (finrank ℝ E)) ℤ L, (b 0 : E) = y) ↔
    (∃ b : Basis (Fin (finrank ℝ E)) ℤ L,
      (b ⟨0, finrank_pos_of_mem_of_ne_zero L hy hy0⟩ : E) = y) := by
  constructor
  · rintro ⟨b, hb⟩
    have h0 : (⟨0, finrank_pos_of_mem_of_ne_zero L hy hy0⟩ : Fin (finrank ℝ E)) = 0 :=
      fin_mk_zero_eq _ _
    rw [h0]
    exact ⟨b, hb⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, by simpa using hb⟩

/-! ## `(b i : E) = y` versus `b i = ⟨y, hy⟩` -/

/-- For a basis of `L` the two formulations agree: `L ↪ E` is injective. -/
theorem basis_coe_eq_iff (L : Submodule ℤ E) {ι : Type*} (b : Basis ι ℤ L) {y : E} (hy : y ∈ L)
    (i : ι) :
    ((b i : L) : E) = y ↔ b i = ⟨y, hy⟩ := by
  constructor
  · intro h
    exact Subtype.ext h
  · intro h
    rw [h]

/-! ## Necessity: a basis starting at `y` forces `y` to be primitive -/

/-- In a `ℤ`-basis of a lattice, viewed as the `ℝ`-basis `ofZLatticeBasis` of the space, the
`i₀`-th coordinate of a real multiple of the `i₀`-th vector is that real multiple itself.  Hence a
real multiple of `b i₀` that lies in `L` is an integer multiple. -/
theorem exists_int_of_eq_smul_of_basis (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ L) (i₀ : ι) (w : L) {c : ℝ}
    (hc : ((w : L) : E) = c • ((b i₀ : L) : E)) : ∃ m : ℤ, c = m := by
  classical
  have hcoord : (b.ofZLatticeBasis ℝ L).repr ((b i₀ : L) : E) = Finsupp.single i₀ (1 : ℝ) := by
    rw [show ((b i₀ : L) : E) = (b.ofZLatticeBasis ℝ L) i₀ from
      (Module.Basis.ofZLatticeBasis_apply (K := ℝ) L b i₀).symm]
    exact (b.ofZLatticeBasis ℝ L).repr_self i₀
  have hlin : (b.ofZLatticeBasis ℝ L).repr ((w : L) : E)
      = c • (b.ofZLatticeBasis ℝ L).repr ((b i₀ : L) : E) := by
    rw [hc, map_smul]
  refine ⟨b.repr w i₀, ?_⟩
  have hc' : c = ((b.ofZLatticeBasis ℝ L).repr ((w : L) : E)) i₀ := by
    rw [hlin, hcoord]
    simp
  rw [hc', Module.Basis.ofZLatticeBasis_repr_apply]

/-- **The converse of the target lemma.**  If `y ≠ 0` occurs as the `i₀`-th vector of a `ℤ`-basis
of `L`, then `y` is primitive.  So the hypothesis `hprim` of `exists_zbasis_cons` is not only
sufficient but necessary: the target lemma is an exact characterisation, and no hypothesis is
missing from it. -/
theorem hprim_of_basis (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ L) {i₀ : ι} {y : E}
    (hby : (b i₀ : E) = y) :
    ∀ z ∈ L, ∀ c : ℝ, z = c • y → ∃ m : ℤ, c = m := by
  intro z hz c hc
  have hz' : ((⟨z, hz⟩ : L) : E) = c • ((b i₀ : L) : E) := by
    show z = c • ((b i₀ : L) : E)
    rw [hc, hby]
  exact exists_int_of_eq_smul_of_basis L b i₀ ⟨z, hz⟩ hz'

/-- The converse in the shape of the target lemma's hypotheses, with the first index:
primitivity is implied by the conclusion. -/
theorem hprim_of_exists_zbasis_cons [NeZero (finrank ℝ E)] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {y : E}
    (h : ∃ b : Basis (Fin (finrank ℝ E)) ℤ L, (b 0 : E) = y) :
    ∀ z ∈ L, ∀ c : ℝ, z = c • y → ∃ m : ℤ, c = m := by
  obtain ⟨b, hb⟩ := h
  exact hprim_of_basis L b hb


/-! ## The target statement with no extra hypothesis

`CountingOMinimal.exists_zbasis_cons` (Section2/Primitive.lean) carries an extra
`[NeZero (finrank ℝ E)]` instance binder, which is forced only by the *notation* `b 0`.  Below, the
index is written out as `⟨0, finrank_pos_of_mem_of_ne_zero L hy hy0⟩`, which is that same `0`, and
the instance binder disappears.  The statement then has exactly the binders and hypotheses of the
text given for `exists_zbasis_cons`, and no others. -/

/-- **The extension lemma, exactly as stated, with no extra hypothesis.** -/
theorem exists_zbasis_cons_noNeZero (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {y : E} (hy : y ∈ L) (hy0 : y ≠ 0)
    (hprim : ∀ z ∈ L, ∀ c : ℝ, z = c • y → ∃ m : ℤ, c = m) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℤ L,
      (b ⟨0, finrank_pos_of_mem_of_ne_zero L hy hy0⟩ : E) = y := by
  haveI : NeZero (finrank ℝ E) := neZero_finrank_of_mem_of_ne_zero L hy hy0
  obtain ⟨b, hb⟩ := exists_zbasis_cons (E := E) L hy hy0 hprim
  have h0 : (⟨0, finrank_pos_of_mem_of_ne_zero L hy hy0⟩ : Fin (finrank ℝ E)) = 0 :=
    fin_mk_zero_eq _ _
  rw [h0]
  exact ⟨b, hb⟩

/-- The same, with the first basis vector regarded as an element of `L`, still with no extra
hypothesis. -/
theorem exists_zbasis_cons_subtype_noNeZero (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {y : E} (hy : y ∈ L) (hy0 : y ≠ 0)
    (hprim : ∀ z ∈ L, ∀ c : ℝ, z = c • y → ∃ m : ℤ, c = m) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℤ L,
      b ⟨0, finrank_pos_of_mem_of_ne_zero L hy hy0⟩ = ⟨y, hy⟩ := by
  obtain ⟨b, hb⟩ := exists_zbasis_cons_noNeZero L hy hy0 hprim
  exact ⟨b, Subtype.ext hb⟩

#print axioms CountingOMinimal.exists_zbasis_cons
#print axioms CountingOMinimal.exists_zbasis_cons'
#print axioms CountingOMinimal.exists_zbasis_cons_noNeZero
#print axioms CountingOMinimal.exists_zbasis_cons_subtype_noNeZero


/-! ## `hprim` is not vacuous: every shortest vector satisfies it

This is the side of the audit that says the hypothesis of the target lemma is *satisfied* where the
project needs it.  In Minkowski's second theorem the vector `y` is a shortest non-zero vector of
`L`, not one known in advance to be primitive; `hprim_of_forall_norm_le` below derives `hprim` from
minimality (round `c` to the nearest integer), so the extension lemma applies to it. -/

/-- **A shortest vector is primitive**, in the exact shape of the hypothesis `hprim` of
`exists_zbasis_cons`: if `y ∈ L` has minimal norm among the non-zero vectors of `L`, then every
real multiple of `y` that lies in `L` is an integer multiple. -/
theorem hprim_of_forall_norm_le (L : Submodule ℤ E) {y : E} (hy : y ∈ L) (hy0 : y ≠ 0)
    (hmin : ∀ v ∈ L, v ≠ 0 → ‖y‖ ≤ ‖v‖) :
    ∀ z ∈ L, ∀ c : ℝ, z = c • y → ∃ m : ℤ, c = m := by
  intro z hz c hc
  -- the nearest integer to `c`
  obtain ⟨m, hm⟩ : ∃ m : ℤ, |c - (m : ℝ)| ≤ 1 / 2 := by
    refine ⟨⌊c + 1 / 2⌋, ?_⟩
    have h1 := Int.floor_le (c + 1 / 2)
    have h2 := Int.lt_floor_add_one (c + 1 / 2)
    rw [abs_le]
    constructor <;> push_cast <;> linarith
  have hmem : z - (m : ℝ) • y ∈ L := by
    refine L.sub_mem hz ?_
    rw [Int.cast_smul_eq_zsmul]
    exact L.smul_mem m hy
  have hdiff : z - (m : ℝ) • y = (c - (m : ℝ)) • y := by rw [hc, sub_smul]
  have hle : ‖z - (m : ℝ) • y‖ ≤ ‖y‖ / 2 := by
    rw [hdiff, norm_smul, Real.norm_eq_abs]
    have hy' : (0 : ℝ) ≤ ‖y‖ := norm_nonneg y
    calc |c - (m : ℝ)| * ‖y‖ ≤ (1 / 2) * ‖y‖ := mul_le_mul_of_nonneg_right hm hy'
      _ = ‖y‖ / 2 := by ring
  rcases eq_or_ne (z - (m : ℝ) • y) 0 with hzero | hne
  · refine ⟨m, ?_⟩
    rw [hdiff, smul_eq_zero] at hzero
    rcases hzero with h | h
    · linarith
    · exact absurd h hy0
  · have hmin' := hmin _ hmem hne
    have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    linarith

/-- **Every shortest vector of a `ℤ`-lattice extends to a `ℤ`-basis** — the target lemma with its
primitivity hypothesis discharged from minimality.  This is the form in which Minkowski's second
theorem consumes the extension lemma. -/
theorem exists_zbasis_cons_of_forall_norm_le (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {y : E} (hy : y ∈ L) (hy0 : y ≠ 0)
    (hmin : ∀ v ∈ L, v ≠ 0 → ‖y‖ ≤ ‖v‖) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℤ L,
      (b ⟨0, finrank_pos_of_mem_of_ne_zero L hy hy0⟩ : E) = y :=
  exists_zbasis_cons_noNeZero L hy hy0 (hprim_of_forall_norm_le L hy hy0 hmin)

#print axioms CountingOMinimal.hprim_of_forall_norm_le
#print axioms CountingOMinimal.exists_zbasis_cons_of_forall_norm_le


/-! ## The hypothesis `hprim` in the two languages used in the project -/

/-- The hypothesis `hprim` of the target lemma is exactly the saturation statement
`L ⊓ ℝ∙y ⊆ ℤ∙y` ("`L ∩ ℝy = ℤy`") that the blueprint and `Section2/CovolumePartial.lean` use for
primitivity.  So a proof may pass from one to the other in either direction. -/
theorem hprim_iff (L : Submodule ℤ E) {y : E} (hy : y ∈ L) (hy0 : y ≠ 0) :
    (∀ z ∈ L, ∀ c : ℝ, z = c • y → ∃ m : ℤ, c = m) ↔
      ∀ z : E, z ∈ L → z ∈ Submodule.span ℝ ({y} : Set E) →
        z ∈ Submodule.span ℤ ({y} : Set E) := by
  constructor
  · intro h z hzL hzR
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hzR
    obtain ⟨m, hm⟩ := h z hzL c hc.symm
    exact Submodule.mem_span_singleton.mpr ⟨m, by
      rw [← Int.cast_smul_eq_zsmul ℝ m y, ← hm]
      exact hc⟩
  · intro h z hz c hc
    have hzR : z ∈ Submodule.span ℝ ({y} : Set E) :=
      Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩
    obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.mp (h z hz hzR)
    refine ⟨m, ?_⟩
    have hzero : (c - (m : ℝ)) • y = 0 := by
      rw [sub_smul, Int.cast_smul_eq_zsmul, hm, ← hc]
      abel
    rcases smul_eq_zero.mp hzero with h' | h'
    · linarith
    · exact absurd h' hy0

#print axioms CountingOMinimal.hprim_iff

/-! ## Axiom audit -/

#print axioms CountingOMinimal.finrank_pos_of_mem_of_ne_zero
#print axioms CountingOMinimal.neZero_finrank_of_mem_of_ne_zero
#print axioms CountingOMinimal.fin_mk_zero_eq
#print axioms CountingOMinimal.exists_zbasis_cons_iff
#print axioms CountingOMinimal.basis_coe_eq_iff
#print axioms CountingOMinimal.exists_int_of_eq_smul_of_basis
#print axioms CountingOMinimal.hprim_of_basis
#print axioms CountingOMinimal.hprim_of_exists_zbasis_cons

end

end CountingOMinimal
