/-
Copyright: TBD (the repository has no licence or copyright holder yet).

# Cassels' Lemma 8: a lattice basis with `|v_i| ≤ (i+1) λ_{i+1}`

Proved here, with no `sorry`, no `axiom` and no `native_decide` (and `#print axioms` reporting only
`[propext, Classical.choice, Quot.sound]`):

* `CountingOMinimal.Cassels.exists_cassels_basis` — **the exact statement** that
  `Statement/Section2.lean` leaves as a `sorry`:

  ```
  ∀ (Λ : Lattice n), ∃ b : Basis (Fin n) ℝ (Space n),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) ∧
      ∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i
  ```

  so `Statement/Section2.lean` can be closed by
  `theorem exists_cassels_basis {n : ℕ} (Λ : Lattice n) : … := Cassels.exists_cassels_basis Λ`.

* `CountingOMinimal.Cassels.exists_cassels_basis_relaxed` — the same with the relaxed constant
  `Ccoef i = 1 + (1/2) ∑_{l<i} Ccoef l` (`Ccoef : ℕ → ℝ` is a `def` below).

* The abstract form, for a discrete `ℤ`-submodule `L` of a finite dimensional real inner product
  space `E` spanning `E`: `exists_zbasis_sharp` (`|bs i| ≤ (i+1) λ_{i+1}`) and
  `exists_zbasis_norm_le` (the relaxed constant).

## The argument

The basis is the *saturated greedy basis*: given the prefix `b 0 … b (i-1)` with `V i = span_ℝ`
and `Z i = ℤ-span`, take `b i` to be the vector of least norm among those lattice vectors whose
distance to `V i` is minimal.  Because that distance is minimal over all classes of
`L / (L ∩ V i)`, the class of `b i` is a shortest vector of that quotient lattice, hence
*primitive*, which yields the saturation `L ∩ (V i + ℝ b i) = Z i + ℤ b i` — this is what makes
the greedy family a `ℤ`-basis (`saturation`, `exists_zbasis_sharp`).  Note that taking merely a
shortest vector outside `V i` gives no proof of saturation.

Length bounds: `d i = dist(b i, V i) = inf {dist(x, V i) : x ∈ L, x ∉ V i} ≤ λ_{i+1}`
(`dInf_le_sMinA`), and Babai's nearest-plane argument gives, for every `p ∈ V i`, a point of `Z i`
within `(1/2) ∑_{j<i} d j` (`exists_close_sharp`); hence
`|b i| ≤ d i + (1/2) ∑_{j<i} d j ≤ (1 + i/2) λ_{i+1} ≤ (i+1) λ_{i+1}` (`norm_le_sharp`).
Replacing `d j` by `|b j|` in the covering step gives the relaxed recursive constant (`Ccoef`).

No Minkowski second theorem, no convex body theorem, no Blichfeldt: only the nearest point in a
subspace, discreteness (finiteness of lattice points in bounded sets) and the definitions.

## Layout

`dst` (distance to a subspace) and its API; `dInf` and `exists_next` (the minimisation producing the
next vector); the prefix `pref`, `Vp`, `Zp`, `ds` and the covering lemmas; `exists_seq`,
`linear_independent` and `saturation` (the greedy family is a `ℤ`-basis); `dInf_le_sMinA`,
`norm_le_sharp`, `norm_le_Ccoef` and the abstract basis theorems; then the transport
`eucLE : Space n ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)` (`‖eucLE x‖ = eucNorm x`), which identifies
`sMinA` with `Lattice.successiveMin`, and the final `exists_cassels_basis`.
-/
import Mathlib
import CountingOMinimal.Statement.Basic
import CountingOMinimal.Section2.Foundation

open Module Submodule

set_option linter.unusedSectionVars false

namespace CountingOMinimal

noncomputable section

namespace Cassels

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Distance to a subspace (from chunk 1) -/

def dst (V : Submodule ℝ E) (x : E) : ℝ := Metric.infDist x (V : Set E)

theorem dst_nonneg (V : Submodule ℝ E) (x : E) : 0 ≤ dst V x :=
  Metric.infDist_nonneg

theorem dst_le (V : Submodule ℝ E) (x : E) (v : V) : dst V x ≤ ‖x - (v : E)‖ := by
  have h := Metric.infDist_le_dist_of_mem (x := x) (s := (V : Set E)) v.2
  rwa [dist_eq_norm] at h

theorem le_dst (V : Submodule ℝ E) (x : E) {c : ℝ} (h : ∀ v : V, c ≤ ‖x - (v : E)‖) :
    c ≤ dst V x := by
  refine (Metric.le_infDist ⟨0, V.zero_mem⟩).mpr ?_
  intro y hy
  rw [dist_eq_norm]
  exact h ⟨y, hy⟩

theorem exists_dst_eq (V : Submodule ℝ E) (x : E) :
    ∃ v ∈ V, ‖x - v‖ = dst V x := by
  have hc : IsComplete (V : Set E) := Submodule.isComplete_of_finiteDimensional V
  obtain ⟨v, hv, hveq⟩ := Submodule.exists_norm_eq_iInf_of_complete_subspace V hc x
  refine ⟨v, hv, ?_⟩
  rw [hveq, dst, Metric.infDist_eq_iInf]
  simp only [dist_eq_norm]

theorem dst_zero_of_mem (V : Submodule ℝ E) {x : E} (hx : x ∈ V) : dst V x = 0 := by
  refine le_antisymm ?_ (dst_nonneg V x)
  have h := dst_le V x ⟨x, hx⟩
  rwa [sub_self, norm_zero] at h

theorem dst_pos (V : Submodule ℝ E) {x : E} (hx : x ∉ V) : 0 < dst V x := by
  obtain ⟨v, hv, hveq⟩ := exists_dst_eq V x
  rcases lt_or_eq_of_le (dst_nonneg V x) with h | h
  · exact h
  · exfalso
    apply hx
    have h1 : ‖x - v‖ = 0 := by rw [hveq, h]
    have h0 : x - v = 0 := norm_eq_zero.mp h1
    exact sub_eq_zero.mp h0 ▸ hv

theorem dst_add_mem (V : Submodule ℝ E) {w : E} (hw : w ∈ V) (y : E) :
    dst V (y + w) = dst V y := by
  refine le_antisymm ?_ ?_
  · refine le_dst V y fun v => ?_
    have h := dst_le V (y + w) ⟨(v : E) + w, V.add_mem v.2 hw⟩
    simp only at h
    rwa [show y + w - ((v : E) + w) = y - v by abel] at h
  · refine le_dst V (y + w) fun v => ?_
    have h := dst_le V y ⟨(v : E) - w, V.sub_mem v.2 hw⟩
    simp only at h
    rwa [show y - ((v : E) - w) = y + w - v by abel] at h

theorem dst_sub_mem (V : Submodule ℝ E) {w : E} (hw : w ∈ V) (y : E) :
    dst V (y - w) = dst V y := by
  have h := dst_add_mem V (w := -w) (V.neg_mem hw) y
  simpa [sub_eq_add_neg] using h

theorem dst_smul (V : Submodule ℝ E) {t : ℝ} (ht : t ≠ 0) (b : E) :
    dst V (t • b) = |t| * dst V b := by
  have htpos : 0 < |t| := abs_pos.mpr ht
  refine le_antisymm ?_ ?_
  · have hdiv : dst V (t • b) / |t| ≤ dst V b := by
      refine le_dst V b fun w => ?_
      have h := dst_le V (t • b) ⟨t • w, V.smul_mem t w.2⟩
      have hEq : t • b - (t • w : E) = t • (b - (w : E)) := (smul_sub t b (w : E)).symm
      rw [hEq, norm_smul, Real.norm_eq_abs] at h
      exact (div_le_iff₀ htpos).mpr (by rw [mul_comm]; exact h)
    have h2 : dst V (t • b) ≤ dst V b * |t| := (div_le_iff₀ htpos).mp hdiv
    simpa [mul_comm] using h2
  · refine le_dst V (t • b) fun v => ?_
    have h := dst_le V b ⟨t⁻¹ • (v : E), V.smul_mem t⁻¹ v.2⟩
    have hEq : t • b - (v : E) = t • (b - t⁻¹ • (v : E)) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ ht, one_smul]
    rw [hEq, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h (le_of_lt htpos)

/-- An integer within `1/2` of a real number. -/
theorem exists_int_abs_sub_le_half (c : ℝ) : ∃ m : ℤ, |c - (m : ℝ)| ≤ 1 / 2 := by
  refine ⟨⌊c + 1 / 2⌋, ?_⟩
  have h1 : ((⌊c + 1 / 2⌋ : ℤ) : ℝ) ≤ c + 1 / 2 := Int.floor_le _
  have h2 : c + 1 / 2 < ((⌊c + 1 / 2⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  rw [abs_le]
  constructor <;> linarith

/-! ## Finiteness of a lattice in a bounded set -/

theorem isClosed_coe (L : Submodule ℤ E) [DiscreteTopology L] : IsClosed (L : Set E) := by
  have h : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
  exact AddSubgroup.isClosed_of_discreteTopology (U := L.toAddSubgroup)

theorem finite_inter_of_bounded (L : Submodule ℤ E) [DiscreteTopology L] {s : Set E}
    (hs : Bornology.IsBounded s) : Set.Finite (s ∩ (L : Set E)) := by
  have h := Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete hs
    (isClosed_coe L)
  simpa [Set.inter_comm] using h

theorem exists_min_norm (L : Submodule ℤ E) [DiscreteTopology L] {S : Set E}
    (hbd : Bornology.IsBounded S) (hne : (S ∩ (L : Set E)).Nonempty) :
    ∃ b, b ∈ S ∩ (L : Set E) ∧ ∀ x ∈ S ∩ (L : Set E), ‖b‖ ≤ ‖x‖ := by
  have hfin : Set.Finite (S ∩ (L : Set E)) := finite_inter_of_bounded L hbd
  have hne' : hfin.toFinset.Nonempty := by
    rw [Set.Finite.toFinset_nonempty]
    exact hne
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image hfin.toFinset (fun x => ‖x‖) hne'
  refine ⟨b, by simpa using hb, fun x hx => ?_⟩
  exact hmin x (by simpa using hx)

/-! ## The step: a lattice vector at minimal distance from `V`, of minimal norm -/

section Step
variable (L : Submodule ℤ E) [DiscreteTopology L]

/-- The infimum of the distances from `V` of the lattice vectors outside `V`. -/
def dInf (V : Submodule ℝ E) : ℝ := sInf {r : ℝ | ∃ x ∈ (L : Set E), x ∉ V ∧ dst V x = r}

theorem dInf_le {V : Submodule ℝ E} {x : E} (hx : x ∈ (L : Set E)) (hxV : x ∉ V) :
    dInf L V ≤ dst V x := by
  refine csInf_le ?_ ⟨x, hx, hxV, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨y, -, -, rfl⟩
  exact dst_nonneg V y

/-- Distance reduction: given a covering radius `R` of `V` by `Z`, any lattice vector outside `V`
has another one of the same distance to `V` but of norm at most `dist + R`. -/
theorem exists_reduced {V : Submodule ℝ E} {Z : Submodule ℤ E} (hZL : Z ≤ L)
    (hZV : ∀ z ∈ Z, (z : E) ∈ V) {R : ℝ}
    (hcover : ∀ p ∈ V, ∃ z ∈ Z, ‖p - (z : E)‖ ≤ R) {x : E} (hx : x ∈ (L : Set E))
    (hxV : x ∉ V) :
    ∃ y ∈ (L : Set E), y ∉ V ∧ dst V y = dst V x ∧ ‖y‖ ≤ dst V x + R := by
  obtain ⟨p, hpV, hp⟩ := exists_dst_eq V x
  obtain ⟨z, hzZ, hzR⟩ := hcover p hpV
  refine ⟨x - z, L.sub_mem hx (hZL hzZ), ?_, dst_sub_mem V (hZV z hzZ) x, ?_⟩
  · intro hcon
    have h1 : dst V (x - z) = dst V x := dst_sub_mem V (hZV z hzZ) x
    rw [dst_zero_of_mem V hcon] at h1
    have h2 := dst_pos V hxV
    linarith
  · have hsplit : x - z = (x - p) + (p - z) := by abel
    calc ‖x - z‖ = ‖(x - p) + (p - z)‖ := by rw [hsplit]
      _ ≤ ‖x - p‖ + ‖p - z‖ := norm_add_le _ _
      _ ≤ dst V x + R := by rw [hp]; exact add_le_add le_rfl hzR

end Step

/-! ## The minimisation that produces the next basis vector -/

section Step2
variable (L : Submodule ℤ E) [DiscreteTopology L]

theorem exists_next {V : Submodule ℝ E} {Z : Submodule ℤ E} (hZL : Z ≤ L)
    (hZV : ∀ z ∈ Z, (z : E) ∈ V) {R : ℝ}
    (hcover : ∀ p ∈ V, ∃ z ∈ Z, ‖p - (z : E)‖ ≤ R)
    (hx : ∃ x, x ∈ (L : Set E) ∧ x ∉ V) :
    ∃ b, b ∈ (L : Set E) ∧ b ∉ V ∧ dst V b = dInf L V ∧
      ‖b‖ ≤ dInf L V + max R 0 ∧
      (∀ x, x ∈ (L : Set E) → x ∉ V → dst V x = dInf L V → ‖b‖ ≤ ‖x‖) := by
  classical
  obtain ⟨x₀, hx₀L, hx₀V⟩ := hx
  set R' : ℝ := max R 0 with hR'def
  have hRR' : R ≤ R' := le_max_left R 0
  set D₀ : ℝ := dst V x₀ with hD₀def
  obtain ⟨y₀, hy₀L, hy₀V, hy₀d, hy₀n⟩ := exists_reduced L hZL hZV hcover hx₀L hx₀V
  have hy₀d' : dst V y₀ = D₀ := by rw [hy₀d, hD₀def]
  have hy₀b : ‖y₀‖ ≤ D₀ + R' := by
    rw [hD₀def]
    exact le_trans hy₀n (add_le_add le_rfl hRR')
  -- the bounded set in which a minimiser lies
  set S : Set E := {x | x ∈ (L : Set E) ∧ x ∉ V ∧ dst V x ≤ D₀ ∧ ‖x‖ ≤ D₀ + R'} with hSdef
  have hy₀S : y₀ ∈ S := by
    rw [hSdef]
    exact ⟨hy₀L, hy₀V, by rw [hy₀d'], hy₀b⟩
  have hSb : Bornology.IsBounded S := by
    refine (isBounded_iff_forall_norm_le).mpr ⟨D₀ + R', ?_⟩
    rintro x hx
    rw [hSdef] at hx
    exact hx.2.2.2
  have hSfin : Set.Finite (S ∩ (L : Set E)) := finite_inter_of_bounded L hSb
  -- an element of `S ∩ L` minimising the distance to `V`
  obtain ⟨b₀, hb₀mem, hb₀min⟩ :=
    Finset.exists_min_image hSfin.toFinset (fun x => dst V x) (by
      rw [Set.Finite.toFinset_nonempty]; exact ⟨y₀, ⟨hy₀S, hy₀L⟩⟩)
  have hb₀S : b₀ ∈ S := by
    have := hb₀mem
    rw [Set.Finite.mem_toFinset] at this
    exact this.1
  -- among those, one of minimal norm
  set T : Set E := {x | x ∈ S ∧ dst V x = dst V b₀} with hTdef
  have hTb : Bornology.IsBounded T := hSb.subset (fun x hx => (hTdef ▸ hx).1)
  obtain ⟨b, hbTmem, hbmin⟩ :=
    exists_min_norm L hTb ⟨b₀, ⟨by
      rw [hTdef]; exact ⟨hb₀S, rfl⟩, by
      rw [hSdef] at hb₀S; exact hb₀S.1⟩⟩
  have hbT : b ∈ T := hbTmem.1
  have hbS : b ∈ S := (hTdef ▸ hbT).1
  have hbmemL : b ∈ (L : Set E) := by rw [hSdef] at hbS; exact hbS.1
  have hbV : b ∉ V := by rw [hSdef] at hbS; exact hbS.2.1
  have hble : dst V b ≤ D₀ := by rw [hSdef] at hbS; exact hbS.2.2.1
  have hbnorm : ‖b‖ ≤ D₀ + R' := by rw [hSdef] at hbS; exact hbS.2.2.2
  have hbd : dst V b = dst V b₀ := (hTdef ▸ hbT).2
  -- `dst V b` is the infimum `dInf L V`
  have hD : dst V b = dInf L V := by
    refine le_antisymm ?_ (dInf_le L hbmemL hbV)
    refine le_csInf ⟨dst V x₀, x₀, hx₀L, hx₀V, rfl⟩ ?_
    rintro _ ⟨x, hxL, hxV, rfl⟩
    rcases le_or_gt (dst V x) D₀ with hle | hlt
    · obtain ⟨y, hyL, hyV, hyd, hyn⟩ := exists_reduced L hZL hZV hcover hxL hxV
      have hyb : ‖y‖ ≤ D₀ + R' := by
        have h1 : ‖y‖ ≤ dst V x + R' := le_trans hyn (add_le_add le_rfl hRR')
        linarith
      have hyS : y ∈ S := by
        rw [hSdef]
        exact ⟨hyL, hyV, by rw [hyd, hD₀def]; exact hle, hyb⟩
      have h1 : dst V b₀ ≤ dst V y := hb₀min y (by
        rw [Set.Finite.mem_toFinset]; exact ⟨hyS, hyL⟩)
      rw [hbd]
      rwa [hyd] at h1
    · exact le_trans hble (le_of_lt hlt)
  have hDle : dInf L V ≤ D₀ := by rw [hD₀def]; exact dInf_le L hx₀L hx₀V
  refine ⟨b, hbmemL, hbV, hD, ?_, ?_⟩
  · -- the norm bound
    obtain ⟨y, hyL, hyV, hyd, hyn⟩ := exists_reduced L hZL hZV hcover hbmemL hbV
    have hyn' : ‖y‖ ≤ dInf L V + R' := by
      have h1 : ‖y‖ ≤ dst V b + R' := le_trans hyn (add_le_add le_rfl hRR')
      rw [hD] at h1
      exact h1
    have hyS : y ∈ S := by
      rw [hSdef]
      refine ⟨hyL, hyV, ?_, ?_⟩
      · rw [hyd, hD]; exact hDle
      · linarith [hDle]
    have h1 : ‖b‖ ≤ ‖y‖ := hbmin y ⟨by rw [hTdef]; exact ⟨hyS, by rw [hyd, hbd]⟩, hyL⟩
    linarith
  · intro x hxL hxV hxd
    rcases le_or_gt ‖x‖ (D₀ + R') with hcase | hcase
    · have hxS : x ∈ S := by
        rw [hSdef]
        exact ⟨hxL, hxV, by rw [hxd]; exact hDle, hcase⟩
      refine hbmin x (by
        exact ⟨by rw [hTdef]; exact ⟨hxS, hxd.trans (hD.symm.trans hbd)⟩, hxL⟩)
    · exact le_trans hbnorm (le_of_lt hcase)

end Step2

/-! ## The prefix machinery and the defining set of the successive minima -/

section Build
variable (L : Submodule ℤ E) [DiscreteTopology L]

/-- The prefix of length `i` of a sequence. -/
def pref (b : ℕ → E) (i : ℕ) : Fin i → E := fun j => b j.val

/-- The `ℝ`-span of the prefix of length `i`. -/
def Vp (b : ℕ → E) (i : ℕ) : Submodule ℝ E := Submodule.span ℝ (Set.range (pref b i))

/-- The `ℤ`-span of the prefix of length `i`. -/
def Zp (b : ℕ → E) (i : ℕ) : Submodule ℤ E := Submodule.span ℤ (Set.range (pref b i))

/-- The distance of `b j` from the span of its predecessors. -/
def ds (b : ℕ → E) (j : ℕ) : ℝ := dst (Vp b j) (b j)

theorem pref_update_le {b : ℕ → E} {k : ℕ} (v : E) {j : ℕ} (hj : j ≤ k) :
    pref (Function.update b k v) j = pref b j := by
  funext i
  simp only [pref]
  by_cases h : (i : ℕ) = k
  · exfalso; omega
  · simp [Function.update, h]

theorem Vp_update_le {b : ℕ → E} {k : ℕ} (v : E) {j : ℕ} (hj : j ≤ k) :
    Vp (Function.update b k v) j = Vp b j := by
  rw [Vp, Vp, pref_update_le v hj]

theorem Zp_update_le {b : ℕ → E} {k : ℕ} (v : E) {j : ℕ} (hj : j ≤ k) :
    Zp (Function.update b k v) j = Zp b j := by
  rw [Zp, Zp, pref_update_le v hj]

theorem Zp_le_Vp (b : ℕ → E) (i : ℕ) : (Zp b i : Set E) ⊆ (Vp b i : Set E) := by
  have h : Zp b i ≤ (Vp b i).restrictScalars ℤ := by
    rw [Zp, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨j, rfl⟩
  exact h

/-- The defining set of the `k`-th successive minimum, abstractly. -/
def sMinSetA (k : ℕ) : Set ℝ :=
  {lam : ℝ | ∃ v : Fin k → E, (∀ j, v j ∈ (L : Set E)) ∧ LinearIndependent ℝ v ∧
    ∀ j, ‖v j‖ ≤ lam}

/-- The `k`-th successive minimum, abstractly. -/
def sMinA (k : ℕ) : ℝ := sInf (sMinSetA L k)

theorem sMinSetA_mono {k l : ℕ} (hkl : l ≤ k) : sMinSetA L k ⊆ sMinSetA L l := by
  rintro lam ⟨v, hv, hli, hb⟩
  exact ⟨fun j => v ⟨j.val, lt_of_lt_of_le j.isLt hkl⟩, fun j => hv _, hli.comp _ (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)), fun j => hb _⟩

theorem sMinA_nonneg {k : ℕ} (hk : 0 < k) : 0 ≤ sMinA L k := by
  refine Real.sInf_nonneg ?_
  rintro lam ⟨v, hv, hli, hb⟩
  exact (norm_nonneg _).trans (hb ⟨0, hk⟩)

/-- The covering lemma: a point of the span of the prefix is within half the sum of the lengths
of the prefix vectors from the `ℤ`-span. -/
theorem exists_close (b : ℕ → E) (i : ℕ) {p : E} (hp : p ∈ Vp b i) :
    ∃ z ∈ Zp b i, ‖p - (z : E)‖ ≤ (1 / 2) * ∑ j : Fin i, ‖pref b i j‖ := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hp
  choose m hm using fun j : Fin i => exists_int_abs_sub_le_half (c j)
  have hmem : ∀ j : Fin i, pref b i j ∈ Zp b i := fun j => Submodule.subset_span ⟨j, rfl⟩
  set z : Zp b i := ∑ j : Fin i, (m j) • (⟨pref b i j, hmem j⟩ : Zp b i) with hz
  refine ⟨z, z.2, ?_⟩
  · have hcoe : (z : E) = ∑ j : Fin i, ((m j : ℤ) : ℝ) • pref b i j := by
      rw [hz, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Submodule.coe_smul, Int.cast_smul_eq_zsmul]
    rw [hcoe, ← hc, ← Finset.sum_sub_distrib]
    have hstep : ∀ j : Fin i, c j • pref b i j - ((m j : ℤ) : ℝ) • pref b i j
        = (c j - ((m j : ℤ) : ℝ)) • pref b i j := fun j => by rw [sub_smul]
    simp only [hstep]
    calc ‖∑ j : Fin i, (c j - ((m j : ℤ) : ℝ)) • pref b i j‖
        ≤ ∑ j : Fin i, ‖(c j - ((m j : ℤ) : ℝ)) • pref b i j‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin i, (1 / 2) * ‖pref b i j‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hm j) (norm_nonneg _)
      _ = (1 / 2) * ∑ j : Fin i, ‖pref b i j‖ := (Finset.mul_sum _ _ _).symm


/-- The defining property of the `i`-th vector of the greedy construction. -/
def NextProp (b : ℕ → E) (i : ℕ) (v : E) : Prop :=
  v ∈ (L : Set E) ∧ v ∉ Vp b i ∧ dst (Vp b i) v = dInf L (Vp b i) ∧
    ‖v‖ ≤ dInf L (Vp b i) + (1 / 2) * ∑ j : Fin i, ds b j.val ∧
    (∀ x, x ∈ (L : Set E) → x ∉ Vp b i → dst (Vp b i) x = dInf L (Vp b i) → ‖v‖ ≤ ‖x‖)

end Build

/-! ## The greedy sequence and its invariants -/

section Build2
variable (L : Submodule ℤ E) [DiscreteTopology L]

/-- Splitting off the last vector of the prefix. -/
theorem range_pref_succ (b : ℕ → E) (i : ℕ) :
    Set.range (pref b (i + 1)) = Set.range (pref b i) ∪ {b i} := by
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    induction j using Fin.lastCases with
    | last => exact Or.inr (by simp [pref])
    | cast j => exact Or.inl ⟨j, by simp [pref]⟩
  · rintro (⟨j, rfl⟩ | rfl)
    · exact ⟨j.castSucc, by simp [pref]⟩
    · exact ⟨Fin.last i, by simp [pref]⟩

theorem Vp_succ (b : ℕ → E) (i : ℕ) :
    Vp b (i + 1) = Vp b i ⊔ Submodule.span ℝ {b i} := by
  rw [Vp, range_pref_succ, Set.union_singleton, Submodule.span_insert, Vp, sup_comm]

end Build2

section Build3
variable (L : Submodule ℤ E) [DiscreteTopology L]

theorem range_pref_zero (b : ℕ → E) : Set.range (pref b 0) = (∅ : Set E) := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨j, -⟩
  exact absurd j.isLt (by omega)

theorem Vp_zero (b : ℕ → E) : Vp b 0 = ⊥ := by
  rw [Vp, range_pref_zero, Submodule.span_empty]

theorem Zp_zero (b : ℕ → E) : Zp b 0 = ⊥ := by
  rw [Zp, range_pref_zero, Submodule.span_empty]

theorem Zp_succ (b : ℕ → E) (i : ℕ) :
    Zp b (i + 1) = Zp b i ⊔ Submodule.span ℤ {b i} := by
  rw [Zp, range_pref_succ, Set.union_singleton, Submodule.span_insert, Zp, sup_comm]

theorem mem_Zp_succ_of_mem {b : ℕ → E} {k : ℕ} {x : E} (h : x ∈ Zp b k) :
    x ∈ Zp b (k + 1) := by
  rw [Zp_succ]
  exact Submodule.mem_sup_left h

theorem smul_mem_Zp_succ {b : ℕ → E} (k : ℕ) (m : ℤ) : (m • b k : E) ∈ Zp b (k + 1) := by
  rw [Zp_succ]
  exact Submodule.mem_sup_right (Submodule.smul_mem _ m (Submodule.subset_span rfl))

theorem Zp_le_of_prefix {b : ℕ → E} {i : ℕ} (hL : ∀ j : Fin i, pref b i j ∈ (L : Set E)) :
    (Zp b i : Set E) ⊆ (L : Set E) := by
  have h : Zp b i ≤ L := by
    rw [Zp, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact hL j
  exact h


theorem ds_update_of_lt {b : ℕ → E} {N : ℕ} (v : E) {j : ℕ} (hj : j < N) :
    ds (Function.update b N v) j = ds b j := by
  unfold ds
  rw [Vp_update_le v (by omega), Function.update_of_ne (by omega) v b]

theorem pref_last_mem_Zp {b : ℕ → E} (k : ℕ) : (b k : E) ∈ Zp b (k + 1) := by
  have h := smul_mem_Zp_succ (b := b) k 1
  simpa using h

/-! ### The relaxed constant -/

/-- The partial sums of the coefficient sequence. -/
def Asum : ℕ → ℝ
  | 0 => 0
  | (i + 1) => 1 + (3 / 2) * Asum i

/-- The coefficient sequence of the relaxed length bound. -/
def Ccoef (i : ℕ) : ℝ := 1 + (1 / 2) * Asum i

theorem Asum_succ (i : ℕ) : Asum (i + 1) = Asum i + Ccoef i := by
  simp only [Asum, Ccoef]; ring

theorem sum_Ccoef (i : ℕ) : ∑ l ∈ Finset.range i, Ccoef l = Asum i := by
  induction i with
  | zero => simp [Asum]
  | succ i ih => rw [Finset.sum_range_succ, ih, Asum_succ]

theorem Ccoef_eq (i : ℕ) : Ccoef i = 1 + (1 / 2) * ∑ l ∈ Finset.range i, Ccoef l := by
  rw [sum_Ccoef]; rfl

theorem Asum_nonneg (i : ℕ) : 0 ≤ Asum i := by
  induction i with
  | zero => simp [Asum]
  | succ i ih => simp only [Asum]; linarith

theorem Ccoef_pos (i : ℕ) : 0 < Ccoef i := by
  have := Asum_nonneg i
  simp only [Ccoef]; linarith

/-! ### Saturation -/

/-- **Babai's covering bound**: a point of `Vp b i` is within `(1/2) ∑_{j<i} d_j` of the
`ℤ`-span of the prefix, where `d_j = ds b j = dist(b j, Vp b j)`. -/
theorem exists_close_sharp (b : ℕ → E) :
    ∀ i : ℕ, ∀ p ∈ Vp b i, ∃ z ∈ Zp b i, ‖p - (z : E)‖ ≤ (1 / 2) * ∑ j : Fin i, ds b j.val := by
  intro i
  induction i with
  | zero =>
    intro p hp
    have hp0 : p = 0 := by
      rw [Vp_zero] at hp
      simpa using hp
    refine ⟨0, (Zp b 0).zero_mem, ?_⟩
    simp [hp0]
  | succ i ih =>
    intro p hp
    rw [Vp_succ] at hp
    obtain ⟨w, hw, y2, hy2, hpy⟩ := Submodule.mem_sup.mp hp
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hy2
    obtain ⟨m, hm⟩ := exists_int_abs_sub_le_half t
    set q : E := w + t • b i - (m : ℝ) • b i with hq
    obtain ⟨q', hq'V, hq'd⟩ := exists_dst_eq (Vp b i) q
    obtain ⟨z', hz'Z, hz'le⟩ := ih q' hq'V
    refine ⟨(m : ℤ) • b i + z', Submodule.add_mem _ (smul_mem_Zp_succ i m) (mem_Zp_succ_of_mem hz'Z), ?_⟩
    have hqdec : q = (t - (m : ℝ)) • b i + w := by
      rw [hq, sub_smul]; abel
    have hdst : dst (Vp b i) q = |t - (m : ℝ)| * ds b i := by
      rw [hqdec, dst_add_mem (Vp b i) hw, ds]
      rcases eq_or_ne (t - (m : ℝ)) 0 with h0 | h0
      · rw [h0, zero_smul, dst_zero_of_mem (Vp b i) (Vp b i).zero_mem,
          abs_zero, zero_mul]
      · rw [dst_smul (Vp b i) h0]
    have h1 : ‖q - q'‖ ≤ (1 / 2) * ds b i := by
      rw [hq'd, hdst]
      exact mul_le_mul_of_nonneg_right hm (dst_nonneg (Vp b i) (b i))
    have h2 : ‖q' - z'‖ ≤ (1 / 2) * ∑ j : Fin i, ds b j.val := hz'le
    have hsplit : p - ((m : ℤ) • b i + z') = (q - q') + (q' - z') := by
      rw [← hpy, hq, Int.cast_smul_eq_zsmul ℝ m (b i)]
      abel
    rw [hsplit]
    calc ‖(q - q') + (q' - z')‖ ≤ ‖q - q'‖ + ‖q' - z'‖ := norm_add_le _ _
      _ ≤ (1 / 2) * ds b i + (1 / 2) * ∑ j : Fin i, ds b j.val := add_le_add h1 h2
      _ = (1 / 2) * ∑ j : Fin (i + 1), ds b j.val := by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          ring

theorem exists_nextProp {b : ℕ → E} {i : ℕ} (hi : i < finrank ℝ E)
    (hL : ∀ j : Fin i, pref b i j ∈ (L : Set E))
    (hspan : Submodule.span ℝ (L : Set E) = ⊤) :
    ∃ v, NextProp L b i v := by
  classical
  have hcard : Module.finrank ℝ ↥(Vp b i) ≤ i := by
    have h1 : Module.finrank ℝ ↥(Vp b i) ≤ (Set.range (pref b i)).ncard :=
      finrank_span_le_ncard _ (Set.finite_range _)
    have h2 : (Set.range (pref b i)).ncard ≤ i := by
      have h := Set.ncard_image_le (f := pref b i) (s := (Set.univ : Set (Fin i)))
      rw [Set.image_univ] at h
      simpa using h
    omega
  have hne_top : Vp b i ≠ ⊤ := by
    intro htop
    have h1 : Module.finrank ℝ ↥(Vp b i) = finrank ℝ E := by rw [htop]; simp
    omega
  have hx : ∃ x, x ∈ (L : Set E) ∧ x ∉ Vp b i := by
    by_contra hcon
    push Not at hcon
    apply hne_top
    have : (L : Set E) ⊆ (Vp b i : Set E) := fun x hx => hcon x hx
    have h2 : Submodule.span ℝ (L : Set E) ≤ Vp b i := Submodule.span_le.mpr this
    rw [hspan] at h2
    exact top_le_iff.mp h2
  have hZL : Zp b i ≤ L := by
    rw [Zp, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact hL j
  obtain ⟨v, hvL, hvV, hvd, hvn, hvmin⟩ := exists_next L hZL (fun z hz => Zp_le_Vp b i hz)
    (R := (1 / 2) * ∑ j : Fin i, ds b j.val) (fun p hp => exists_close_sharp b i p hp) hx
  refine ⟨v, hvL, hvV, hvd, ?_, hvmin⟩
  have hnn : (0:ℝ) ≤ (1 / 2) * ∑ j : Fin i, ds b j.val := by
    refine mul_nonneg (by norm_num) ?_
    exact Finset.sum_nonneg fun j _ => dst_nonneg (Vp b j.val) (b j.val)
  rw [max_eq_left hnn] at hvn
  exact hvn


/-- The greedy sequence exists. -/
theorem exists_seq (hspan : Submodule.span ℝ (L : Set E) = ⊤) :
    ∀ N : ℕ, N ≤ finrank ℝ E → ∃ b : ℕ → E, ∀ j < N, NextProp L b j (b j) := by
  intro N
  induction N with
  | zero => intro _; exact ⟨fun _ => 0, by omega⟩
  | succ N ih =>
    intro hN
    obtain ⟨b, hb⟩ := ih (by omega)
    obtain ⟨v, hv⟩ := exists_nextProp L (b := b) (i := N) (by omega)
      (fun j => (hb j.val j.isLt).1) hspan
    refine ⟨Function.update b N v, ?_⟩
    intro j hj
    rcases Nat.lt_or_ge j N with hlt | hge
    · have h1 : NextProp L b j (b j) := hb j hlt
      have h3 : (Function.update b N v) j = b j :=
        Function.update_of_ne (by omega) v b
      have h2 : Vp (Function.update b N v) j = Vp b j := Vp_update_le v (by omega)
      have h5 : pref (Function.update b N v) j = pref b j := pref_update_le v (by omega)
      have h6 : (∑ l : Fin j, ds (Function.update b N v) l.val) = ∑ l : Fin j, ds b l.val :=
        Finset.sum_congr rfl fun l _ => ds_update_of_lt v (by omega)
      have : NextProp L (Function.update b N v) j ((Function.update b N v) j) =
          NextProp L b j (b j) := by
        simp only [NextProp, h3, h2, h5, h6]
      rw [this]; exact h1
    · have hje : j = N := by omega
      rw [hje]
      have h3 : (Function.update b N v) N = v := Function.update_self N v b
      have h2 : Vp (Function.update b N v) N = Vp b N := Vp_update_le v le_rfl
      have h5 : pref (Function.update b N v) N = pref b N := pref_update_le v le_rfl
      have h6 : (∑ l : Fin N, ds (Function.update b N v) l.val) = ∑ l : Fin N, ds b l.val :=
        Finset.sum_congr rfl fun l _ => ds_update_of_lt v l.isLt
      have : NextProp L (Function.update b N v) N ((Function.update b N v) N) =
          NextProp L b N v := by
        simp only [NextProp, h3, h2, h5, h6]
      rw [this]; exact hv

/-- The prefix of the greedy sequence is linearly independent over `ℝ`. -/
theorem linearIndependent_pref {b : ℕ → E} (i : ℕ) (h : ∀ j < i, NextProp L b j (b j)) :
    LinearIndependent ℝ (pref b i) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hcon
  push Not at hcon
  obtain ⟨j₁, hj₁⟩ := hcon
  obtain ⟨j₀, hj₀mem, hj₀max⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun j : Fin i => g j ≠ 0)) (fun j => j.val)
    ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁⟩⟩
  have hj₀ne : g j₀ ≠ 0 := (Finset.mem_filter.mp hj₀mem).2
  -- separate the `j₀` term
  have hsplit := Finset.sum_erase_add (Finset.univ : Finset (Fin i))
    (fun t => g t • pref b i t) (Finset.mem_univ j₀)
  rw [hg] at hsplit
  have hmain : g j₀ • pref b i j₀ = -∑ t ∈ Finset.univ.erase j₀, g t • pref b i t := by
    rw [eq_neg_iff_add_eq_zero]
    rw [add_comm] at hsplit
    exact hsplit
  have hS : (∑ t ∈ Finset.univ.erase j₀, g t • pref b i t) ∈ Vp b j₀.val := by
    refine Submodule.sum_mem _ fun t ht => ?_
    by_cases hgt : g t = 0
    · simp [hgt]
    · have h1 : t.val ≤ j₀.val := hj₀max t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hgt⟩)
      have h2 : t ≠ j₀ := Finset.ne_of_mem_erase ht
      have hlt : t.val < j₀.val := by
        rcases lt_or_eq_of_le h1 with h | h
        · exact h
        · exact absurd (Fin.ext h.symm) (Ne.symm h2)
      refine Submodule.smul_mem _ _ ?_
      rw [Vp]
      exact Submodule.subset_span ⟨⟨t.val, hlt⟩, by simp [pref]⟩
  have hmem : pref b i j₀ ∈ Vp b j₀.val := by
    have h1 : g j₀ • pref b i j₀ ∈ Vp b j₀.val := by
      rw [hmain]
      exact Submodule.neg_mem _ hS
    have h2 := Submodule.smul_mem (Vp b j₀.val) (g j₀)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hj₀ne, one_smul] at h2
  exact (h j₀.val j₀.isLt).2.1 hmem


/-- Saturation: the lattice vectors in the span of the prefix are exactly its `ℤ`-span. -/
theorem saturation {b : ℕ → E} :
    ∀ i : ℕ, (∀ j < i, NextProp L b j (b j)) →
      (L : Set E) ∩ (Vp b i : Set E) = (Zp b i : Set E) := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [Vp_zero, Zp_zero]
    ext x
    simp
  | succ k ih =>
    intro h
    have hk : (L : Set E) ∩ (Vp b k : Set E) = (Zp b k : Set E) := ih (fun j hj => h j (by omega))
    have hbk := h k (by omega)
    have hbkL : b k ∈ (L : Set E) := hbk.1
    have hbkV : b k ∉ Vp b k := hbk.2.1
    have hbkd : dst (Vp b k) (b k) = dInf L (Vp b k) := hbk.2.2.1
    refine Set.Subset.antisymm ?_ ?_
    · -- lattice points in the new span are in the new ℤ-span
      rintro x ⟨hxL, hxV⟩
      rw [Vp_succ] at hxV
      obtain ⟨y₁, hy₁, y₂, hy₂, hyx⟩ := Submodule.mem_sup.mp hxV
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy₂
      obtain ⟨m, hm⟩ := exists_int_abs_sub_le_half c
      set t : ℝ := c - (m : ℝ) with ht
      have htm : |t| ≤ 1 / 2 := hm
      have hcast : ((m : ℝ) • b k : E) = (m : ℤ) • b k := Int.cast_smul_eq_zsmul ℝ m (b k)
      have hyL : x - (m : ℝ) • b k ∈ (L : Set E) := by
        have h1 : x - (m : ℝ) • b k = x - (m : ℤ) • b k := by rw [hcast]
        rw [h1]
        exact L.sub_mem hxL (L.smul_mem m hbkL)
      have hydec : x - (m : ℝ) • b k = t • b k + y₁ := by
        calc x - (m : ℝ) • b k = (y₁ + c • b k) - (m : ℝ) • b k := by rw [hyx]
          _ = t • b k + y₁ := by rw [sub_smul]; abel
      have ht0 : t = 0 := by
        by_contra htne
        have hyV : x - (m : ℝ) • b k ∉ Vp b k := by
          intro hmem
          rw [hydec] at hmem
          have h6 : t • b k ∈ Vp b k := by
            have h7 := Submodule.sub_mem (p := Vp b k) hmem hy₁
            simpa using h7
          have h8 := Submodule.smul_mem (Vp b k) t⁻¹ h6
          rw [smul_smul, inv_mul_cancel₀ htne, one_smul] at h8
          exact hbkV h8
        have hdst : dst (Vp b k) (x - (m : ℝ) • b k) = |t| * dInf L (Vp b k) := by
          rw [hydec, dst_add_mem (Vp b k) hy₁, dst_smul (Vp b k) htne, hbkd]
        have h1 : dInf L (Vp b k) ≤ dst (Vp b k) (x - (m : ℝ) • b k) := dInf_le L hyL hyV
        rw [hdst] at h1
        have hpos : 0 < dInf L (Vp b k) := by rw [← hbkd]; exact dst_pos (Vp b k) hbkV
        nlinarith
      have hxeq : x = (m : ℝ) • b k + y₁ := by
        have h2 := hydec
        rw [ht0, zero_smul, zero_add] at h2
        rw [← h2]; abel
      have hy₁Zp : y₁ ∈ Zp b k := by
        have h1 : y₁ ∈ (L : Set E) ∩ (Vp b k : Set E) := by
          refine ⟨?_, hy₁⟩
          have h2 := hydec
          rw [ht0, zero_smul, zero_add] at h2
          exact h2 ▸ hyL
        rwa [hk] at h1
      rw [hxeq, hcast]
      exact Submodule.add_mem _ (smul_mem_Zp_succ k m) (mem_Zp_succ_of_mem hy₁Zp)
    · -- the ℤ-span lies in the lattice and in the span
      have hZpL : (Zp b k : Set E) ⊆ (L : Set E) :=
        Zp_le_of_prefix (L := L) (b := b) (i := k) (fun j => (h j.val (by omega)).1)
      intro x hx
      refine ⟨?_, ?_⟩
      · rw [Zp_succ] at hx
        obtain ⟨z₁, hz₁, z₂, hz₂, hzx⟩ := Submodule.mem_sup.mp hx
        rw [← hzx]
        refine L.add_mem (hZpL hz₁) ?_
        obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.mp hz₂
        exact L.smul_mem m hbkL
      · rw [Zp_succ] at hx
        obtain ⟨z₁, hz₁, z₂, hz₂, hzx⟩ := Submodule.mem_sup.mp hx
        rw [← hzx, Vp_succ]
        refine Submodule.add_mem _ ?_ ?_
        · exact Submodule.mem_sup_left (Zp_le_Vp b k hz₁)
        · obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.mp hz₂
          have h2 : ((m : ℤ) • b k : E) = (m : ℝ) • b k := (Int.cast_smul_eq_zsmul ℝ m (b k)).symm
          rw [h2]
          exact Submodule.mem_sup_right (Submodule.smul_mem _ (m : ℝ) (Submodule.subset_span rfl))

end Build3

/-! ## The successive minima bound and the abstract Cassels theorem -/

section Build4
variable (L : Submodule ℤ E) [DiscreteTopology L]

theorem sMinSetA_bddBelow {k : ℕ} (hk : 0 < k) : BddBelow (sMinSetA L k) := by
  refine ⟨0, ?_⟩
  rintro lam ⟨v, hv, hli, hb⟩
  exact (norm_nonneg _).trans (hb ⟨0, hk⟩)

theorem sMinA_mono {l j : ℕ} (hl : 0 < l) (h : l ≤ j) (hne' : (sMinSetA L j).Nonempty) :
    sMinA L l ≤ sMinA L j := by
  refine le_csInf hne' ?_
  intro b hb
  exact csInf_le (sMinSetA_bddBelow L hl) (sMinSetA_mono L (k := j) (l := l) h hb)

/-- The `j`-th greedy distance is at most the `(j+1)`-st successive minimum. -/
theorem dInf_le_sMinA {b : ℕ → E} {j : ℕ} (hne : (sMinSetA L (j + 1)).Nonempty) :
    dInf L (Vp b j) ≤ sMinA L (j + 1) := by
  have hcard : Module.finrank ℝ ↥(Vp b j) ≤ j := by
    have h1 : Module.finrank ℝ ↥(Vp b j) ≤ (Set.range (pref b j)).ncard :=
      finrank_span_le_ncard _ (Set.finite_range _)
    have h2 : (Set.range (pref b j)).ncard ≤ j := by
      have h := Set.ncard_image_le (f := pref b j) (s := (Set.univ : Set (Fin j)))
      rw [Set.image_univ] at h
      simpa using h
    omega
  refine le_csInf hne ?_
  rintro lam ⟨v, hvL, hvli, hvb⟩
  have hex : ∃ k : Fin (j + 1), v k ∉ Vp b j := by
    by_contra hcon
    push Not at hcon
    have h1 : Submodule.span ℝ (Set.range v) ≤ Vp b j :=
      Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hcon k)
    have h2 : Module.finrank ℝ ↥(Submodule.span ℝ (Set.range v)) = j + 1 := by
      rw [finrank_span_eq_card hvli]
      simp
    have h3 := Submodule.finrank_mono h1
    omega
  obtain ⟨k, hk⟩ := hex
  calc dInf L (Vp b j) ≤ dst (Vp b j) (v k) := dInf_le L (hvL k) hk
    _ ≤ ‖v k‖ := by
        have h := dst_le (Vp b j) (v k) ⟨0, (Vp b j).zero_mem⟩
        simpa using h
    _ ≤ lam := hvb k

/-- The length bound for the greedy sequence. -/
theorem norm_le_Ccoef {b : ℕ → E} {N : ℕ}
    (hb : ∀ j < N, NextProp L b j (b j))
    (hne : ∀ j < N, (sMinSetA L (j + 1)).Nonempty) :
    ∀ j < N, ‖b j‖ ≤ Ccoef j * sMinA L (j + 1) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have hbj := hb j hj
    have h1' : ‖b j‖ ≤ dInf L (Vp b j) + (1 / 2) * ∑ l : Fin j, ds b l.val := hbj.2.2.2.1
    have hds : (∑ l : Fin j, ds b l.val) ≤ ∑ l : Fin j, ‖pref b j l‖ := by
      refine Finset.sum_le_sum fun l _ => ?_
      have h := dst_le (Vp b l.val) (b l.val) ⟨0, (Vp b l.val).zero_mem⟩
      rw [sub_zero] at h
      exact h
    have h1 : ‖b j‖ ≤ dInf L (Vp b j) + (1 / 2) * ∑ l : Fin j, ‖pref b j l‖ := by
      refine h1'.trans (add_le_add le_rfl ?_)
      exact mul_le_mul_of_nonneg_left hds (by norm_num)
    have h2 : dInf L (Vp b j) ≤ sMinA L (j + 1) := dInf_le_sMinA L (hne j (by omega))
    have h3 : (∑ l : Fin j, ‖pref b j l‖) ≤ (∑ l : Fin j, Ccoef l.val) * sMinA L (j + 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun l _ => ?_
      have hl : ‖pref b j l‖ ≤ Ccoef l.val * sMinA L (l.val + 1) := ih l.val l.isLt (by omega)
      refine hl.trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (Ccoef_pos l.val).le
      refine sMinA_mono L (by omega) (by omega) (hne j (by omega))
    have h4 : (0:ℝ) ≤ 1 / 2 := by norm_num
    have h5 : (0:ℝ) ≤ sMinA L (j + 1) := by
      refine Real.sInf_nonneg ?_
      rintro lam ⟨v, hv, hli, hbnd⟩
      exact (norm_nonneg _).trans (hbnd ⟨0, Nat.succ_pos j⟩)
    have hsum : (∑ l : Fin j, Ccoef l.val) = ∑ l ∈ Finset.range j, Ccoef l := by
      rw [Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [dif_pos (Finset.mem_range.mp hx)]
    have h6 : 1 + (1 / 2) * ∑ l : Fin j, Ccoef l.val = Ccoef j := by
      rw [hsum, ← Ccoef_eq j]
    refine h1.trans ?_
    calc dInf L (Vp b j) + (1 / 2) * ∑ l : Fin j, ‖pref b j l‖
        ≤ sMinA L (j + 1) + (1 / 2) * ((∑ l : Fin j, Ccoef l.val) * sMinA L (j + 1)) := by
          refine add_le_add h2 ?_
          exact mul_le_mul_of_nonneg_left h3 h4
      _ = Ccoef j * sMinA L (j + 1) := by
          rw [← h6]; ring

/-- **Cassels' basis lemma** (abstract form): a lattice in a finite dimensional real inner
product space has a `ℤ`-basis whose `i`-th vector has length at most `Ccoef i · λ_{i+1}`. -/
theorem exists_zbasis_norm_le (hspan : Submodule.span ℝ (L : Set E) = ⊤)
    (hne : ∀ j < finrank ℝ E, (sMinSetA L (j + 1)).Nonempty) :
    ∃ bs : Basis (Fin (finrank ℝ E)) ℤ L,
      ∀ i : Fin (finrank ℝ E), ‖(bs i : E)‖ ≤ Ccoef i.val * sMinA L (i.val + 1) := by
  classical
  set n := finrank ℝ E with hn
  obtain ⟨b, hb⟩ := exists_seq L hspan n le_rfl
  have hli : LinearIndependent ℝ (pref b n) := linearIndependent_pref L n hb
  have hsat := saturation L n hb
  have hmem : ∀ j : Fin n, b j.val ∈ (L : Set E) := fun j => (hb j.val j.isLt).1
  -- the prefix spans everything
  have hVtop : Vp b n = ⊤ := by
    have h1 : Module.finrank ℝ ↥(Vp b n) = n := by
      rw [Vp, finrank_span_eq_card hli]
      simp
    exact Submodule.eq_top_of_finrank_eq (by rw [h1, hn])
  have hLZp : (L : Set E) = (Zp b n : Set E) := by
    have h4 := hsat
    rw [hVtop] at h4
    simpa using h4
  set v : Fin n → L := fun i => ⟨b i.val, hmem i⟩ with hv
  have hliZ : LinearIndependent ℤ v := by
    have h1 : LinearIndependent ℤ (fun i : Fin n => (b i.val : E)) := hli.restrict_scalars' ℤ
    exact LinearIndependent.of_comp (Submodule.subtype L) h1
  have hspanZ : (⊤ : Submodule ℤ L) ≤ Submodule.span ℤ (Set.range v) := by
    intro x _
    have hx : (x : E) ∈ Zp b n := by
      have h5 : (x : E) ∈ (L : Set E) := x.2
      rwa [hLZp] at h5
    have hx' : (x : E) ∈ Submodule.span ℤ (Set.range (fun i : Fin n => (v i : E))) := by
      have h6 : Set.range (fun i : Fin n => (v i : E)) = Set.range (pref b n) := by
        rw [hv]
        rfl
      rw [h6]
      exact hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx'
    refine (Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨c, ?_⟩
    refine Subtype.ext ?_
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul]
    exact hc
  refine ⟨Basis.mk hliZ hspanZ, ?_⟩
  intro i
  have h := norm_le_Ccoef L hb hne i.val i.isLt
  simpa [v] using h


/-- The sharp length bound: `|b j| ≤ (j+1) λ_{j+1}`. -/
theorem norm_le_sharp {b : ℕ → E} {N : ℕ}
    (hb : ∀ j < N, NextProp L b j (b j))
    (hne : ∀ j < N, (sMinSetA L (j + 1)).Nonempty) :
    ∀ j < N, ‖b j‖ ≤ ((j : ℝ) + 1) * sMinA L (j + 1) := by
  intro j hj
  have hbj := hb j hj
  have h1 : ‖b j‖ ≤ dInf L (Vp b j) + (1 / 2) * ∑ l : Fin j, ds b l.val := hbj.2.2.2.1
  have h2 : dInf L (Vp b j) ≤ sMinA L (j + 1) := dInf_le_sMinA L (hne j hj)
  have h3 : ∀ l : Fin j, ds b l.val ≤ sMinA L (j + 1) := by
    intro l
    have hd : ds b l.val = dInf L (Vp b l.val) := (hb l.val (by omega)).2.2.1
    rw [hd]
    exact (dInf_le_sMinA L (hne l.val (by omega))).trans
      (sMinA_mono L (by omega) (by omega) (hne j hj))
  have h4 : (∑ l : Fin j, ds b l.val) ≤ (j : ℝ) * sMinA L (j + 1) := by
    calc ∑ l : Fin j, ds b l.val ≤ ∑ _l : Fin j, sMinA L (j + 1) :=
          Finset.sum_le_sum fun l _ => h3 l
      _ = (j : ℝ) * sMinA L (j + 1) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h5 : (0 : ℝ) ≤ sMinA L (j + 1) := by
    refine Real.sInf_nonneg ?_
    rintro lam ⟨v, hv, hli, hbnd⟩
    exact (norm_nonneg _).trans (hbnd ⟨0, Nat.succ_pos j⟩)
  calc ‖b j‖ ≤ dInf L (Vp b j) + (1 / 2) * ∑ l : Fin j, ds b l.val := h1
    _ ≤ sMinA L (j + 1) + (1 / 2) * ((j : ℝ) * sMinA L (j + 1)) :=
        add_le_add h2 (mul_le_mul_of_nonneg_left h4 (by norm_num))
    _ = (1 + (j : ℝ) / 2) * sMinA L (j + 1) := by ring
    _ ≤ ((j : ℝ) + 1) * sMinA L (j + 1) := by
        refine mul_le_mul_of_nonneg_right ?_ h5
        linarith [Nat.cast_nonneg (α := ℝ) j]

/-- **Cassels' basis lemma** (abstract, sharp form): the `i`-th vector of the basis has length at
most `(i+1) · λ_{i+1}`. -/
theorem exists_zbasis_sharp (hspan : Submodule.span ℝ (L : Set E) = ⊤)
    (hne : ∀ j < finrank ℝ E, (sMinSetA L (j + 1)).Nonempty) :
    ∃ bs : Basis (Fin (finrank ℝ E)) ℤ L,
      ∀ i : Fin (finrank ℝ E), ‖(bs i : E)‖ ≤ ((i.val : ℝ) + 1) * sMinA L (i.val + 1) := by
  classical
  set n := finrank ℝ E with hn
  obtain ⟨b, hb⟩ := exists_seq L hspan n le_rfl
  have hli : LinearIndependent ℝ (pref b n) := linearIndependent_pref L n hb
  have hsat := saturation L n hb
  have hmem : ∀ j : Fin n, b j.val ∈ (L : Set E) := fun j => (hb j.val j.isLt).1
  have hVtop : Vp b n = ⊤ := by
    have h1 : Module.finrank ℝ ↥(Vp b n) = n := by
      rw [Vp, finrank_span_eq_card hli]
      simp
    exact Submodule.eq_top_of_finrank_eq (by rw [h1, hn])
  have hLZp : (L : Set E) = (Zp b n : Set E) := by
    have h4 := hsat
    rw [hVtop] at h4
    simpa using h4
  set v : Fin n → L := fun i => ⟨b i.val, hmem i⟩ with hv
  have hliZ : LinearIndependent ℤ v := by
    have h1 : LinearIndependent ℤ (fun i : Fin n => (b i.val : E)) := hli.restrict_scalars' ℤ
    exact LinearIndependent.of_comp (Submodule.subtype L) h1
  have hspanZ : (⊤ : Submodule ℤ L) ≤ Submodule.span ℤ (Set.range v) := by
    intro x _
    have hx : (x : E) ∈ Zp b n := by
      have h5 : (x : E) ∈ (L : Set E) := x.2
      rwa [hLZp] at h5
    have hx' : (x : E) ∈ Submodule.span ℤ (Set.range (fun i : Fin n => (v i : E))) := by
      have h6 : Set.range (fun i : Fin n => (v i : E)) = Set.range (pref b n) := by
        rw [hv]
        rfl
      rw [h6]
      exact hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx'
    refine (Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨c, ?_⟩
    refine Subtype.ext ?_
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul]
    exact hc
  refine ⟨Basis.mk hliZ hspanZ, ?_⟩
  intro i
  have h := norm_le_sharp L hb hne i.val i.isLt
  simpa [v] using h

end Build4


/-! ## Transport to the paper's `Space n = Fin n → ℝ` and the main theorem -/

set_option maxHeartbeats 1000000

section Transport

/-- `EuclideanSpace ℝ (Fin n)`, the Euclidean model space. -/
abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The linear isometry `ℝⁿ → EuclideanSpace ℝ (Fin n)` (the identity on coordinates). -/
def eucLE (n : ℕ) : Space n ≃ₗ[ℝ] Euc n := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm

theorem eucLE_apply (n : ℕ) (x : Space n) : eucLE n x = WithLp.toLp 2 x := rfl

theorem norm_eucLE (n : ℕ) (x : Space n) : ‖eucLE n x‖ = eucNorm x := by
  rw [eucLE_apply, EuclideanSpace.norm_eq]
  simp only [WithLp.ofLp_toLp, eucNorm, Real.norm_eq_abs, sq_abs]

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
      ((eucLE n).symm.continuous_of_finiteDimensional.comp continuous_subtype_val) hmem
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

/-- **Cassels' basis lemma**, in the relaxed form consumed by §2: every lattice `Λ ⊆ ℝⁿ` has a
basis `b` of `ℝⁿ` whose `ℤ`-span is `Λ` and whose `i`-th vector satisfies
`|b i| ≤ Ccoef i · λ_{i+1}`, with `Ccoef i = 1 + (1/2) ∑_{l<i} Ccoef l` depending only on `i`. -/
theorem exists_cassels_basis_relaxed {n : ℕ} (Λ : Lattice n) :
    ∃ b : Basis (Fin n) ℝ (Space n),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) ∧
      ∀ i : Fin n, eucNorm (b i) ≤ Ccoef i.val * Λ.successiveMin i := by
  classical
  haveI hdisc : DiscreteTopology (transL n Λ) := transL_discrete n Λ
  have hspan : Submodule.span ℝ (transL n Λ : Set (Euc n)) = ⊤ := transL_span n Λ
  haveI hZL : IsZLattice ℝ (transL n Λ) := ⟨hspan⟩
  obtain ⟨bs, hbs⟩ := exists_zbasis_norm_le (transL n Λ) hspan (hne_transL n Λ)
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
    simpa using finCongr_symm_apply_coe (finrank_euc n) i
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
        simp only [map_sum, map_smul, LinearEquiv.symm_apply_apply] at h2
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

/-- **Cassels, *An Introduction to the Geometry of Numbers*, Lemma 8 (p. 135)**: every lattice
`Λ ⊆ ℝⁿ` has a basis `b` of `ℝⁿ` whose `ℤ`-span is `Λ` and whose `i`-th vector satisfies
`|b i| ≤ (i+1) λ_{i+1}`.  This is the exact form consumed by §2 of Barroero--Widmer. -/
theorem exists_cassels_basis {n : ℕ} (Λ : Lattice n) :
    ∃ b : Basis (Fin n) ℝ (Space n),
      Λ.toSubmodule = Submodule.span ℤ (Set.range b) ∧
      ∀ i : Fin n, eucNorm (b i) ≤ ((i : ℕ) + 1) * Λ.successiveMin i := by
  classical
  haveI hdisc : DiscreteTopology (transL n Λ) := transL_discrete n Λ
  have hspan : Submodule.span ℝ (transL n Λ : Set (Euc n)) = ⊤ := transL_span n Λ
  haveI hZL : IsZLattice ℝ (transL n Λ) := ⟨hspan⟩
  obtain ⟨bs, hbs⟩ := exists_zbasis_sharp (transL n Λ) hspan (hne_transL n Λ)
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
    simpa using finCongr_symm_apply_coe (finrank_euc n) i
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
        simp only [map_sum, map_smul, LinearEquiv.symm_apply_apply] at h2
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
    have hpos : (0 : ℝ) ≤ sMinA (transL n Λ) (i.val + 1) := by
      rw [sMinA_transL n Λ i]
      exact (successiveMin_pos Λ i).le
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ hpos)
    push_cast
    linarith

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
