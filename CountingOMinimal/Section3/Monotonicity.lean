/-
Copyright: TBD (the repository has no licence or copyright holder yet).

# The monotonicity theorem of van den Dries (3.1.2): preparation

`CountingOMinimal/Section3/Continuity.lean` proves the first half of van den Dries,
*Tame Topology and O-minimal Structures*, Theorem 3.1.2: a definable `f : ℝ → ℝ` has finitely
many discontinuities, and no interval of local extrema.  This file supplies what the second
half (the finite splitting into pieces on which `f` is continuous and constant or strictly
monotone) rests on:

* (universal block elimination, `definable_forallBlock`, is in `Section3/Lemma315.lean`);
* `isLocalConst_iff_localMax_localMin` and the definability of the locally-constant set;
* the definability and **finiteness** of the sets of non-locally-constant local maxima and
  local minima, which together with the discontinuities are the breakpoints of the splitting.

## Main results

* `definable_localConstPts` — the locally-constant set is definable (it is the
  intersection of the local-maximum and local-minimum sets);
* `localMaxNCReal_finite`, `localMinNCReal_finite` — the non-locally-constant local maxima and
  minima form finite sets.  These, with the discontinuities, are the breakpoints of the
  monotonicity theorem's splitting, which is the next stage.
-/
import CountingOMinimal.Section3.Continuity
import CountingOMinimal.Section3.Lemma315

open Set Function

namespace CountingOMinimal

noncomputable section

variable (S : OMinStructure)

/-! ## Universal block elimination -/

/-! ## Local constancy -/

/-- **Local constancy is "local max and local min".**  One direction is definitional; the
other takes the smaller of the two radii. -/
theorem isLocalConst_iff_localMax_localMin {g : ℝ → ℝ} {x : ℝ} :
    IsLocalConst g x ↔ IsLocalMax g x ∧ IsLocalMin g x := by
  constructor
  · rintro ⟨d, hd, hc⟩
    exact ⟨⟨d, hd, fun y hy => by rw [hc y hy]⟩, ⟨d, hd, fun y hy => by rw [hc y hy]⟩⟩
  · rintro ⟨⟨d₁, hd₁, h₁⟩, ⟨d₂, hd₂, h₂⟩⟩
    refine ⟨min d₁ d₂, lt_min hd₁ hd₂, fun y hy => ?_⟩
    have hy₁ : |y - x| < d₁ := lt_of_lt_of_le hy (min_le_left _ _)
    have hy₂ : |y - x| < d₂ := lt_of_lt_of_le hy (min_le_right _ _)
    exact le_antisymm (h₁ y hy₁) (h₂ y hy₂)

/-- The set of points at which `g` is locally constant, as a subset of `Space 1`. -/
def localConstPts (g : ℝ → ℝ) : Set (Space 1) := localMaxPts g ∩ localMinPts g

theorem mem_localConstPts {g : ℝ → ℝ} {x : ℝ} :
    (fun _ : Fin 1 => x) ∈ localConstPts g ↔ IsLocalConst g x := by
  rw [localConstPts, Set.mem_inter_iff, mem_localMaxPts, mem_localMinPts,
    isLocalConst_iff_localMax_localMin]

/-- **The locally-constant set is definable.**  No new machine work: it is the intersection of
the local-maximum and local-minimum sets. -/
theorem definable_localConstPts {g : ℝ → ℝ} (hg : S.Definable 2 (graphF g)) :
    S.Definable 1 (localConstPts g) :=
  lemma_3_1_i_proof S (definable_localMaxPts S hg) (definable_localMinPts S hg)

/-! ## Non-locally-constant local extrema -/

/-- The points at which `g` has a local maximum but is not locally constant. -/
def localMaxNC (g : ℝ → ℝ) : Set (Space 1) := localMaxPts g ∩ (localConstPts g)ᶜ

/-- The points at which `g` has a local minimum but is not locally constant. -/
def localMinNC (g : ℝ → ℝ) : Set (Space 1) := localMinPts g ∩ (localConstPts g)ᶜ

theorem mem_localMaxNC {g : ℝ → ℝ} {x : ℝ} :
    (fun _ : Fin 1 => x) ∈ localMaxNC g ↔ IsLocalMax g x ∧ ¬ IsLocalConst g x := by
  rw [localMaxNC, Set.mem_inter_iff, mem_localMaxPts, Set.mem_compl_iff, mem_localConstPts]

theorem mem_localMinNC {g : ℝ → ℝ} {x : ℝ} :
    (fun _ : Fin 1 => x) ∈ localMinNC g ↔ IsLocalMin g x ∧ ¬ IsLocalConst g x := by
  rw [localMinNC, Set.mem_inter_iff, mem_localMinPts, Set.mem_compl_iff, mem_localConstPts]

theorem definable_localMaxNC {g : ℝ → ℝ} (hg : S.Definable 2 (graphF g)) :
    S.Definable 1 (localMaxNC g) :=
  lemma_3_1_i_proof S (definable_localMaxPts S hg)
    (S.definable_compl 1 (definable_localConstPts S hg))

theorem definable_localMinNC {g : ℝ → ℝ} (hg : S.Definable 2 (graphF g)) :
    S.Definable 1 (localMinNC g) :=
  lemma_3_1_i_proof S (definable_localMinPts S hg)
    (S.definable_compl 1 (definable_localConstPts S hg))

/-! ## Shrinking an interval away from a finite set -/

/-- Inside any nondegenerate interval there is a nondegenerate open subinterval avoiding a
given finite set. -/
theorem exists_Ioo_avoid {D : Set ℝ} (hD : D.Finite) {u v : ℝ} (huv : u < v) :
    ∃ u' v' : ℝ, u < u' ∧ u' < v' ∧ v' < v ∧ Set.Ioo u' v' ∩ D = ∅ := by
  have hinf : (Set.Ioo u v).Infinite := Ioo_infinite huv
  have hex : ∃ p ∈ Set.Ioo u v, p ∉ D := by
    by_contra h
    push Not at h
    exact hinf (hD.subset h)
  obtain ⟨p, hp, hpD⟩ := hex
  have hopen : IsOpen Dᶜ := hD.isClosed.isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen p hpD
  have hpu : 0 < p - u := by linarith [hp.1]
  have hvp : 0 < v - p := by linarith [hp.2]
  set δ : ℝ := min ε (min (p - u) (v - p)) with hδ
  have hδpos : 0 < δ := lt_min hε (lt_min hpu hvp)
  have hδε : δ ≤ ε := by rw [hδ]; exact min_le_left _ _
  have hδu : δ ≤ p - u := by
    rw [hδ]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hδv : δ ≤ v - p := by
    rw [hδ]; exact le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨p - δ / 2, p + δ / 2, by linarith, by linarith, by linarith, ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro z ⟨hz1, hz2⟩
  have hzlo : p - δ / 2 < z := hz1.1
  have hzhi : z < p + δ / 2 := hz1.2
  have hzdist : dist z p < ε := by
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith
  exact (hball hzdist) hz2

/-! ## The non-locally-constant local extrema are finite

These are the breakpoints of the splitting: at a local maximum or minimum the function is not
monotone in any neighbourhood, and if it is also not locally constant then it is an
`IsLocalInj` failure.  `not_interval_localMax` (Continuity.lean) says no interval can consist
of such points, so by `definable_finite_of_no_interval` the set is finite. -/

/-- The set of real numbers at which `g` has a local maximum but is not locally constant. -/
def localMaxNCReal (g : ℝ → ℝ) : Set ℝ := {x : ℝ | IsLocalMax g x ∧ ¬ IsLocalConst g x}

/-- The set of real numbers at which `g` has a local minimum but is not locally constant. -/
def localMinNCReal (g : ℝ → ℝ) : Set ℝ := {x : ℝ | IsLocalMin g x ∧ ¬ IsLocalConst g x}

theorem mem_localMaxNCReal {g : ℝ → ℝ} {x : ℝ} :
    x ∈ localMaxNCReal g ↔ IsLocalMax g x ∧ ¬ IsLocalConst g x := Iff.rfl

theorem mem_localMinNCReal {g : ℝ → ℝ} {x : ℝ} :
    x ∈ localMinNCReal g ↔ IsLocalMin g x ∧ ¬ IsLocalConst g x := Iff.rfl

/-- Every point of `Space 1` is determined by its coordinate, so a set of points is finite iff
its set of coordinates is. -/
theorem finite_space1_iff {A : Set (Space 1)} :
    A.Finite ↔ ((fun p : Space 1 => p 0) '' A).Finite := by
  constructor
  · exact Set.Finite.image _
  · intro h
    refine Set.Finite.of_finite_image h ?_
    intro p _ q _ hpq
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    rw [hi]
    exact hpq

theorem space1_eq_apply_zero (p : Space 1) : p = fun _ : Fin 1 => p 0 := by
  funext i
  rw [Subsingleton.elim i 0]

theorem image_localMaxNCReal (g : ℝ → ℝ) :
    (fun p : Space 1 => p 0) '' localMaxNC g = localMaxNCReal g := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [space1_eq_apply_zero p] at hp
    exact (mem_localMaxNC (g := g)).mp hp
  · intro hx
    refine ⟨fun _ => x, ?_, rfl⟩
    rw [space1_eq_apply_zero (fun _ : Fin 1 => x)]
    exact (mem_localMaxNC (g := g)).mpr hx

theorem image_localMinNCReal (g : ℝ → ℝ) :
    (fun p : Space 1 => p 0) '' localMinNC g = localMinNCReal g := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [space1_eq_apply_zero p] at hp
    exact (mem_localMinNC (g := g)).mp hp
  · intro hx
    refine ⟨fun _ => x, ?_, rfl⟩
    rw [space1_eq_apply_zero (fun _ : Fin 1 => x)]
    exact (mem_localMinNC (g := g)).mpr hx

theorem definable_localMaxNCReal {g : ℝ → ℝ} (hg : S.Definable 2 (graphF g)) :
    S.Definable 1 {x : Space 1 | x 0 ∈ localMaxNCReal g} := by
  have hset : {x : Space 1 | x 0 ∈ localMaxNCReal g} = localMaxNC g := by
    ext p
    rw [space1_eq_apply_zero p]
    exact (mem_localMaxNC (g := g)).symm
  rw [hset]
  exact definable_localMaxNC S hg

theorem definable_localMinNCReal {g : ℝ → ℝ} (hg : S.Definable 2 (graphF g)) :
    S.Definable 1 {x : Space 1 | x 0 ∈ localMinNCReal g} := by
  have hset : {x : Space 1 | x 0 ∈ localMinNCReal g} = localMinNC g := by
    ext p
    rw [space1_eq_apply_zero p]
    exact (mem_localMinNC (g := g)).symm
  rw [hset]
  exact definable_localMinNC S hg

/-- **The non-locally-constant local maxima of a definable function are finite.** -/
theorem localMaxNCReal_finite {g : ℝ → ℝ} (hg : S.Definable 2 (graphF g)) :
    (localMaxNCReal g).Finite := by
  refine definable_finite_of_no_interval S (definable_localMaxNCReal S hg) ?_
  intro u v huv hsub
  obtain ⟨u', v', hu1, hu2, hv2, hdisj⟩ :=
    exists_Ioo_avoid (finite_discontinuities S hg) huv
  have hsub' : Set.Ioo u' v' ⊆ localMaxNCReal g :=
    fun x hx => hsub ⟨lt_trans hu1 hx.1, lt_trans hx.2 hv2⟩
  have hcont : ContinuousOn g (Set.Ioo u' v') := by
    intro x hx
    have hxD : x ∉ ({y : ℝ | ¬ ContinuousAt g y} : Set ℝ) := by
      intro h
      have hmem : x ∈ Set.Ioo u' v' ∩ {y : ℝ | ¬ ContinuousAt g y} := ⟨hx, h⟩
      rw [hdisj] at hmem
      exact hmem
    exact (Classical.not_not.mp hxD).continuousWithinAt
  exact not_interval_localMax hu2 hcont
    (fun x hx => (mem_localMaxNCReal.mp (hsub' hx)).1)
    (fun x hx => (mem_localMaxNCReal.mp (hsub' hx)).2)

/-- **The non-locally-constant local minima of a definable function are finite.** -/
theorem localMinNCReal_finite {g : ℝ → ℝ} (hg : S.Definable 2 (graphF g)) :
    (localMinNCReal g).Finite := by
  refine definable_finite_of_no_interval S (definable_localMinNCReal S hg) ?_
  intro u v huv hsub
  obtain ⟨u', v', hu1, hu2, hv2, hdisj⟩ :=
    exists_Ioo_avoid (finite_discontinuities S hg) huv
  have hsub' : Set.Ioo u' v' ⊆ localMinNCReal g :=
    fun x hx => hsub ⟨lt_trans hu1 hx.1, lt_trans hx.2 hv2⟩
  have hcont : ContinuousOn g (Set.Ioo u' v') := by
    intro x hx
    have hxD : x ∉ ({y : ℝ | ¬ ContinuousAt g y} : Set ℝ) := by
      intro h
      have hmem : x ∈ Set.Ioo u' v' ∩ {y : ℝ | ¬ ContinuousAt g y} := ⟨hx, h⟩
      rw [hdisj] at hmem
      exact hmem
    exact (Classical.not_not.mp hxD).continuousWithinAt
  exact not_interval_localMin hu2 hcont
    (fun x hx => (mem_localMinNCReal.mp (hsub' hx)).1)
    (fun x hx => (mem_localMinNCReal.mp (hsub' hx)).2)

/-! ## The closure of a definable subset of `ℝ`

The transition points of the locally-constant set are its boundary, which is where a definable
function can change from locally constant to locally injective without a discontinuity or a
local extremum (`max(t, 0)` at `t = 0`).  This section makes that boundary definable. -/

/-- Polynomial strict inequalities are definable. -/
theorem definable_poly_lt {n : ℕ} (q : MvPolynomial (Fin n) ℝ) :
    S.Definable n {x : Space n | MvPolynomial.eval x q < 0} :=
  S.semialgebraic n (IsSemialgebraic.lt q)

/-- `|p i - p j| < p k` is definable: it is the intersection of the two linear half-spaces
`p i - p j < p k` and `p j - p i < p k`. -/
theorem definable_abs_sub_lt {n : ℕ} (i j k : Fin n) :
    S.Definable n {p : Space n | |p i - p j| < p k} := by
  have h1 : S.Definable n {p : Space n | p i - p j < p k} := by
    have h := definable_poly_lt S
      (MvPolynomial.X i - MvPolynomial.X j - MvPolynomial.X k)
    have hset : {x : Space n | MvPolynomial.eval x
        (MvPolynomial.X i - MvPolynomial.X j - MvPolynomial.X k) < 0}
        = {p : Space n | p i - p j < p k} := by
      ext p
      simp only [Set.mem_ofPred_eq, MvPolynomial.eval_sub, MvPolynomial.eval_X]
      constructor <;> intro hp <;> linarith
    rwa [hset] at h
  have h2 : S.Definable n {p : Space n | p j - p i < p k} := by
    have h := definable_poly_lt S
      (MvPolynomial.X j - MvPolynomial.X i - MvPolynomial.X k)
    have hset : {x : Space n | MvPolynomial.eval x
        (MvPolynomial.X j - MvPolynomial.X i - MvPolynomial.X k) < 0}
        = {p : Space n | p j - p i < p k} := by
      ext p
      simp only [Set.mem_ofPred_eq, MvPolynomial.eval_sub, MvPolynomial.eval_X]
      constructor <;> intro hp <;> linarith
    rwa [hset] at h
  have h := lemma_3_1_i_proof S h1 h2
  have hset : ({p : Space n | p i - p j < p k} ∩ {p : Space n | p j - p i < p k})
      = {p : Space n | |p i - p j| < p k} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, abs_sub_lt_iff]
  rwa [hset] at h

/-- A definable subset of `ℝ`, read on a coordinate: `{x : Space n | fun _ => x i ∈ A}`. -/
theorem definable_coordMem {n : ℕ} {A : Set (Space 1)} (hA : S.Definable 1 A)
    (i : Fin n) : S.Definable n {x : Space n | (fun _ : Fin 1 => x i) ∈ A} := by
  have h := definable_coordMap_preimage S (fun _ : Fin 1 => i) hA
  have hset : {x : Space n | coordMap (fun _ : Fin 1 => i) x ∈ A}
      = {x : Space n | (fun _ : Fin 1 => x i) ∈ A} := by
    ext x
    have hfun : coordMap (fun _ : Fin 1 => i) x = fun _ : Fin 1 => x i := by
      funext j
      simp [coordMap]
    simp only [Set.mem_ofPred_eq]
    rw [hfun]
  rwa [hset] at h

/-- The closure of a set of reals, in the form used for definability. -/
theorem closure_eq_setOf_abs {A : Set ℝ} :
    closure A = {x : ℝ | ∀ ε > 0, ∃ y ∈ A, |y - x| < ε} := by
  ext x
  rw [Metric.mem_closure_iff]
  constructor
  · intro h ε hε
    obtain ⟨y, hy, hd⟩ := h ε hε
    exact ⟨y, hy, by simpa [Real.dist_eq, abs_sub_comm] using hd⟩
  · intro h ε hε
    obtain ⟨y, hy, hd⟩ := h ε hε
    exact ⟨y, hy, by simpa [Real.dist_eq, abs_sub_comm] using hd⟩

/-- **A point is in the closure of `A` iff there is no gap around it**, in the form that is
convenient for definability: no `ε > 0` separates `x` from `A`. -/
theorem closure_iff_no_gap {A : Set ℝ} {x : ℝ} :
    x ∈ closure A ↔ ¬ ∃ ε, 0 < ε ∧ ∀ y : ℝ, ¬ (|y - x| < ε ∧ y ∈ A) := by
  rw [closure_eq_setOf_abs]
  constructor
  · rintro h ⟨ε, hε, hall⟩
    obtain ⟨y, hyA, hyε⟩ := h ε hε
    exact hall y ⟨hyε, hyA⟩
  · intro h ε hε
    by_contra hcon
    push Not at hcon
    exact h ⟨ε, hε, fun y hy => absurd hy.1 (not_lt.mpr (hcon y hy.2))⟩

end
