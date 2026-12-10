/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# The monotonicity theorem of van den Dries (3.1.2): the breakpoints

`CountingOMinimal/Section3/Continuity.lean` proves the first half of van den Dries,
*Tame Topology and O-minimal Structures*, Theorem 3.1.2: a definable `f : ℝ → ℝ` has finitely
many discontinuities, and no interval of local extrema.  This file supplies the finite
breakpoint set of the second half — the finite splitting into pieces on which `f` is continuous
and constant or strictly monotone.

The breakpoints are of three kinds, and all three sets are proved finite here or in
`Continuity.lean`:

* the discontinuities (`finite_discontinuities`);
* the local maxima and minima at which `f` is not locally constant
  (`localMaxNCReal_finite`, `localMinNCReal_finite`), by `not_interval_localMax`;
* the **transition points** of the locally-constant set
  (`transitionReal_finite`): points outside it but in its closure, where `f` can pass from
  locally constant to locally injective without a discontinuity or a local extremum.  The
  example is `max(t, 0)` at `t = 0`, which is why this third class cannot be omitted.

## Main results

* `isLocalConst_iff_localMax_localMin` — local constancy is "local max and local min", which
  makes the locally-constant set definable for free;
* `definable_localConstPts`, `definable_localMaxNC`, `definable_localMinNC`,
  `localMaxNCReal_finite`, `localMinNCReal_finite`;
* `closure_eq_setOf_abs`, `closure_iff_no_gap`, `definable_closureReal` — the closure of a
  definable subset of `ℝ` is definable, through the metric formula and universal block
  elimination (`definable_forallBlock`, in `Section3/Lemma315.lean`);
* `definable_transitionReal`, `transitionReal_finite` — the boundary of the locally-constant
  set is definable and finite.

The remaining step of the monotonicity theorem is the splitting itself: on a piece avoiding
the breakpoints, the locally-constant and locally-injective points are open and cover a
connected interval, so one of them is everything, and `ContinuousOn.strictMonoOn_of_injOn_Ioo`
finishes.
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

/-! ## Coordinate readings of the appended vectors -/

theorem two0 (p : Space 2) (z : Space 1) : (pair p z) 0 = p 0 := by
  show Fin.append p z (0 : Fin (2 + 1)) = p 0
  rw [show (0 : Fin (2 + 1)) = Fin.castAdd 1 (0 : Fin 2) from rfl, Fin.append_left]

theorem two1 (p : Space 2) (z : Space 1) : (pair p z) 1 = p 1 := by
  show Fin.append p z (1 : Fin (2 + 1)) = p 1
  rw [show (1 : Fin (2 + 1)) = Fin.castAdd 1 (1 : Fin 2) from rfl, Fin.append_left]

theorem two2 (p : Space 2) (z : Space 1) : (pair p z) 2 = z 0 := by
  show Fin.append p z (2 : Fin (2 + 1)) = z 0
  rw [show (2 : Fin (2 + 1)) = Fin.natAdd 2 (0 : Fin 1) from rfl, Fin.append_right]

theorem bin0 (p : Space 1) (e : Space 1) : (pair p e) 0 = p 0 := by
  show Fin.append p e (0 : Fin (1 + 1)) = p 0
  rw [show (0 : Fin (1 + 1)) = Fin.castAdd 1 (0 : Fin 1) from rfl, Fin.append_left]

theorem bin1 (p : Space 1) (e : Space 1) : (pair p e) 1 = e 0 := by
  show Fin.append p e (1 : Fin (1 + 1)) = e 0
  rw [show (1 : Fin (1 + 1)) = Fin.natAdd 1 (0 : Fin 1) from rfl, Fin.append_right]

/-! ## The gap set: `ε > 0` with no point of `A` within `ε` of `x` -/

/-- The witness set "some point of `A` within `ε` of `x`", in the coordinates `(x, ε, y)`. -/
def gapWitness (A : Set ℝ) : Set (Space 3) :=
  {p | |p 2 - p 0| < p 1 ∧ (fun _ : Fin 1 => p 2) ∈ {x : Space 1 | x 0 ∈ A}}

theorem definable_gapWitness {A : Set ℝ}
    (hA : S.Definable 1 {x : Space 1 | x 0 ∈ A}) : S.Definable 3 (gapWitness A) :=
  lemma_3_1_i_proof S (definable_abs_sub_lt S (2 : Fin 3) (0 : Fin 3) (1 : Fin 3))
    (definable_coordMem S hA (2 : Fin 3))

/-- The gap set in the coordinates `(x, ε)`: `ε > 0` and no point of `A` within `ε` of `x`. -/
def gapSet (A : Set ℝ) : Set (Space 2) :=
  {p | 0 < p 1 ∧ ∀ z : Space 1, pair p z ∈ (gapWitness A)ᶜ}

theorem mem_gapSet {A : Set ℝ} {p : Space 2} :
    p ∈ gapSet A ↔ 0 < p 1 ∧ ∀ z : Space 1, ¬ (|z 0 - p 0| < p 1 ∧ z 0 ∈ A) := by
  have hcoord : ∀ z : Space 1,
      (pair p z ∈ (gapWitness A)ᶜ)
        ↔ ¬ (|z 0 - p 0| < p 1 ∧ z 0 ∈ A) := by
    intro z
    simp only [Set.mem_compl_iff, gapWitness, Set.mem_ofPred_eq, not_and]
    rw [two0, two1, two2]
  simp only [gapSet, Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨h.1, fun z => (hcoord z).mp (h.2 z)⟩,
    fun h => ⟨h.1, fun z => (hcoord z).mpr (h.2 z)⟩⟩

theorem definable_gapSet {A : Set ℝ}
    (hA : S.Definable 1 {x : Space 1 | x 0 ∈ A}) : S.Definable 2 (gapSet A) := by
  have hpos : S.Definable 2 {p : Space 2 | 0 < p 1} := by
    have h := definable_poly_lt S (n := 2) (- MvPolynomial.X (1 : Fin 2))
    have hset : {x : Space 2 | MvPolynomial.eval x (- MvPolynomial.X (1 : Fin 2)) < 0}
        = {p : Space 2 | 0 < p 1} := by
      ext p
      simp only [Set.mem_ofPred_eq, MvPolynomial.eval_neg, MvPolynomial.eval_X]
      constructor <;> intro hp <;> linarith
    rwa [hset] at h
  have hno : S.Definable 3 (gapWitness A)ᶜ :=
    S.definable_compl 3 (definable_gapWitness S hA)
  have hall : S.Definable 2 {p : Space 2 | ∀ z : Space 1, pair p z ∈ (gapWitness A)ᶜ} :=
    definable_forallBlock S 1 hno
  have h := lemma_3_1_i_proof S (by simpa using hpos) hall
  have hset : ({p : Space 2 | 0 < p 1} ∩ {p : Space 2 | ∀ z : Space 1, pair p z ∈ (gapWitness A)ᶜ})
      = gapSet A := rfl
  rwa [hset] at h

/-! ## The closure of a definable subset of `ℝ` is definable -/

theorem definable_closureReal {A : Set ℝ}
    (hA : S.Definable 1 {x : Space 1 | x 0 ∈ A}) :
    S.Definable 1 {x : Space 1 | x 0 ∈ closure A} := by
  have hgap := definable_gapSet S hA
  have hex : S.Definable 1 {x : Space 1 | ∃ e : Space 1, pair x e ∈ gapSet A} :=
    definable_projLast S 1 hgap
  have hcomp := S.definable_compl 1 hex
  have hset : {x : Space 1 | x 0 ∈ closure A}
      = ({x : Space 1 | ∃ e : Space 1, pair x e ∈ gapSet A})ᶜ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    rw [closure_iff_no_gap]
    constructor
    · rintro h ⟨e, he⟩
      rw [mem_gapSet, bin0, bin1] at he
      exact h ⟨e 0, he.1, fun y hy => he.2 (fun _ => y) (by simpa using hy)⟩
    · rintro h ⟨ε, hε, hall⟩
      refine h ⟨fun _ => ε, ?_⟩
      rw [mem_gapSet, bin0, bin1]
      exact ⟨by simpa using hε, fun z => hall (z 0)⟩
  rw [hset]
  exact hcomp

/-! ## The boundary of the locally-constant set is finite

A transition point — where the function stops being locally constant without a discontinuity or
a local extremum, as `max(t, 0)` does at `0` — is a point outside the locally-constant set that
lies in its closure.  That set contains no interval: its complement contains the locally
constant set, and the o-minimal cover of the latter consists of intervals, each of which must
lie entirely to one side of an interval of transition points. -/

/-- The locally-constant set, as a set of reals. -/
def localConstReal (f : ℝ → ℝ) : Set ℝ := {x : ℝ | IsLocalConst f x}

theorem definable_localConstReal {g : ℝ → ℝ} (hg : S.Definable 2 (graphF g)) :
    S.Definable 1 {x : Space 1 | x 0 ∈ localConstReal g} := by
  have hset : {x : Space 1 | x 0 ∈ localConstReal g} = localConstPts g := by
    ext p
    rw [space1_eq_apply_zero p]
    exact (mem_localConstPts (g := g)).symm
  rw [hset]
  exact definable_localConstPts S hg

/-- **The transition points of a definable function**: not locally constant, but in the closure
of the locally-constant set. -/
def transitionReal (f : ℝ → ℝ) : Set ℝ :=
  {x : ℝ | ¬ IsLocalConst f x ∧ x ∈ closure (localConstReal f)}

theorem definable_transitionReal {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f)) :
    S.Definable 1 {x : Space 1 | x 0 ∈ transitionReal f} := by
  have hΦ := definable_localConstReal S hf
  have hcl := definable_closureReal S hΦ
  have h := lemma_3_1_i_proof S (S.definable_compl 1 hΦ) hcl
  have hset : ({x : Space 1 | x 0 ∈ localConstReal f})ᶜ
      ∩ {x : Space 1 | x 0 ∈ closure (localConstReal f)}
      = {x : Space 1 | x 0 ∈ transitionReal f} := rfl
  rwa [hset] at h

/-- **The transition points of a definable function are finite.** -/
theorem transitionReal_finite {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f)) :
    (transitionReal f).Finite := by
  refine definable_finite_of_no_interval S (definable_transitionReal S hf) ?_
  intro u v huv hsub
  have hnotmem : ∀ x ∈ Set.Ioo u v, ¬ IsLocalConst f x := fun x hx => (hsub hx).1
  have hclos : Set.Ioo u v ⊆ closure (localConstReal f) := fun x hx => (hsub hx).2
  have hdisj : localConstReal f ∩ Set.Ioo u v = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hxΦ, hx⟩
    exact hnotmem x hx hxΦ
  obtain ⟨h, J, hJ, hEq⟩ := ominimal_ordConnected S (definable_localConstReal S hf)
  have hJsub : ∀ k, J k ⊆ Set.Iic u ∪ Set.Ici v := by
    intro k x hx
    by_cases h1 : x ≤ u
    · exact Or.inl h1
    rw [not_le] at h1
    by_cases h2 : v ≤ x
    · exact Or.inr h2
    rw [not_le] at h2
    exfalso
    have hxΦ : x ∈ localConstReal f := by
      rw [show localConstReal f = ⋃ k, J k from hEq]
      exact Set.mem_iUnion.mpr ⟨k, hx⟩
    exact Set.eq_empty_iff_forall_notMem.mp hdisj x ⟨hxΦ, ⟨h1, h2⟩⟩
  have hΦsub : localConstReal f ⊆ Set.Iic u ∪ Set.Ici v := by
    rw [show localConstReal f = ⋃ k, J k from hEq]
    intro x hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    exact hJsub k hk
  have hclosed : IsClosed (Set.Iic u ∪ Set.Ici v) := isClosed_Iic.union isClosed_Ici
  have hclosure : closure (localConstReal f) ⊆ Set.Iic u ∪ Set.Ici v :=
    hclosed.closure_subset_iff.mpr hΦsub
  have hmem : (u + v) / 2 ∈ Set.Ioo u v := by
    constructor <;> linarith
  rcases hclosure (hclos hmem) with h1 | h1
  · have h1' : (u + v) / 2 ≤ u := h1
    linarith [hmem.1]
  · have h1' : v ≤ (u + v) / 2 := h1
    linarith [hmem.2]

/-! ## Boundary points between a point of an open set and a point outside it

If an interval meets an open set `Φ` and also its complement, it meets the boundary
`Φᶜ ∩ closure Φ` — this is what forces a piece of the splitting to lie entirely inside the
locally-constant set or entirely outside it. -/

/-- **A boundary point between a point of `Φ` and a point outside `Φ`.**  Taking the supremum
of `Φ ∩ [a,b]` gives a point that is in the closure of `Φ` and, because `Φ` is open, cannot be
in `Φ`. -/
theorem exists_frontier_between {Φ : Set ℝ} (hΦ : IsOpen Φ) {a b : ℝ} (hab : a < b)
    (ha : a ∈ Φ) (hb : b ∉ Φ) :
    ∃ r ∈ Set.Icc a b, r ∈ Φᶜ ∧ r ∈ closure Φ := by
  set S : Set ℝ := Φ ∩ Set.Icc a b with hSdef
  have hSne : S.Nonempty := ⟨a, ha, le_refl a, le_of_lt hab⟩
  have hSbdd : BddAbove S := ⟨b, fun z hz => hz.2.2⟩
  have hsge : a ≤ sSup S := le_csSup hSbdd ⟨ha, le_refl a, le_of_lt hab⟩
  have hsle : sSup S ≤ b := csSup_le hSne (fun z hz => hz.2.2)
  have hsub : S ⊆ Φ := fun z hz => hz.1
  refine ⟨sSup S, ⟨hsge, hsle⟩, ?_, ?_⟩
  · intro hs
    have hslt : sSup S < b := lt_of_le_of_ne hsle (fun h => hb (h ▸ hs))
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΦ (sSup S) hs
    set δ : ℝ := min (ε / 2) ((b - sSup S) / 2) with hδ
    have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
    have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hδb : sSup S + δ ≤ b := by
      have := min_le_right (ε / 2) ((b - sSup S) / 2)
      rw [← hδ] at this
      linarith
    have hmemS : sSup S + δ ∈ S := by
      refine ⟨?_, ?_, ?_⟩
      · apply hball
        rw [Metric.mem_ball, Real.dist_eq,
          show sSup S + δ - sSup S = δ by ring, abs_of_pos hδpos]
        exact hδε
      · linarith
      · exact hδb
    have : sSup S + δ ≤ sSup S := le_csSup hSbdd hmemS
    linarith
  · have : sSup S ∈ closure S := by
      rw [Metric.mem_closure_iff]
      intro δ hδ
      obtain ⟨t, htS, ht⟩ := exists_lt_of_lt_csSup hSne (by linarith : sSup S - δ < sSup S)
      refine ⟨t, htS, ?_⟩
      rw [Real.dist_eq, abs_of_nonneg (by linarith [le_csSup hSbdd htS] : 0 ≤ sSup S - t)]
      linarith
    exact closure_mono hsub this

/-- **A boundary point between a point outside `Φ` and a point of `Φ`**: the mirror image,
taking the infimum of `Φ ∩ [a,b]`. -/
theorem exists_frontier_between' {Φ : Set ℝ} (hΦ : IsOpen Φ) {a b : ℝ} (hab : a < b)
    (ha : a ∉ Φ) (hb : b ∈ Φ) :
    ∃ r ∈ Set.Icc a b, r ∈ Φᶜ ∧ r ∈ closure Φ := by
  set S : Set ℝ := Φ ∩ Set.Icc a b with hSdef
  have hSne : S.Nonempty := ⟨b, hb, le_of_lt hab, le_refl b⟩
  have hSbdd : BddBelow S := ⟨a, fun z hz => hz.2.1⟩
  have hsge : a ≤ sInf S := le_csInf hSne (fun z hz => hz.2.1)
  have hsle : sInf S ≤ b := csInf_le hSbdd ⟨hb, le_of_lt hab, le_refl b⟩
  have hsub : S ⊆ Φ := fun z hz => hz.1
  refine ⟨sInf S, ⟨hsge, hsle⟩, ?_, ?_⟩
  · intro hs
    have hsgt : a < sInf S := lt_of_le_of_ne hsge (fun h => ha (h ▸ hs))
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΦ (sInf S) hs
    set δ : ℝ := min (ε / 2) ((sInf S - a) / 2) with hδ
    have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
    have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hδa : a ≤ sInf S - δ := by
      have := min_le_right (ε / 2) ((sInf S - a) / 2)
      rw [← hδ] at this
      linarith
    have hmemS : sInf S - δ ∈ S := by
      refine ⟨?_, ?_, ?_⟩
      · apply hball
        rw [Metric.mem_ball, Real.dist_eq,
          show sInf S - δ - sInf S = -δ by ring, abs_neg, abs_of_pos hδpos]
        exact hδε
      · exact hδa
      · linarith
    have : sInf S ≤ sInf S - δ := csInf_le hSbdd hmemS
    linarith
  · have : sInf S ∈ closure S := by
      rw [Metric.mem_closure_iff]
      intro δ hδ
      obtain ⟨t, htS, ht⟩ := exists_lt_of_csInf_lt hSne (by linarith : sInf S < sInf S + δ)
      refine ⟨t, htS, ?_⟩
      rw [Real.dist_eq, abs_of_nonpos (by linarith [csInf_le hSbdd htS] : sInf S - t ≤ 0)]
      linarith
    exact closure_mono hsub this

/-! ## The splitting theorem

With the breakpoints finite and the boundary of the locally-constant set finite, the splitting
is now an assembly: on a piece avoiding the breakpoints, the locally-constant set either
contains the piece (and `f` is constant there) or misses it (and `f` is injective, hence
strictly monotone). -/

/-- The locally-constant set is open. -/
theorem isOpen_localConstReal (f : ℝ → ℝ) : IsOpen (localConstReal f) := by
  refine Metric.isOpen_iff.mpr fun x hx => ?_
  obtain ⟨d, hd, hc⟩ := hx
  refine ⟨d, hd, fun y hy => ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hy
  refine ⟨d - |y - x|, by linarith, fun z hz => ?_⟩
  have hzy : |z - y| < d - |y - x| := by simpa [Real.dist_eq] using hz
  have hzx : |z - x| < d := by
    have h2 : |z - x| ≤ |z - y| + |y - x| := by
      rw [show z - x = (z - y) + (y - x) by ring]
      exact abs_add_le _ _
    linarith
  rw [hc z hzx, hc y hy]

/-- **A piece with no locally-constant point and no non-locally-constant local extremum is
injective.**  Two points with the same value bound a closed interval on which `f` is either
constant — making its interior locally constant — or has an interior extremum. -/
theorem injOn_of_no_localConst_no_extremum {f : ℝ → ℝ} {x y : ℝ} (hxy : x < y)
    (hcont : ContinuousOn f (Set.Ioo x y))
    (hnoΦ : ∀ z ∈ Set.Ioo x y, ¬ IsLocalConst f z)
    (hnoMax : ∀ z ∈ Set.Ioo x y, z ∉ localMaxNCReal f)
    (hnoMin : ∀ z ∈ Set.Ioo x y, z ∉ localMinNCReal f) :
    Set.InjOn f (Set.Ioo x y) := by
  intro u hu v hv huv
  by_contra hne
  rcases lt_or_gt_of_ne hne with huvlt | hvult
  · -- `u < v`
    have huvIcc : Set.Icc u v ⊆ Set.Ioo x y := fun z hz =>
      ⟨lt_of_lt_of_le hu.1 hz.1, lt_of_le_of_lt hz.2 hv.2⟩
    have hcont' : ContinuousOn f (Set.Icc u v) := hcont.mono huvIcc
    by_cases hconst : ∀ z ∈ Set.Icc u v, f z = f u
    · -- constant on `[u,v]`: the interior is locally constant
      have hmid : (u + v) / 2 ∈ Set.Ioo u v := ⟨by linarith, by linarith⟩
      have hlc : IsLocalConst f ((u + v) / 2) := by
        refine ⟨(v - u) / 2, by linarith, fun w hw => ?_⟩
        have hwIcc : w ∈ Set.Icc u v := by
          rw [abs_lt] at hw
          exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
        rw [hconst w hwIcc, hconst _ ⟨le_of_lt hmid.1, le_of_lt hmid.2⟩]
      exact hnoΦ _ (huvIcc ⟨by linarith, by linarith⟩) hlc
    · -- not constant: an interior extremum
      push Not at hconst
      obtain ⟨z, hz, hzne⟩ := hconst
      have hzu : z ≠ u := fun h => hzne (h ▸ rfl)
      have hzv : z ≠ v := fun h => hzne (by rw [h, huv])
      have hzIoo : z ∈ Set.Ioo u v := by
        refine ⟨?_, ?_⟩
        · rcases lt_or_eq_of_le hz.1 with h | h
          · exact h
          · exact absurd h.symm hzu
        · rcases lt_or_eq_of_le hz.2 with h | h
          · exact h
          · exact absurd h hzv
      rcases lt_or_gt_of_ne hzne with hlt | hlt
      · -- `f z < f u`: an interior minimum
        obtain ⟨p, hp, hpmin⟩ := isCompact_Icc.exists_isMinOn
          (Set.nonempty_Icc.mpr (le_of_lt huvlt)) hcont'
        have hple : f p ≤ f z := hpmin hz
        have hpv : p ≠ u := fun h => by
          rw [h] at hple; rw [huv] at hlt; linarith
        have hpu : p ≠ v := fun h => by
          rw [h] at hple; linarith
        have hpIoo : p ∈ Set.Ioo u v := by
          refine ⟨?_, ?_⟩
          · rcases lt_or_eq_of_le hp.1 with h | h
            · exact h
            · exact absurd h.symm hpv
          · rcases lt_or_eq_of_le hp.2 with h | h
            · exact h
            · exact absurd h hpu
        have hlmin : IsLocalMin f p := by
          refine ⟨min (p - u) (v - p), lt_min (by linarith [hpIoo.1]) (by linarith [hpIoo.2]), fun w hw => ?_⟩
          rw [abs_lt] at hw
          have hm1 : min (p - u) (v - p) ≤ p - u := min_le_left _ _
          have hm2 : min (p - u) (v - p) ≤ v - p := min_le_right _ _
          exact hpmin ⟨by linarith [hw.1, hm1], by linarith [hw.2, hm2]⟩
        have hnc : ¬ IsLocalConst f p := hnoΦ p (huvIcc ⟨le_of_lt hpIoo.1, le_of_lt hpIoo.2⟩)
        exact hnoMin p (huvIcc ⟨le_of_lt hpIoo.1, le_of_lt hpIoo.2⟩)
          ((mem_localMinNCReal).mpr ⟨hlmin, hnc⟩)
      · -- `f u < f z`: an interior maximum
        obtain ⟨p, hp, hpmax⟩ := isCompact_Icc.exists_isMaxOn
          (Set.nonempty_Icc.mpr (le_of_lt huvlt)) hcont'
        have hple : f z ≤ f p := hpmax hz
        have hpv : p ≠ u := fun h => by
          rw [h] at hple; rw [huv] at hlt; linarith
        have hpu : p ≠ v := fun h => by
          rw [h] at hple; linarith
        have hpIoo : p ∈ Set.Ioo u v := by
          refine ⟨?_, ?_⟩
          · rcases lt_or_eq_of_le hp.1 with h | h
            · exact h
            · exact absurd h.symm hpv
          · rcases lt_or_eq_of_le hp.2 with h | h
            · exact h
            · exact absurd h hpu
        have hlmax : IsLocalMax f p := by
          refine ⟨min (p - u) (v - p), lt_min (by linarith [hpIoo.1]) (by linarith [hpIoo.2]), fun w hw => ?_⟩
          rw [abs_lt] at hw
          have hm1 : min (p - u) (v - p) ≤ p - u := min_le_left _ _
          have hm2 : min (p - u) (v - p) ≤ v - p := min_le_right _ _
          exact hpmax ⟨by linarith [hw.1, hm1], by linarith [hw.2, hm2]⟩
        have hnc : ¬ IsLocalConst f p := hnoΦ p (huvIcc ⟨le_of_lt hpIoo.1, le_of_lt hpIoo.2⟩)
        exact hnoMax p (huvIcc ⟨le_of_lt hpIoo.1, le_of_lt hpIoo.2⟩)
          ((mem_localMaxNCReal).mpr ⟨hlmax, hnc⟩)
  · -- `v < u`: the same argument with the roles exchanged
    have hvuIcc : Set.Icc v u ⊆ Set.Ioo x y := fun z hz =>
      ⟨lt_of_lt_of_le hv.1 hz.1, lt_of_le_of_lt hz.2 hu.2⟩
    have hcont' : ContinuousOn f (Set.Icc v u) := hcont.mono hvuIcc
    by_cases hconst : ∀ z ∈ Set.Icc v u, f z = f v
    · have hmid : (v + u) / 2 ∈ Set.Ioo v u := ⟨by linarith, by linarith⟩
      have hlc : IsLocalConst f ((v + u) / 2) := by
        refine ⟨(u - v) / 2, by linarith, fun w hw => ?_⟩
        have hwIcc : w ∈ Set.Icc v u := by
          rw [abs_lt] at hw
          exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
        rw [hconst w hwIcc, hconst _ ⟨le_of_lt hmid.1, le_of_lt hmid.2⟩]
      exact hnoΦ _ (hvuIcc ⟨by linarith, by linarith⟩) hlc
    · push Not at hconst
      obtain ⟨z, hz, hzne⟩ := hconst
      have hzv : z ≠ v := fun h => hzne (h ▸ rfl)
      have hzu : z ≠ u := fun h => hzne (by rw [h, huv.symm])
      have hzIoo : z ∈ Set.Ioo v u := by
        refine ⟨?_, ?_⟩
        · rcases lt_or_eq_of_le hz.1 with h | h
          · exact h
          · exact absurd h.symm hzv
        · rcases lt_or_eq_of_le hz.2 with h | h
          · exact h
          · exact absurd h hzu
      rcases lt_or_gt_of_ne hzne with hlt | hlt
      · obtain ⟨p, hp, hpmin⟩ := isCompact_Icc.exists_isMinOn
          (Set.nonempty_Icc.mpr (le_of_lt hvult)) hcont'
        have hple : f p ≤ f z := hpmin hz
        have hpv : p ≠ v := fun h => by rw [h] at hple; rw [← huv] at hlt; linarith
        have hpu : p ≠ u := fun h => by rw [h] at hple; linarith
        have hpIoo : p ∈ Set.Ioo v u := by
          refine ⟨?_, ?_⟩
          · rcases lt_or_eq_of_le hp.1 with h | h
            · exact h
            · exact absurd h.symm hpv
          · rcases lt_or_eq_of_le hp.2 with h | h
            · exact h
            · exact absurd h hpu
        have hlmin : IsLocalMin f p := by
          refine ⟨min (p - v) (u - p), lt_min (by linarith [hpIoo.1]) (by linarith [hpIoo.2]), fun w hw => ?_⟩
          rw [abs_lt] at hw
          have hm1 : min (p - v) (u - p) ≤ p - v := min_le_left _ _
          have hm2 : min (p - v) (u - p) ≤ u - p := min_le_right _ _
          exact hpmin ⟨by linarith [hw.1, hm1], by linarith [hw.2, hm2]⟩
        have hnc : ¬ IsLocalConst f p := hnoΦ p (hvuIcc ⟨le_of_lt hpIoo.1, le_of_lt hpIoo.2⟩)
        exact hnoMin p (hvuIcc ⟨le_of_lt hpIoo.1, le_of_lt hpIoo.2⟩)
          ((mem_localMinNCReal).mpr ⟨hlmin, hnc⟩)
      · obtain ⟨p, hp, hpmax⟩ := isCompact_Icc.exists_isMaxOn
          (Set.nonempty_Icc.mpr (le_of_lt hvult)) hcont'
        have hple : f z ≤ f p := hpmax hz
        have hpv : p ≠ v := fun h => by rw [h] at hple; rw [← huv] at hlt; linarith
        have hpu : p ≠ u := fun h => by rw [h] at hple; linarith
        have hpIoo : p ∈ Set.Ioo v u := by
          refine ⟨?_, ?_⟩
          · rcases lt_or_eq_of_le hp.1 with h | h
            · exact h
            · exact absurd h.symm hpv
          · rcases lt_or_eq_of_le hp.2 with h | h
            · exact h
            · exact absurd h hpu
        have hlmax : IsLocalMax f p := by
          refine ⟨min (p - v) (u - p), lt_min (by linarith [hpIoo.1]) (by linarith [hpIoo.2]), fun w hw => ?_⟩
          rw [abs_lt] at hw
          have hm1 : min (p - v) (u - p) ≤ p - v := min_le_left _ _
          have hm2 : min (p - v) (u - p) ≤ u - p := min_le_right _ _
          exact hpmax ⟨by linarith [hw.1, hm1], by linarith [hw.2, hm2]⟩
        have hnc : ¬ IsLocalConst f p := hnoΦ p (hvuIcc ⟨le_of_lt hpIoo.1, le_of_lt hpIoo.2⟩)
        exact hnoMax p (hvuIcc ⟨le_of_lt hpIoo.1, le_of_lt hpIoo.2⟩)
          ((mem_localMaxNCReal).mpr ⟨hlmax, hnc⟩)

/-! ## The splitting theorem -/

/-- **The monotonicity theorem of van den Dries (3.1.2), breakpoint form.**  For a definable
`f : ℝ → ℝ` and `a < b` there is a finite set `F ⊆ (a,b)` such that on every open subinterval of
`(a,b)` avoiding `F`, the function `f` is continuous and either constant or strictly
monotone. -/
theorem exists_breakpoints {f : ℝ → ℝ} (hf : S.Definable 2 (graphF f)) {a b : ℝ} (hab : a < b) :
    ∃ F : Finset ℝ, (∀ z ∈ F, a < z ∧ z < b) ∧
      ∀ x y : ℝ, a ≤ x → x < y → y ≤ b → (∀ z ∈ F, ¬ (x < z ∧ z < y)) →
        ContinuousOn f (Set.Ioo x y) ∧
          ((∀ u ∈ Set.Ioo x y, ∀ v ∈ Set.Ioo x y, f u = f v) ∨
            StrictMonoOn f (Set.Ioo x y) ∨ StrictAntiOn f (Set.Ioo x y)) := by
  classical
  have hD : ({y : ℝ | ¬ ContinuousAt f y}).Finite := finite_discontinuities S hf
  have hmax : (localMaxNCReal f).Finite := localMaxNCReal_finite S hf
  have hmin : (localMinNCReal f).Finite := localMinNCReal_finite S hf
  have htr : (transitionReal f).Finite := transitionReal_finite S hf
  set F : Finset ℝ :=
    (((hD.toFinset ∪ hmax.toFinset) ∪ hmin.toFinset) ∪ htr.toFinset).filter
      (fun z => a < z ∧ z < b) with hF
  refine ⟨F, ?_, ?_⟩
  · intro z hz
    rw [hF] at hz
    exact (Finset.mem_filter.mp hz).2
  intro x y hax hxy hyb havoid
  have hmemF : ∀ z : ℝ, a < z → z < b →
      (z ∈ ({y : ℝ | ¬ ContinuousAt f y}) ∨ z ∈ localMaxNCReal f ∨
        z ∈ localMinNCReal f ∨ z ∈ transitionReal f) → z ∈ F := by
    intro z h1 h2 hz
    rw [hF]
    refine Finset.mem_filter.mpr ⟨?_, h1, h2⟩
    have hz' : z ∈ hD.toFinset ∨ z ∈ hmax.toFinset ∨ z ∈ hmin.toFinset ∨
        z ∈ htr.toFinset := by
      rcases hz with h | h | h | h
      · exact Or.inl (hD.mem_toFinset.mpr h)
      · exact Or.inr (Or.inl (hmax.mem_toFinset.mpr h))
      · exact Or.inr (Or.inr (Or.inl (hmin.mem_toFinset.mpr h)))
      · exact Or.inr (Or.inr (Or.inr (htr.mem_toFinset.mpr h)))
    have hz'' : (z ∈ hD.toFinset ∪ hmax.toFinset ∪ hmin.toFinset ∪ htr.toFinset) := by
      simp only [Finset.mem_union]
      tauto
    exact hz''
  have hout : ∀ z : ℝ, x < z → z < y →
      z ∉ ({y : ℝ | ¬ ContinuousAt f y}) ∧ z ∉ localMaxNCReal f ∧
        z ∉ localMinNCReal f ∧ z ∉ transitionReal f := by
    intro z h1 h2
    have h1' : a < z := lt_of_le_of_lt hax h1
    have h2' : z < b := lt_of_lt_of_le h2 hyb
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hz
    · exact havoid z (hmemF z h1' h2' (Or.inl hz)) ⟨h1, h2⟩
    · exact havoid z (hmemF z h1' h2' (Or.inr (Or.inl hz))) ⟨h1, h2⟩
    · exact havoid z (hmemF z h1' h2' (Or.inr (Or.inr (Or.inl hz)))) ⟨h1, h2⟩
    · exact havoid z (hmemF z h1' h2' (Or.inr (Or.inr (Or.inr hz)))) ⟨h1, h2⟩
  have hcont : ContinuousOn f (Set.Ioo x y) := by
    intro z hz
    have hzD : ¬ ¬ ContinuousAt f z := (hout z hz.1 hz.2).1
    exact (Classical.not_not.mp hzD).continuousWithinAt
  refine ⟨hcont, ?_⟩
  by_cases hcase : ∃ p ∈ Set.Ioo x y, IsLocalConst f p
  · -- the piece lies inside the locally-constant set, so `f` is constant on it
    left
    have hΦopen : IsOpen (localConstReal f) := isOpen_localConstReal f
    have hall : ∀ z ∈ Set.Ioo x y, IsLocalConst f z := by
      intro z hz
      by_contra hznot
      obtain ⟨p, hp, hplc⟩ := hcase
      have hfr : ∃ r ∈ Set.Ioo x y, r ∉ localConstReal f ∧ r ∈ closure (localConstReal f) := by
        rcases lt_trichotomy p z with h | h | h
        · obtain ⟨r, hr, hr1, hr2⟩ := exists_frontier_between hΦopen h hplc hznot
          exact ⟨r, ⟨lt_of_lt_of_le hp.1 hr.1, lt_of_le_of_lt hr.2 hz.2⟩, hr1, hr2⟩
        · exact absurd (h ▸ hplc) hznot
        · obtain ⟨r, hr, hr1, hr2⟩ := exists_frontier_between' hΦopen h hznot hplc
          exact ⟨r, ⟨lt_of_lt_of_le hz.1 hr.1, lt_of_le_of_lt hr.2 hp.2⟩, hr1, hr2⟩
      obtain ⟨r, hr, hr1, hr2⟩ := hfr
      obtain ⟨-, -, -, htr'⟩ := hout r hr.1 hr.2
      exact htr' ⟨hr1, hr2⟩
    have hlc : IsLocallyConstant (fun q : ↥(Set.Ioo x y) => f q.1) := by
      intro s
      rw [isOpen_iff_mem_nhds]
      intro q hq
      obtain ⟨d, hd, hc⟩ := hall q.1 q.2
      have hU : {q' : ↥(Set.Ioo x y) | q'.1 ∈ Set.Ioo (q.1 - d) (q.1 + d)} ∈ nhds q :=
        IsOpen.mem_nhds (isOpen_Ioo.preimage continuous_subtype_val) ⟨by linarith, by linarith⟩
      refine Filter.mem_of_superset hU ?_
      intro q' hq'
      have hfeq : f q'.1 = f q.1 :=
        hc q'.1 (by rw [abs_lt]; constructor <;> linarith [hq'.1, hq'.2])
      show f q'.1 ∈ s
      rw [hfeq]
      exact hq
    intro u hu v hv
    haveI : PreconnectedSpace ↥(Set.Ioo x y) :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
    exact hlc.apply_eq_of_isPreconnected (x := ⟨u, hu⟩) (y := ⟨v, hv⟩)
      isPreconnected_univ (mem_univ _) (mem_univ _)
  · -- no locally-constant point: injective, hence strictly monotone
    right
    have hnoΦ : ∀ z ∈ Set.Ioo x y, ¬ IsLocalConst f z := fun z hz h => hcase ⟨z, hz, h⟩
    have hnoMax : ∀ z ∈ Set.Ioo x y, z ∉ localMaxNCReal f := by
      intro z hz
      obtain ⟨-, h⟩ := (hout z hz.1 hz.2).1, (hout z hz.1 hz.2).2.1
      exact h
    have hnoMin : ∀ z ∈ Set.Ioo x y, z ∉ localMinNCReal f := by
      intro z hz
      exact (hout z hz.1 hz.2).2.2.1
    have hinj : Set.InjOn f (Set.Ioo x y) :=
      injOn_of_no_localConst_no_extremum hxy hcont hnoΦ hnoMax hnoMin
    exact ContinuousOn.strictMonoOn_of_injOn_Ioo hxy hcont hinj

end
