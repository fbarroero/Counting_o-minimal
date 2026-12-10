/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# The peak set of a definable family of finite subsets of `ℝ` is finite

Member m5 of swarm smxd1yjce, direction d2 (count-based route).

For a definable family `A ⊆ ℝ²` with finite vertical fibres, `FibreCard.lean` shows that uniform
finiteness is equivalent to the absence of *peak points*: points of the base in every
neighbourhood of which the fibre cardinality is unbounded.  This file proves that the peak set is
**finite**, by an argument that uses no cell decomposition and no normal points.

The mechanism is a bound of the fibre cardinality by a definable function.  For a finite fibre
`F ⊆ ℝ` let `lo`, `hi` be its minimum and maximum and `gap > 0` its *minimal gap*
`min {y' - y : y, y' ∈ F, y < y'}`.  With `n = #F ≥ 2` points, the `n - 1` consecutive gaps are
each at least `gap` and add up to `hi - lo`, so

  `(n - 1) * gap ≤ hi - lo`,   i.e.   `n ≤ 1 + (hi - lo) / gap`.

The right-hand side is a *definable* function `ρ` of the parameter (the fibre-wise minimum,
maximum and minimal gap are all first-order definable), so `n ≤ 1 + ρ` everywhere.  Hence at a
point where `ρ` is continuous, `n` is bounded on a neighbourhood, so a peak is a discontinuity of
`ρ`; o-minimality in one variable (van den Dries, *Tame Topology*, 3.1.2, in the form
`finite_discontinuities`) says a definable `ℝ → ℝ` has finitely many discontinuities.

This is a genuine structural statement about the residual problem: the locus where a definable
family of finite sets is locally unbounded is finite.
-/
import CountingOMinimal.Section3.Planar
import CountingOMinimal.Section3.FibreCard
import CountingOMinimal.Section3.Continuity
import CountingOMinimal.Section3.Lemma315

open Set Function
namespace CountingOMinimal
noncomputable section

variable (S : OMinStructure)

/-! ## 0. Coordinates -/

theorem snocPt_fst (x : Space 1) (y : ℝ) : (snocPt x y) 0 = x 0 := by
  simp [snocPt]

theorem snocPt_snd (x : Space 1) (y : ℝ) : (snocPt x y) 1 = y := by
  simp [snocPt]

theorem space_two_ext {p q : Space 2} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  funext i
  fin_cases i
  · exact h0
  · exact h1

theorem mem_vfib' {A : Set (Space 2)} {x : Space 1} {t : ℝ} :
    t ∈ vfib A x ↔ snocPt (fun _ : Fin 1 => x 0) t ∈ A := by
  rw [mem_vfib]
  rw [space1_eq x]

/-! ## 1. The fibre-wise minimum and maximum -/

/-- The index map `Fin 2 → Fin 3`, `(0,1) ↦ (0,2)`: keep the parameter, read the *value*
coordinate as the third coordinate. -/
def iVal3 : Fin 2 → Fin 3 := fun i => if (i : ℕ) = 0 then 0 else 2

theorem coordMap_iVal3 (q : Space 3) :
    coordMap iVal3 q = snocPt (fun _ : Fin 1 => q 0) (q 2) := by
  funext i
  fin_cases i <;> simp [coordMap, iVal3, snocPt]

/-- The set of triples `(x, y, z)` with `(x,z) ∈ A` and `z < y`: the witness that `y` is not the
minimum of the fibre over `x`. -/
def belowBig (A : Set (Space 2)) : Set (Space (2 + 1)) :=
  {q | snocPt (fun _ : Fin 1 => q 0) (q 2) ∈ A ∧ q 2 < q 1}

theorem definable_belowBig {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable (2 + 1) (belowBig A) := by
  have h1 : S.Definable (2 + 1)
      {q : Space (2 + 1) | snocPt (fun _ : Fin 1 => q 0) (q 2) ∈ A} := by
    have h := definable_coordMap_preimage S iVal3 hA
    convert h using 2
    ext q
    rw [coordMap_iVal3]
  have h2 : S.Definable (2 + 1) {q : Space (2 + 1) | q 2 < q 1} :=
    def_coord_lt S (n := 2 + 1) 2 1
  exact lemma_3_1_i_proof S h1 h2

/-- The set of points of `A` that are minimal in their vertical fibre. -/
def fibMinSet (A : Set (Space 2)) : Set (Space 2) :=
  A ∩ {p : Space 2 | ∀ z : Space 1, pair p z ∉ belowBig A}

/-- General coordinate reading off `pair`. -/
theorem pair_coord_left {m n : ℕ} (p : Space m) (z : Space n) (i : Fin m) :
    (pair p z) (Fin.castAdd n i) = p i := Fin.append_left p z i

/-- General coordinate reading off `pair`. -/
theorem pair_coord_right {m n : ℕ} (p : Space m) (z : Space n) (j : Fin n) :
    (pair p z) (Fin.natAdd m j) = z j := Fin.append_right p z j

theorem pair_coord_zero {p : Space 2} {z : Space 1} : (pair p z) 0 = p 0 :=
  pair_coord_left p z 0
theorem pair_coord_two {p : Space 2} {z : Space 1} : (pair p z) 2 = z 0 :=
  pair_coord_right p z 0

theorem belowBig_pair_iff {A : Set (Space 2)} {x : Space 1} {y : ℝ} {z : Space 1} :
    pair (snocPt x y) z ∈ belowBig A ↔
      (snocPt (fun _ : Fin 1 => x 0) (z 0) ∈ A ∧ z 0 < y) := by
  have h0 : (pair (snocPt x y) z) 0 = x 0 := by rw [pair_coord_zero, snocPt_fst]
  have h1 : (pair (snocPt x y) z) 1 = y := by
    rw [show (pair (snocPt x y) z) 1 = (snocPt x y) 1 from rfl, snocPt_snd]
  have h2 : (pair (snocPt x y) z) 2 = z 0 := pair_coord_two
  show (snocPt (fun _ : Fin 1 => (pair (snocPt x y) z) 0) ((pair (snocPt x y) z) 2) ∈ A) ∧
      ((pair (snocPt x y) z) 2 < (pair (snocPt x y) z) 1) ↔ _
  rw [h0, h1, h2]

theorem mem_fibMinSet {A : Set (Space 2)} {x : Space 1} {y : ℝ} :
    snocPt x y ∈ fibMinSet A ↔ (snocPt x y ∈ A ∧ ∀ t ∈ vfib A x, ¬ t < y) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun t ht hlt => ?_⟩
    have ht' : snocPt (fun _ : Fin 1 => x 0) t ∈ A := (mem_vfib' (A := A) (x := x)).mp ht
    refine h2 (fun _ : Fin 1 => t) ?_
    rw [belowBig_pair_iff]
    exact ⟨by simpa using ht', hlt⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun z hz => ?_⟩
    rw [belowBig_pair_iff] at hz
    obtain ⟨hza, hlt⟩ := hz
    exact absurd hlt (h2 _ ((mem_vfib' (A := A) (x := x)).mpr hza))

/-- The fibrewise minimum is definable. -/
theorem definable_fibMinSet {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 2 (fibMinSet A) :=
  lemma_3_1_i_proof S hA
    (definable_forallBlock S 1 (S.definable_compl (2 + 1) (definable_belowBig S hA)))

/-- The set of triples `(x, y, z)` with `(x,z) ∈ A` and `y < z`: the witness that `y` is not the
maximum of the fibre over `x`. -/
def aboveBig (A : Set (Space 2)) : Set (Space (2 + 1)) :=
  {q | snocPt (fun _ : Fin 1 => q 0) (q 2) ∈ A ∧ q 1 < q 2}

theorem definable_aboveBig {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable (2 + 1) (aboveBig A) := by
  have h1 : S.Definable (2 + 1)
      {q : Space (2 + 1) | snocPt (fun _ : Fin 1 => q 0) (q 2) ∈ A} := by
    have h := definable_coordMap_preimage S iVal3 hA
    convert h using 2
    ext q
    rw [coordMap_iVal3]
  have h2 : S.Definable (2 + 1) {q : Space (2 + 1) | q 1 < q 2} :=
    def_coord_lt S (n := 2 + 1) 1 2
  exact lemma_3_1_i_proof S h1 h2

/-- The set of points of `A` that are maximal in their vertical fibre. -/
def fibMaxSet (A : Set (Space 2)) : Set (Space 2) :=
  A ∩ {p : Space 2 | ∀ z : Space 1, pair p z ∉ aboveBig A}

theorem aboveBig_pair_iff {A : Set (Space 2)} {x : Space 1} {y : ℝ} {z : Space 1} :
    pair (snocPt x y) z ∈ aboveBig A ↔
      (snocPt (fun _ : Fin 1 => x 0) (z 0) ∈ A ∧ y < z 0) := by
  have h0 : (pair (snocPt x y) z) 0 = x 0 := by rw [pair_coord_zero, snocPt_fst]
  have h1 : (pair (snocPt x y) z) 1 = y := by
    rw [show (pair (snocPt x y) z) 1 = (snocPt x y) 1 from rfl, snocPt_snd]
  have h2 : (pair (snocPt x y) z) 2 = z 0 := pair_coord_two
  show (snocPt (fun _ : Fin 1 => (pair (snocPt x y) z) 0) ((pair (snocPt x y) z) 2) ∈ A) ∧
      ((pair (snocPt x y) z) 1 < (pair (snocPt x y) z) 2) ↔ _
  rw [h0, h1, h2]

theorem mem_fibMaxSet {A : Set (Space 2)} {x : Space 1} {y : ℝ} :
    snocPt x y ∈ fibMaxSet A ↔ (snocPt x y ∈ A ∧ ∀ t ∈ vfib A x, ¬ y < t) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun t ht hlt => ?_⟩
    have ht' : snocPt (fun _ : Fin 1 => x 0) t ∈ A := (mem_vfib' (A := A) (x := x)).mp ht
    refine h2 (fun _ : Fin 1 => t) ?_
    rw [aboveBig_pair_iff]
    exact ⟨by simpa using ht', hlt⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun z hz => ?_⟩
    rw [aboveBig_pair_iff] at hz
    obtain ⟨hza, hlt⟩ := hz
    exact absurd hlt (h2 _ ((mem_vfib' (A := A) (x := x)).mpr hza))

/-- The fibrewise maximum is definable. -/
theorem definable_fibMaxSet {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 2 (fibMaxSet A) :=
  lemma_3_1_i_proof S hA
    (definable_forallBlock S 1 (S.definable_compl (2 + 1) (definable_aboveBig S hA)))

/-- The set of quadruples `(x, g, y, z)` with `(x,y), (x,z) ∈ A`, `y < z` and `z < y + g`: the
witness that the fibre over `x` has two points at distance `< g`. -/
def closeBig (A : Set (Space 2)) : Set (Space (2 + 2)) :=
  {q | snocPt (fun _ : Fin 1 => q 0) (q 2) ∈ A ∧ snocPt (fun _ : Fin 1 => q 0) (q 3) ∈ A ∧
    q 2 < q 3 ∧ q 3 < q 2 + q 1}

/-- `Fin 2 → Fin 4` with `0 ↦ 0`, `1 ↦ 2`. -/
def iA4 : Fin 2 → Fin 4 := fun i => if (i : ℕ) = 0 then 0 else 2

/-- `Fin 2 → Fin 4` with `0 ↦ 0`, `1 ↦ 3`. -/
def iB4 : Fin 2 → Fin 4 := fun i => if (i : ℕ) = 0 then 0 else 3

theorem coordMap_iA4 (q : Space 4) :
    coordMap iA4 q = snocPt (fun _ : Fin 1 => q 0) (q 2) := by
  funext i
  fin_cases i <;> simp [coordMap, iA4, snocPt]

theorem coordMap_iB4 (q : Space 4) :
    coordMap iB4 q = snocPt (fun _ : Fin 1 => q 0) (q 3) := by
  funext i
  fin_cases i <;> simp [coordMap, iB4, snocPt]

theorem definable_closeBig {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable (2 + 2) (closeBig A) := by
  have h1 : S.Definable (2 + 2)
      {q : Space (2 + 2) | snocPt (fun _ : Fin 1 => q 0) (q 2) ∈ A} := by
    have h := definable_coordMap_preimage S iA4 hA
    convert h using 2
    ext q
    rw [coordMap_iA4]
  have h2 : S.Definable (2 + 2)
      {q : Space (2 + 2) | snocPt (fun _ : Fin 1 => q 0) (q 3) ∈ A} := by
    have h := definable_coordMap_preimage S iB4 hA
    convert h using 2
    ext q
    rw [coordMap_iB4]
  have h3 : S.Definable (2 + 2) {q : Space (2 + 2) | q 2 < q 3} :=
    def_coord_lt S (n := 2 + 2) 2 3
  have h4 : S.Definable (2 + 2) {q : Space (2 + 2) | q 3 < q 2 + q 1} :=
    def_coord_lt_add S (n := 2 + 2) 3 2 1
  have h := lemma_3_1_i_proof S (lemma_3_1_i_proof S (lemma_3_1_i_proof S h1 h2) h3) h4
  convert h using 2
  apply Set.ext
  intro q
  simp only [closeBig, mem_ofPred_eq, mem_inter_iff]
  tauto

/-- `(x, g)` such that no two fibre points over `x` are at distance `< g`. -/
def gapLower (A : Set (Space 2)) : Set (Space 2) :=
  {p : Space 2 | ∀ w : Space 2, pair p w ∉ closeBig A}

/-- The quadruples exhibiting a pair of fibre points at distance exactly `g`. -/
def attained (A : Set (Space 2)) : Set (Space (2 + 2)) :=
  {q | snocPt (fun _ : Fin 1 => q 0) (q 2) ∈ A ∧ snocPt (fun _ : Fin 1 => q 0) (q 3) ∈ A ∧
    q 2 < q 3 ∧ q 3 = q 2 + q 1}

theorem definable_attained {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable (2 + 2) (attained A) := by
  have h1 : S.Definable (2 + 2)
      {q : Space (2 + 2) | snocPt (fun _ : Fin 1 => q 0) (q 2) ∈ A} := by
    have h := definable_coordMap_preimage S iA4 hA
    convert h using 2
    ext q
    rw [coordMap_iA4]
  have h2 : S.Definable (2 + 2)
      {q : Space (2 + 2) | snocPt (fun _ : Fin 1 => q 0) (q 3) ∈ A} := by
    have h := definable_coordMap_preimage S iB4 hA
    convert h using 2
    ext q
    rw [coordMap_iB4]
  have h3 : S.Definable (2 + 2) {q : Space (2 + 2) | q 2 < q 3} :=
    def_coord_lt S (n := 2 + 2) 2 3
  have h4 : S.Definable (2 + 2) {q : Space (2 + 2) | ¬ (q 3 < q 2 + q 1)} :=
    S.definable_compl (2 + 2) (def_coord_lt_add S (n := 2 + 2) 3 2 1)
  have h5 : S.Definable (2 + 2) {q : Space (2 + 2) | ¬ (q 2 + q 1 < q 3)} :=
    S.definable_compl (2 + 2) (def_coord_add_lt S (n := 2 + 2) 2 1 3)
  have h45 : S.Definable (2 + 2) {q : Space (2 + 2) | q 3 = q 2 + q 1} := by
    have h := lemma_3_1_i_proof S h4 h5
    have hset : ({q : Space (2 + 2) | ¬ (q 3 < q 2 + q 1)} ∩
        {q : Space (2 + 2) | ¬ (q 2 + q 1 < q 3)})
        = {q : Space (2 + 2) | q 3 = q 2 + q 1} := by
      apply Set.ext
      intro q
      simp only [mem_inter_iff, mem_ofPred_eq, not_lt]
      constructor
      · rintro ⟨h1, h2⟩
        linarith
      · intro h
        exact ⟨by linarith, by linarith⟩
    rw [← hset]
    exact h
  have h := lemma_3_1_i_proof S (lemma_3_1_i_proof S (lemma_3_1_i_proof S h1 h2) h3) h45
  convert h using 2
  apply Set.ext
  intro q
  simp only [attained, mem_ofPred_eq, mem_inter_iff]
  tauto

/-- `(x, g)` where `g > 0` is the minimal distance between two points of the fibre over `x`. -/
def fibGapSet (A : Set (Space 2)) : Set (Space 2) :=
  gapLower A ∩ {p : Space 2 | ∃ w : Space 2, pair p w ∈ attained A}

/-- The fibrewise minimal gap is definable. -/
theorem definable_fibGapSet {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 2 (fibGapSet A) :=
  lemma_3_1_i_proof S
    (definable_forallBlock S 2 (S.definable_compl (2 + 2) (definable_closeBig S hA)))
    (definable_projLast S 2 (definable_attained S hA))

theorem closeBig_pair_iff {A : Set (Space 2)} {x : Space 1} {g : ℝ} {w : Space 2} :
    pair (snocPt x g) w ∈ closeBig A ↔
      (snocPt (fun _ : Fin 1 => x 0) (w 0) ∈ A ∧ snocPt (fun _ : Fin 1 => x 0) (w 1) ∈ A ∧
        w 0 < w 1 ∧ w 1 < w 0 + g) := by
  have h0 : (pair (snocPt x g) w) 0 = x 0 := by
    have h := pair_coord_left (snocPt x g) w (0 : Fin 2)
    rw [snocPt_fst] at h
    exact h
  have h1 : (pair (snocPt x g) w) 1 = g := by
    have h := pair_coord_left (snocPt x g) w (1 : Fin 2)
    rw [snocPt_snd] at h
    exact h
  have h2 : (pair (snocPt x g) w) 2 = w 0 := pair_coord_right (snocPt x g) w 0
  have h3 : (pair (snocPt x g) w) 3 = w 1 := pair_coord_right (snocPt x g) w 1
  show (snocPt (fun _ : Fin 1 => (pair (snocPt x g) w) 0) ((pair (snocPt x g) w) 2) ∈ A ∧
      snocPt (fun _ : Fin 1 => (pair (snocPt x g) w) 0) ((pair (snocPt x g) w) 3) ∈ A ∧
      (pair (snocPt x g) w) 2 < (pair (snocPt x g) w) 3 ∧
      (pair (snocPt x g) w) 3 < (pair (snocPt x g) w) 2 + (pair (snocPt x g) w) 1) ↔ _
  rw [h0, h1, h2, h3]

theorem attained_pair_iff {A : Set (Space 2)} {x : Space 1} {g : ℝ} {w : Space 2} :
    pair (snocPt x g) w ∈ attained A ↔
      (snocPt (fun _ : Fin 1 => x 0) (w 0) ∈ A ∧ snocPt (fun _ : Fin 1 => x 0) (w 1) ∈ A ∧
        w 0 < w 1 ∧ w 1 = w 0 + g) := by
  have h0 : (pair (snocPt x g) w) 0 = x 0 := by
    have h := pair_coord_left (snocPt x g) w (0 : Fin 2)
    rw [snocPt_fst] at h
    exact h
  have h1 : (pair (snocPt x g) w) 1 = g := by
    have h := pair_coord_left (snocPt x g) w (1 : Fin 2)
    rw [snocPt_snd] at h
    exact h
  have h2 : (pair (snocPt x g) w) 2 = w 0 := pair_coord_right (snocPt x g) w 0
  have h3 : (pair (snocPt x g) w) 3 = w 1 := pair_coord_right (snocPt x g) w 1
  show (snocPt (fun _ : Fin 1 => (pair (snocPt x g) w) 0) ((pair (snocPt x g) w) 2) ∈ A ∧
      snocPt (fun _ : Fin 1 => (pair (snocPt x g) w) 0) ((pair (snocPt x g) w) 3) ∈ A ∧
      (pair (snocPt x g) w) 2 < (pair (snocPt x g) w) 3 ∧
      (pair (snocPt x g) w) 3 = (pair (snocPt x g) w) 2 + (pair (snocPt x g) w) 1) ↔ _
  rw [h0, h1, h2, h3]

theorem mem_fibGapSet {A : Set (Space 2)} {x : Space 1} {g : ℝ} :
    snocPt x g ∈ fibGapSet A ↔
      ((∀ y ∈ vfib A x, ∀ z ∈ vfib A x, y < z → g ≤ z - y) ∧
        (∃ y ∈ vfib A x, ∃ z ∈ vfib A x, y < z ∧ z = y + g)) := by
  constructor
  · rintro ⟨h1, w, hw⟩
    rw [attained_pair_iff] at hw
    obtain ⟨hw1, hw2, hw3, hw4⟩ := hw
    have hw1' : w 0 ∈ vfib A x := (mem_vfib' (A := A) (x := x)).mpr (by simpa using hw1)
    have hw2' : w 1 ∈ vfib A x := (mem_vfib' (A := A) (x := x)).mpr (by simpa using hw2)
    refine ⟨fun y hy z hz hlt => ?_, w 0, hw1', w 1, hw2', hw3, hw4⟩
    by_contra hcon
    push Not at hcon
    have hy' : snocPt (fun _ : Fin 1 => x 0) y ∈ A := (mem_vfib' (A := A) (x := x)).mp hy
    have hz' : snocPt (fun _ : Fin 1 => x 0) z ∈ A := (mem_vfib' (A := A) (x := x)).mp hz
    refine h1 (snocPt (fun _ : Fin 1 => y) z) ?_
    rw [closeBig_pair_iff]
    rw [snocPt_fst, snocPt_snd]
    exact ⟨by simpa using hy', by simpa using hz', hlt, by linarith⟩
  · rintro ⟨h1, y, hy, z, hz, hlt, heq⟩
    have hy' : snocPt (fun _ : Fin 1 => x 0) y ∈ A := (mem_vfib' (A := A) (x := x)).mp hy
    have hz' : snocPt (fun _ : Fin 1 => x 0) z ∈ A := (mem_vfib' (A := A) (x := x)).mp hz
    refine ⟨fun w hw => ?_, snocPt (fun _ : Fin 1 => y) z, ?_⟩
    · rw [closeBig_pair_iff] at hw
      obtain ⟨hw1, hw2, hw3, hw4⟩ := hw
      have hw1' : w 0 ∈ vfib A x := (mem_vfib' (A := A) (x := x)).mpr (by simpa using hw1)
      have hw2' : w 1 ∈ vfib A x := (mem_vfib' (A := A) (x := x)).mpr (by simpa using hw2)
      have := h1 _ hw1' _ hw2' hw3
      linarith
    · rw [attained_pair_iff]
      rw [snocPt_fst, snocPt_snd]
      exact ⟨by simpa using hy', by simpa using hz', hlt, heq⟩

theorem snocPt_space1 (x : Space 1) (t : ℝ) :
    snocPt x t = snocPt (fun _ : Fin 1 => x 0) t := by
  rw [space1_eq x]

theorem mem_vfib_snocPt {A : Set (Space 2)} {x : Space 1} {y : ℝ} :
    y ∈ vfib A x ↔ snocPt x y ∈ A := by
  rw [mem_vfib']
  exact ⟨fun h => by rw [snocPt_space1]; exact h,
    fun h => by rw [snocPt_space1] at h; exact h⟩

/-! ## 3. The fibre-wise minimum, maximum and minimal gap on a finite fibre -/

/-- **The fibre-wise minimum exists.** -/
theorem exists_mem_fibMinSet {A : Set (Space 2)} {x : Space 1}
    (hfin : (vfib A x).Finite) (hne : (vfib A x).Nonempty) :
    ∃ y, snocPt x y ∈ fibMinSet A := by
  obtain ⟨y, hy, hmin⟩ := Set.exists_min_image (vfib A x) id hfin hne
  refine ⟨y, ?_⟩
  rw [mem_fibMinSet]
  refine ⟨(mem_vfib_snocPt).mp hy, fun t ht hlt => ?_⟩
  exact absurd (hmin t ht) (not_le.mpr hlt)

/-- **The fibre-wise maximum exists.** -/
theorem exists_mem_fibMaxSet {A : Set (Space 2)} {x : Space 1}
    (hfin : (vfib A x).Finite) (hne : (vfib A x).Nonempty) :
    ∃ y, snocPt x y ∈ fibMaxSet A := by
  obtain ⟨y, hy, hmax⟩ := Set.exists_max_image (vfib A x) id hfin hne
  refine ⟨y, ?_⟩
  rw [mem_fibMaxSet]
  refine ⟨(mem_vfib_snocPt).mp hy, fun t ht hlt => ?_⟩
  exact absurd (hmax t ht) (not_le.mpr hlt)

/-- **At most one point of the fibre is minimal.** -/
theorem fibMinSet_unique {A : Set (Space 2)} {x : Space 1} {y y' : ℝ}
    (hy : snocPt x y ∈ fibMinSet A) (hy' : snocPt x y' ∈ fibMinSet A) : y = y' := by
  rw [mem_fibMinSet] at hy hy'
  have h1 : y ∈ vfib A x := (mem_vfib_snocPt).mpr hy.1
  have h2 : y' ∈ vfib A x := (mem_vfib_snocPt).mpr hy'.1
  have h3 : ¬ (y' < y) := hy.2 y' h2
  have h4 : ¬ (y < y') := hy'.2 y h1
  linarith

/-- **At most one point of the fibre is maximal.** -/
theorem fibMaxSet_unique {A : Set (Space 2)} {x : Space 1} {y y' : ℝ}
    (hy : snocPt x y ∈ fibMaxSet A) (hy' : snocPt x y' ∈ fibMaxSet A) : y = y' := by
  rw [mem_fibMaxSet] at hy hy'
  have h1 : y ∈ vfib A x := (mem_vfib_snocPt).mpr hy.1
  have h2 : y' ∈ vfib A x := (mem_vfib_snocPt).mpr hy'.1
  have h3 : ¬ (y < y') := hy.2 y' h2
  have h4 : ¬ (y' < y) := hy'.2 y h1
  linarith

/-- **The minimal gap exists at a fibre with at least two points.** -/
theorem exists_mem_fibGapSet {A : Set (Space 2)} {x : Space 1}
    (hfin : (vfib A x).Finite) (h2 : 2 ≤ (vfib A x).ncard) :
    ∃ g, snocPt x g ∈ fibGapSet A := by
  classical
  obtain ⟨z, hz, hzm⟩ := exists_inj_of_ncard_le hfin h2
  have hne01 : z 0 ≠ z 1 := by
    intro h
    exact (by decide : (0 : Fin 2) ≠ 1) (hz h)
  have hne : ({p : ℝ × ℝ | p.1 ∈ vfib A x ∧ p.2 ∈ vfib A x ∧ p.1 < p.2}).Nonempty := by
    rcases lt_or_gt_of_ne hne01 with hlt | hlt
    · exact ⟨(z 0, z 1), hzm 0, hzm 1, hlt⟩
    · exact ⟨(z 1, z 0), hzm 1, hzm 0, hlt⟩
  have hfinP : ({p : ℝ × ℝ | p.1 ∈ vfib A x ∧ p.2 ∈ vfib A x ∧ p.1 < p.2}).Finite :=
    (hfin.prod hfin).subset (fun p hp => ⟨hp.1, hp.2.1⟩)
  obtain ⟨q, hq, hmin⟩ :=
    Set.exists_min_image {p : ℝ × ℝ | p.1 ∈ vfib A x ∧ p.2 ∈ vfib A x ∧ p.1 < p.2}
      (fun p => p.2 - p.1) hfinP hne
  refine ⟨q.2 - q.1, ?_⟩
  rw [mem_fibGapSet]
  refine ⟨fun y hy z' hz' hlt => ?_, q.1, hq.1, q.2, hq.2.1, hq.2.2, by ring⟩
  exact hmin (y, z') ⟨hy, hz', hlt⟩

/-- **At most one minimal gap.** -/
theorem fibGapSet_unique {A : Set (Space 2)} {x : Space 1} {g g' : ℝ}
    (hg : snocPt x g ∈ fibGapSet A) (hg' : snocPt x g' ∈ fibGapSet A) : g = g' := by
  rw [mem_fibGapSet] at hg hg'
  obtain ⟨h1, y, hy, z', hz', hlt, heq⟩ := hg
  obtain ⟨h1', y', hy', z2, hz2, hlt', heq'⟩ := hg'
  have ha : g ≤ g' := by
    have h := h1 y' hy' z2 hz2 hlt'
    rw [heq'] at h
    linarith
  have hb : g' ≤ g := by
    have h := h1' y hy z' hz' hlt
    rw [heq] at h
    linarith
  linarith

/-! ## 4. The cardinality bound `#F ≤ 1 + (max - min) / gap` -/

/-- **The fibre cardinality is bounded by the diameter divided by the minimal gap.**
With `n ≥ 2` points the `n - 1` consecutive gaps are each at least `gap` and add up to `hi - lo`,
so `(n - 1) * gap ≤ hi - lo`. -/
theorem ratio_bound {A : Set (Space 2)} {x : Space 1} {lo hi g : ℝ}
    (hfin : (vfib A x).Finite) (h2 : 2 ≤ (vfib A x).ncard)
    (hlo : snocPt x lo ∈ fibMinSet A) (hhi : snocPt x hi ∈ fibMaxSet A)
    (hg : snocPt x g ∈ fibGapSet A) :
    ((vfib A x).ncard : ℝ) ≤ 1 + (hi - lo) / g := by
  classical
  set F := vfib A x with hF
  set n := F.ncard with hn
  obtain ⟨z, hzmono, hzmem⟩ := exists_strictMono_enum hfin (m := n) hn.symm
  have hrange : Set.range z = F := range_eq_of_strictMono hfin hn.symm hzmono hzmem
  have hlomem : lo ∈ F := (mem_vfib_snocPt).mpr (mem_fibMinSet.mp hlo).1
  have himem : hi ∈ F := (mem_vfib_snocPt).mpr (mem_fibMaxSet.mp hhi).1
  have hlolow : ∀ t ∈ F, lo ≤ t := fun t ht => le_of_not_gt ((mem_fibMinSet.mp hlo).2 t ht)
  have hhiup : ∀ t ∈ F, t ≤ hi := fun t ht => le_of_not_gt ((mem_fibMaxSet.mp hhi).2 t ht)
  obtain ⟨hguniv, y0, hy0, z0, hz0, hlt0, heq0⟩ := mem_fibGapSet.mp hg
  have hgpos : 0 < g := by
    have h := hguniv y0 hy0 z0 hz0 hlt0
    linarith
  have hpos : 0 < n := by omega
  haveI : NeZero n := ⟨by omega⟩
  have hz0lo : z 0 = lo := by
    refine le_antisymm ?_ ?_
    · rw [← hrange] at hlomem
      obtain ⟨i, hi'⟩ := hlomem
      rw [← hi']
      exact hzmono.monotone (Fin.zero_le i)
    · have hmem : z 0 ∈ F := by rw [← hrange]; exact ⟨0, rfl⟩
      exact hlolow _ hmem
  have key : ∀ (i : ℕ) (h : i < n), lo + (i : ℝ) * g ≤ z ⟨i, h⟩ := by
    intro i
    induction i with
    | zero =>
      intro h
      have h0 : (⟨0, h⟩ : Fin n) = 0 := Fin.ext rfl
      rw [h0, hz0lo]
      simp
    | succ i ih =>
      intro h
      have hi : i < n := by omega
      have hltfin : (⟨i, hi⟩ : Fin n) < ⟨i + 1, h⟩ := Fin.mk_lt_mk.mpr (by omega)
      have hstep : g ≤ z ⟨i + 1, h⟩ - z ⟨i, hi⟩ :=
        hguniv (z ⟨i, hi⟩) (hzmem _) (z ⟨i + 1, h⟩) (hzmem _) (hzmono hltfin)
      have hprev := ih hi
      push_cast
      nlinarith [hprev, hstep]
  have hlast_lt : n - 1 < n := by omega
  have hlast := key (n - 1) hlast_lt
  have hzlast : z ⟨n - 1, hlast_lt⟩ = hi := by
    refine le_antisymm ?_ ?_
    · have hmem : z ⟨n - 1, hlast_lt⟩ ∈ F := by rw [← hrange]; exact ⟨_, rfl⟩
      exact hhiup _ hmem
    · rw [← hrange] at himem
      obtain ⟨i, hi'⟩ := himem
      rw [← hi']
      apply hzmono.monotone
      rw [Fin.le_iff_val_le_val]
      show (i : ℕ) ≤ n - 1
      have := i.isLt
      omega
  have hbound : ((n - 1 : ℕ) : ℝ) * g ≤ hi - lo := by
    rw [hzlast] at hlast
    linarith
  have hnone : ((n : ℝ) - 1) = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    ring
  have hdiv : ((n : ℝ) - 1) ≤ (hi - lo) / g := by
    rw [le_div_iff₀ hgpos, hnone]
    exact hbound
  have hgoal : (n : ℝ) ≤ 1 + (hi - lo) / g := by linarith
  simpa [hF, hn] using hgoal

/-! ## 5. The ratio function `(max - min) / gap` as a definable graph -/

theorem def_coord_mul_eq {n : ℕ} (i j k l : Fin n) :
    S.Definable n {p : Space n | p i * p j = p k - p l} := by
  have h := S.semialgebraic n
    (IsSemialgebraic.zero (MvPolynomial.X i * MvPolynomial.X j - MvPolynomial.X k
      + MvPolynomial.X l : MvPolynomial (Fin n) ℝ))
  have hset : {p : Space n | p i * p j = p k - p l}
      = {x : Space n | MvPolynomial.eval x (MvPolynomial.X i * MvPolynomial.X j
          - MvPolynomial.X k + MvPolynomial.X l) = 0} := by
    apply Set.ext
    intro p
    simp only [mem_ofPred_eq, MvPolynomial.eval_sub, MvPolynomial.eval_add,
      MvPolynomial.eval_mul, MvPolynomial.eval_X]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact h

theorem def_coord_eq_zero {n : ℕ} (i : Fin n) :
    S.Definable n {p : Space n | p i = 0} := by
  have h := S.semialgebraic n (IsSemialgebraic.zero (MvPolynomial.X i : MvPolynomial (Fin n) ℝ))
  have hset : {p : Space n | p i = 0}
      = {x : Space n | MvPolynomial.eval x (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) = 0} := by
    apply Set.ext
    intro p
    simp [MvPolynomial.eval_X]
  rw [hset]
  exact h

/-- `Fin 2 → Fin 5` selecting coordinates `0` and `2`. -/
def i02_5 : Fin 2 → Fin 5 := fun i => if (i : ℕ) = 0 then 0 else 2
/-- `Fin 2 → Fin 5` selecting coordinates `0` and `3`. -/
def i03_5 : Fin 2 → Fin 5 := fun i => if (i : ℕ) = 0 then 0 else 3
/-- `Fin 2 → Fin 5` selecting coordinates `0` and `4`. -/
def i04_5 : Fin 2 → Fin 5 := fun i => if (i : ℕ) = 0 then 0 else 4
/-- `Fin 1 → Fin 5` selecting coordinate `0`. -/
def i0_5 : Fin 1 → Fin 5 := fun _ => 0

/-- The point `(a,b,c)` of `ℝ³`. -/
def pt3 (a b c : ℝ) : Space 3 :=
  fun i => if (i : ℕ) = 0 then a else if (i : ℕ) = 1 then b else c

theorem pt3_zero (a b c : ℝ) : pt3 a b c 0 = a := by simp [pt3]
theorem pt3_one (a b c : ℝ) : pt3 a b c 1 = b := by simp [pt3]
theorem pt3_two (a b c : ℝ) : pt3 a b c 2 = c := by simp [pt3]

/-- The minimal gap at a fibre with two points is positive. -/
theorem fibGapSet_pos {A : Set (Space 2)} {x : Space 1} {g : ℝ}
    (hg : snocPt x g ∈ fibGapSet A) : 0 < g := by
  obtain ⟨h1, y, hy, z, hz, hlt, heq⟩ := mem_fibGapSet.mp hg
  have h := h1 y hy z hz hlt
  linarith

/-- A fibre with two distinct points does not lie in `countLt A 2`. -/
theorem not_mem_countLt_two {A : Set (Space 2)} {x : Space 1} {y z : ℝ}
    (hy : y ∈ vfib A x) (hz : z ∈ vfib A x) (hlt : y < z) : x ∉ countLt A 2 := by
  intro hcon
  simp only [countLt, mem_ofPred_eq] at hcon
  refine hcon ⟨fun i : Fin 2 => if (i : ℕ) = 0 then y else z, ?_, ?_⟩
  · intro i
    fin_cases i
    · simpa using hy
    · simpa using hz
  · intro i j hij heq
    fin_cases i <;> fin_cases j <;> simp_all

/-- The condition set, in `Space 5 = (x, r, lo, hi, g)`: `lo`, `hi`, `g` are the fibre-wise
minimum, maximum and minimal gap, `r * g = hi - lo`, and the fibre has at least two points. -/
def ratioBig (A : Set (Space 2)) : Set (Space (2 + 3)) :=
  {q | coordMap i02_5 q ∈ fibMinSet A ∧ coordMap i03_5 q ∈ fibMaxSet A ∧
    coordMap i04_5 q ∈ fibGapSet A ∧ q 1 * q 4 = q 3 - q 2 ∧ coordMap i0_5 q ∉ countLt A 2}

theorem definable_ratioBig {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable (2 + 3) (ratioBig A) := by
  have h1 : S.Definable (2 + 3) {q : Space (2 + 3) | coordMap i02_5 q ∈ fibMinSet A} :=
    definable_coordMap_preimage S i02_5 (definable_fibMinSet S hA)
  have h2 : S.Definable (2 + 3) {q : Space (2 + 3) | coordMap i03_5 q ∈ fibMaxSet A} :=
    definable_coordMap_preimage S i03_5 (definable_fibMaxSet S hA)
  have h3 : S.Definable (2 + 3) {q : Space (2 + 3) | coordMap i04_5 q ∈ fibGapSet A} :=
    definable_coordMap_preimage S i04_5 (definable_fibGapSet S hA)
  have h4 : S.Definable (2 + 3) {q : Space (2 + 3) | q 1 * q 4 = q 3 - q 2} :=
    def_coord_mul_eq S 1 4 3 2
  have h5 : S.Definable (2 + 3) {q : Space (2 + 3) | coordMap i0_5 q ∉ countLt A 2} :=
    S.definable_compl (2 + 3)
      (definable_coordMap_preimage S i0_5 (definable_countLt S hA 2))
  have h := lemma_3_1_i_proof S (lemma_3_1_i_proof S (lemma_3_1_i_proof S
    (lemma_3_1_i_proof S h1 h2) h3) h4) h5
  convert h using 2
  apply Set.ext
  intro q
  simp only [ratioBig, mem_ofPred_eq, mem_inter_iff]
  tauto

/-- The graph of the ratio function. -/
def ratioSet (A : Set (Space 2)) : Set (Space 2) :=
  {p : Space 2 | ∃ w : Space 3, pair p w ∈ ratioBig A}
    ∪ {p : Space 2 | coordMap (fun _ : Fin 1 => (0 : Fin 2)) p ∈ countLt A 2 ∧ p 1 = 0}

theorem definable_ratioSet {A : Set (Space 2)} (hA : S.Definable 2 A) :
    S.Definable 2 (ratioSet A) := by
  have h1 : S.Definable 2 {p : Space 2 | ∃ w : Space 3, pair p w ∈ ratioBig A} :=
    definable_projLast S 3 (definable_ratioBig S hA)
  have h2 : S.Definable 2 {p : Space 2 |
      coordMap (fun _ : Fin 1 => (0 : Fin 2)) p ∈ countLt A 2 ∧ p 1 = 0} :=
    lemma_3_1_i_proof S
      (definable_coordMap_preimage S (fun _ : Fin 1 => (0 : Fin 2))
        (definable_countLt S hA 2))
      (def_coord_eq_zero S 1)
  exact S.definable_union 2 h1 h2

/-! ## 6. The membership criterion for the ratio graph -/

theorem coord_i02 (x : Space 1) (r : ℝ) (w : Space 3) :
    coordMap i02_5 (pair (snocPt x r) w) = snocPt x (w 0) := by
  funext i
  fin_cases i
  · exact (pair_coord_left (snocPt x r) w (0 : Fin 2)).trans (snocPt_fst x r)
  · exact pair_coord_right (snocPt x r) w 0

theorem coord_i03 (x : Space 1) (r : ℝ) (w : Space 3) :
    coordMap i03_5 (pair (snocPt x r) w) = snocPt x (w 1) := by
  funext i
  fin_cases i
  · exact (pair_coord_left (snocPt x r) w (0 : Fin 2)).trans (snocPt_fst x r)
  · exact pair_coord_right (snocPt x r) w 1

theorem coord_i04 (x : Space 1) (r : ℝ) (w : Space 3) :
    coordMap i04_5 (pair (snocPt x r) w) = snocPt x (w 2) := by
  funext i
  fin_cases i
  · exact (pair_coord_left (snocPt x r) w (0 : Fin 2)).trans (snocPt_fst x r)
  · exact pair_coord_right (snocPt x r) w 2

theorem coord_i0 (x : Space 1) (r : ℝ) (w : Space 3) :
    coordMap i0_5 (pair (snocPt x r) w) = (fun _ : Fin 1 => x 0) := by
  funext i
  exact (pair_coord_left (snocPt x r) w (0 : Fin 2)).trans (snocPt_fst x r)

theorem ratio_gen_one (x : Space 1) (r : ℝ) (w : Space 3) :
    (pair (snocPt x r) w) 1 = r :=
  (show (pair (snocPt x r) w) 1 = (snocPt x r) 1 from rfl).trans (snocPt_snd x r)

theorem ratio_gen_two (x : Space 1) (r : ℝ) (w : Space 3) :
    (pair (snocPt x r) w) 2 = w 0 := pair_coord_right (snocPt x r) w 0

theorem ratio_gen_three (x : Space 1) (r : ℝ) (w : Space 3) :
    (pair (snocPt x r) w) 3 = w 1 := pair_coord_right (snocPt x r) w 1

theorem ratio_gen_four (x : Space 1) (r : ℝ) (w : Space 3) :
    (pair (snocPt x r) w) 4 = w 2 := pair_coord_right (snocPt x r) w 2

theorem ratio_q_one (x : Space 1) (r lo hi g : ℝ) :
    (pair (snocPt x r) (pt3 lo hi g)) 1 = r := by
  rw [show (pair (snocPt x r) (pt3 lo hi g)) 1 = (snocPt x r) 1 from rfl, snocPt_snd]

theorem ratio_q_two (x : Space 1) (r lo hi g : ℝ) :
    (pair (snocPt x r) (pt3 lo hi g)) 2 = lo :=
  (pair_coord_right (snocPt x r) (pt3 lo hi g) 0).trans (pt3_zero lo hi g)

theorem ratio_q_three (x : Space 1) (r lo hi g : ℝ) :
    (pair (snocPt x r) (pt3 lo hi g)) 3 = hi :=
  (pair_coord_right (snocPt x r) (pt3 lo hi g) 1).trans (pt3_one lo hi g)

theorem ratio_q_four (x : Space 1) (r lo hi g : ℝ) :
    (pair (snocPt x r) (pt3 lo hi g)) 4 = g :=
  (pair_coord_right (snocPt x r) (pt3 lo hi g) 2).trans (pt3_two lo hi g)

theorem ratio_w_zero (lo hi g : ℝ) : (pt3 lo hi g) 0 = lo := pt3_zero lo hi g
theorem ratio_w_one (lo hi g : ℝ) : (pt3 lo hi g) 1 = hi := pt3_one lo hi g
theorem ratio_w_two (lo hi g : ℝ) : (pt3 lo hi g) 2 = g := pt3_two lo hi g

/-- **Membership in the ratio graph.** -/
theorem mem_ratioSet_iff {A : Set (Space 2)} {x : Space 1} {r : ℝ} :
    snocPt x r ∈ ratioSet A ↔
      (∃ (lo hi g : ℝ), snocPt x lo ∈ fibMinSet A ∧ snocPt x hi ∈ fibMaxSet A ∧
        snocPt x g ∈ fibGapSet A ∧ r * g = hi - lo)
      ∨ (x ∈ countLt A 2 ∧ r = 0) := by
  constructor
  · intro h
    rcases h with h | h
    · obtain ⟨w, hw⟩ := h
      rw [ratioBig] at hw
      simp only [mem_ofPred_eq] at hw
      obtain ⟨hw1, hw2, hw3, hw4, hw5⟩ := hw
      rw [coord_i02] at hw1
      rw [coord_i03] at hw2
      rw [coord_i04] at hw3
      rw [coord_i0] at hw5
      refine Or.inl ⟨w 0, w 1, w 2, hw1, hw2, hw3, ?_⟩
      rw [ratio_gen_one, ratio_gen_two, ratio_gen_three, ratio_gen_four] at hw4
      exact hw4
    · obtain ⟨h1, h2⟩ := h
      refine Or.inr ⟨?_, h2⟩
      have e : coordMap (fun _ : Fin 1 => (0 : Fin 2)) (snocPt x r) = fun _ : Fin 1 => x 0 := by
        funext i
        simp [coordMap, snocPt_fst]
      rw [e] at h1
      rwa [show x = fun _ : Fin 1 => x 0 from space1_eq x] at h1
  · rintro (⟨lo, hi, g, hlo, hhi, hg, hr⟩ | ⟨h1, h2⟩)
    · refine Or.inl ⟨pt3 lo hi g, ?_⟩
      rw [ratioBig]
      simp only [mem_ofPred_eq]
      rw [coord_i02, coord_i03, coord_i04, ratio_w_zero, ratio_w_one, ratio_w_two, coord_i0]
      refine ⟨hlo, hhi, hg, ?_, ?_⟩
      · rw [ratio_q_one, ratio_q_two, ratio_q_three, ratio_q_four]
        exact hr
      · intro hcon
        obtain ⟨-, y, hy, z, hz, hlt, -⟩ := mem_fibGapSet.mp hg
        have hx : x ∉ countLt A 2 := not_mem_countLt_two hy hz hlt
        exact hx (by rwa [← space1_eq x] at hcon)
    · refine Or.inr ⟨?_, h2⟩
      have e : coordMap (fun _ : Fin 1 => (0 : Fin 2)) (snocPt x r) = fun _ : Fin 1 => x 0 := by
        funext i
        simp [coordMap, snocPt_fst]
      rw [e]
      rwa [show x = fun _ : Fin 1 => x 0 from space1_eq x]

/-! ## 7. The ratio graph is the graph of a function -/

/-- **The ratio graph meets every vertical line.** -/
theorem ratioSet_exists {A : Set (Space 2)} (hfin : ∀ x : Space 1, (vfib A x).Finite)
    (x : Space 1) : ∃ r : ℝ, snocPt x r ∈ ratioSet A := by
  classical
  by_cases h2 : 2 ≤ (vfib A x).ncard
  · have hne : (vfib A x).Nonempty := (Set.ncard_pos (hfin x)).mp (by omega)
    obtain ⟨lo, hlo⟩ := exists_mem_fibMinSet (hfin x) hne
    obtain ⟨hi, hhi⟩ := exists_mem_fibMaxSet (hfin x) hne
    obtain ⟨g, hg⟩ := exists_mem_fibGapSet (hfin x) h2
    refine ⟨(hi - lo) / g, ?_⟩
    rw [mem_ratioSet_iff]
    refine Or.inl ⟨lo, hi, g, hlo, hhi, hg, ?_⟩
    exact div_mul_cancel₀ _ (ne_of_gt (fibGapSet_pos hg))
  · refine ⟨0, ?_⟩
    rw [mem_ratioSet_iff]
    refine Or.inr ⟨?_, rfl⟩
    rw [countLt_iff (hfin x)]
    omega

/-- **The ratio graph meets every vertical line at most once.** -/
theorem ratioSet_unique {A : Set (Space 2)} {x : Space 1} {r r' : ℝ}
    (hfin : (vfib A x).Finite)
    (hr : snocPt x r ∈ ratioSet A) (hr' : snocPt x r' ∈ ratioSet A) : r = r' := by
  have key : ∀ (g : ℝ), snocPt x g ∈ fibGapSet A → 2 ≤ (vfib A x).ncard := by
    intro g hg
    obtain ⟨-, y, hy, z, hz, hlt, -⟩ := mem_fibGapSet.mp hg
    by_contra hcon
    exact not_mem_countLt_two hy hz hlt ((countLt_iff hfin 2).mpr (by omega))
  rw [mem_ratioSet_iff] at hr hr'
  rcases hr with ⟨lo, hi, g, hlo, hhi, hg, hrg⟩ | ⟨hc, h0⟩
  · rcases hr' with ⟨lo', hi', g', hlo', hhi', hg', hrg'⟩ | ⟨hc', h0'⟩
    · have e1 : lo = lo' := fibMinSet_unique hlo hlo'
      have e2 : hi = hi' := fibMaxSet_unique hhi hhi'
      have e3 : g = g' := fibGapSet_unique hg hg'
      subst e1
      subst e2
      subst e3
      have hgpos : 0 < g := fibGapSet_pos hg
      exact mul_right_cancel₀ (ne_of_gt hgpos) (by rw [hrg, hrg'])
    · exact absurd (key g hg) (by rw [countLt_iff hfin] at hc'; omega)
  · rcases hr' with ⟨lo', hi', g', hlo', hhi', hg', hrg'⟩ | ⟨hc', h0'⟩
    · exact absurd (key g' hg') (by rw [countLt_iff hfin] at hc; omega)
    · rw [h0, h0']

/-- The fibre-wise ratio: `(max - min)/gap` where the fibre has at least two points, `0` where it
has fewer. -/
def ratioVal (A : Set (Space 2)) (hfin : ∀ x : Space 1, (vfib A x).Finite) (x : Space 1) : ℝ :=
  Classical.choose (ratioSet_exists hfin x)

theorem ratioVal_mem (A : Set (Space 2)) (hfin : ∀ x : Space 1, (vfib A x).Finite)
    (x : Space 1) : snocPt x (ratioVal A hfin x) ∈ ratioSet A :=
  Classical.choose_spec (ratioSet_exists hfin x)

theorem ratioVal_eq {A : Set (Space 2)} {hfin : ∀ x : Space 1, (vfib A x).Finite}
    {x : Space 1} {r : ℝ} (hr : snocPt x r ∈ ratioSet A) : r = ratioVal A hfin x :=
  ratioSet_unique (hfin x) hr (ratioVal_mem A hfin x)

/-- The ratio as a function of the real parameter. -/
def ratioReal (A : Set (Space 2)) (hfin : ∀ x : Space 1, (vfib A x).Finite) : ℝ → ℝ :=
  fun t => ratioVal A hfin (fun _ : Fin 1 => t)

theorem snocPt_init_two_m5 (p : Space 2) : snocPt (fun _ : Fin 1 => p 0) (p 1) = p := by
  refine space_two_ext ?_ ?_
  · rw [snocPt_fst]
  · rw [snocPt_snd]

/-- **The ratio graph is the graph of the ratio function.** -/
theorem graphF_ratioReal {A : Set (Space 2)} (hfin : ∀ x : Space 1, (vfib A x).Finite) :
    graphF (ratioReal A hfin) = ratioSet A := by
  apply Set.ext
  intro p
  show p 1 = ratioVal A hfin (fun _ : Fin 1 => p 0) ↔ p ∈ ratioSet A
  constructor
  · intro h
    have hmem := ratioVal_mem A hfin (fun _ : Fin 1 => p 0)
    rw [← snocPt_init_two_m5 p, h]
    exact hmem
  · intro h
    have hmem : snocPt (fun _ : Fin 1 => p 0) (p 1) ∈ ratioSet A := by
      rw [snocPt_init_two_m5]
      exact h
    exact ratioVal_eq (hfin := hfin) hmem

/-- **The ratio function is definable.** -/
theorem definable_ratioReal {A : Set (Space 2)} (hA : S.Definable 2 A)
    (hfin : ∀ x : Space 1, (vfib A x).Finite) : S.Definable 2 (graphF (ratioReal A hfin)) := by
  rw [graphF_ratioReal hfin]
  exact definable_ratioSet S hA

/-- **The cardinality bound.** -/
theorem ncard_le_ratioReal {A : Set (Space 2)} {x : Space 1} {r : ℝ}
    (hfin : (vfib A x).Finite) (h2 : 2 ≤ (vfib A x).ncard)
    (hr : snocPt x r ∈ ratioSet A) : ((vfib A x).ncard : ℝ) ≤ 1 + r := by
  rw [mem_ratioSet_iff] at hr
  rcases hr with ⟨lo, hi, g, hlo, hhi, hg, hrg⟩ | ⟨hc, h0⟩
  · have hgpos : 0 < g := fibGapSet_pos hg
    have hbound := ratio_bound hfin h2 hlo hhi hg
    have hrg' : r = (hi - lo) / g := by
      rw [eq_div_iff (ne_of_gt hgpos)]
      exact hrg
    rw [hrg']
    exact hbound
  · rw [h0]
    rw [countLt_iff hfin] at hc
    have : ((vfib A x).ncard : ℝ) ≤ 1 := by
      have : (vfib A x).ncard ≤ 1 := by omega
      exact_mod_cast this
    linarith

/-! ## 8. The cardinality is bounded by the ratio -/

/-- **Every fibre cardinality is at most `1 + ratio`.** -/
theorem ncard_le_ratioVal {A : Set (Space 2)} (hfin : ∀ x : Space 1, (vfib A x).Finite)
    (x : Space 1) : ((vfib A x).ncard : ℝ) ≤ 1 + ratioVal A hfin x := by
  by_cases h2 : 2 ≤ (vfib A x).ncard
  · exact ncard_le_ratioReal (x := x) (r := ratioVal A hfin x) (hfin x) h2
      (ratioVal_mem A hfin x)
  · have hle : (vfib A x).ncard ≤ 1 := by omega
    have hzero : ratioVal A hfin x = 0 := by
      have hmem := ratioVal_mem A hfin x
      rw [mem_ratioSet_iff] at hmem
      rcases hmem with ⟨lo, hi, g, hlo, hhi, hg, hrg⟩ | ⟨hc, h0⟩
      · obtain ⟨-, y, hy, z, hz, hlt, -⟩ := mem_fibGapSet.mp hg
        exfalso
        exact not_mem_countLt_two hy hz hlt ((countLt_iff (hfin x) 2).mpr (by omega))
      · exact h0
    rw [hzero]
    have : ((vfib A x).ncard : ℝ) ≤ 1 := by exact_mod_cast hle
    linarith

/-! ## 9. The peak set is finite -/

/-- The cardinality bound in the shape of the real parameter. -/
theorem fibCard_le_ratioReal {A : Set (Space 2)} (hfin : ∀ x : Space 1, (vfib A x).Finite)
    (t : ℝ) : (fibCard (Z := A) t : ℝ) ≤ 1 + ratioReal A hfin t :=
  ncard_le_ratioVal hfin (fun _ : Fin 1 => t)

/-- The set of *peak points* of a family `A ⊆ ℝ²` indexed by the last coordinate: points of the
base in every neighbourhood of which the fibre cardinality is unbounded. -/
def peakSet (A : Set (Space 2)) : Set ℝ :=
  {x : ℝ | ∀ ε > 0, ∀ N : ℕ, ∃ t : ℝ, |t - x| < ε ∧ N < (fibSet (Z := A) t).ncard}

theorem mem_peakSet {A : Set (Space 2)} {x : ℝ} :
    x ∈ peakSet A ↔ ∀ ε > 0, ∀ N : ℕ, ∃ t : ℝ, |t - x| < ε ∧ N < fibCard (Z := A) t :=
  Iff.rfl

/-- **A peak point is a discontinuity of the ratio function.**  At a point where the ratio is
continuous the fibre cardinality is bounded on a neighbourhood, by
`ncard_le_ratioVal`. -/
theorem peakSet_subset_discont {A : Set (Space 2)}
    (hfin : ∀ x : Space 1, (vfib A x).Finite) :
    peakSet A ⊆ {x : ℝ | ¬ ContinuousAt (ratioReal A hfin) x} := by
  intro x₀ hpeak hcont
  rw [mem_peakSet] at hpeak
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδpos, hδ⟩ := hcont 1 (by norm_num)
  set N : ℕ := Nat.ceil (1 + (ratioReal A hfin x₀ + 1)) with hN
  obtain ⟨t, ht, hbig⟩ := hpeak δ hδpos N
  have hdist : dist t x₀ < δ := by rwa [Real.dist_eq]
  have hsmall : dist (ratioReal A hfin t) (ratioReal A hfin x₀) < 1 := hδ hdist
  rw [Real.dist_eq] at hsmall
  have hft : ratioReal A hfin t < ratioReal A hfin x₀ + 1 := by
    have := abs_lt.mp hsmall
    linarith
  have hbound := fibCard_le_ratioReal (A := A) hfin t
  have hcast : (fibCard (Z := A) t : ℝ) ≤ 1 + (ratioReal A hfin x₀ + 1) := by linarith
  have hceil : 1 + (ratioReal A hfin x₀ + 1) ≤ (N : ℝ) := Nat.le_ceil _
  have hlt : fibCard (Z := A) t < N := by
    have : (fibCard (Z := A) t : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast this
  omega

/-- **Locality off the discontinuities of the ratio.**  At every continuity point of `ratioReal`
the fibre cardinality is bounded on a neighbourhood.  Equivalently: the only points of the base at
which local boundedness can fail are the (finitely many) discontinuities of the definable ratio
function. -/
theorem exists_local_bound_off_disc {A : Set (Space 2)}
    (hfin : ∀ x : Space 1, (vfib A x).Finite) {x₀ : ℝ}
    (hcont : ContinuousAt (ratioReal A hfin) x₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
      ∀ t : ℝ, |t - x₀| < ε → (fibCard (Z := A) t) ≤ N := by
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδpos, hδ⟩ := hcont 1 (by norm_num)
  refine ⟨δ, hδpos, Nat.ceil (1 + (ratioReal A hfin x₀ + 1)), fun t ht => ?_⟩
  have hdist : dist t x₀ < δ := by rwa [Real.dist_eq]
  have hsmall : dist (ratioReal A hfin t) (ratioReal A hfin x₀) < 1 := hδ hdist
  rw [Real.dist_eq] at hsmall
  have hft : ratioReal A hfin t < ratioReal A hfin x₀ + 1 := by
    have := abs_lt.mp hsmall
    linarith
  have hbound := fibCard_le_ratioReal (A := A) hfin t
  have hceil : 1 + (ratioReal A hfin x₀ + 1) ≤ ((Nat.ceil (1 + (ratioReal A hfin x₀ + 1)) : ℕ) : ℝ) :=
    Nat.le_ceil _
  have : (fibCard (Z := A) t : ℝ) < ((Nat.ceil (1 + (ratioReal A hfin x₀ + 1)) : ℕ) : ℝ) := by
    linarith
  exact_mod_cast this.le

/-- **The peak set of a definable family of finite subsets of `ℝ` is finite.**

This is the sharp form of the residual problem: uniform finiteness (`FibreCard`'s absence of peak
points) can fail only at a finite set of parameters.  The proof uses no cell decomposition and no
normal points: the fibre-wise ratio `(max - min)/minimal gap` is a definable function dominating
the cardinality, and a definable `ℝ → ℝ` has finitely many discontinuities (van den Dries,
*Tame Topology and O-minimal Structures*, Theorem 3.1.2). -/
theorem peakSet_finite {A : Set (Space 2)} (hA : S.Definable 2 A)
    (hfin : ∀ t : ℝ, (fibSet (Z := A) t).Finite) : (peakSet A).Finite := by
  have hfin' : ∀ x : Space 1, (vfib A x).Finite := fun x => hfin (x 0)
  have hsub := peakSet_subset_discont (A := A) hfin'
  exact (finite_discontinuities S (definable_ratioReal S hA hfin')).subset hsub

/-! ## 10. The complement of the peak set is locally bounded -/

/-- The `Space 1` and the `ℝ` encodings of a fibre have the same cardinality. -/
theorem ncard_fiber_eq_fibCardPK {A : Set (Space 2)} (x : Space 1) :
    (fiber (m := 1) (n := 1) A x).ncard = (fibSet (Z := A) (x 0)).ncard := by
  rw [← ncard_vfib_eq A x]
  rfl

/-- **A non-peak is a point of local boundedness.** -/
theorem not_mem_peakSet_iff {A : Set (Space 2)} {x : ℝ} :
    x ∉ peakSet A ↔ ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
      ∀ t : ℝ, |t - x| < ε → (fibSet (Z := A) t).ncard ≤ N := by
  have key : ∀ (N : ℕ) (ε : ℝ), ¬ (∃ t : ℝ, |t - x| < ε ∧ N < (fibSet (Z := A) t).ncard) ↔
      ∀ t : ℝ, |t - x| < ε → (fibSet (Z := A) t).ncard ≤ N := by
    intro N ε
    constructor
    · rintro h t ht
      by_contra hlt
      exact h ⟨t, ht, by omega⟩
    · rintro h ⟨t, ht, hlt⟩
      exact absurd hlt (by have := h t ht; omega)
  constructor
  · intro h
    by_contra hcon
    apply h
    intro ε hε N
    by_contra hno
    exact hcon ⟨ε, hε, N, (key N ε).mp hno⟩
  · rintro ⟨ε, hεpos, N, hN⟩ hpeak
    obtain ⟨t, ht, hbig⟩ := hpeak ε hεpos N
    exact absurd (hN t ht) (by omega)

/-- **A peak has no neighbourhood of bounded fibre cardinality.**  Consequently "the cardinality
is bounded near every peak" is the same statement as "there are no peaks": the finiteness of the
peak set does not by itself reduce the problem. -/
theorem peakSet_not_locally_bounded {A : Set (Space 2)} {x : ℝ} (hx : x ∈ peakSet A) :
    ¬ ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
      ∀ t : ℝ, |t - x| < ε → (fibSet (Z := A) t).ncard ≤ N :=
  fun h => (not_mem_peakSet_iff.mpr h) hx

/-! ## 11. Uniform finiteness only needs a bound near the peaks -/

/-- **A repackaging of peak-freeness, located at the peaks.**

For a definable family of finite subsets of `ℝ`, this asks that the fibre cardinality be bounded
on a neighbourhood of each of the finitely many *peak* points (`peakSet_finite`), and bounded near
infinity.

WARNING (this is why the notion of peak is the honest residue): by definition a peak has *no*
neighbourhood of bounded cardinality (`peakSet_not_locally_bounded` below), so the first conjunct
here is *equivalent* to the peak set being empty.  `peakSet_finite` therefore locates the
difficulty at finitely many points of the base but does not by itself weaken the hypothesis. -/
def NoPeakSharpPeak (S : OMinStructure) : Prop :=
  ∀ (A : Set (Space 2)), S.Definable 2 A → (∀ t : ℝ, (fibSet (Z := A) t).Finite) →
    (∀ x ∈ peakSet A, ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
      ∀ t : ℝ, |t - x| < ε → (fibSet (Z := A) t).ncard ≤ N) ∧
    (∃ R : ℝ, ∃ N : ℕ, ∀ s : ℝ, R < |s| → (fibSet (Z := A) s).ncard ≤ N)

/-- **Bounded near the finitely many peaks and near infinity gives a global bound.** -/
theorem exists_bound_of_peak_bound {A : Set (Space 2)} (hA : S.Definable 2 A)
    (hfin : ∀ t : ℝ, (fibSet (Z := A) t).Finite)
    (hP : ∀ x ∈ peakSet A, ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
      ∀ t : ℝ, |t - x| < ε → (fibSet (Z := A) t).ncard ≤ N)
    (hinf : ∃ R : ℝ, ∃ N : ℕ, ∀ s : ℝ, R < |s| → (fibSet (Z := A) s).ncard ≤ N) :
    ∃ M : ℕ, ∀ t : ℝ, (fibSet (Z := A) t).ncard ≤ M := by
  classical
  choose eps hmid using hP
  choose Nb hNb using fun x hx => (hmid x hx).2
  have heps : ∀ (x : ℝ) (hx : x ∈ peakSet A), 0 < eps x hx := fun x hx => (hmid x hx).1
  have hPfin : (peakSet A).Finite := peakSet_finite S hA hfin
  obtain ⟨R, Ninf, hR⟩ := hinf
  -- totalize the chosen data
  set epsT : ℝ → ℝ := fun x => if hx : x ∈ peakSet A then eps x hx else 1 with hepsT
  set NbT : ℝ → ℕ := fun x => if hx : x ∈ peakSet A then Nb x hx else 0 with hNbT
  have hepsT' : ∀ (x : ℝ) (hx : x ∈ peakSet A), epsT x = eps x hx := fun x hx => dite_eq_left hx
  have hNbT' : ∀ (x : ℝ) (hx : x ∈ peakSet A), NbT x = Nb x hx := fun x hx => dite_eq_left hx
  set U : Set ℝ := ⋃ x ∈ peakSet A, Set.Ioo (x - epsT x) (x + epsT x) with hU
  set K : Set ℝ := Set.Icc (-R) R \ U with hK
  -- the peak neighbourhoods bound the count on `U`
  have hUbound : ∀ t ∈ U, (fibSet (Z := A) t).ncard ≤ hPfin.toFinset.sup NbT := by
    intro t ht
    obtain ⟨x, hxP, htx⟩ := mem_iUnion₂.mp ht
    have h1 : x - epsT x < t := htx.1
    have h2 : t < x + epsT x := htx.2
    rw [hepsT' x hxP] at h1 h2
    have hb := hNb x hxP t (by
      rw [abs_lt]
      constructor <;> linarith)
    calc (fibSet (Z := A) t).ncard ≤ Nb x hxP := hb
      _ = NbT x := (hNbT' x hxP).symm
      _ ≤ hPfin.toFinset.sup NbT := Finset.le_sup (hPfin.mem_toFinset.mpr hxP)
  -- off the peaks, local boundedness
  have hloc : ∀ y ∈ K, ∃ ε > 0, ∃ N : ℕ,
      ∀ t ∈ K, |t - y| < ε → (fibSet (Z := A) t).ncard ≤ N := by
    intro y hy
    have hyP : y ∉ peakSet A := fun hc => hy.2 (mem_iUnion₂.mpr ⟨y, hc, by
      refine Set.mem_Ioo.mpr ⟨?_, ?_⟩
      · have := heps y hc
        rw [hepsT' y hc]
        linarith
      · have := heps y hc
        rw [hepsT' y hc]
        linarith⟩)
    obtain ⟨ε, hε, N, hN⟩ := not_mem_peakSet_iff.mp hyP
    exact ⟨ε, hε, N, fun t _ ht => hN t ht⟩
  have hopen : IsOpen U := by
    rw [hU]
    exact isOpen_iUnion fun x => isOpen_iUnion fun _ => isOpen_Ioo
  have hKc : IsCompact K := by
    have hclosed : IsClosed K := by
      rw [hK]
      exact isClosed_Icc.inter hopen.isClosed_compl
    exact isCompact_Icc.of_isClosed_subset hclosed (fun x hx => hx.1)
  obtain ⟨NK, hNK⟩ := exists_ncard_bound_of_isCompact hKc hloc
  refine ⟨max NK (max (hPfin.toFinset.sup NbT) Ninf), fun t => ?_⟩
  by_cases ht : t ∈ Set.Icc (-R) R
  · by_cases htU : t ∈ U
    · refine le_trans (hUbound t htU) ?_
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (hNK t ⟨ht, htU⟩) (le_max_left _ _)
  · have hgt : R < |t| := by
      rw [lt_abs]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    refine le_trans (hR t hgt) ?_
    exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- **Uniform finiteness of finite fibres, from a bound near the peaks.** -/
theorem u1_of_peak_bound {A : Set (Space 2)} (hA : S.Definable 2 A)
    (hfin : ∀ x : Space 1, (fiber (m := 1) (n := 1) A x).Finite)
    (hP : ∀ x ∈ peakSet A, ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
      ∀ t : ℝ, |t - x| < ε → (fibSet (Z := A) t).ncard ≤ N)
    (hinf : ∃ R : ℝ, ∃ N : ℕ, ∀ s : ℝ, R < |s| → (fibSet (Z := A) s).ncard ≤ N) :
    ∃ M : ℕ, ∀ x : Space 1, (fiber (m := 1) (n := 1) A x).ncard ≤ M := by
  have hfin' : ∀ t : ℝ, (fibSet (Z := A) t).Finite := by
    intro t
    have h := (finite_vfib_iff A (fun _ : Fin 1 => t)).mpr (hfin (fun _ : Fin 1 => t))
    simpa [vfib] using h
  obtain ⟨M, hM⟩ := exists_bound_of_peak_bound S hA hfin' hP hinf
  exact ⟨M, fun x => by rw [ncard_fiber_eq_fibCardPK]; exact hM (x 0)⟩

/-- **The target `u1` of §3 follows from `NoPeakSharpPeak`.** -/
theorem u1_of_noPeakSharp (h : NoPeakSharpPeak S) {A : Set (Space 2)} (hA : S.Definable 2 A)
    (hfin : ∀ x : Space 1, (fiber (m := 1) (n := 1) A x).Finite) :
    ∃ M : ℕ, ∀ x : Space 1, (fiber (m := 1) (n := 1) A x).ncard ≤ M := by
  have hfin' : ∀ t : ℝ, (fibSet (Z := A) t).Finite := by
    intro t
    have h := (finite_vfib_iff A (fun _ : Fin 1 => t)).mpr (hfin (fun _ : Fin 1 => t))
    simpa [vfib] using h
  obtain ⟨hP, hinf⟩ := h A hA hfin'
  exact u1_of_peak_bound S hA hfin hP hinf

/-! ## 12. Uniform finiteness from the absence of peaks -/

/-- **The residual hypothesis.**  For every definable family of finite subsets of `ℝ` the fibre
cardinality is bounded on a neighbourhood of every point of the base, and bounded near infinity.

The first half is the negation of "there is a peak point", the exact missing input identified by
`FibreCard.ncard_bounded_or_peak`.  The second half is the first half for the family after the
base change `x ↦ x/(1+|x|)`, a definable bijection `ℝ → (-1,1)` preserving the fibres that turns
`±∞` into the two points `∓1`. -/
def NoPeakPeak (S : OMinStructure) : Prop :=
  ∀ (A : Set (Space 2)), S.Definable 2 A → (∀ t : ℝ, (fibSet (Z := A) t).Finite) →
    (∀ t : ℝ, ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
      ∀ s : ℝ, |s - t| < ε → (fibSet (Z := A) s).ncard ≤ N) ∧
    (∃ R : ℝ, ∃ N : ℕ, ∀ s : ℝ, R < |s| → (fibSet (Z := A) s).ncard ≤ N)

/-- **Uniform finiteness of finite fibres, from the absence of peaks.**  This is the target `u1`
of §3 reduced to the pointwise statement `NoPeakPeak`. -/
theorem u1_of_noPeak (h : NoPeakPeak S) {A : Set (Space 2)} (hA : S.Definable 2 A)
    (hfin : ∀ x : Space 1, (fiber (m := 1) (n := 1) A x).Finite) :
    ∃ M : ℕ, ∀ x : Space 1, (fiber (m := 1) (n := 1) A x).ncard ≤ M := by
  classical
  have hfin' : ∀ t : ℝ, (fibSet (Z := A) t).Finite := by
    intro t
    have h := (finite_vfib_iff A (fun _ : Fin 1 => t)).mpr (hfin (fun _ : Fin 1 => t))
    simpa [vfib] using h
  obtain ⟨hloc, R, Ninf, hinf⟩ := h A hA hfin'
  have hnopeak : ∀ x ∈ Set.Icc (-R) R, ¬ ∀ ε > 0, ∀ N : ℕ,
      ∃ t ∈ Set.Icc (-R) R, |t - x| < ε ∧ N < (fibSet (Z := A) t).ncard := by
    intro x _ hpeak
    obtain ⟨ε, hεpos, N, hN⟩ := hloc x
    obtain ⟨t, -, ht, hbig⟩ := hpeak ε hεpos N
    exact absurd (hN t ht) (by omega)
  have hbound : ∃ N : ℕ, ∀ t ∈ Set.Icc (-R) R, (fibSet (Z := A) t).ncard ≤ N := by
    rcases ncard_bounded_or_peak (Z := A) (u := -R) (v := R) with hb | hp
    · exact hb
    · obtain ⟨x, hx, hpx⟩ := hp
      exact absurd hpx (hnopeak x hx)
  obtain ⟨N₁, hN₁⟩ := hbound
  refine ⟨max N₁ Ninf, fun x => ?_⟩
  rw [ncard_fiber_eq_fibCardPK]
  by_cases hx : |x 0| ≤ R
  · exact le_trans (hN₁ _ (Set.mem_Icc.mpr (abs_le.mp hx))) (le_max_left _ _)
  · push Not at hx
    exact le_trans (hinf _ hx) (le_max_right _ _)

/-- **Every uniform fibre bound gives peak-freeness.** -/
theorem noPeak_of_u1
    (h : ∀ (A : Set (Space 2)), S.Definable 2 A →
      (∀ x : Space 1, (fiber (m := 1) (n := 1) A x).Finite) →
      ∃ M : ℕ, ∀ x : Space 1, (fiber (m := 1) (n := 1) A x).ncard ≤ M) : NoPeakPeak S := by
  classical
  intro A hA hfin
  have hfin1 : ∀ x : Space 1, (fiber (m := 1) (n := 1) A x).Finite := by
    intro x
    exact (finite_vfib_iff A x).mp (by simpa [vfib] using hfin (x 0))
  obtain ⟨M, hM⟩ := h A hA hfin1
  have hcard : ∀ t : ℝ, (fibSet (Z := A) t).ncard ≤ M := fun t => by
    have h := hM (fun _ : Fin 1 => t)
    rwa [ncard_fiber_eq_fibCardPK] at h
  exact ⟨fun t => ⟨1, one_pos, M, fun s _ => hcard s⟩, ⟨0, M, fun s _ => hcard s⟩⟩

/-- **Uniform finiteness (`u1`) is equivalent to the absence of peak points.**  This is the
machine-checked form of the last paragraph of `FibreCard.lean`: the remaining content of §3 is
exactly the statement that a definable family of finite subsets of `ℝ` has no peak. -/
theorem u1_iff_noPeak :
    NoPeakPeak S ↔ ∀ (A : Set (Space 2)), S.Definable 2 A →
      (∀ x : Space 1, (fiber (m := 1) (n := 1) A x).Finite) →
      ∃ M : ℕ, ∀ x : Space 1, (fiber (m := 1) (n := 1) A x).ncard ≤ M :=
  ⟨fun h A hA hfin => u1_of_noPeak S h hA hfin, fun h => noPeak_of_u1 S h⟩

/-! ## 13. The residue in its sharpest form: bound the count at the discontinuities of the ratio -/

/-- **The residue, with the finite candidate set named.**

Since `exists_local_bound_off_disc` shows that the fibre cardinality is bounded on a
neighbourhood of every *continuity* point of the definable ratio function, the only places where
local boundedness of the fibre cardinality can fail are the finitely many discontinuities of
`ratioReal A hfin`.  This predicate asks for a bound exactly there (and near infinity).

It is *not* self-contradictory, unlike a bound "at the peaks" (`peakSet_not_locally_bounded`): a
discontinuity of the ratio need not be a peak (two sheets merging produce one, as in
`FibreCard`'s counterexample `A = {y = 0} ∪ {y = x}`).  Proved equivalent to `u1` below. -/
def PeakResidue (S : OMinStructure) : Prop :=
  ∀ (A : Set (Space 2)) (hA : S.Definable 2 A) (hfin : ∀ x : Space 1, (vfib A x).Finite),
    (∀ x : ℝ, ¬ ContinuousAt (ratioReal A hfin) x → ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
      ∀ t : ℝ, |t - x| < ε → (fibCard (Z := A) t) ≤ N) ∧
    (∃ R : ℝ, ∃ N : ℕ, ∀ s : ℝ, R < |s| → (fibCard (Z := A) s) ≤ N)

/-- **`PeakResidue` gives `NoPeakPeak`.** -/
theorem noPeak_of_peakResidue (h : PeakResidue S) : NoPeakPeak S := by
  intro A hA hfin
  have hfin' : ∀ x : Space 1, (vfib A x).Finite := fun x => hfin (x 0)
  obtain ⟨hdisc, hinf⟩ := h A hA hfin'
  refine ⟨fun t => ?_, hinf⟩
  by_cases hc : ContinuousAt (ratioReal A hfin') t
  · obtain ⟨ε, hε, N, hN⟩ := exists_local_bound_off_disc (A := A) hfin' hc
    exact ⟨ε, hε, N, fun s hs => hN s hs⟩
  · exact hdisc t hc

/-- **The target `u1` of §3 follows from `PeakResidue`.** -/
theorem u1_of_peakResidue (h : PeakResidue S) {A : Set (Space 2)} (hA : S.Definable 2 A)
    (hfin : ∀ x : Space 1, (fiber (m := 1) (n := 1) A x).Finite) :
    ∃ M : ℕ, ∀ x : Space 1, (fiber (m := 1) (n := 1) A x).ncard ≤ M :=
  u1_of_noPeak S (noPeak_of_peakResidue S h) hA hfin

/-- **`u1` gives `PeakResidue`.** -/
theorem peakResidue_of_u1
    (h : ∀ (A : Set (Space 2)), S.Definable 2 A →
      (∀ x : Space 1, (fiber (m := 1) (n := 1) A x).Finite) →
      ∃ M : ℕ, ∀ x : Space 1, (fiber (m := 1) (n := 1) A x).ncard ≤ M) : PeakResidue S := by
  intro A hA hfin
  have hfin1 : ∀ x : Space 1, (fiber (m := 1) (n := 1) A x).Finite := by
    intro x
    exact (finite_vfib_iff A x).mp (by simpa [vfib] using hfin x)
  obtain ⟨M, hM⟩ := h A hA hfin1
  have hcard : ∀ t : ℝ, (fibCard (Z := A) t) ≤ M := fun t => by
    have hh := hM (fun _ : Fin 1 => t)
    rwa [ncard_fiber_eq_fibCardPK] at hh
  exact ⟨fun x _ => ⟨1, one_pos, M, fun t _ => hcard t⟩, ⟨0, M, fun s _ => hcard s⟩⟩

/-- **Uniform finiteness is equivalent to `PeakResidue`**: a bound at the finitely many
discontinuities of the definable ratio function, plus a bound near infinity, is exactly the
remaining content of §3. -/
theorem u1_iff_peakResidue :
    PeakResidue S ↔ ∀ (A : Set (Space 2)), S.Definable 2 A →
      (∀ x : Space 1, (fiber (m := 1) (n := 1) A x).Finite) →
      ∃ M : ℕ, ∀ x : Space 1, (fiber (m := 1) (n := 1) A x).ncard ≤ M :=
  ⟨fun h A hA hfin => u1_of_peakResidue S h hA hfin, fun h => peakResidue_of_u1 S h⟩

end
end CountingOMinimal

#print axioms CountingOMinimal.definable_fibMinSet
#print axioms CountingOMinimal.definable_fibMaxSet
#print axioms CountingOMinimal.definable_fibGapSet
#print axioms CountingOMinimal.ratio_bound
#print axioms CountingOMinimal.definable_ratioSet
#print axioms CountingOMinimal.graphF_ratioReal
#print axioms CountingOMinimal.exists_local_bound_off_disc
#print axioms CountingOMinimal.peakSet_finite
#print axioms CountingOMinimal.not_mem_peakSet_iff
#print axioms CountingOMinimal.exists_bound_of_peak_bound
#print axioms CountingOMinimal.u1_of_peak_bound
#print axioms CountingOMinimal.u1_of_noPeakSharp
#print axioms CountingOMinimal.u1_of_noPeak
#print axioms CountingOMinimal.peakSet_not_locally_bounded
#print axioms CountingOMinimal.noPeak_of_u1
#print axioms CountingOMinimal.u1_iff_noPeak
#print axioms CountingOMinimal.noPeak_of_peakResidue
#print axioms CountingOMinimal.u1_of_peakResidue
#print axioms CountingOMinimal.peakResidue_of_u1
#print axioms CountingOMinimal.u1_iff_peakResidue
