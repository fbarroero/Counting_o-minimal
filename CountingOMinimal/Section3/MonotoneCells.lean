/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# §3: a monotone cell decomposition — cells whose slices are order-connected, and separate monotonicity

Paper context: §3 (Definition 3.3, Theorem 3.6), used in §5 for the finiteness of `H^d` (route (a) of
`docs/plan.md`).

Two unconditional refinement theorems, in every dimension and with no hypotheses on the definable
data:

* `coordinateConnectedRefinement_all : ∀ n, CoordinateConnectedRefinement S n` — every cell admits a
  finite *subcell* partition into cells `B` that are `CoordinateSlicesOrdConnected`: for every
  coordinate direction `i` and every point `x`, the fibre `{t | update x i t ∈ B}` is an interval
  (order-connected).  Infinite `EReal` band endpoints are handled (`ccEK`, `Fbot`/`Gtop` splittings).
  Cell induction uses the geometric lifts `coordinateSlicesOrdConnected_graphSet` and
  `coordinateSlicesOrdConnected_ivlSet`.
* `exists_separatelyMonotoneFamily_subcellPartition` — for any definable target `T ⊆ Space n` and any
  finite family of definable functions on it, there is a finite subcell partition of `T` such that
  every cell is coordinate-slices order-connected **and every function of the family is separately
  monotone or antitone on every cell** (`SeparatelyMonotoneOn`).  Route: a `C¹` refinement with
  one-signed partial derivatives (`exists_c1OneSign_subcellPartition_adapted`), then the geometric
  refinement, then `separatelyMonotoneOn_of_oneSigned_partialDeriv` (order-connected slices plus a
  one-signed derivative give monotonicity of the slice).
* Variants: `exists_uniformlySeparatelyMonotoneFamily_subcellPartition` (one fixed direction per
  coordinate, for reflection arguments) and `exists_boundedSeparatelyMonotoneFamily_subcellPartition`
  (bounded image, with boundedness an explicit hypothesis — it is *not* inferred from monotonicity).

This is ingredient (a3) of the telescoping route to `H^d`-finiteness: it turns an arbitrary bounded
definable `d`-cell into finitely many cells on which the defining functions are bounded and separately
monotone, which is exactly what a slab covering estimate consumes
(`Section5/FiniteCoverMeasure.lean`).

Provenance: swarm `smxg1v05h`, member m4; every declaration prints only
[propext, Classical.choice, Quot.sound].
-/
import CountingOMinimal.Section3.C1Band

open Set Function Filter Topology
open scoped ContDiff

namespace CountingOMinimal.MonotoneCells

noncomputable section

open CountingOMinimal
open CountingOMinimal.DefinableFDeriv

variable {S : OMinStructure}

/-- Updating the last coordinate of `snocPt x t` is the same as changing `t`. -/
lemma update_snocPt_last {n : ℕ} (x : Space n) (t s : ℝ) :
    Function.update (snocPt x t) (Fin.last n) s = snocPt x s := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [snocPt]
  · simp [snocPt, Fin.castSucc_ne_last]

/-- Vertical fibres of cells are order-connected, in every dimension and for
cells of every index. -/
lemma ordConnected_verticalSlice_of_isCell {n d : ℕ} {C : Set (Space (n + 1))}
    (hC : IsCell S (n + 1) C d) (x : Space n) :
    {t : ℝ | snocPt x t ∈ C}.OrdConnected := by
  cases hC with
  | point r =>
      constructor
      intro a ha b hb z hz
      have ha' : a = r := by
        have h := ha
        change (snocPt x a) 0 = r at h
        simpa [snocPt] using h
      have hb' : b = r := by
        have h := hb
        change (snocPt x b) 0 = r at h
        simpa [snocPt] using h
      have hz' : z = r := by linarith [hz.1, hz.2]
      change (snocPt x z) 0 = r
      simpa [snocPt] using hz'
  | interval a b hab =>
      constructor
      intro u hu v hv z hz
      change (a : EReal) < ((snocPt x z) 0 : EReal) ∧
        ((snocPt x z) 0 : EReal) < b
      change (a : EReal) < (u : EReal) ∧ (u : EReal) < b at hu
      change (a : EReal) < (v : EReal) ∧ (v : EReal) < b at hv
      change (a : EReal) < (z : EReal) ∧ (z : EReal) < b
      constructor
      · exact lt_of_lt_of_le hu.1 (by exact_mod_cast hz.1)
      · exact lt_of_le_of_lt (by exact_mod_cast hz.2) hv.2
  | graph hX hf hd =>
      constructor
      intro a ha b hb z hz
      simp only [mem_setOf_eq, init_snocPt, lastCoord_snocPt] at ha hb ⊢
      have haz : a = z := by linarith [ha.2, hb.2, hz.1, hz.2]
      rw [← haz]
      exact ha
  | ivl hX hf hg hfd hgd hfg =>
      constructor
      intro a ha b hb z hz
      simp only [mem_setOf_eq, init_snocPt, lastCoord_snocPt] at ha hb ⊢
      refine ⟨ha.1, ?_, ?_⟩
      · exact lt_of_lt_of_le ha.2.1 (by exact_mod_cast hz.1)
      · exact lt_of_le_of_lt (by exact_mod_cast hz.2) hb.2.2

/-- The strict negative locus of a definable scalar function is definable. -/
lemma definable_negative_of_graphOn {n : ℕ} {g : Space n → ℝ}
    (hg : S.Definable (n + 1) (graphOn g)) : S.Definable n {p | g p < 0} := by
  have hlast : S.Definable (n + 1) {p : Space (n + 1) | lastCoord p < 0} :=
    definable_lt_const_coord (S := S) (N := n + 1) 0 (Fin.last n)
  have hinter : S.Definable (n + 1) (graphOn g ∩ {p | lastCoord p < 0}) :=
    lemma_3_1_i_proof S hg hlast
  have hp := definable_projLast (S := S) (m := n) 1 hinter
  have hset : {x : Space n | ∃ z : Space 1, pair x z ∈
      (graphOn g ∩ {p | lastCoord p < 0})} = {p | g p < 0} := by
    ext x
    constructor
    · rintro ⟨z, hz, hneg⟩
      change g (init (pair x z)) = lastCoord (pair x z) at hz
      rw [init_pair_one, lastCoord_pair_one] at hz
      change lastCoord (pair x z) < 0 at hneg
      rw [lastCoord_pair_one] at hneg
      change g x < 0
      rwa [hz]
    · intro hx
      refine ⟨fun _ => g x, ?_, ?_⟩
      · change g (init (pair x (fun _ => g x))) = lastCoord (pair x (fun _ => g x))
        rw [init_pair_one, lastCoord_pair_one]
      · change lastCoord (pair x (fun _ => g x)) < 0
        rw [lastCoord_pair_one]
        exact hx
  rwa [hset] at hp

/-- A function is either nonnegative everywhere on `C` or nonpositive
everywhere on `C`. -/
def OneSignOn {n : ℕ} (g : Space n → ℝ) (C : Set (Space n)) : Prop :=
  (∀ p ∈ C, 0 ≤ g p) ∨ (∀ p ∈ C, g p ≤ 0)

lemma OneSignOn.mono {n : ℕ} {g : Space n → ℝ} {C D : Set (Space n)}
    (h : OneSignOn g C) (hD : D ⊆ C) : OneSignOn g D :=
  h.imp (fun hp p hpD => hp p (hD hpD)) (fun hp p hpD => hp p (hD hpD))

/-- A finite family of cells partitioning a given cell (or definable target). -/
def IsSubcellPartition (S : OMinStructure) (n : ℕ) (C : Set (Space n))
    (D : Finset (Set (Space n))) : Prop :=
  (∀ B ∈ D, ∃ e : ℕ, IsCell S n B e ∧ B ⊆ C) ∧
    (∀ B ∈ D, ∀ B' ∈ D, B ≠ B' → Disjoint B B') ∧
    (∀ p ∈ C, ∃ B ∈ D, p ∈ B)

lemma IsSubcellPartition.biUnion {n : ℕ} {C : Set (Space n)}
    {D : Finset (Set (Space n))} (hD : IsSubcellPartition S n C D)
    {E : Set (Space n) → Finset (Set (Space n))}
    (hE : ∀ B ∈ D, IsSubcellPartition S n B (E B)) :
    IsSubcellPartition S n C (D.biUnion E) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨B, hBD, hAE⟩ := Finset.mem_biUnion.mp hA
    obtain ⟨e, hAcell, hAB⟩ := (hE B hBD).1 A hAE
    obtain ⟨e', hBcell, hBC⟩ := hD.1 B hBD
    exact ⟨e, hAcell, hAB.trans hBC⟩
  · intro A hA A' hA' hne
    obtain ⟨B, hBD, hAE⟩ := Finset.mem_biUnion.mp hA
    obtain ⟨B', hBD', hAE'⟩ := Finset.mem_biUnion.mp hA'
    by_cases hBB : B = B'
    · subst B'
      exact (hE B hBD).2.1 A hAE A' hAE' hne
    · have hdis := hD.2.1 B hBD B' hBD' hBB
      have hsub := (hE B hBD).1 A hAE
      have hsub' := (hE B' hBD').1 A' hAE'
      obtain ⟨e, hAe, hAB⟩ := hsub
      obtain ⟨e', hAe', hAB'⟩ := hsub'
      exact hdis.mono hAB hAB'
  · intro p hp
    obtain ⟨B, hBD, hpB⟩ := hD.2.2 p hp
    obtain ⟨A, hAE, hpA⟩ := (hE B hBD).2.2 p hpB
    exact ⟨A, Finset.mem_biUnion.mpr ⟨B, hBD, hAE⟩, hpA⟩

lemma differentiableAt_snocPt {n : ℕ} (x : Space n) (t : ℝ) :
    DifferentiableAt ℝ (fun s : ℝ => snocPt x s) t := by
  have hc : ContDiff ℝ 1 (fun s : ℝ => snocPt x s) := by
    rw [← contDiffOn_univ]
    exact BandStep.contDiffOn_snocPt_one contDiffOn_const contDiffOn_id
  exact (hc.differentiable (by norm_num)).differentiableAt

lemma contDiffOn_verticalSlice {n : ℕ} {f : Space (n + 1) → ℝ}
    {C : Set (Space (n + 1))} (hf : ContDiffOn ℝ 1 f C) (x : Space n) :
    ContDiffOn ℝ 1 (fun t : ℝ => f (snocPt x t)) {t : ℝ | snocPt x t ∈ C} := by
  have hc : ContDiff ℝ 1 (fun s : ℝ => snocPt x s) := by
    rw [← contDiffOn_univ]
    exact BandStep.contDiffOn_snocPt_one contDiffOn_const contDiffOn_id
  exact hf.comp hc.contDiffOn (fun _ ht => ht)

lemma differentiableAt_verticalSlice_of_mem_interior {n : ℕ}
    {f : Space (n + 1) → ℝ} {C : Set (Space (n + 1))}
    (hf : ContDiffOn ℝ 1 f C) (x : Space n) {t : ℝ}
    (ht : t ∈ interior {s : ℝ | snocPt x s ∈ C}) :
    DifferentiableAt ℝ (fun s : ℝ => f (snocPt x s)) t := by
  have hc := (contDiffOn_verticalSlice hf x).mono (interior_subset :
    interior {s : ℝ | snocPt x s ∈ C} ⊆ {s : ℝ | snocPt x s ∈ C})
  exact (hc.contDiffAt (isOpen_interior.mem_nhds ht)).differentiableAt one_ne_zero

/-- Nonnegative last partial derivatives give vertical monotonicity on a set
whose vertical fibres are order-connected. -/
lemma monotoneOn_verticalSlice_of_partialDeriv_nonneg {n : ℕ}
    {f : Space (n + 1) → ℝ} {C : Set (Space (n + 1))}
    (hf : ContDiffOn ℝ 1 f C)
    (hconn : ∀ x : Space n, {t : ℝ | snocPt x t ∈ C}.OrdConnected)
    (hsign : ∀ p ∈ C, 0 ≤ partialDeriv f p (Fin.last n)) (x : Space n) :
    MonotoneOn (fun t : ℝ => f (snocPt x t)) {t : ℝ | snocPt x t ∈ C} := by
  let D : Set ℝ := {t : ℝ | snocPt x t ∈ C}
  let g : ℝ → ℝ := fun t => f (snocPt x t)
  have hmaps : MapsTo (fun t : ℝ => snocPt x t) D C := fun t ht => ht
  have hsnoc : Continuous (fun t : ℝ => snocPt x t) :=
    continuous_snocPt.comp (continuous_const.prodMk continuous_id)
  apply monotoneOn_of_hasDerivWithinAt_nonneg (hconn x).convex
    (f' := fun t => partialDeriv f (snocPt x t) (Fin.last n))
  · exact hf.continuousOn.comp hsnoc.continuousOn hmaps
  · intro t ht
    have hdiff := differentiableAt_verticalSlice_of_mem_interior hf x ht
    have hd := hdiff.hasDerivAt.hasDerivWithinAt (s := interior D)
    simpa [g, partialDeriv, update_snocPt_last, snocPt] using hd
  · intro t ht
    have htD : t ∈ D := interior_subset ht
    exact hsign _ htD

/-- Nonpositive last partial derivatives give vertical antitonicity on a set
whose vertical fibres are order-connected. -/
lemma antitoneOn_verticalSlice_of_partialDeriv_nonpos {n : ℕ}
    {f : Space (n + 1) → ℝ} {C : Set (Space (n + 1))}
    (hf : ContDiffOn ℝ 1 f C)
    (hconn : ∀ x : Space n, {t : ℝ | snocPt x t ∈ C}.OrdConnected)
    (hsign : ∀ p ∈ C, partialDeriv f p (Fin.last n) ≤ 0) (x : Space n) :
    AntitoneOn (fun t : ℝ => f (snocPt x t)) {t : ℝ | snocPt x t ∈ C} := by
  let D : Set ℝ := {t : ℝ | snocPt x t ∈ C}
  let g : ℝ → ℝ := fun t => f (snocPt x t)
  have hmaps : MapsTo (fun t : ℝ => snocPt x t) D C := fun t ht => ht
  have hsnoc : Continuous (fun t : ℝ => snocPt x t) :=
    continuous_snocPt.comp (continuous_const.prodMk continuous_id)
  apply antitoneOn_of_hasDerivWithinAt_nonpos (hconn x).convex
    (f' := fun t => partialDeriv f (snocPt x t) (Fin.last n))
  · exact hf.continuousOn.comp hsnoc.continuousOn hmaps
  · intro t ht
    have hdiff := differentiableAt_verticalSlice_of_mem_interior hf x ht
    have hd := hdiff.hasDerivAt.hasDerivWithinAt (s := interior D)
    simpa [g, partialDeriv, update_snocPt_last, snocPt] using hd
  · intro t ht
    have htD : t ∈ D := interior_subset ht
    exact hsign _ htD

/-- The geometric condition needed to turn one-signed partial derivatives into
separate monotonicity: every coordinate fibre of `C` is order-connected. -/
def CoordinateSlicesOrdConnected {n : ℕ} (C : Set (Space n)) : Prop :=
  ∀ (x : Space n) (i : Fin n), {t : ℝ | Function.update x i t ∈ C}.OrdConnected

/-- Monotonicity or antitonicity of every coordinate slice, with the direction
allowed to depend on the base point and coordinate. -/
def SeparatelyMonotoneOn {n : ℕ} (f : Space n → ℝ) (C : Set (Space n)) : Prop :=
  ∀ (x : Space n) (i : Fin n),
    MonotoneOn (fun t : ℝ => f (Function.update x i t)) {t : ℝ | Function.update x i t ∈ C} ∨
    AntitoneOn (fun t : ℝ => f (Function.update x i t)) {t : ℝ | Function.update x i t ∈ C}

lemma SeparatelyMonotoneOn.congr {n : ℕ} {f g : Space n → ℝ} {C : Set (Space n)}
    (hfg : ∀ p ∈ C, f p = g p) (hf : SeparatelyMonotoneOn f C) :
    SeparatelyMonotoneOn g C := by
  intro x i
  rcases hf x i with hm | hm
  · left
    intro a ha b hb hab
    have h := hm ha hb hab
    change f (Function.update x i a) ≤ f (Function.update x i b) at h
    rw [hfg _ ha, hfg _ hb] at h
    exact h
  · right
    intro a ha b hb hab
    have h := hm ha hb hab
    change f (Function.update x i b) ≤ f (Function.update x i a) at h
    rw [hfg _ ha, hfg _ hb] at h
    exact h

/-- The stronger uniform-direction form: for each coordinate, all of its fibres
are monotone, or all of them are antitone. -/
def UniformlySeparatelyMonotoneOn {n : ℕ} (f : Space n → ℝ) (C : Set (Space n)) : Prop :=
  ∀ i : Fin n,
    (∀ x : Space n,
      MonotoneOn (fun t : ℝ => f (Function.update x i t)) {t : ℝ | Function.update x i t ∈ C}) ∨
    (∀ x : Space n,
      AntitoneOn (fun t : ℝ => f (Function.update x i t)) {t : ℝ | Function.update x i t ∈ C})

lemma UniformlySeparatelyMonotoneOn.toSeparatelyMonotoneOn {n : ℕ}
    {f : Space n → ℝ} {C : Set (Space n)} (h : UniformlySeparatelyMonotoneOn f C) :
    SeparatelyMonotoneOn f C := by
  intro x i
  rcases h i with hm | hm
  · exact Or.inl (hm x)
  · exact Or.inr (hm x)

lemma update_last_eq_snocPt {n : ℕ} (p : Space (n + 1)) (t : ℝ) :
    Function.update p (Fin.last n) t = snocPt (init p) t := by
  calc
    Function.update p (Fin.last n) t =
        Function.update (snocPt (init p) (lastCoord p)) (Fin.last n) t := by
      rw [snocPt_init_lastCoord]
    _ = snocPt (init p) t := update_snocPt_last _ _ _

@[simp] lemma init_update_castSucc {n : ℕ} (p : Space (n + 1)) (i : Fin n) (t : ℝ) :
    init (Function.update p (Fin.castSucc i) t) = Function.update (init p) i t := by
  change Fin.init (Function.update p (Fin.castSucc i) t) =
    Function.update (Fin.init p) i t
  exact Fin.init_update_castSucc p i t

@[simp] lemma lastCoord_update_castSucc {n : ℕ} (p : Space (n + 1)) (i : Fin n) (t : ℝ) :
    lastCoord (Function.update p (Fin.castSucc i) t) = lastCoord p := by
  simp [lastCoord, Function.update_of_ne (Ne.symm (Fin.castSucc_ne_last i))]

/-- Graphs over coordinate-connected bases with separately monotone defining
functions have order-connected coordinate fibres. -/
lemma coordinateSlicesOrdConnected_graphSet {n : ℕ} {B : Set (Space n)} {h : Space n → ℝ}
    (hB : CoordinateSlicesOrdConnected B) (hh : SeparatelyMonotoneOn h B) :
    CoordinateSlicesOrdConnected {p : Space (n + 1) | init p ∈ B ∧ lastCoord p = h (init p)} := by
  intro p j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · constructor
    intro a ha b hb z hz
    simp only [mem_ofPred_eq, update_last_eq_snocPt, init_snocPt, lastCoord_snocPt] at ha hb ⊢
    exact ⟨ha.1, by linarith [ha.2, hb.2, hz.1, hz.2]⟩
  · constructor
    intro a ha b hb z hz
    simp only [mem_ofPred_eq, init_update_castSucc, lastCoord_update_castSucc] at ha hb ⊢
    have hI := hB (init p) i
    have hzI : Function.update (init p) i z ∈ B := hI.out' ha.1 hb.1 hz
    refine ⟨hzI, ?_⟩
    rcases hh (init p) i with hm | hm
    · have h₁ := hm ha.1 hzI hz.1
      have h₂ := hm hzI hb.1 hz.2
      linarith [ha.2, hb.2]
    · have h₁ := hm ha.1 hzI hz.1
      have h₂ := hm hzI hb.1 hz.2
      linarith [ha.2, hb.2]

/-- Separate monotonicity for extended-real-valued functions. -/
def ERealSeparatelyMonotoneOn {n : ℕ} (f : Space n → EReal) (B : Set (Space n)) : Prop :=
  ∀ (x : Space n) (i : Fin n),
    MonotoneOn (fun t : ℝ => f (Function.update x i t)) {t : ℝ | Function.update x i t ∈ B} ∨
    AntitoneOn (fun t : ℝ => f (Function.update x i t)) {t : ℝ | Function.update x i t ∈ B}

/-- The strict order isomorphism `ccEK` transfers separate monotonicity to an
extended-real-valued function. -/
lemma erealSeparatelyMonotoneOn_of_ccEK {n : ℕ} {f : Space n → EReal}
    {B : Set (Space n)} (hf : SeparatelyMonotoneOn (fun x => ccEK (f x)) B) :
    ERealSeparatelyMonotoneOn f B := by
  intro x i
  rcases hf x i with hm | hm
  · left
    intro a ha b hb hab
    exact ccEK_strictMono.le_iff_le.mp (hm ha hb hab)
  · right
    intro a ha b hb hab
    exact ccEK_strictMono.le_iff_le.mp (hm ha hb hab)

/-- Bands over coordinate-connected bases with separately monotone extended-real
endpoints have order-connected coordinate fibres.  Infinite endpoints are allowed. -/
lemma coordinateSlicesOrdConnected_ivlSet {n : ℕ} {B : Set (Space n)}
    {f g : Space n → EReal}
    (hB : CoordinateSlicesOrdConnected B)
    (hf : ERealSeparatelyMonotoneOn f B) (hg : ERealSeparatelyMonotoneOn g B) :
    CoordinateSlicesOrdConnected {p : Space (n + 1) | init p ∈ B ∧
      f (init p) < (lastCoord p : EReal) ∧ (lastCoord p : EReal) < g (init p)} := by
  intro p j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · constructor
    intro a ha b hb z hz
    simp only [mem_ofPred_eq, update_last_eq_snocPt, init_snocPt, lastCoord_snocPt] at ha hb ⊢
    refine ⟨ha.1, ?_, ?_⟩
    · exact lt_of_lt_of_le ha.2.1 (by exact_mod_cast hz.1)
    · exact lt_of_le_of_lt (by exact_mod_cast hz.2) hb.2.2
  · constructor
    intro a ha b hb z hz
    simp only [mem_ofPred_eq, init_update_castSucc, lastCoord_update_castSucc] at ha hb ⊢
    have hI := hB (init p) i
    have hzI : Function.update (init p) i z ∈ B := hI.out' ha.1 hb.1 hz
    refine ⟨hzI, ?_, ?_⟩
    · rcases hf (init p) i with hm | hm
      · exact lt_of_le_of_lt (hm hzI hb.1 hz.2) hb.2.1
      · exact lt_of_le_of_lt (hm ha.1 hzI hz.1) ha.2.1
    · rcases hg (init p) i with hm | hm
      · exact lt_of_lt_of_le ha.2.2 (hm ha.1 hzI hz.1)
      · exact lt_of_lt_of_le hb.2.2 (hm hzI hb.1 hz.2)

/-- The geometric refinement assertion used by the induction on cell height. -/
def CoordinateConnectedRefinement (S : OMinStructure) (n : ℕ) : Prop :=
  ∀ {C : Set (Space n)} {d : ℕ}, IsCell S n C d →
    ∃ D : Finset (Set (Space n)), IsSubcellPartition S n C D ∧
      ∀ B ∈ D, CoordinateSlicesOrdConnected B

lemma contDiffOn_updateSlice {n : ℕ} {f : Space n → ℝ} {C : Set (Space n)}
    (hf : ContDiffOn ℝ 1 f C) (x : Space n) (i : Fin n) :
    ContDiffOn ℝ 1 (fun t : ℝ => f (Function.update x i t))
      {t : ℝ | Function.update x i t ∈ C} := by
  have hc : ContDiff ℝ 1 (fun t : ℝ => Function.update x i t) := by
    rw [contDiff_pi]
    intro j
    by_cases hji : j = i
    · subst j
      simp only [Function.update_self]
      exact contDiff_id
    · simp only [Function.update_of_ne hji]
      exact contDiff_const
  exact hf.comp hc.contDiffOn (fun _ ht => ht)

/-- One-signed coordinate partials give separate monotonicity as soon as all
coordinate fibres are order-connected. -/
lemma separatelyMonotoneOn_of_oneSigned_partialDeriv {n : ℕ}
    {f : Space n → ℝ} {C : Set (Space n)} (hf : ContDiffOn ℝ 1 f C)
    (hconn : CoordinateSlicesOrdConnected C)
    (hsign : ∀ i : Fin n, OneSignOn (fun p => partialDeriv f p i) C) :
    SeparatelyMonotoneOn f C := by
  intro x i
  let D : Set ℝ := {t : ℝ | Function.update x i t ∈ C}
  let g : ℝ → ℝ := fun t => f (Function.update x i t)
  have hg : ContDiffOn ℝ 1 g D := contDiffOn_updateSlice hf x i
  have hdiff : ∀ t ∈ interior D, DifferentiableAt ℝ g t := by
    intro t ht
    have hc := hg.mono (interior_subset : interior D ⊆ D)
    exact (hc.contDiffAt (isOpen_interior.mem_nhds ht)).differentiableAt one_ne_zero
  rcases hsign i with hpos | hneg
  · left
    apply monotoneOn_of_hasDerivWithinAt_nonneg (hconn x i).convex
      (f' := fun t => partialDeriv f (Function.update x i t) i)
    · exact hg.continuousOn
    · intro t ht
      have hd := (hdiff t ht).hasDerivAt.hasDerivWithinAt (s := interior D)
      simpa [g, partialDeriv] using hd
    · intro t ht
      have htD : t ∈ D := interior_subset ht
      exact hpos _ htD
  · right
    apply antitoneOn_of_hasDerivWithinAt_nonpos (hconn x i).convex
      (f' := fun t => partialDeriv f (Function.update x i t) i)
    · exact hg.continuousOn
    · intro t ht
      have hd := (hdiff t ht).hasDerivAt.hasDerivWithinAt (s := interior D)
      simpa [g, partialDeriv] using hd
    · intro t ht
      have htD : t ∈ D := interior_subset ht
      exact hneg _ htD

/-- Uniform-direction strengthening of
`separatelyMonotoneOn_of_oneSigned_partialDeriv`. -/
lemma uniformlySeparatelyMonotoneOn_of_oneSigned_partialDeriv {n : ℕ}
    {f : Space n → ℝ} {C : Set (Space n)} (hf : ContDiffOn ℝ 1 f C)
    (hconn : CoordinateSlicesOrdConnected C)
    (hsign : ∀ i : Fin n, OneSignOn (fun p => partialDeriv f p i) C) :
    UniformlySeparatelyMonotoneOn f C := by
  intro i
  rcases hsign i with hpos | hneg
  · left
    intro x
    let D : Set ℝ := {t : ℝ | Function.update x i t ∈ C}
    let g : ℝ → ℝ := fun t => f (Function.update x i t)
    have hg : ContDiffOn ℝ 1 g D := contDiffOn_updateSlice hf x i
    apply monotoneOn_of_hasDerivWithinAt_nonneg (hconn x i).convex
      (f' := fun t => partialDeriv f (Function.update x i t) i)
    · exact hg.continuousOn
    · intro t ht
      have hc := hg.mono (interior_subset : interior D ⊆ D)
      have hdiff := (hc.contDiffAt (isOpen_interior.mem_nhds ht)).differentiableAt one_ne_zero
      have hd := hdiff.hasDerivAt.hasDerivWithinAt (s := interior D)
      simpa [g, partialDeriv] using hd
    · intro t ht
      have htD : t ∈ D := interior_subset ht
      exact hpos _ htD
  · right
    intro x
    let D : Set ℝ := {t : ℝ | Function.update x i t ∈ C}
    let g : ℝ → ℝ := fun t => f (Function.update x i t)
    have hg : ContDiffOn ℝ 1 g D := contDiffOn_updateSlice hf x i
    apply antitoneOn_of_hasDerivWithinAt_nonpos (hconn x i).convex
      (f' := fun t => partialDeriv f (Function.update x i t) i)
    · exact hg.continuousOn
    · intro t ht
      have hc := hg.mono (interior_subset : interior D ⊆ D)
      have hdiff := (hc.contDiffAt (isOpen_interior.mem_nhds ht)).differentiableAt one_ne_zero
      have hd := hdiff.hasDerivAt.hasDerivWithinAt (s := interior D)
      simpa [g, partialDeriv] using hd
    · intro t ht
      have htD : t ∈ D := interior_subset ht
      exact hneg _ htD

/-- Every definable scalar function has a finite C¹ cell partition on whose
cells every totalized coordinate partial is one-signed. -/
theorem exists_c1_cellPartition_oneSigned_partialDeriv (S : OMinStructure)
    {n : ℕ} (hn : 1 ≤ n) (f : Space n → ℝ)
    (hf : S.Definable (n + 1) (graphOn f)) :
    ∃ D : Finset (Set (Space n)), IsCellPartitionAdapted S n D Set.univ ∧
      ∀ C ∈ D, ContDiffOn ℝ 1 f C ∧
        ∀ i : Fin n, OneSignOn (fun p => partialDeriv f p i) C := by
  classical
  let neg : Fin n → Set (Space n) := fun i => {p | partialDeriv f p i < 0}
  let As : Finset (Set (Space n)) := Finset.univ.image neg
  have hAs : ∀ A ∈ As, S.Definable n A := by
    intro A hA
    simp only [As, Finset.mem_image, Finset.mem_univ, true_and] at hA
    obtain ⟨i, rfl⟩ := hA
    exact definable_negative_of_graphOn (definable_graphOn_partialDeriv S hf i)
  obtain ⟨D, hD, hpart, hc1⟩ :=
    BandStep.c1RefinedBase_pos_all_proved S n hn As {f} Set.univ hAs
      (by simpa using hf) (definable_univ S n)
  refine ⟨D, hD, ?_⟩
  intro C hC
  refine ⟨hc1 C hC f (Finset.mem_singleton_self f), ?_⟩
  intro i
  have hi : neg i ∈ As := by
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  rcases hpart (neg i) hi C hC with hsub | hdisj
  · right
    intro p hp
    exact le_of_lt (hsub hp)
  · left
    intro p hp
    exact le_of_not_gt fun hneg => Set.disjoint_left.mp hdisj hp hneg

/-- A finite-family, target-adapted form of the one-signed C¹ cell refinement.
The extra sets `A₀` can be used to split exceptional endpoint loci. -/
theorem exists_c1OneSign_subcellPartition_adapted (S : OMinStructure) {n : ℕ}
    (hn : 1 ≤ n) (A₀ : Finset (Set (Space n)))
    (hA₀ : ∀ A ∈ A₀, S.Definable n A) (fs : Finset (Space n → ℝ))
    (hfs : ∀ f ∈ fs, S.Definable (n + 1) (graphOn f)) (T : Set (Space n))
    (hT : S.Definable n T) :
    ∃ D : Finset (Set (Space n)), IsSubcellPartition S n T D ∧
      (∀ A ∈ A₀, ∀ B ∈ D, B ⊆ A ∨ Disjoint B A) ∧
      ∀ B ∈ D, ∀ f ∈ fs, ContDiffOn ℝ 1 f B ∧
        ∀ i : Fin n, OneSignOn (fun p => partialDeriv f p i) B := by
  classical
  let neg : (Space n → ℝ) → Fin n → Set (Space n) :=
    fun f i => {p | partialDeriv f p i < 0}
  let As : Finset (Set (Space n)) :=
    A₀ ∪ fs.biUnion (fun f => Finset.univ.image (neg f))
  have hAs : ∀ A ∈ As, S.Definable n A := by
    intro A hA
    simp only [As, Finset.mem_union] at hA
    rcases hA with hA | hA
    · exact hA₀ A hA
    · obtain ⟨f, hffs, hA⟩ := Finset.mem_biUnion.mp hA
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hA
      obtain ⟨i, rfl⟩ := hA
      exact definable_negative_of_graphOn (definable_graphOn_partialDeriv S (hfs f hffs) i)
  obtain ⟨D₀, hD₀, hpart, hc1⟩ :=
    BandStep.c1RefinedBase_pos_all_proved S n hn As fs T hAs hfs hT
  let D : Finset (Set (Space n)) := D₀.filter (fun B => decide (B ⊆ T))
  have hmem : ∀ {B : Set (Space n)}, B ∈ D ↔ B ∈ D₀ ∧ B ⊆ T := by
    intro B
    simp only [D, Finset.mem_filter, decide_eq_true_eq]
  have hpartT : Partitions D₀ T := hD₀.2.2.2
  refine ⟨D, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro B hB
      obtain ⟨e, he⟩ := hD₀.1 B (hmem.mp hB).1
      exact ⟨e, he, (hmem.mp hB).2⟩
    · intro B hB B' hB' hne
      exact hD₀.2.1 B (hmem.mp hB).1 B' (hmem.mp hB').1 hne
    · intro p hp
      obtain ⟨B, hB, hpB⟩ := hD₀.2.2.1 p
      have hBT : B ⊆ T := by
        rcases hpartT B hB with hsub | hdis
        · exact hsub
        · exact absurd (Set.disjoint_left.mp hdis hpB hp) not_false
      exact ⟨B, hmem.mpr ⟨hB, hBT⟩, hpB⟩
  · intro A hA B hB
    exact hpart A (Finset.mem_union_left _ hA) B (hmem.mp hB).1
  · intro B hB f hffs
    refine ⟨hc1 B (hmem.mp hB).1 f hffs, ?_⟩
    intro i
    have hi : neg f i ∈ As := by
      apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨f, hffs, ?_⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    rcases hpart (neg f i) hi B (hmem.mp hB).1 with hsub | hdis
    · right
      intro p hp
      exact le_of_lt (hsub hp)
    · left
      intro p hp
      exact le_of_not_gt fun hneg => Set.disjoint_left.mp hdis hp hneg

/-- Using the geometric induction hypothesis at level `n`, refine any definable
target so that a total real representative is separately monotone on every
piece. -/
theorem exists_realSeparatelyMonotone_subcellPartition (S : OMinStructure) {n : ℕ}
    (hn : 1 ≤ n) (ih : CoordinateConnectedRefinement S n)
    (T : Set (Space n)) (hT : S.Definable n T) (f : Space n → ℝ)
    (hf : S.Definable (n + 1) (graphOn f)) :
    ∃ D : Finset (Set (Space n)), IsSubcellPartition S n T D ∧
      ∀ B ∈ D, CoordinateSlicesOrdConnected B ∧ SeparatelyMonotoneOn f B := by
  classical
  obtain ⟨D₀, hD₀, -, hreg⟩ := exists_c1OneSign_subcellPartition_adapted S hn ∅
    (by simp) {f} (by simpa using hf) T hT
  have hgeom : ∀ B ∈ D₀, ∃ E : Finset (Set (Space n)),
      IsSubcellPartition S n B E ∧ ∀ A ∈ E, CoordinateSlicesOrdConnected A := by
    intro B hB
    obtain ⟨e, hBcell, hBT⟩ := hD₀.1 B hB
    exact ih hBcell
  choose E hE using hgeom
  let E' : Set (Space n) → Finset (Set (Space n)) :=
    fun B => if h : B ∈ D₀ then E B h else ∅
  have hE' : ∀ B (hB : B ∈ D₀), E' B = E B hB := by
    intro B hB
    simp [E', hB]
  have hEok : ∀ B ∈ D₀, IsSubcellPartition S n B (E' B) := by
    intro B hB
    rw [hE' B hB]
    exact (hE B hB).1
  refine ⟨D₀.biUnion E', hD₀.biUnion hEok, ?_⟩
  intro A hA
  obtain ⟨B, hBD, hAE⟩ := Finset.mem_biUnion.mp hA
  rw [hE' B hBD] at hAE
  have hsub : A ⊆ B := by
    obtain ⟨e, hAe, hAsub⟩ := (hE B hBD).1.1 A hAE
    exact hAsub
  have hconn : CoordinateSlicesOrdConnected A := (hE B hBD).2 A hAE
  have hfmem : f ∈ ({f} : Finset (Space n → ℝ)) := Finset.mem_singleton_self f
  have hreg' := hreg B hBD f hfmem
  refine ⟨hconn, separatelyMonotoneOn_of_oneSigned_partialDeriv
    (hreg'.1.mono hsub) hconn (fun i => (hreg'.2 i).mono hsub)⟩

/-- The graph-boundary form of `exists_realSeparatelyMonotone_subcellPartition`.
The total representative is `extendReal X h`; only the final monotonicity is
transferred pointwise back to `h`. -/
theorem exists_graphBase_coordinateMonotone (S : OMinStructure) {n : ℕ}
    (hn : 1 ≤ n) (ih : CoordinateConnectedRefinement S n)
    {X : Set (Space n)} {h : Space n → ℝ} (hXdef : S.Definable n X)
    (hgr : S.Definable (n + 1) {p : Space (n + 1) |
      init p ∈ X ∧ lastCoord p = h (init p)}) :
    ∃ D : Finset (Set (Space n)), IsSubcellPartition S n X D ∧
      ∀ B ∈ D, CoordinateSlicesOrdConnected B ∧ SeparatelyMonotoneOn h B := by
  have hD : DRealOn S n X h := dRealOn_iff.mpr hgr
  let h' : Space n → ℝ := extendReal X h
  have h'def : S.Definable (n + 1) (graphOn h') := definable_graphOn_extendReal hXdef hD
  obtain ⟨D, hDpart, hprop⟩ := exists_realSeparatelyMonotone_subcellPartition
    S hn ih X hXdef h' h'def
  refine ⟨D, hDpart, ?_⟩
  intro B hB
  obtain ⟨e, hBcell, hBX⟩ := hDpart.1 B hB
  refine ⟨(hprop B hB).1, SeparatelyMonotoneOn.congr ?_ (hprop B hB).2⟩
  intro p hp
  exact extendReal_of_mem (hBX hp)

/-- Lift a base partition to graph cells.  Coordinate-connectedness is
inherited from the separately monotone graph boundary. -/
theorem graphLift_coordinateMonotone_subcellPartition (S : OMinStructure) {n : ℕ}
    {X : Set (Space n)} {h : Space n → ℝ} (hf : ContinuousOn h X)
    (hgr : S.Definable (n + 1) {p : Space (n + 1) |
      init p ∈ X ∧ lastCoord p = h (init p)})
    {D : Finset (Set (Space n))} (hD : IsSubcellPartition S n X D)
    (hconn : ∀ B ∈ D, CoordinateSlicesOrdConnected B)
    (hmono : ∀ B ∈ D, SeparatelyMonotoneOn h B) :
    IsSubcellPartition S (n + 1)
      {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = h (init p)}
      (D.image (fun B => {p : Space (n + 1) | init p ∈ B ∧ lastCoord p = h (init p)})) ∧
      ∀ C' ∈ D.image (fun B => {p : Space (n + 1) |
        init p ∈ B ∧ lastCoord p = h (init p)}), CoordinateSlicesOrdConnected C' := by
  classical
  let lift : Set (Space n) → Set (Space (n + 1)) :=
    fun B => {p : Space (n + 1) | init p ∈ B ∧ lastCoord p = h (init p)}
  change IsSubcellPartition S (n + 1)
    {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = h (init p)} (D.image lift) ∧ _
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro C' hC'
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC'
    obtain ⟨e, hBcell, hBX⟩ := hD.1 B hB
    have hBdef : S.Definable n B := IsCell.definable S hBcell
    have hcyl : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ B} :=
      S.definable_cons n hBdef
    have hBgr : S.Definable (n + 1)
        {p : Space (n + 1) | init p ∈ B ∧ lastCoord p = h (init p)} := by
      have hset : {p : Space (n + 1) | init p ∈ B ∧ lastCoord p = h (init p)} =
          {p : Space (n + 1) | init p ∈ B} ∩
            {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = h (init p)} := by
        ext p
        simp only [mem_inter_iff, mem_ofPred_eq]
        tauto
      rw [hset]
      exact lemma_3_1_i_proof S hcyl hgr
    refine ⟨e, IsCell.graph hBcell (hf.mono hBX) hBgr, ?_⟩
    intro p hp
    exact ⟨hBX hp.1, hp.2⟩
  · intro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp hC₁
    obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp hC₂
    by_cases hBB : B₁ = B₂
    · subst B₂
      exact absurd rfl hne
    · rw [Set.disjoint_left]
      intro p hp₁ hp₂
      exact Set.disjoint_left.mp (hD.2.1 B₁ hB₁ B₂ hB₂ hBB) hp₁.1 hp₂.1
  · intro p hp
    obtain ⟨B, hB, hpB⟩ := hD.2.2 (init p) hp.1
    exact ⟨lift B, Finset.mem_image.mpr ⟨B, hB, rfl⟩, hpB, hp.2⟩
  · intro C' hC'
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC'
    exact coordinateSlicesOrdConnected_graphSet (hconn B hB) (hmono B hB)

lemma separatelyMonotoneOn_const {n : ℕ} (B : Set (Space n)) (c : ℝ) :
    SeparatelyMonotoneOn (fun _ : Space n => c) B := by
  intro x i
  exact Or.inl (fun _ _ _ _ _ => le_rfl)

/-- Base refinement for an extended-real band: both endpoints become
separately monotone, including the possible infinite endpoint loci. -/
theorem exists_ivlBase_coordinateMonotone (S : OMinStructure) {n : ℕ}
    (hn : 1 ≤ n) (ih : CoordinateConnectedRefinement S n)
    {X : Set (Space n)} {f g : Space n → EReal} (hXdef : S.Definable n X)
    (hfd : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
      f (init p) = (lastCoord p : EReal)})
    (hgd : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
      g (init p) = (lastCoord p : EReal)})
    (hfg : ∀ x ∈ X, f x < g x) :
    ∃ D : Finset (Set (Space n)), IsSubcellPartition S n X D ∧
      ∀ B ∈ D, CoordinateSlicesOrdConnected B ∧
        ERealSeparatelyMonotoneOn f B ∧ ERealSeparatelyMonotoneOn g B := by
  classical
  have hfd' : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
      (lastCoord p : EReal) = f (init p)} := by
    convert hfd using 2
    ext p
    constructor <;> rintro ⟨hx, h⟩ <;> exact ⟨hx, h.symm⟩
  have hgd' : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
      (lastCoord p : EReal) = g (init p)} := by
    convert hgd using 2
    ext p
    constructor <;> rintro ⟨hx, h⟩ <;> exact ⟨hx, h.symm⟩
  have hfne_top : ∀ x ∈ X, f x ≠ ⊤ := by
    intro x hx htop
    have hlt := hfg x hx
    rw [htop] at hlt
    exact (not_lt_of_ge (show g x ≤ ⊤ from le_top)) hlt
  have hgne_bot : ∀ x ∈ X, g x ≠ ⊥ := by
    intro x hx hbot
    have hlt := hfg x hx
    rw [hbot] at hlt
    exact (not_lt_of_ge (show (⊥ : EReal) ≤ f x from bot_le)) hlt
  let Fbot : Set (Space n) := {x | x ∈ X ∧ f x = ⊥}
  let Gtop : Set (Space n) := {x | x ∈ X ∧ g x = ⊤}
  have hFbot : S.Definable n Fbot := definable_ereal_bot hXdef hfd' hfne_top
  have hGtop : S.Definable n Gtop := definable_ereal_top hXdef hgd' hgne_bot
  have hftr : DRealOn S n X (fun x => (f x).toReal) := by
    rw [dRealOn_iff]
    exact param_definable_ereal_toReal_top hXdef hfd' hfne_top
  have hgtr : DRealOn S n X (fun x => (g x).toReal) := by
    rw [dRealOn_iff]
    exact param_definable_ereal_toReal_bot hXdef hgd' hgne_bot
  let ftr : Space n → ℝ := extendReal X (fun x => (f x).toReal)
  let gtr : Space n → ℝ := extendReal X (fun x => (g x).toReal)
  have hftrd : S.Definable (n + 1) (graphOn ftr) := definable_graphOn_extendReal hXdef hftr
  have hgtrd : S.Definable (n + 1) (graphOn gtr) := definable_graphOn_extendReal hXdef hgtr
  have hftrv : DMapOn S univ (fun x : Space n => fun _ : Fin 1 => ftr x) :=
    dmapOn_univ_of_graphOf (isDefinableMap_fin1_of_graphOn hftrd)
  have hgtrv : DMapOn S univ (fun x : Space n => fun _ : Fin 1 => gtr x) :=
    dmapOn_univ_of_graphOf (isDefinableMap_fin1_of_graphOn hgtrd)
  let hF : Space n → ℝ := fun x => ccK (ftr x)
  let hG : Space n → ℝ := fun x => ccK (gtr x)
  have hFd : S.Definable (n + 1) (graphOn hF) := by
    simpa only [hF] using definable_graphOn_comp S hftrv (definable_graphOn_ccK (S := S))
  have hGd : S.Definable (n + 1) (graphOn hG) := by
    simpa only [hG] using definable_graphOn_comp S hgtrv (definable_graphOn_ccK (S := S))
  obtain ⟨D₀, hD₀, hsplit, hreg⟩ := exists_c1OneSign_subcellPartition_adapted S hn
    {Fbot, Gtop} (by
      intro A hA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl
      · exact hFbot
      · exact hGtop)
    {hF, hG} (by
      intro h hh
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl
      · exact hFd
      · exact hGd) X hXdef
  have hgeom : ∀ B ∈ D₀, ∃ E : Finset (Set (Space n)),
      IsSubcellPartition S n B E ∧ ∀ A ∈ E, CoordinateSlicesOrdConnected A := by
    intro B hB
    obtain ⟨e, hBcell, hBX⟩ := hD₀.1 B hB
    exact ih hBcell
  choose E hE using hgeom
  let E' : Set (Space n) → Finset (Set (Space n)) :=
    fun B => if h : B ∈ D₀ then E B h else ∅
  have hE' : ∀ B (hB : B ∈ D₀), E' B = E B hB := by
    intro B hB
    simp [E', hB]
  have hEok : ∀ B ∈ D₀, IsSubcellPartition S n B (E' B) := by
    intro B hB
    rw [hE' B hB]
    exact (hE B hB).1
  refine ⟨D₀.biUnion E', hD₀.biUnion hEok, ?_⟩
  intro A hA
  obtain ⟨B, hBD, hAE⟩ := Finset.mem_biUnion.mp hA
  rw [hE' B hBD] at hAE
  have hsub : A ⊆ B := by
    obtain ⟨e, hAe, hAsub⟩ := (hE B hBD).1.1 A hAE
    exact hAsub
  have hBX : B ⊆ X := (hD₀.1 B hBD).choose_spec.2
  have hAX : A ⊆ X := hsub.trans hBX
  have hconn : CoordinateSlicesOrdConnected A := (hE B hBD).2 A hAE
  refine ⟨hconn, erealSeparatelyMonotoneOn_of_ccEK ?_,
    erealSeparatelyMonotoneOn_of_ccEK ?_⟩
  · rcases hsplit Fbot (by simp) B hBD with hbad | hgood
    · apply SeparatelyMonotoneOn.congr (f := fun _ : Space n => (-1 : ℝ))
        (g := fun x => ccEK (f x)) ?_ (separatelyMonotoneOn_const A (-1))
      intro p hp
      have hpbot := (hbad (hsub hp)).2
      rw [hpbot, ccEK_bot]
    · have hreg' := hreg B hBD hF (by simp)
      have hmono := separatelyMonotoneOn_of_oneSigned_partialDeriv
        (hreg'.1.mono hsub) hconn (fun i => (hreg'.2 i).mono hsub)
      apply SeparatelyMonotoneOn.congr (f := hF) (g := fun x => ccEK (f x)) ?_ hmono
      intro p hp
      have hpX := hAX hp
      have hpB := hsub hp
      have hpbot : f p ≠ ⊥ := by
        intro hb
        exact Set.disjoint_left.mp hgood hpB ⟨hpX, hb⟩
      change ccK (ftr p) = ccEK (f p)
      rw [show ftr p = (f p).toReal from extendReal_of_mem hpX,
        ccEK, if_neg hpbot, if_neg (hfne_top p hpX)]
  · rcases hsplit Gtop (by simp) B hBD with hbad | hgood
    · apply SeparatelyMonotoneOn.congr (f := fun _ : Space n => (1 : ℝ))
        (g := fun x => ccEK (g x)) ?_ (separatelyMonotoneOn_const A 1)
      intro p hp
      have hptop := (hbad (hsub hp)).2
      rw [hptop, ccEK_top]
    · have hreg' := hreg B hBD hG (by simp)
      have hmono := separatelyMonotoneOn_of_oneSigned_partialDeriv
        (hreg'.1.mono hsub) hconn (fun i => (hreg'.2 i).mono hsub)
      apply SeparatelyMonotoneOn.congr (f := hG) (g := fun x => ccEK (g x)) ?_ hmono
      intro p hp
      have hpX := hAX hp
      have hpB := hsub hp
      have hptop : g p ≠ ⊤ := by
        intro ht
        exact Set.disjoint_left.mp hgood hpB ⟨hpX, ht⟩
      change ccK (gtr p) = ccEK (g p)
      rw [show gtr p = (g p).toReal from extendReal_of_mem hpX,
        ccEK, if_neg (hgne_bot p hpX), if_neg hptop]

/-- Lift a base partition to extended-real band cells. -/
theorem ivlLift_coordinateMonotone_subcellPartition (S : OMinStructure) {n : ℕ}
    {X : Set (Space n)} {f g : Space n → EReal} (hf : ContinuousOn f X)
    (hg : ContinuousOn g X)
    (hfd : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
      f (init p) = (lastCoord p : EReal)})
    (hgd : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧
      g (init p) = (lastCoord p : EReal)})
    (hfg : ∀ x ∈ X, f x < g x)
    {D : Finset (Set (Space n))} (hD : IsSubcellPartition S n X D)
    (hconn : ∀ B ∈ D, CoordinateSlicesOrdConnected B)
    (hmonoF : ∀ B ∈ D, ERealSeparatelyMonotoneOn f B)
    (hmonoG : ∀ B ∈ D, ERealSeparatelyMonotoneOn g B) :
    IsSubcellPartition S (n + 1)
      {p : Space (n + 1) | init p ∈ X ∧ f (init p) < (lastCoord p : EReal) ∧
        (lastCoord p : EReal) < g (init p)}
      (D.image (fun B => {p : Space (n + 1) | init p ∈ B ∧
        f (init p) < (lastCoord p : EReal) ∧ (lastCoord p : EReal) < g (init p)})) ∧
      ∀ C' ∈ D.image (fun B => {p : Space (n + 1) | init p ∈ B ∧
        f (init p) < (lastCoord p : EReal) ∧ (lastCoord p : EReal) < g (init p)}),
        CoordinateSlicesOrdConnected C' := by
  classical
  let lift : Set (Space n) → Set (Space (n + 1)) :=
    fun B => {p : Space (n + 1) | init p ∈ B ∧ f (init p) < (lastCoord p : EReal) ∧
      (lastCoord p : EReal) < g (init p)}
  change IsSubcellPartition S (n + 1)
    {p : Space (n + 1) | init p ∈ X ∧ f (init p) < (lastCoord p : EReal) ∧
      (lastCoord p : EReal) < g (init p)} (D.image lift) ∧ _
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro C' hC'
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC'
    obtain ⟨e, hBcell, hBX⟩ := hD.1 B hB
    have hBdef : S.Definable n B := IsCell.definable S hBcell
    have hcyl : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ B} :=
      S.definable_cons n hBdef
    have hBfd : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ B ∧
        f (init p) = (lastCoord p : EReal)} := by
      have hset : {p : Space (n + 1) | init p ∈ B ∧ f (init p) = (lastCoord p : EReal)} =
          {p : Space (n + 1) | init p ∈ B} ∩
            {p : Space (n + 1) | init p ∈ X ∧ f (init p) = (lastCoord p : EReal)} := by
        ext p
        simp only [mem_inter_iff, mem_ofPred_eq]
        tauto
      rw [hset]
      exact lemma_3_1_i_proof S hcyl hfd
    have hBgd : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ B ∧
        g (init p) = (lastCoord p : EReal)} := by
      have hset : {p : Space (n + 1) | init p ∈ B ∧ g (init p) = (lastCoord p : EReal)} =
          {p : Space (n + 1) | init p ∈ B} ∩
            {p : Space (n + 1) | init p ∈ X ∧ g (init p) = (lastCoord p : EReal)} := by
        ext p
        simp only [mem_inter_iff, mem_ofPred_eq]
        tauto
      rw [hset]
      exact lemma_3_1_i_proof S hcyl hgd
    refine ⟨e + 1, IsCell.ivl hBcell (hf.mono hBX) (hg.mono hBX) hBfd hBgd
      (fun x hx => hfg x (hBX hx)), ?_⟩
    intro p hp
    exact ⟨hBX hp.1, hp.2⟩
  · intro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp hC₁
    obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp hC₂
    by_cases hBB : B₁ = B₂
    · subst B₂
      exact absurd rfl hne
    · rw [Set.disjoint_left]
      intro p hp₁ hp₂
      exact Set.disjoint_left.mp (hD.2.1 B₁ hB₁ B₂ hB₂ hBB) hp₁.1 hp₂.1
  · intro p hp
    obtain ⟨B, hB, hpB⟩ := hD.2.2 (init p) hp.1
    exact ⟨lift B, Finset.mem_image.mpr ⟨B, hB, rfl⟩, hpB, hp.2⟩
  · intro C' hC'
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC'
    exact coordinateSlicesOrdConnected_ivlSet (hconn B hB) (hmonoF B hB) (hmonoG B hB)

/-- **Finite-family separate-monotone refinement.** Every finite family of total
definable real functions has a finite subcell partition of any prescribed
definable target on whose cells the coordinate fibres are order-connected and
all the functions are separately monotone. -/
theorem exists_separatelyMonotoneFamily_subcellPartition_of_refinement
    (S : OMinStructure) {n : ℕ} (hn : 1 ≤ n)
    (ih : CoordinateConnectedRefinement S n) (T : Set (Space n)) (hT : S.Definable n T)
    (fs : Finset (Space n → ℝ))
    (hfs : ∀ f ∈ fs, S.Definable (n + 1) (graphOn f)) :
    ∃ D : Finset (Set (Space n)), IsSubcellPartition S n T D ∧
      ∀ B ∈ D, CoordinateSlicesOrdConnected B ∧
        ∀ f ∈ fs, SeparatelyMonotoneOn f B := by
  classical
  obtain ⟨D₀, hD₀, -, hreg⟩ := exists_c1OneSign_subcellPartition_adapted S hn ∅
    (by simp) fs hfs T hT
  have hgeom : ∀ B ∈ D₀, ∃ E : Finset (Set (Space n)),
      IsSubcellPartition S n B E ∧ ∀ A ∈ E, CoordinateSlicesOrdConnected A := by
    intro B hB
    obtain ⟨e, hBcell, hBT⟩ := hD₀.1 B hB
    exact ih hBcell
  choose E hE using hgeom
  let E' : Set (Space n) → Finset (Set (Space n)) :=
    fun B => if h : B ∈ D₀ then E B h else ∅
  have hE' : ∀ B (hB : B ∈ D₀), E' B = E B hB := by
    intro B hB
    simp [E', hB]
  have hEok : ∀ B ∈ D₀, IsSubcellPartition S n B (E' B) := by
    intro B hB
    rw [hE' B hB]
    exact (hE B hB).1
  refine ⟨D₀.biUnion E', hD₀.biUnion hEok, ?_⟩
  intro A hA
  obtain ⟨B, hBD, hAE⟩ := Finset.mem_biUnion.mp hA
  rw [hE' B hBD] at hAE
  have hsub : A ⊆ B := by
    obtain ⟨e, hAe, hAsub⟩ := (hE B hBD).1.1 A hAE
    exact hAsub
  have hconn : CoordinateSlicesOrdConnected A := (hE B hBD).2 A hAE
  refine ⟨hconn, ?_⟩
  intro f hffs
  have hreg' := hreg B hBD f hffs
  exact separatelyMonotoneOn_of_oneSigned_partialDeriv
    (hreg'.1.mono hsub) hconn (fun i => (hreg'.2 i).mono hsub)

/-- On the same refinement, any cell whose coordinate fibres are all
order-connected has separately monotone coordinate slices.  This implication is
the exact extra geometric input still needed for an all-coordinate monotone
cell decomposition. -/
theorem exists_c1_cellPartition_separatelyMonotone_on_coordinateConnected
    (S : OMinStructure) {n : ℕ} (hn : 1 ≤ n) (f : Space n → ℝ)
    (hf : S.Definable (n + 1) (graphOn f)) :
    ∃ D : Finset (Set (Space n)), IsCellPartitionAdapted S n D Set.univ ∧
      ∀ C ∈ D, ContDiffOn ℝ 1 f C ∧
        (∀ i : Fin n, OneSignOn (fun p => partialDeriv f p i) C) ∧
        (CoordinateSlicesOrdConnected C → SeparatelyMonotoneOn f C) := by
  obtain ⟨D, hD, hprop⟩ := exists_c1_cellPartition_oneSigned_partialDeriv S hn f hf
  refine ⟨D, hD, ?_⟩
  intro C hC
  exact ⟨(hprop C hC).1, (hprop C hC).2, fun hconn =>
    separatelyMonotoneOn_of_oneSigned_partialDeriv (hprop C hC).1 hconn (hprop C hC).2⟩

/-- Every cell of a common C¹ refinement can be made vertically monotone or
antitone, with all coordinate partials one-signed. -/
theorem exists_c1_cellPartition_verticalMono (S : OMinStructure) (n : ℕ)
    (f : Space (n + 1) → ℝ) (hf : S.Definable (n + 2) (graphOn f)) :
    ∃ D : Finset (Set (Space (n + 1))), IsCellPartitionAdapted S (n + 1) D Set.univ ∧
      ∀ C ∈ D, ContDiffOn ℝ 1 f C ∧
        (∀ i : Fin (n + 1), OneSignOn (fun p => partialDeriv f p i) C) ∧
        ∀ x : Space n,
          MonotoneOn (fun t : ℝ => f (snocPt x t)) {t : ℝ | snocPt x t ∈ C} ∨
          AntitoneOn (fun t : ℝ => f (snocPt x t)) {t : ℝ | snocPt x t ∈ C} := by
  obtain ⟨D, hD, hprop⟩ := exists_c1_cellPartition_oneSigned_partialDeriv S (by omega) f hf
  refine ⟨D, hD, ?_⟩
  intro C hC
  obtain ⟨d, hCd⟩ := hD.1 C hC
  refine ⟨(hprop C hC).1, (hprop C hC).2, ?_⟩
  intro x
  have hconn : ∀ y : Space n, {t : ℝ | snocPt y t ∈ C}.OrdConnected :=
    ordConnected_verticalSlice_of_isCell hCd
  have hsign := (hprop C hC).2 (Fin.last n)
  rcases hsign with hpos | hneg
  · exact Or.inl (monotoneOn_verticalSlice_of_partialDeriv_nonneg
      (hprop C hC).1 hconn hpos x)
  · exact Or.inr (antitoneOn_verticalSlice_of_partialDeriv_nonpos
      (hprop C hC).1 hconn hneg x)

lemma coordinateSlicesOrdConnected_one {C : Set (Space 1)} {d : ℕ}
    (hC : IsCell S 1 C d) : CoordinateSlicesOrdConnected C := by
  intro x i
  have hi : i = 0 := Subsingleton.elim i 0
  subst i
  let z : Space 0 := fun j => Fin.elim0 j
  have h := ordConnected_verticalSlice_of_isCell hC z
  convert h using 1
  ext t
  change Function.update x 0 t ∈ C ↔ snocPt z t ∈ C
  have hpt : Function.update x 0 t = snocPt z t := by
    funext j
    fin_cases j
    simp [snocPt]
  rw [hpt]

lemma isSubcellPartition_singleton {n : ℕ} {C : Set (Space n)} {d : ℕ}
    (hC : IsCell S n C d) : IsSubcellPartition S n C {C} := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    rw [Finset.mem_singleton] at hB
    subst B
    exact ⟨d, hC, subset_rfl⟩
  · intro B hB B' hB' hne
    rw [Finset.mem_singleton] at hB hB'
    subst B
    subst B'
    exact absurd rfl hne
  · intro p hp
    exact ⟨C, Finset.mem_singleton_self C, hp⟩

lemma singleton_coordinateConnected_one (S : OMinStructure)
    {C : Set (Space 1)} {d : ℕ} (hC : IsCell S 1 C d) :
    ∃ D : Finset (Set (Space 1)), IsSubcellPartition S 1 C D ∧
      ∀ B ∈ D, CoordinateSlicesOrdConnected B := by
  refine ⟨{C}, isSubcellPartition_singleton hC, ?_⟩
  intro B hB
  rw [Finset.mem_singleton] at hB
  subst B
  exact coordinateSlicesOrdConnected_one hC

/-- **Every cell has a finite subcell partition whose cells have
order-connected coordinate fibres in every direction.** -/
theorem coordinateConnectedRefinement_all (S : OMinStructure) :
    ∀ n : ℕ, CoordinateConnectedRefinement S n := by
  intro n
  induction n with
  | zero =>
      intro C d hC
      cases hC
  | succ n ih =>
      intro C d hC
      cases hC with
      | point r =>
          exact singleton_coordinateConnected_one S (IsCell.point r)
      | interval a b hab =>
          exact singleton_coordinateConnected_one S (IsCell.interval a b hab)
      | graph hX hf hgr =>
          have hn : 1 ≤ n := by
            by_contra h
            have hn0 : n = 0 := by omega
            subst n
            cases hX
          obtain ⟨D, hD, hprop⟩ := exists_graphBase_coordinateMonotone S hn ih
            (IsCell.definable S hX) hgr
          exact ⟨_, graphLift_coordinateMonotone_subcellPartition S hf hgr hD
            (fun B hB => (hprop B hB).1) (fun B hB => (hprop B hB).2)⟩
      | ivl hX hf hg hfd hgd hfg =>
          have hn : 1 ≤ n := by
            by_contra h
            have hn0 : n = 0 := by omega
            subst n
            cases hX
          obtain ⟨D, hD, hprop⟩ := exists_ivlBase_coordinateMonotone S hn ih
            (IsCell.definable S hX) hfd hgd hfg
          exact ⟨_, ivlLift_coordinateMonotone_subcellPartition S hf hg hfd hgd hfg hD
            (fun B hB => (hprop B hB).1) (fun B hB => (hprop B hB).2.1)
            (fun B hB => (hprop B hB).2.2)⟩

/-- Unconditional finite-family separately monotone subcell refinement. -/
theorem exists_separatelyMonotoneFamily_subcellPartition (S : OMinStructure) {n : ℕ}
    (hn : 1 ≤ n) (T : Set (Space n)) (hT : S.Definable n T)
    (fs : Finset (Space n → ℝ))
    (hfs : ∀ f ∈ fs, S.Definable (n + 1) (graphOn f)) :
    ∃ D : Finset (Set (Space n)), IsSubcellPartition S n T D ∧
      ∀ B ∈ D, CoordinateSlicesOrdConnected B ∧
        ∀ f ∈ fs, SeparatelyMonotoneOn f B :=
  exists_separatelyMonotoneFamily_subcellPartition_of_refinement S hn
    (coordinateConnectedRefinement_all S n) T hT fs hfs

/-- The uniform-direction finite-family form, suitable for coordinate
reflections in subsequent covering arguments. -/
theorem exists_uniformlySeparatelyMonotoneFamily_subcellPartition (S : OMinStructure) {n : ℕ}
    (hn : 1 ≤ n) (T : Set (Space n)) (hT : S.Definable n T)
    (fs : Finset (Space n → ℝ))
    (hfs : ∀ f ∈ fs, S.Definable (n + 1) (graphOn f)) :
    ∃ D : Finset (Set (Space n)), IsSubcellPartition S n T D ∧
      ∀ B ∈ D, CoordinateSlicesOrdConnected B ∧
        ∀ f ∈ fs, UniformlySeparatelyMonotoneOn f B := by
  classical
  obtain ⟨D₀, hD₀, -, hreg⟩ := exists_c1OneSign_subcellPartition_adapted S hn ∅
    (by simp) fs hfs T hT
  have hgeom : ∀ B ∈ D₀, ∃ E : Finset (Set (Space n)),
      IsSubcellPartition S n B E ∧ ∀ A ∈ E, CoordinateSlicesOrdConnected A := by
    intro B hB
    obtain ⟨e, hBcell, hBT⟩ := hD₀.1 B hB
    exact coordinateConnectedRefinement_all S n hBcell
  choose E hE using hgeom
  let E' : Set (Space n) → Finset (Set (Space n)) :=
    fun B => if h : B ∈ D₀ then E B h else ∅
  have hE' : ∀ B (hB : B ∈ D₀), E' B = E B hB := by
    intro B hB
    simp [E', hB]
  have hEok : ∀ B ∈ D₀, IsSubcellPartition S n B (E' B) := by
    intro B hB
    rw [hE' B hB]
    exact (hE B hB).1
  refine ⟨D₀.biUnion E', hD₀.biUnion hEok, ?_⟩
  intro A hA
  obtain ⟨B, hBD, hAE⟩ := Finset.mem_biUnion.mp hA
  rw [hE' B hBD] at hAE
  have hsub : A ⊆ B := by
    obtain ⟨e, hAe, hAsub⟩ := (hE B hBD).1.1 A hAE
    exact hAsub
  have hconn : CoordinateSlicesOrdConnected A := (hE B hBD).2 A hAE
  refine ⟨hconn, ?_⟩
  intro f hffs
  have hreg' := hreg B hBD f hffs
  exact uniformlySeparatelyMonotoneOn_of_oneSigned_partialDeriv
    (hreg'.1.mono hsub) hconn (fun i => (hreg'.2 i).mono hsub)

/-- The bounded form: if every family member has bounded image on the target,
then the separately monotone refinement also has bounded image on every cell. -/
theorem exists_boundedSeparatelyMonotoneFamily_subcellPartition (S : OMinStructure) {n : ℕ}
    (hn : 1 ≤ n) (T : Set (Space n)) (hT : S.Definable n T)
    (fs : Finset (Space n → ℝ))
    (hfs : ∀ f ∈ fs, S.Definable (n + 1) (graphOn f))
    (hbdd : ∀ f ∈ fs, Bornology.IsBounded (f '' T)) :
    ∃ D : Finset (Set (Space n)), IsSubcellPartition S n T D ∧
      ∀ B ∈ D, CoordinateSlicesOrdConnected B ∧
        ∀ f ∈ fs, SeparatelyMonotoneOn f B ∧ Bornology.IsBounded (f '' B) := by
  obtain ⟨D, hD, hprop⟩ := exists_separatelyMonotoneFamily_subcellPartition S hn T hT fs hfs
  refine ⟨D, hD, ?_⟩
  intro B hB
  obtain ⟨e, hBcell, hBT⟩ := hD.1 B hB
  refine ⟨(hprop B hB).1, ?_⟩
  intro f hffs
  exact ⟨(hprop B hB).2 f hffs, (hbdd f hffs).subset (Set.image_mono hBT)⟩

end

end CountingOMinimal.MonotoneCells

#print axioms CountingOMinimal.MonotoneCells.coordinateConnectedRefinement_all
#print axioms CountingOMinimal.MonotoneCells.exists_separatelyMonotoneFamily_subcellPartition
#print axioms CountingOMinimal.MonotoneCells.exists_uniformlySeparatelyMonotoneFamily_subcellPartition
#print axioms CountingOMinimal.MonotoneCells.uniformlySeparatelyMonotoneOn_of_oneSigned_partialDeriv
#print axioms CountingOMinimal.MonotoneCells.exists_boundedSeparatelyMonotoneFamily_subcellPartition
#print axioms CountingOMinimal.MonotoneCells.exists_realSeparatelyMonotone_subcellPartition
#print axioms CountingOMinimal.MonotoneCells.exists_ivlBase_coordinateMonotone
#print axioms CountingOMinimal.MonotoneCells.ordConnected_verticalSlice_of_isCell
#print axioms CountingOMinimal.MonotoneCells.coordinateSlicesOrdConnected_graphSet
#print axioms CountingOMinimal.MonotoneCells.coordinateSlicesOrdConnected_ivlSet
#print axioms CountingOMinimal.MonotoneCells.exists_c1_cellPartition_oneSigned_partialDeriv
#print axioms CountingOMinimal.MonotoneCells.separatelyMonotoneOn_of_oneSigned_partialDeriv
#print axioms CountingOMinimal.MonotoneCells.exists_c1_cellPartition_separatelyMonotone_on_coordinateConnected
#print axioms CountingOMinimal.MonotoneCells.exists_c1_cellPartition_verticalMono
