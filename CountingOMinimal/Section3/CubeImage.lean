/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# The `ivl` (region) constructor is a cube image, in every base dimension

Member m7 of swarm `smxd8mulu`, direction `d10`.

`ChartFree.lean` reduces "every cell is a cube image" to the single residual step
`IsCubeImageRegionStep S`: the region between the graphs of two `EReal`-valued definable
functions `f < g` over a cube image `X` is itself a cube image (of dimension one more).
Only the case `X = {point}` was proved there (`isCubeImage_ivl_over_point`).  This file
proves the general step.

The parametrisation is
`u ↦ (φ (init u), ereInterpOn (f (φ (init u))) (g (φ (init u))) (lastCoord u))`,
where `φ` parametrises `X`.  Membership and surjectivity are `ereInterpOn_mem` and
`ereInterpOn_surj` from `Param.lean`; the work is the definability of the graph, which is
split into the four endpoint patterns `(a,b)`, `(a,⊤)`, `(⊥,b)`, `(⊥,⊤)`, each of which
turns `y = ereInterpOn a b t` into a polynomial equation in the base value, the height
value, `t` and `y` (the `ereInterpOn_*_iff` reductions of `Param.lean`).

No `sorry`, no `axiom`, no `native_decide`; nothing from the statement layer.
-/
import CountingOMinimal.Section3.ChartFree
import CountingOMinimal.Section3.Param

open Set Function
namespace CountingOMinimal
noncomputable section

variable {S : OMinStructure}

/-- Two `Fin`s of the same value are equal. -/
private theorem fin_ext_eq {N : ℕ} {i j : Fin N} (h : (i : ℕ) = (j : ℕ)) : i = j := Fin.ext h

/-! ## 1. Coordinate bookkeeping in the ambient space `(d+1) + (n+1)` -/

section Coords

variable {d n : ℕ}

/-- The base block `init (snd (fst Q))` of `Q : Space ((d+1)+(n+1)+k)` has coordinate `j`
equal to coordinate `(d+1)+j` of `Q`. -/
theorem initSndFst_coord {k : ℕ} (Q : Space (((d + 1) + (n + 1)) + k)) (j : Fin n) :
    (init (snd (m := d + 1) (n := n + 1) (fst (m := (d + 1) + (n + 1)) (n := k) Q))) j
      = Q ⟨(d + 1) + (j : ℕ), by have := j.isLt; omega⟩ := by
  simp only [init, snd, fst, Fin.val_castSucc, Fin.val_natAdd, Fin.val_castAdd]
  exact congrArg Q (fin_ext_eq (by simp))

/-- The point `snocPt (init (snd (fst Q))) v` agrees with `Q`'s base block on the first `n`
coordinates. -/
theorem snocPt_initSndFst_coord {k : ℕ} (Q : Space (((d + 1) + (n + 1)) + k)) (v : ℝ) (j : Fin n) :
    (snocPt (init (snd (m := d + 1) (n := n + 1) (fst (m := (d + 1) + (n + 1)) (n := k) Q))) v)
        (Fin.castSucc j)
      = Q ⟨(d + 1) + (j : ℕ), by have := j.isLt; omega⟩ := by
  rw [snocPt]
  simp only [Fin.val_castSucc]
  rw [dif_pos j.isLt]
  exact initSndFst_coord Q j

/-- The `λ`-coordinate: `lastCoord (fst (fst Q))` is coordinate `d` of `Q`. -/
theorem lastCoordFstFst {k : ℕ} (Q : Space (((d + 1) + (n + 1)) + k)) :
    lastCoord (fst (m := d + 1) (n := n + 1) (fst (m := (d + 1) + (n + 1)) (n := k) Q))
      = Q ⟨d, by omega⟩ := by
  simp only [lastCoord, fst, Fin.val_last, Fin.val_natAdd, Fin.val_castAdd]
  exact congrArg Q (fin_ext_eq (by simp))

/-- The `y`-coordinate: `lastCoord (snd (fst Q))` is coordinate `(d+1)+n` of `Q`. -/
theorem lastCoordSndFst {k : ℕ} (Q : Space (((d + 1) + (n + 1)) + k)) :
    lastCoord (snd (m := d + 1) (n := n + 1) (fst (m := (d + 1) + (n + 1)) (n := k) Q))
      = Q ⟨(d + 1) + n, by omega⟩ := by
  simp only [lastCoord, snd, fst, Fin.val_last, Fin.val_natAdd, Fin.val_castAdd]
  exact congrArg Q (fin_ext_eq (by simp))

end Coords

/-! ## 2. Substituting a witness into a definable set of `Space (n+1)` -/

section SubstWitness

variable {d n k : ℕ}

/-- **Replacing the last coordinate by a coordinate of the ambient space.**  For a definable
`G ⊆ ℝ^{n+1}` and a coordinate index `c` of `Q : Space (((d+1)+(n+1))+k)` beyond the base
block, the set of `Q` for which the point `(init (snd (fst Q)), Q c) ∈ ℝ^{n+1}` lies in `G` is
definable. -/
theorem definable_substWitness {G : Set (Space (n + 1))} (hG : S.Definable (n + 1) G)
    (c : ℕ) (hc : c < ((d + 1) + (n + 1)) + k) (hd : d + 1 + n < c) :
    S.Definable (((d + 1) + (n + 1)) + k)
      {Q : Space (((d + 1) + (n + 1)) + k) |
        snocPt (init (snd (m := d + 1) (n := n + 1) (fst (m := (d + 1) + (n + 1)) (n := k) Q)))
          (Q ⟨c, hc⟩) ∈ G} := by
  classical
  set e : Fin (n + 1) → Fin (((d + 1) + (n + 1)) + k) := fun i =>
    if h : (i : ℕ) < n then ⟨(d + 1) + i, by omega⟩ else ⟨c, hc⟩ with he
  have he_lt : ∀ (i : Fin (n + 1)), (h : (i : ℕ) < n) → e i = ⟨(d + 1) + i, by omega⟩ := by
    intro i h
    simp only [he]
    rw [dif_pos h]
  have he_last : e (Fin.last n) = ⟨c, hc⟩ := by
    simp only [he, Fin.val_last]
    rw [dif_neg (Nat.lt_irrefl n)]
  have hcoord : ∀ Q : Space (((d + 1) + (n + 1)) + k),
      coordMap e Q = snocPt (init (snd (m := d + 1) (n := n + 1)
        (fst (m := (d + 1) + (n + 1)) (n := k) Q))) (Q ⟨c, hc⟩) := by
    intro Q
    funext i
    rw [coordMap_apply]
    by_cases h : (i : ℕ) < n
    · rw [he_lt i h]
      exact (snocPt_initSndFst_coord Q (Q ⟨c, hc⟩) ⟨i, h⟩).symm
    · have hi : i = Fin.last n := fin_ext_eq (by simp only [Fin.val_last]; omega)
      subst hi
      rw [he_last]
      exact (lastCoord_snocPt _ _).symm
  have h := definable_preimage_coordEmb S e hG
  convert h using 2
  ext Q
  rw [hcoord Q]

end SubstWitness

/-! ## 3. The two pointwise-coordinate identities for the enlarged space -/

section WitnessCoords

variable {d n : ℕ}

/-- In `Space (((d+1)+(n+1))+2)`, the first witness is coordinate `(d+1)+(n+1)`. -/
theorem witness0_coord (Q : Space (((d + 1) + (n + 1)) + 2)) :
    (snd (m := (d + 1) + (n + 1)) (n := 2) Q) 0 = Q ⟨(d + 1) + (n + 1), by omega⟩ := by
  simp only [snd, Fin.val_zero, Fin.val_natAdd]
  exact congrArg Q (fin_ext_eq (by simp))

/-- In `Space (((d+1)+(n+1))+2)`, the second witness is coordinate `(d+1)+(n+1)+1`. -/
theorem witness1_coord (Q : Space (((d + 1) + (n + 1)) + 2)) :
    (snd (m := (d + 1) + (n + 1)) (n := 2) Q) 1 = Q ⟨(d + 1) + (n + 1) + 1, by omega⟩ := by
  simp only [snd, Fin.val_one, Fin.val_natAdd]
  exact congrArg Q (fin_ext_eq (by simp))

end WitnessCoords

/-! ## 4. Base-level pieces: the graph of an `EReal`-valued function and its finite locus -/

section BaseLevel

variable {n : ℕ}

/-- The `toReal` graph of `f` over `X`, as a subset of `Space (n+1)`. -/
def ereGraph (X : Set (Space n)) (f : Space n → EReal) : Set (Space (n + 1)) :=
  {p | init p ∈ X ∧ (lastCoord p : EReal) = f (init p)}

/-- The locus where `f` is finite, i.e. real-valued. -/
def ereFinite (X : Set (Space n)) (f : Space n → EReal) : Set (Space n) :=
  {x | ∃ t : ℝ, snocPt x t ∈ ereGraph X f}

theorem mem_ereGraph {X : Set (Space n)} {f : Space n → EReal} {x : Space n} {t : ℝ} :
    snocPt x t ∈ ereGraph X f ↔ x ∈ X ∧ (t : EReal) = f x := by
  have h1 : init (snocPt x t) = x := init_snocPt x t
  have h2 : lastCoord (snocPt x t) = t := lastCoord_snocPt x t
  simp only [ereGraph, mem_ofPred_eq, h1, h2]

theorem definable_ereFinite {X : Set (Space n)} {f : Space n → EReal}
    (hf : S.Definable (n + 1) (ereGraph X f)) :
    S.Definable n (ereFinite X f) := by
  have h := S.definable_proj n hf
  convert h using 2
  ext x
  simp [ereFinite, ereGraph]

theorem ereFinite_eq {X : Set (Space n)} {f : Space n → EReal} {x : Space n} :
    x ∈ ereFinite X f ↔ x ∈ X ∧ f x ≠ ⊥ ∧ f x ≠ ⊤ := by
  constructor
  · rintro ⟨t, hmem⟩
    rw [mem_ereGraph] at hmem
    exact ⟨hmem.1, by rw [← hmem.2]; simp, by rw [← hmem.2]; simp⟩
  · rintro ⟨hx, hb, ht⟩
    exact ⟨(f x).toReal, mem_ereGraph.mpr ⟨hx, by rw [EReal.coe_toReal ht hb]⟩⟩

/-- **The real graph of `f` over its finite locus is definable.** -/
theorem definable_ereal_toReal_finite {X : Set (Space n)} {f : Space n → EReal}
    (hX : S.Definable n X) (hf : S.Definable (n + 1) (ereGraph X f)) :
    S.Definable (n + 1) {p : Space (n + 1) | init p ∈ ereFinite X f ∧ lastCoord p = (f (init p)).toReal} := by
  classical
  have hfin : S.Definable n (ereFinite X f) := definable_ereFinite hf
  have hf' : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ ereFinite X f ∧ (lastCoord p : EReal) = f (init p)} := by
    have hcyl : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ ereFinite X f} :=
      S.definable_cons n hfin
    have hset : ({p : Space (n + 1) | init p ∈ ereFinite X f} ∩ ereGraph X f)
        = {p : Space (n + 1) | init p ∈ ereFinite X f ∧ (lastCoord p : EReal) = f (init p)} := by
      ext p
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, (ereFinite_eq.mp h1).1, h2⟩
    have h := lemma_3_1_i_proof S hcyl hf
    rw [hset] at h
    exact h
  have hne : ∀ x ∈ ereFinite X f, f x ≠ ⊥ := fun x hx => ((ereFinite_eq.mp hx).2.1)
  exact param_definable_ereal_toReal_bot (S := S) hfin hf' hne

theorem mem_realGraph {X : Set (Space n)} {f : Space n → EReal} {x : Space n} {s : ℝ} :
    snocPt x s ∈ {p : Space (n + 1) | init p ∈ ereFinite X f ∧ lastCoord p = (f (init p)).toReal}
      ↔ x ∈ ereFinite X f ∧ s = (f x).toReal := by
  have h1 : init (snocPt x s) = x := init_snocPt x s
  have h2 : lastCoord (snocPt x s) = s := lastCoord_snocPt x s
  simp only [mem_ofPred_eq, h1, h2]

theorem realGraph_mem_iff_coe {X : Set (Space n)} {f : Space n → EReal} {x : Space n}
    (hx : x ∈ ereFinite X f) : f x = (((f x).toReal : ℝ) : EReal) := by
  obtain ⟨hb, ht⟩ := (ereFinite_eq.mp hx).2
  exact (EReal.coe_toReal ht hb).symm

end BaseLevel

/-! ## 5. Ambient-level pullbacks -/

section Ambient

variable {d n k : ℕ}

/-- The base block of the ambient point, as an index map pullback. -/
theorem definable_basePre {A : Set (Space n)} (hA : S.Definable n A) :
    S.Definable (((d + 1) + (n + 1)) + k)
      {Q : Space (((d + 1) + (n + 1)) + k) |
        init (snd (m := d + 1) (n := n + 1) (fst (m := (d + 1) + (n + 1)) (n := k) Q)) ∈ A} := by
  classical
  have hcoord : ∀ Q : Space (((d + 1) + (n + 1)) + k),
      coordMap (fun j : Fin n => (⟨(d + 1) + (j : ℕ), by omega⟩ : Fin (((d + 1) + (n + 1)) + k))) Q
        = init (snd (m := d + 1) (n := n + 1) (fst (m := (d + 1) + (n + 1)) (n := k) Q)) := by
    intro Q
    funext j
    rw [coordMap_apply]
    exact (initSndFst_coord Q j).symm
  have h := definable_preimage_coordEmb S
    (fun j : Fin n => (⟨(d + 1) + (j : ℕ), by omega⟩ : Fin (((d + 1) + (n + 1)) + k))) hA
  convert h using 2
  ext Q
  rw [hcoord Q]

/-- The `λ`-coordinate of the ambient point lies in `(0,1)`. -/
theorem definable_lamCube :
    S.Definable (((d + 1) + (n + 1)) + k)
      {Q : Space (((d + 1) + (n + 1)) + k) |
        0 < lastCoord (fst (m := d + 1) (n := n + 1) (fst (m := (d + 1) + (n + 1)) (n := k) Q)) ∧
        lastCoord (fst (m := d + 1) (n := n + 1) (fst (m := (d + 1) + (n + 1)) (n := k) Q)) < 1} := by
  classical
  have hcoord : ∀ Q : Space (((d + 1) + (n + 1)) + k),
      coordMap (fun _ : Fin 2 => (⟨d, by omega⟩ : Fin (((d + 1) + (n + 1)) + k))) Q
        = fun _ : Fin 2 =>
          lastCoord (fst (m := d + 1) (n := n + 1) (fst (m := (d + 1) + (n + 1)) (n := k) Q)) := by
    intro Q
    funext j
    rw [coordMap_apply]
    exact lastCoordFstFst Q
  have hpos : S.Definable 2 {x : Space 2 | 0 < x 0 ∧ x 0 < 1} :=
    lemma_3_1_i_proof S (param_definable_coord_pos (S := S) (0 : Fin 2))
      (param_definable_coord_lt_one (S := S) (0 : Fin 2))
  have h := definable_preimage_coordEmb S
    (fun _ : Fin 2 => (⟨d, by omega⟩ : Fin (((d + 1) + (n + 1)) + k))) hpos
  convert h using 2
  ext Q
  rw [hcoord Q]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2⟩

end Ambient

/-! ## 6. The parametrising map of the region, its membership and its surjectivity -/

section ParamMap

variable {d n : ℕ}

/-- **The parametrisation of the region between the graphs of `f` and `g`** over the cube
image `X = φ '' unitCube d`.  Outside the cube it is set to zero, which makes the graph
definability below a finite case analysis. -/
def regionParam (φ : Space d → Space n) (f g : Space n → EReal) (u : Space (d + 1)) :
    Space (n + 1) := by
  classical
  exact if u ∈ unitCube (d + 1) then
    snocPt (φ (init u)) (ereInterpOn (f (φ (init u))) (g (φ (init u))) (lastCoord u))
  else fun _ => 0

theorem regionParam_of_mem {φ : Space d → Space n} {f g : Space n → EReal} {u : Space (d + 1)}
    (hu : u ∈ unitCube (d + 1)) :
    regionParam φ f g u
      = snocPt (φ (init u)) (ereInterpOn (f (φ (init u))) (g (φ (init u))) (lastCoord u)) := by
  classical
  simp only [regionParam, hu, if_pos]

theorem regionParam_of_not_mem {φ : Space d → Space n} {f g : Space n → EReal} {u : Space (d + 1)}
    (hu : u ∉ unitCube (d + 1)) : regionParam φ f g u = fun _ => 0 := by
  classical
  simp [regionParam, hu]

/-- **The region parametrisation lands in the region.** -/
theorem regionParam_mem {φ : Space d → Space n} {f g : Space n → EReal} {X : Set (Space n)}
    (hfg : ∀ x ∈ X, f x < g x) (hmap : MapsTo φ (unitCube d) X) :
    MapsTo (regionParam φ f g) (unitCube (d + 1))
      {p : Space (n + 1) | init p ∈ X ∧ f (init p) < (lastCoord p : EReal) ∧
        (lastCoord p : EReal) < g (init p)} := by
  intro u hu
  obtain ⟨hu1, hu2, hu3⟩ := mem_unitCube_succ.mp hu
  have hx : φ (init u) ∈ X := hmap hu1
  rw [regionParam_of_mem hu]
  exact ⟨by simpa using hx, by simpa using (ereInterpOn_mem (hfg _ hx) hu2 hu3).1,
    by simpa using (ereInterpOn_mem (hfg _ hx) hu2 hu3).2⟩

/-- **The region parametrisation is onto the region.** -/
theorem regionParam_surj {φ : Space d → Space n} {f g : Space n → EReal} {X : Set (Space n)}
    (hfg : ∀ x ∈ X, f x < g x) (hsurj : X ⊆ φ '' unitCube d) :
    {p : Space (n + 1) | init p ∈ X ∧ f (init p) < (lastCoord p : EReal) ∧
      (lastCoord p : EReal) < g (init p)} ⊆ regionParam φ f g '' unitCube (d + 1) := by
  rintro p ⟨hx, h1, h2⟩
  obtain ⟨v, hv, hveq⟩ := hsurj hx
  obtain ⟨t, ht0, ht1, hteq⟩ := ereInterpOn_surj (hfg (init p) hx) h1 h2
  have hu : snocPt v t ∈ unitCube (d + 1) :=
    mem_unitCube_succ.mpr ⟨by rw [init_snocPt]; exact hv,
      by rw [lastCoord_snocPt]; exact ht0, by rw [lastCoord_snocPt]; exact ht1⟩
  refine ⟨snocPt v t, hu, ?_⟩
  rw [regionParam_of_mem hu, init_snocPt, lastCoord_snocPt, hveq, hteq, snocPt_init_lastCoord]

end ParamMap

/-! ## 7. The ambient coordinates of a graph point -/

section Region

variable {d n : ℕ}

/-- The ambient dimension `(d+1) + (n+1)` of the graph of the region parametrisation. -/
abbrev regN (d n : ℕ) : ℕ := (d + 1) + (n + 1)

/-- The base block of an enlarged ambient point. -/
def regBase (d n : ℕ) {k : ℕ} (Q : Space (regN d n + k)) : Space n :=
  init (snd (m := d + 1) (n := n + 1) (fst (m := regN d n) (n := k) Q))

/-- The `λ`-coordinate of an enlarged ambient point. -/
def regLam (d n : ℕ) {k : ℕ} (Q : Space (regN d n + k)) : ℝ :=
  lastCoord (fst (m := d + 1) (n := n + 1) (fst (m := regN d n) (n := k) Q))

/-- The height block of an enlarged ambient point. -/
def regY (d n : ℕ) {k : ℕ} (Q : Space (regN d n + k)) : ℝ :=
  lastCoord (snd (m := d + 1) (n := n + 1) (fst (m := regN d n) (n := k) Q))

theorem fst_zero {q : Space (regN d n)} : fst (m := regN d n) (n := 0) q = q := rfl

theorem fst_nested_two {q : Space (regN d n)} (F G : ℝ) :
    fst (m := regN d n) (n := 2)
      (snocPt (n := regN d n + 1) (snocPt (n := regN d n) q F) G) = q := by
  funext i
  simp [fst, snocPt]

theorem fst_nested_one {q : Space (regN d n)} (F : ℝ) :
    fst (m := regN d n) (n := 1) (snocPt (n := regN d n) q F) = q := by
  funext i
  simp [fst, snocPt]

theorem regBase_snocPt_snocPt {q : Space (regN d n)} (F G : ℝ) :
    regBase d n (k := 2) (snocPt (n := regN d n + 1) (snocPt (n := regN d n) q F) G)
      = regBase d n (k := 0) q := by
  simp only [regBase, fst_nested_two, fst_zero]

theorem regLam_snocPt_snocPt {q : Space (regN d n)} (F G : ℝ) :
    regLam d n (k := 2) (snocPt (n := regN d n + 1) (snocPt (n := regN d n) q F) G)
      = regLam d n (k := 0) q := by
  simp only [regLam, fst_nested_two, fst_zero]

theorem regY_snocPt_snocPt {q : Space (regN d n)} (F G : ℝ) :
    regY d n (k := 2) (snocPt (n := regN d n + 1) (snocPt (n := regN d n) q F) G)
      = regY d n (k := 0) q := by
  simp only [regY, fst_nested_two, fst_zero]

theorem regBase_snocPt {q : Space (regN d n)} (F : ℝ) :
    regBase d n (k := 1) (snocPt (n := regN d n) q F) = regBase d n (k := 0) q := by
  simp only [regBase, fst_nested_one, fst_zero]

theorem regLam_snocPt {q : Space (regN d n)} (F : ℝ) :
    regLam d n (k := 1) (snocPt (n := regN d n) q F) = regLam d n (k := 0) q := by
  simp only [regLam, fst_nested_one, fst_zero]

theorem regY_snocPt {q : Space (regN d n)} (F : ℝ) :
    regY d n (k := 1) (snocPt (n := regN d n) q F) = regY d n (k := 0) q := by
  simp only [regY, fst_nested_one, fst_zero]

theorem wit0_snocPt_snocPt {q : Space (regN d n)} (F G : ℝ) :
    (snd (m := regN d n) (n := 2) (snocPt (n := regN d n + 1) (snocPt (n := regN d n) q F) G)) 0 = F := by
  simp [snd, snocPt]

theorem wit1_snocPt_snocPt {q : Space (regN d n)} (F G : ℝ) :
    (snd (m := regN d n) (n := 2) (snocPt (n := regN d n + 1) (snocPt (n := regN d n) q F) G)) 1 = G := by
  simp [snd, snocPt]

theorem wit0_snocPt {q : Space (regN d n)} (F : ℝ) :
    (snd (m := regN d n) (n := 1) (snocPt (n := regN d n) q F)) 0 = F := by
  simp [snd, snocPt]

/-- The real graph of `f` over the finite locus. -/
abbrev realGraph (X : Set (Space n)) (f : Space n → EReal) : Set (Space (n + 1)) :=
  {p | init p ∈ ereFinite X f ∧ lastCoord p = (f (init p)).toReal}

theorem definable_realGraph {X : Set (Space n)} {f : Space n → EReal}
    (hX : S.Definable n X) (hf : S.Definable (n + 1) (ereGraph X f)) :
    S.Definable (n + 1) (realGraph X f) :=
  definable_ereal_toReal_finite hX hf

theorem mem_realGraph' {X : Set (Space n)} {f : Space n → EReal} {x : Space n} {s : ℝ} :
    snocPt x s ∈ realGraph X f ↔ x ∈ ereFinite X f ∧ s = (f x).toReal :=
  mem_realGraph

/-- The set of enlarged ambient points whose chosen coordinate is a real value of `f`. -/
def witF (d n : ℕ) {k : ℕ} (X : Set (Space n)) (f : Space n → EReal) (c : ℕ)
    (hc : c < regN d n + k) : Set (Space (regN d n + k)) :=
  {Q | snocPt (regBase d n Q) (Q ⟨c, hc⟩) ∈ realGraph X f}

theorem definable_witF {k c : ℕ} {hc : c < regN d n + k} {X : Set (Space n)} {f : Space n → EReal}
    (hG : S.Definable (n + 1) (realGraph X f)) (hd : d + 1 + n < c) :
    S.Definable (regN d n + k) (witF d n X f c hc) :=
  definable_substWitness (S := S) hG c hc hd

theorem mem_witF {k c : ℕ} {hc : c < regN d n + k} {X : Set (Space n)} {f : Space n → EReal}
    {Q : Space (regN d n + k)} :
    Q ∈ witF d n X f c hc ↔ regBase d n Q ∈ ereFinite X f ∧ Q ⟨c, hc⟩ = (f (regBase d n Q)).toReal :=
  mem_realGraph'

/-- The enlarged ambient points whose base block lies in a definable base set. -/
def basePre (d n : ℕ) {k : ℕ} (A : Set (Space n)) : Set (Space (regN d n + k)) :=
  {Q | regBase d n Q ∈ A}

theorem definable_basePre' {k : ℕ} {A : Set (Space n)} (hA : S.Definable n A) :
    S.Definable (regN d n + k) (basePre d n A) :=
  definable_basePre (S := S) hA

/-- The enlarged ambient points with `λ ∈ (0,1)`. -/
def lamIoo (d n : ℕ) {k : ℕ} : Set (Space (regN d n + k)) :=
  {Q | 0 < regLam d n Q ∧ regLam d n Q < 1}

theorem definable_lamIoo {k : ℕ} : S.Definable (regN d n + k) (lamIoo d n (k := k)) :=
  definable_lamCube (S := S)

/-- A polynomial equation on the enlarged ambient space. -/
def polyZero (d n : ℕ) {k : ℕ} (p : MvPolynomial (Fin (regN d n + k)) ℝ) :
    Set (Space (regN d n + k)) :=
  {Q | MvPolynomial.eval Q p = 0}

theorem definable_polyZero {k : ℕ} (p : MvPolynomial (Fin (regN d n + k)) ℝ) :
    S.Definable (regN d n + k) (polyZero d n p) :=
  param_definable_poly_eq (S := S) p

end Region

/-! ## 8. The four endpoint patterns as definable sets -/

section CaseSets

variable {d n : ℕ}

/-- Coordinate equality for the height coordinate. -/
theorem regY_eq_coord {k : ℕ} (Q : Space (regN d n + k)) :
    regY d n Q = Q ⟨(d + 1) + n, by first | omega | (simp only [regN]; omega)⟩ :=
  lastCoordSndFst Q

/-- Coordinate equality for the `λ` coordinate. -/
theorem regLam_eq_coord {k : ℕ} (Q : Space (regN d n + k)) :
    regLam d n Q = Q ⟨d, by first | omega | (simp only [regN]; omega)⟩ :=
  lastCoordFstFst Q

/-- The `(a,b)` equation. -/
noncomputable def pFF (d n : ℕ) : MvPolynomial (Fin (regN d n + 2)) ℝ :=
  MvPolynomial.X ⟨(d + 1) + n, by first | omega | (simp only [regN]; omega)⟩ -
    (MvPolynomial.X ⟨regN d n, by first | omega | (simp only [regN]; omega)⟩ +
      MvPolynomial.X ⟨d, by first | omega | (simp only [regN]; omega)⟩ *
        (MvPolynomial.X ⟨regN d n + 1, by first | omega | (simp only [regN]; omega)⟩ - MvPolynomial.X ⟨regN d n, by first | omega | (simp only [regN]; omega)⟩))

/-- The `(a,⊤)` equation. -/
noncomputable def pFT (d n : ℕ) : MvPolynomial (Fin (regN d n + 1)) ℝ :=
  MvPolynomial.X ⟨(d + 1) + n, by first | omega | (simp only [regN]; omega)⟩ * (1 - MvPolynomial.X ⟨d, by first | omega | (simp only [regN]; omega)⟩) -
    (MvPolynomial.X ⟨regN d n, by first | omega | (simp only [regN]; omega)⟩ * (1 - MvPolynomial.X ⟨d, by first | omega | (simp only [regN]; omega)⟩) +
      MvPolynomial.X ⟨d, by first | omega | (simp only [regN]; omega)⟩)

/-- The `(⊥,b)` equation. -/
noncomputable def pBG (d n : ℕ) : MvPolynomial (Fin (regN d n + 1)) ℝ :=
  MvPolynomial.X ⟨(d + 1) + n, by first | omega | (simp only [regN]; omega)⟩ * MvPolynomial.X ⟨d, by first | omega | (simp only [regN]; omega)⟩ -
    (MvPolynomial.X ⟨regN d n, by first | omega | (simp only [regN]; omega)⟩ * MvPolynomial.X ⟨d, by first | omega | (simp only [regN]; omega)⟩ -
      (1 - MvPolynomial.X ⟨d, by first | omega | (simp only [regN]; omega)⟩))

/-- The `(⊥,⊤)` equation. -/
noncomputable def pBT (d n : ℕ) : MvPolynomial (Fin (regN d n)) ℝ :=
  MvPolynomial.X ⟨(d + 1) + n, by first | omega | (simp only [regN]; omega)⟩ * MvPolynomial.X ⟨d, by first | omega | (simp only [regN]; omega)⟩ *
      (1 - MvPolynomial.X ⟨d, by first | omega | (simp only [regN]; omega)⟩) -
    ((1 - MvPolynomial.X ⟨d, by first | omega | (simp only [regN]; omega)⟩) * (1 - MvPolynomial.X ⟨d, by first | omega | (simp only [regN]; omega)⟩) -
      MvPolynomial.X ⟨d, by first | omega | (simp only [regN]; omega)⟩ * MvPolynomial.X ⟨d, by first | omega | (simp only [regN]; omega)⟩)

/-- **The `(a,b)` case.** -/
def ffSet (d n : ℕ) (X : Set (Space n)) (f g : Space n → EReal) :
    Set (Space (regN d n + 2)) :=
  witF d n X f (regN d n) (by first | omega | (simp only [regN]; omega)) ∩ witF d n X g (regN d n + 1) (by first | omega | (simp only [regN]; omega))
    ∩ lamIoo d n ∩ polyZero d n (pFF d n)

/-- **The `(a,⊤)` case.** -/
def ftSet (d n : ℕ) (X : Set (Space n)) (f g : Space n → EReal) :
    Set (Space (regN d n + 1)) :=
  witF d n X f (regN d n) (by first | omega | (simp only [regN]; omega)) ∩ basePre d n (ereFinite X g)ᶜ
    ∩ lamIoo d n ∩ polyZero d n (pFT d n)

/-- **The `(⊥,b)` case.** -/
def bgSet (d n : ℕ) (X : Set (Space n)) (f g : Space n → EReal) :
    Set (Space (regN d n + 1)) :=
  basePre d n (ereFinite X f)ᶜ ∩ witF d n X g (regN d n) (by first | omega | (simp only [regN]; omega))
    ∩ lamIoo d n ∩ polyZero d n (pBG d n)

/-- **The `(⊥,⊤)` case.** -/
def btSet (d n : ℕ) (X : Set (Space n)) (f g : Space n → EReal) : Set (Space (regN d n)) :=
  basePre d n (k := 0) (ereFinite X f)ᶜ ∩ basePre d n (k := 0) (ereFinite X g)ᶜ
    ∩ lamIoo d n (k := 0) ∩ polyZero d n (k := 0) (pBT d n)

/-! ### Definability of the four cases -/

theorem definable_ffSet {X : Set (Space n)} {f g : Space n → EReal}
    (hX : S.Definable n X) (hf : S.Definable (n + 1) (ereGraph X f))
    (hg : S.Definable (n + 1) (ereGraph X g)) :
    S.Definable (regN d n + 2) (ffSet d n X f g) := by
  have hF := definable_witF (d := d) (n := n) (k := 2) (c := regN d n) (hc := by first | omega | (simp only [regN]; omega))
    (definable_realGraph (S := S) hX hf) (by first | omega | (simp only [regN]; omega))
  have hG := definable_witF (d := d) (n := n) (k := 2) (c := regN d n + 1) (hc := by first | omega | (simp only [regN]; omega))
    (definable_realGraph (S := S) hX hg) (by first | omega | (simp only [regN]; omega))
  exact lemma_3_1_i_proof S (lemma_3_1_i_proof S (lemma_3_1_i_proof S hF hG)
    (definable_lamIoo (d := d) (n := n) (k := 2))) (definable_polyZero (d := d) (n := n) _)

theorem definable_ftSet {X : Set (Space n)} {f g : Space n → EReal}
    (hX : S.Definable n X) (hf : S.Definable (n + 1) (ereGraph X f))
    (hg : S.Definable (n + 1) (ereGraph X g)) :
    S.Definable (regN d n + 1) (ftSet d n X f g) := by
  have hF := definable_witF (d := d) (n := n) (k := 1) (c := regN d n) (hc := by first | omega | (simp only [regN]; omega))
    (definable_realGraph (S := S) hX hf) (by first | omega | (simp only [regN]; omega))
  have hGf : S.Definable (regN d n + 1) (basePre d n (ereFinite X g)ᶜ) :=
    S.definable_compl _ (definable_basePre' (S := S) (d := d) (n := n) (k := 1)
      (definable_ereFinite (S := S) hg))
  exact lemma_3_1_i_proof S (lemma_3_1_i_proof S (lemma_3_1_i_proof S hF hGf)
    (definable_lamIoo (d := d) (n := n) (k := 1))) (definable_polyZero (d := d) (n := n) _)

theorem definable_bgSet {X : Set (Space n)} {f g : Space n → EReal}
    (hX : S.Definable n X) (hf : S.Definable (n + 1) (ereGraph X f))
    (hg : S.Definable (n + 1) (ereGraph X g)) :
    S.Definable (regN d n + 1) (bgSet d n X f g) := by
  have hG := definable_witF (d := d) (n := n) (k := 1) (c := regN d n) (hc := by first | omega | (simp only [regN]; omega))
    (definable_realGraph (S := S) hX hg) (by first | omega | (simp only [regN]; omega))
  have hFf : S.Definable (regN d n + 1) (basePre d n (ereFinite X f)ᶜ) :=
    S.definable_compl _ (definable_basePre' (S := S) (d := d) (n := n) (k := 1)
      (definable_ereFinite (S := S) hf))
  exact lemma_3_1_i_proof S (lemma_3_1_i_proof S (lemma_3_1_i_proof S hFf hG)
    (definable_lamIoo (d := d) (n := n) (k := 1))) (definable_polyZero (d := d) (n := n) _)

theorem definable_btSet {X : Set (Space n)} {f g : Space n → EReal}
    (hX : S.Definable n X) (hf : S.Definable (n + 1) (ereGraph X f))
    (hg : S.Definable (n + 1) (ereGraph X g)) :
    S.Definable (regN d n) (btSet d n X f g) := by
  have hFf : S.Definable (regN d n) (basePre d n (k := 0) (ereFinite X f)ᶜ) := by
    have h := S.definable_compl (regN d n + 0) (definable_basePre' (S := S) (d := d) (n := n)
      (k := 0) (definable_ereFinite (S := S) hf))
    simpa [basePre, Set.compl_setOf] using h
  have hGf : S.Definable (regN d n) (basePre d n (k := 0) (ereFinite X g)ᶜ) := by
    have h := S.definable_compl (regN d n + 0) (definable_basePre' (S := S) (d := d) (n := n)
      (k := 0) (definable_ereFinite (S := S) hg))
    simpa [basePre, Set.compl_setOf] using h
  exact lemma_3_1_i_proof S (lemma_3_1_i_proof S (lemma_3_1_i_proof S hFf hGf)
    (definable_lamIoo (d := d) (n := n) (k := 0)))
    (definable_polyZero (d := d) (n := n) (k := 0) (pBT d n))

/-! ### Projections -/

/-- Existential elimination of the last coordinate. -/
def projE (N : ℕ) (A : Set (Space (N + 1))) : Set (Space N) :=
  {q | ∃ t : ℝ, snocPt (n := N) q t ∈ A}

theorem definable_projE {N : ℕ} {A : Set (Space (N + 1))} (hA : S.Definable (N + 1) A) :
    S.Definable N (projE N A) :=
  S.definable_proj N hA

/-- Existential elimination of one witness coordinate. -/
abbrev proj1 (d n : ℕ) (A : Set (Space (regN d n + 1))) : Set (Space (regN d n)) :=
  projE (regN d n) A

theorem definable_proj1 {A : Set (Space (regN d n + 1))} (hA : S.Definable (regN d n + 1) A) :
    S.Definable (regN d n) (proj1 d n A) :=
  definable_projE hA

/-- Existential elimination of two witness coordinates. -/
abbrev proj2 (d n : ℕ) (A : Set (Space (regN d n + 2))) : Set (Space (regN d n)) :=
  projE (regN d n) (projE (regN d n + 1) A)

theorem definable_proj2 {A : Set (Space (regN d n + 2))} (hA : S.Definable (regN d n + 2) A) :
    S.Definable (regN d n) (proj2 d n A) :=
  definable_projE (definable_projE hA)

/-- The definable height set of the region parametrisation. -/
def heightSet (d n : ℕ) (X : Set (Space n)) (f g : Space n → EReal) : Set (Space (regN d n)) :=
  proj2 d n (ffSet d n X f g) ∪ proj1 d n (ftSet d n X f g) ∪ proj1 d n (bgSet d n X f g)
    ∪ btSet d n X f g

theorem definable_heightSet {X : Set (Space n)} {f g : Space n → EReal}
    (hX : S.Definable n X) (hf : S.Definable (n + 1) (ereGraph X f))
    (hg : S.Definable (n + 1) (ereGraph X g)) :
    S.Definable (regN d n) (heightSet d n X f g) :=
  S.definable_union _ (S.definable_union _ (S.definable_union _
    (definable_proj2 (definable_ffSet hX hf hg))
    (definable_proj1 (definable_ftSet hX hf hg)))
    (definable_proj1 (definable_bgSet hX hf hg)))
    (definable_btSet hX hf hg)

end CaseSets

/-! ## 9. Membership characterisations of the four cases -/

section CaseMem

variable {d n : ℕ} {X : Set (Space n)} {f g : Space n → EReal}

theorem wit_coord_zero {q : Space (regN d n)} (F G : ℝ) :
    (snocPt (n := regN d n + 1) (snocPt (n := regN d n) q F) G)
        ⟨regN d n, by first | omega | (simp only [regN]; omega)⟩ = F := by
  have h := wit0_snocPt_snocPt (d := d) (n := n) (q := q) F G
  rw [show (⟨regN d n, by first | omega | (simp only [regN]; omega)⟩ : Fin (regN d n + 2))
      = Fin.natAdd (regN d n) (0 : Fin 2) from fin_ext_eq (by simp)]
  exact h

theorem wit_coord_one {q : Space (regN d n)} (F G : ℝ) :
    (snocPt (n := regN d n + 1) (snocPt (n := regN d n) q F) G)
        ⟨regN d n + 1, by first | omega | (simp only [regN]; omega)⟩ = G := by
  have h := wit1_snocPt_snocPt (d := d) (n := n) (q := q) F G
  rw [show (⟨regN d n + 1, by first | omega | (simp only [regN]; omega)⟩ : Fin (regN d n + 2))
      = Fin.natAdd (regN d n) (1 : Fin 2) from fin_ext_eq (by simp)]
  exact h

theorem wit_coord_one_one {q : Space (regN d n)} (F : ℝ) :
    (snocPt (n := regN d n) q F) ⟨regN d n, by first | omega | (simp only [regN]; omega)⟩ = F := by
  have h := wit0_snocPt (d := d) (n := n) (q := q) F
  rw [show (⟨regN d n, by first | omega | (simp only [regN]; omega)⟩ : Fin (regN d n + 1))
      = Fin.natAdd (regN d n) (0 : Fin 1) from fin_ext_eq (by simp)]
  exact h

theorem eval_pFF {q : Space (regN d n)} (F G : ℝ) :
    MvPolynomial.eval (snocPt (n := regN d n + 1) (snocPt (n := regN d n) q F) G) (pFF d n)
      = regY d n (k := 2) (snocPt (n := regN d n + 1) (snocPt (n := regN d n) q F) G) -
        (F + regLam d n (k := 2) (snocPt (n := regN d n + 1) (snocPt (n := regN d n) q F) G) *
          (G - F)) := by
  simp [pFF, wit_coord_zero, wit_coord_one, regY_eq_coord, regLam_eq_coord]

theorem eval_pFT {q : Space (regN d n)} (F : ℝ) :
    MvPolynomial.eval (snocPt (n := regN d n) q F) (pFT d n)
      = regY d n (k := 1) (snocPt (n := regN d n) q F) * (1 - regLam d n (k := 1) (snocPt (n := regN d n) q F)) -
        (F * (1 - regLam d n (k := 1) (snocPt (n := regN d n) q F)) +
          regLam d n (k := 1) (snocPt (n := regN d n) q F)) := by
  simp [pFT, wit_coord_one_one, regY_eq_coord, regLam_eq_coord]

theorem eval_pBG {q : Space (regN d n)} (G : ℝ) :
    MvPolynomial.eval (snocPt (n := regN d n) q G) (pBG d n)
      = regY d n (k := 1) (snocPt (n := regN d n) q G) * regLam d n (k := 1) (snocPt (n := regN d n) q G) -
        (G * regLam d n (k := 1) (snocPt (n := regN d n) q G) -
          (1 - regLam d n (k := 1) (snocPt (n := regN d n) q G))) := by
  simp [pBG, wit_coord_one_one, regY_eq_coord, regLam_eq_coord]

theorem eval_pBT {q : Space (regN d n)} :
    MvPolynomial.eval q (pBT d n)
      = regY d n (k := 0) q * regLam d n (k := 0) q * (1 - regLam d n (k := 0) q) -
        ((1 - regLam d n (k := 0) q) * (1 - regLam d n (k := 0) q) -
          regLam d n (k := 0) q * regLam d n (k := 0) q) := by
  simp [pBT, regY_eq_coord, regLam_eq_coord]

theorem mem_ffSet {q : Space (regN d n)} (F G : ℝ) :
    (snocPt (n := regN d n + 1) (snocPt (n := regN d n) q F) G) ∈ ffSet d n X f g ↔
      (regBase d n (k := 0) q ∈ ereFinite X f ∧ F = (f (regBase d n (k := 0) q)).toReal) ∧
      (regBase d n (k := 0) q ∈ ereFinite X g ∧ G = (g (regBase d n (k := 0) q)).toReal) ∧
      (0 < regLam d n (k := 0) q ∧ regLam d n (k := 0) q < 1) ∧
      regY d n (k := 0) q - (F + regLam d n (k := 0) q * (G - F)) = 0 := by
  simp only [ffSet, Set.mem_inter_iff, lamIoo, polyZero, Set.mem_setOf_eq,
    mem_witF, regBase_snocPt_snocPt, regLam_snocPt_snocPt, regY_snocPt_snocPt, eval_pFF,
    wit_coord_zero, wit_coord_one]
  tauto

theorem mem_ftSet {q : Space (regN d n)} (F : ℝ) :
    (snocPt (n := regN d n) q F) ∈ ftSet d n X f g ↔
      (regBase d n (k := 0) q ∈ ereFinite X f ∧ F = (f (regBase d n (k := 0) q)).toReal) ∧
      regBase d n (k := 0) q ∉ ereFinite X g ∧
      (0 < regLam d n (k := 0) q ∧ regLam d n (k := 0) q < 1) ∧
      regY d n (k := 0) q * (1 - regLam d n (k := 0) q) -
        (F * (1 - regLam d n (k := 0) q) + regLam d n (k := 0) q) = 0 := by
  simp only [ftSet, Set.mem_inter_iff, lamIoo, polyZero, basePre, Set.mem_setOf_eq,
    Set.mem_compl_iff, mem_witF, regBase_snocPt, regLam_snocPt, regY_snocPt, eval_pFT,
    wit_coord_one_one]
  tauto

theorem mem_bgSet {q : Space (regN d n)} (G : ℝ) :
    (snocPt (n := regN d n) q G) ∈ bgSet d n X f g ↔
      regBase d n (k := 0) q ∉ ereFinite X f ∧
      (regBase d n (k := 0) q ∈ ereFinite X g ∧ G = (g (regBase d n (k := 0) q)).toReal) ∧
      (0 < regLam d n (k := 0) q ∧ regLam d n (k := 0) q < 1) ∧
      regY d n (k := 0) q * regLam d n (k := 0) q -
        (G * regLam d n (k := 0) q - (1 - regLam d n (k := 0) q)) = 0 := by
  simp only [bgSet, Set.mem_inter_iff, lamIoo, polyZero, basePre, Set.mem_setOf_eq,
    Set.mem_compl_iff, mem_witF, regBase_snocPt, regLam_snocPt, regY_snocPt, eval_pBG,
    wit_coord_one_one]
  tauto

theorem mem_btSet {q : Space (regN d n)} :
    q ∈ btSet d n X f g ↔
      regBase d n (k := 0) q ∉ ereFinite X f ∧ regBase d n (k := 0) q ∉ ereFinite X g ∧
      (0 < regLam d n (k := 0) q ∧ regLam d n (k := 0) q < 1) ∧
      regY d n (k := 0) q * regLam d n (k := 0) q * (1 - regLam d n (k := 0) q) -
        ((1 - regLam d n (k := 0) q) * (1 - regLam d n (k := 0) q) -
          regLam d n (k := 0) q * regLam d n (k := 0) q) = 0 := by
  simp [btSet, lamIoo, polyZero, basePre, eval_pBT]
  tauto

theorem mem_ffProj {q : Space (regN d n)} :
    q ∈ proj2 d n (ffSet d n X f g) ↔
      ∃ F G : ℝ, (snocPt (n := regN d n + 1) (snocPt (n := regN d n) q F) G) ∈ ffSet d n X f g := by
  simp only [proj2, projE, Set.mem_setOf_eq]

theorem mem_ftProj {q : Space (regN d n)} :
    q ∈ proj1 d n (ftSet d n X f g) ↔ ∃ F : ℝ, (snocPt (n := regN d n) q F) ∈ ftSet d n X f g :=
  Iff.rfl

theorem mem_bgProj {q : Space (regN d n)} :
    q ∈ proj1 d n (bgSet d n X f g) ↔ ∃ G : ℝ, (snocPt (n := regN d n) q G) ∈ bgSet d n X f g :=
  Iff.rfl

end CaseMem

/-! ## 10. The height equivalence: the four cases spell out `ereInterpOn` -/

section HeightIff

variable {X : Set (Space n)} {f g : Space n → EReal}

theorem eq_bot_of_not_mem_finite {x : Space n} (hbase : x ∈ X) (hne : f x ≠ ⊤)
    (h : x ∉ ereFinite X f) : f x = ⊥ := by
  rcases ereal_trichotomy (f x) with h1 | ⟨r, hr⟩ | h3
  · exact h1
  · exact absurd (show x ∈ ereFinite X f from ⟨r, mem_ereGraph.mpr ⟨hbase, hr.symm⟩⟩) h
  · exact absurd h3 hne

theorem eq_top_of_not_mem_finite {x : Space n} (hbase : x ∈ X) (hne : g x ≠ ⊥)
    (h : x ∉ ereFinite X g) : g x = ⊤ := by
  rcases ereal_trichotomy (g x) with h1 | ⟨r, hr⟩ | h3
  · exact absurd h1 hne
  · exact absurd (show x ∈ ereFinite X g from ⟨r, mem_ereGraph.mpr ⟨hbase, hr.symm⟩⟩) h
  · exact h3

/-- **The height set is exactly the set of points whose height is `ereInterpOn` of the
endpoints.**  This is the mathematical content of the graph definability: the four endpoint
patterns of `ereInterp` become polynomial equations. -/
theorem mem_heightSet_iff (hfg : ∀ x ∈ X, f x < g x) {q : Space (regN d n)}
    (hbase : regBase d n (k := 0) q ∈ X)
    (hlam : 0 < regLam d n (k := 0) q ∧ regLam d n (k := 0) q < 1) :
    q ∈ heightSet d n X f g ↔
      regY d n (k := 0) q
        = ereInterpOn (f (regBase d n (k := 0) q)) (g (regBase d n (k := 0) q))
            (regLam d n (k := 0) q) := by
  classical
  have hftop : f (regBase d n (k := 0) q) ≠ ⊤ := fun h => absurd (hfg _ hbase) (by rw [h]; exact not_top_lt)
  have hgbot : g (regBase d n (k := 0) q) ≠ ⊥ := fun h => absurd (hfg _ hbase) (by rw [h]; exact not_lt_bot)
  rw [heightSet]
  constructor
  · rintro (((hFF | hFT) | hBG) | hBT)
    · obtain ⟨F, G, hm⟩ := mem_ffProj.mp hFF
      rw [mem_ffSet] at hm
      obtain ⟨⟨hxF, hF⟩, ⟨hxG, hG⟩, -, hpoly⟩ := hm
      have hfx : f (regBase d n (k := 0) q) = (F : EReal) := by
        rw [hF]
        exact realGraph_mem_iff_coe hxF
      have hgx : g (regBase d n (k := 0) q) = (G : EReal) := by
        rw [hG]
        exact realGraph_mem_iff_coe hxG
      rw [hfx, hgx]
      exact (ereInterpOn_ff_iff (t := regLam d n (k := 0) q) (y := regY d n (k := 0) q)
        (s := F) (r := G)).mpr (Or.inl ⟨hlam.1, hlam.2, hpoly⟩)
    · obtain ⟨F, hm⟩ := mem_ftProj.mp hFT
      rw [mem_ftSet] at hm
      obtain ⟨⟨hxF, hF⟩, hxnG, -, hpoly⟩ := hm
      have hfx : f (regBase d n (k := 0) q) = (F : EReal) := by
        rw [hF]
        exact realGraph_mem_iff_coe hxF
      have hgx : g (regBase d n (k := 0) q) = ⊤ := eq_top_of_not_mem_finite hbase hgbot hxnG
      rw [hfx, hgx]
      exact (ereInterpOn_ft_iff (t := regLam d n (k := 0) q) (y := regY d n (k := 0) q)
        (s := F)).mpr (Or.inl ⟨hlam.1, hlam.2, hpoly⟩)
    · obtain ⟨G, hm⟩ := mem_bgProj.mp hBG
      rw [mem_bgSet] at hm
      obtain ⟨hxnF, ⟨hxG, hG⟩, -, hpoly⟩ := hm
      have hfx : f (regBase d n (k := 0) q) = ⊥ := eq_bot_of_not_mem_finite hbase hftop hxnF
      have hgx : g (regBase d n (k := 0) q) = (G : EReal) := by
        rw [hG]
        exact realGraph_mem_iff_coe hxG
      rw [hfx, hgx]
      exact (ereInterpOn_bg_iff (t := regLam d n (k := 0) q) (y := regY d n (k := 0) q)
        (r := G)).mpr (Or.inl ⟨hlam.1, hlam.2, hpoly⟩)
    · rw [mem_btSet] at hBT
      obtain ⟨hxnF, hxnG, -, hpoly⟩ := hBT
      have hfx : f (regBase d n (k := 0) q) = ⊥ := eq_bot_of_not_mem_finite hbase hftop hxnF
      have hgx : g (regBase d n (k := 0) q) = ⊤ := eq_top_of_not_mem_finite hbase hgbot hxnG
      rw [hfx, hgx]
      exact (ereInterpOn_bt_iff (t := regLam d n (k := 0) q) (y := regY d n (k := 0) q)).mpr
        (Or.inl ⟨hlam.1, hlam.2, hpoly⟩)
  · intro heq
    by_cases hxF : regBase d n (k := 0) q ∈ ereFinite X f
    · by_cases hxG : regBase d n (k := 0) q ∈ ereFinite X g
      · have hkey := heq
        rw [realGraph_mem_iff_coe hxF, realGraph_mem_iff_coe hxG] at hkey
        have hiff := (ereInterpOn_ff_iff (t := regLam d n (k := 0) q) (y := regY d n (k := 0) q)
          (s := (f (regBase d n (k := 0) q)).toReal)
          (r := (g (regBase d n (k := 0) q)).toReal)).mp hkey
        rcases hiff with ⟨h1, h2, h3⟩ | ⟨hbad, -⟩
        · exact Or.inl (Or.inl (Or.inl (mem_ffProj.mpr ⟨_, _, by
            rw [mem_ffSet]
            exact ⟨⟨hxF, rfl⟩, ⟨hxG, rfl⟩, ⟨h1, h2⟩, h3⟩⟩)))
        · exact absurd ⟨hlam.1, hlam.2⟩ hbad
      · have hgx : g (regBase d n (k := 0) q) = ⊤ := eq_top_of_not_mem_finite hbase hgbot hxG
        have hkey := heq
        rw [realGraph_mem_iff_coe hxF, hgx] at hkey
        have hiff := (ereInterpOn_ft_iff (t := regLam d n (k := 0) q) (y := regY d n (k := 0) q)
          (s := (f (regBase d n (k := 0) q)).toReal)).mp hkey
        rcases hiff with ⟨h1, h2, h3⟩ | ⟨hbad, -⟩
        · exact Or.inl (Or.inl (Or.inr (mem_ftProj.mpr ⟨_, by
            rw [mem_ftSet]
            exact ⟨⟨hxF, rfl⟩, hxG, ⟨h1, h2⟩, h3⟩⟩)))
        · exact absurd ⟨hlam.1, hlam.2⟩ hbad
    · have hfx : f (regBase d n (k := 0) q) = ⊥ := eq_bot_of_not_mem_finite hbase hftop hxF
      by_cases hxG : regBase d n (k := 0) q ∈ ereFinite X g
      · have hkey := heq
        rw [hfx, realGraph_mem_iff_coe hxG] at hkey
        have hiff := (ereInterpOn_bg_iff (t := regLam d n (k := 0) q) (y := regY d n (k := 0) q)
          (r := (g (regBase d n (k := 0) q)).toReal)).mp hkey
        rcases hiff with ⟨h1, h2, h3⟩ | ⟨hbad, -⟩
        · exact Or.inl (Or.inr (mem_bgProj.mpr ⟨_, by
            rw [mem_bgSet]
            exact ⟨hxF, ⟨hxG, rfl⟩, ⟨h1, h2⟩, h3⟩⟩))
        · exact absurd ⟨hlam.1, hlam.2⟩ hbad
      · have hgx : g (regBase d n (k := 0) q) = ⊤ := eq_top_of_not_mem_finite hbase hgbot hxG
        have hkey := heq
        rw [hfx, hgx] at hkey
        have hiff := (ereInterpOn_bt_iff (t := regLam d n (k := 0) q) (y := regY d n (k := 0) q)).mp hkey
        rcases hiff with ⟨h1, h2, h3⟩ | ⟨hbad, -⟩
        · exact Or.inr (by
            rw [mem_btSet]
            exact ⟨hxF, hxG, ⟨h1, h2⟩, h3⟩)
        · exact absurd ⟨hlam.1, hlam.2⟩ hbad

/-! ## 11. The graph of the region parametrisation -/

end HeightIff

section GraphSet

variable {d n : ℕ}

/-- The set of ambient points whose base block is the image of the cube parameter. -/
def alignSet (φ : Space d → Space n) : Set (Space (regN d n)) :=
  {q | init (snd (m := d + 1) (n := n + 1) q)
    = φ (init (fst (m := d + 1) (n := n + 1) q))}

/-- The ambient points whose cube parameter is in the open cube. -/
def cubeCyl (d n : ℕ) : Set (Space (regN d n)) :=
  {q | fst (m := d + 1) (n := n + 1) q ∈ unitCube (d + 1)}

/-- The ambient points over the junk value `0`. -/
def zeroSnd (d n : ℕ) : Set (Space (regN d n)) :=
  {q | snd (m := d + 1) (n := n + 1) q = fun _ => 0}

theorem regBase_zero (q : Space (regN d n)) :
    regBase d n (k := 0) q = init (snd (m := d + 1) (n := n + 1) q) := rfl

theorem regLam_zero (q : Space (regN d n)) :
    regLam d n (k := 0) q = lastCoord (fst (m := d + 1) (n := n + 1) q) := rfl

theorem regY_zero (q : Space (regN d n)) :
    regY d n (k := 0) q = lastCoord (snd (m := d + 1) (n := n + 1) q) := rfl

theorem snocPt_eq_iff {k : ℕ} {p : Space (k + 1)} {x : Space k} {t : ℝ} :
    snocPt x t = p ↔ init p = x ∧ lastCoord p = t := by
  constructor
  · rintro rfl
    exact ⟨init_snocPt x t, lastCoord_snocPt x t⟩
  · rintro ⟨h1, h2⟩
    rw [← h1, ← h2, snocPt_init_lastCoord]

theorem eq_snocPt_iff {k : ℕ} {p : Space (k + 1)} {x : Space k} {t : ℝ} :
    p = snocPt x t ↔ init p = x ∧ lastCoord p = t := by
  rw [eq_comm, snocPt_eq_iff]

/-- **The graph of the region parametrisation.** -/
theorem graphOf_regionParam_eq {φ : Space d → Space n} {f g : Space n → EReal}
    {X : Set (Space n)} (hfg : ∀ x ∈ X, f x < g x) (hmap : MapsTo φ (unitCube d) X) :
    graphOf (regionParam φ f g) =
      (alignSet φ ∩ cubeCyl d n ∩ heightSet d n X f g) ∪ ((cubeCyl d n)ᶜ ∩ zeroSnd d n) := by
  ext q
  rw [graphOf, mem_ofPred_eq]
  by_cases hc : q ∈ cubeCyl d n
  · have hu : fst (m := d + 1) (n := n + 1) q ∈ unitCube (d + 1) := hc
    have hu' : init (fst (m := d + 1) (n := n + 1) q) ∈ unitCube d := (mem_unitCube_succ.mp hu).1
    have hxX : φ (init (fst (m := d + 1) (n := n + 1) q)) ∈ X := hmap hu'
    have hlam : 0 < regLam d n (k := 0) q ∧ regLam d n (k := 0) q < 1 := by
      obtain ⟨-, h2, h3⟩ := mem_unitCube_succ.mp hu
      exact ⟨by rw [regLam_zero]; exact h2, by rw [regLam_zero]; exact h3⟩
    rw [regionParam_of_mem hu, snocPt_eq_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have hbase : regBase d n (k := 0) q ∈ X := by
        rw [regBase_zero, h1]
        exact hxX
      refine Or.inl ⟨⟨?_, hc⟩, ?_⟩
      · rw [alignSet, mem_ofPred_eq]
        exact h1
      · rw [mem_heightSet_iff hfg hbase hlam, regY_zero, regLam_zero, regBase_zero, h1]
        exact h2
    · rintro (⟨⟨halign, -⟩, hheight⟩ | ⟨hnot, -⟩)
      · rw [alignSet, mem_ofPred_eq] at halign
        have hbase : regBase d n (k := 0) q ∈ X := by
          rw [regBase_zero, halign]
          exact hxX
        refine ⟨halign, ?_⟩
        rw [mem_heightSet_iff hfg hbase hlam] at hheight
        rw [regY_zero, regLam_zero, regBase_zero, halign] at hheight
        exact hheight
      · exact absurd hc hnot
  · have hu : fst (m := d + 1) (n := n + 1) q ∉ unitCube (d + 1) := hc
    rw [regionParam_of_not_mem hu]
    have hz : ((fun _ => 0 : Space (n + 1)) = snd (m := d + 1) (n := n + 1) q) ↔ q ∈ zeroSnd d n := by
      rw [zeroSnd, mem_ofPred_eq]
      exact eq_comm
    rw [hz]
    constructor
    · intro h
      exact Or.inr ⟨hc, h⟩
    · rintro (⟨⟨-, hB⟩, -⟩ | ⟨-, hE⟩)
      · exact absurd hB hc
      · exact hE

/-! ### Definability of the pieces -/

theorem definable_cubeCyl (d n : ℕ) : S.Definable (regN d n) (cubeCyl d n) :=
  definable_cylFst S (n + 1) (definable_unitCube (S := S) (d + 1))

theorem definable_zeroSnd (d n : ℕ) : S.Definable (regN d n) (zeroSnd d n) := by
  have hset : zeroSnd d n
      = ⋂ j : Fin (n + 1), {q : Space (regN d n) | snd (m := d + 1) (n := n + 1) q j = 0} := by
    ext q
    simp only [zeroSnd, mem_ofPred_eq, mem_iInter, funext_iff]
  rw [hset]
  refine definable_setOf_forall S _ (fun j => ?_)
  have h := definable_preimage_coordEmb S
    (fun _ : Fin 1 => (⟨(d + 1) + (j : ℕ), by first | omega | (simp only [regN]; omega)⟩ : Fin (regN d n)))
    (S.definable_point 0)
  convert h using 2
  ext q
  have hidx : ∀ jj : Fin (n + 1),
      (Fin.natAdd (d + 1) jj : Fin (regN d n)) = ⟨(d + 1) + (jj : ℕ), by first | omega | (simp only [regN]; omega)⟩ :=
    fun jj => fin_ext_eq rfl
  rw [show snd (m := d + 1) (n := n + 1) q j = q (Fin.natAdd (d + 1) j) from rfl, hidx j]
  simp [coordMap]

theorem definable_alignSet {φ : Space d → Space n} (hφ : S.Definable (d + n) (graphOf φ)) :
    S.Definable (regN d n) (alignSet φ) := by
  classical
  set eA : Fin (d + n) → Fin (regN d n) := Fin.append
    (fun i : Fin d => (⟨i.val, by first | omega | (simp only [regN]; omega)⟩ : Fin (regN d n)))
    (fun j : Fin n => (⟨(d + 1) + (j : ℕ), by first | omega | (simp only [regN]; omega)⟩ : Fin (regN d n)))
    with heA
  have hcoord : ∀ q : Space (regN d n),
      coordMap eA q = pair (init (fst (m := d + 1) (n := n + 1) q))
        (init (snd (m := d + 1) (n := n + 1) q)) := by
    intro q
    funext i
    rw [coordMap_apply]
    refine Fin.addCases (m := d) (n := n) ?_ ?_ i
    · intro j
      simp only [heA, Fin.append_left, pair, fst, init, coordMap_apply, Fin.val_castAdd]
      exact congrArg q (fin_ext_eq (by simp))
    · intro j
      simp only [heA, Fin.append_right, pair, snd, init, coordMap_apply, Fin.val_natAdd,
        Fin.val_castSucc]
      exact congrArg q (fin_ext_eq (by simp))
  have h := definable_preimage_coordEmb S eA hφ
  convert h using 2
  ext q
  rw [hcoord q]
  simp only [graphOf, alignSet, mem_ofPred_eq, fst_pair, snd_pair]
  exact eq_comm

/-- **The graph of the region parametrisation is definable.** -/
theorem definable_graphOf_regionParam {φ : Space d → Space n} {f g : Space n → EReal}
    {X : Set (Space n)} (hφ : S.Definable (d + n) (graphOf φ)) (hX : S.Definable n X)
    (hf : S.Definable (n + 1) (ereGraph X f)) (hg : S.Definable (n + 1) (ereGraph X g))
    (hfg : ∀ x ∈ X, f x < g x) (hmap : MapsTo φ (unitCube d) X) :
    S.Definable (regN d n) (graphOf (regionParam φ f g)) := by
  rw [graphOf_regionParam_eq hfg hmap]
  refine S.definable_union _ ?_ ?_
  · exact lemma_3_1_i_proof S
      (lemma_3_1_i_proof S (definable_alignSet hφ) (definable_cubeCyl d n))
      (definable_heightSet hX hf hg)
  · exact lemma_3_1_i_proof S (S.definable_compl _ (definable_cubeCyl d n)) (definable_zeroSnd d n)

end GraphSet

/-! ## 12. The region step, and cells are cube images in every dimension -/

/-- **The residual step of `ChartFree.lean`: the region between two definable `EReal`-valued
functions over a cube image is a cube image of one higher dimension.** -/
theorem isCubeImageRegionStep (S : OMinStructure) : IsCubeImageRegionStep S := by
  intro n d X f g hX hf hg hfg
  obtain ⟨φ, hφ, hmap, hsurj⟩ := hX
  have hXdef : S.Definable n X := definable_of_isCubeImage (S := S) ⟨φ, hφ, hmap, hsurj⟩
  have hf' : S.Definable (n + 1) (ereGraph X f) := by
    rw [show ereGraph X f = {p : Space (n + 1) | init p ∈ X ∧ (lastCoord p : EReal) = f (init p)}
      from rfl]
    simpa only [eq_comm] using hf
  have hg' : S.Definable (n + 1) (ereGraph X g) := by
    rw [show ereGraph X g = {p : Space (n + 1) | init p ∈ X ∧ (lastCoord p : EReal) = g (init p)}
      from rfl]
    simpa only [eq_comm] using hg
  refine ⟨regionParam φ f g, ?_, regionParam_mem hfg hmap, regionParam_surj hfg hsurj⟩
  exact definable_graphOf_regionParam hφ hXdef hf' hg' hfg hmap

/-- **Every cell of an o-minimal structure is the image of a definable map on an open cube of
its dimension, at every ambient dimension.** -/
theorem isCell_isCubeImage (S : OMinStructure) :
    ∀ (n d : ℕ) (C : Set (Space n)), IsCell S n C d → IsCubeImage S d C :=
  isCell_isCubeImage_of_regionStep (S := S) (isCubeImageRegionStep S)


/-! ## Axiom audit -/

#print axioms CountingOMinimal.isCubeImageRegionStep
#print axioms CountingOMinimal.isCell_isCubeImage
#print axioms CountingOMinimal.mem_heightSet_iff
#print axioms CountingOMinimal.graphOf_regionParam_eq
#print axioms CountingOMinimal.definable_graphOf_regionParam
#print axioms CountingOMinimal.definable_heightSet
#print axioms CountingOMinimal.regionParam_mem
#print axioms CountingOMinimal.regionParam_surj

end
end CountingOMinimal
