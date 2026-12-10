/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# The chart-free piecewise-continuity step: the reduction to `CellRefine`, and `PC_2`

Member `m2` of swarm `smxdajm59`, direction `d7`.  `CellRefine` holds for every cell of
index at most one at every dimension; the `ivl` constructor over a base of index `>= 1` is
where the chart-free argument stops (see `docs/plan.md` §5o-quinquies).
-/
import CountingOMinimal.Section3.CellDecomp3
import CountingOMinimal.Section3.ChartFree
import CountingOMinimal.Section3.OpenContinuity
import CountingOMinimal.Section3.OCHpc
import CountingOMinimal.Section3.Capstone

open Set Function
namespace CountingOMinimal
noncomputable section

variable {S : OMinStructure}

/-! ## 1. The continuity body, first presentation `(x, e, d, u, v, y)` -/

/-- Prefix size `(x, e, d, u, v)`. -/
abbrev PB (n : ℕ) : ℕ := (((n + 1) + 1) + 1) + 1

/-- The `x`-block inside the prefix `Space (PB n)`. -/
def pcX (n : ℕ) (i : Fin n) : Fin (PB n) :=
  ⟨(i : ℕ), by have := i.isLt; simp only [PB]; omega⟩

/-- The `e`-coordinate inside the prefix. -/
def pcE (n : ℕ) : Fin (PB n) := ⟨n, by simp only [PB]; omega⟩

/-- The `d`-coordinate inside the prefix. -/
def pcD (n : ℕ) : Fin (PB n) := ⟨n + 1, by simp only [PB]; omega⟩

/-- The `u`-coordinate inside the prefix. -/
def cU (n : ℕ) : Fin (PB n) := ⟨n + 2, by simp only [PB]; omega⟩

/-- The `v`-coordinate inside the prefix. -/
def cV (n : ℕ) : Fin (PB n) := ⟨n + 3, by simp only [PB]; omega⟩

/-- The `x`-block inside the full body. -/
abbrev bX (n : ℕ) (i : Fin n) : Fin (PB n + n) := Fin.castAdd n (pcX n i)

/-- The `e`-coordinate inside the full body. -/
abbrev pcbE (n : ℕ) : Fin (PB n + n) := Fin.castAdd n (pcE n)

/-- The `d`-coordinate inside the full body. -/
abbrev bD (n : ℕ) : Fin (PB n + n) := Fin.castAdd n (pcD n)

/-- The `u`-coordinate inside the full body. -/
abbrev bU (n : ℕ) : Fin (PB n + n) := Fin.castAdd n (cU n)

/-- The `v`-coordinate inside the full body. -/
abbrev bV (n : ℕ) : Fin (PB n + n) := Fin.castAdd n (cV n)

/-- The `y`-block inside the full body. -/
abbrev bY (n : ℕ) (i : Fin n) : Fin (PB n + n) := Fin.natAdd (PB n) i

/-- The index map `(x, u)` of the prefix `(x, e, d, u, v)`. -/
def pcXU (n : ℕ) : Fin (n + 1) → Fin (PB n) :=
  fun i => if h : (i : ℕ) < n then pcX n ⟨(i : ℕ), h⟩ else cU n

/-- The index map `(x, u)` of the full body. -/
def bodyXU (n : ℕ) : Fin (n + 1) → Fin (PB n + n) :=
  fun i => Fin.castAdd n (pcXU n i)

/-- The index map `(y, v)` of the full body. -/
def bodyYV (n : ℕ) : Fin (n + 1) → Fin (PB n + n) :=
  fun i => if h : (i : ℕ) < n then bY n ⟨(i : ℕ), h⟩ else bV n

theorem cXU_castAdd (n : ℕ) (i : Fin n) : pcXU n (Fin.castAdd 1 i) = pcX n i := by
  have h : ((Fin.castAdd 1 i : Fin (n + 1)) : ℕ) < n := i.isLt
  simp only [pcXU]
  rw [dif_pos h]
  exact congrArg (pcX n) (Fin.ext rfl)

theorem cXU_natAdd (n : ℕ) (k : Fin 1) : pcXU n (Fin.natAdd n k) = cU n := by
  have h : ¬ ((Fin.natAdd n k : Fin (n + 1)) : ℕ) < n := by
    simp only [Fin.val_natAdd]; omega
  simp only [pcXU]
  rw [dif_neg h]

theorem bodyXU_castAdd (n : ℕ) (i : Fin n) : bodyXU n (Fin.castAdd 1 i) = bX n i := by
  rw [bodyXU, cXU_castAdd, bX]

theorem bodyXU_natAdd (n : ℕ) (k : Fin 1) : bodyXU n (Fin.natAdd n k) = bU n := by
  rw [bodyXU, cXU_natAdd, bU]

theorem bodyYV_castAdd (n : ℕ) (i : Fin n) : bodyYV n (Fin.castAdd 1 i) = bY n i := by
  have h : ((Fin.castAdd 1 i : Fin (n + 1)) : ℕ) < n := i.isLt
  simp only [bodyYV]
  rw [dif_pos h]
  exact congrArg (bY n) (Fin.ext rfl)

theorem bodyYV_natAdd (n : ℕ) (k : Fin 1) : bodyYV n (Fin.natAdd n k) = bV n := by
  have h : ¬ ((Fin.natAdd n k : Fin (n + 1)) : ℕ) < n := by
    simp only [Fin.val_natAdd]; omega
  simp only [bodyYV]
  rw [dif_neg h]

/-- `snocPt` is `pair` with a constant last block. -/
theorem snocPt_eq_pair {m : ℕ} (x : Space m) (t : ℝ) :
    snocPt x t = pair x (fun _ : Fin 1 => t) := by
  funext i
  by_cases h : (i : ℕ) < m
  · have hi : i = Fin.castAdd 1 (⟨(i : ℕ), h⟩ : Fin m) := Fin.ext rfl
    rw [hi, snocPt_apply_castAdd, pair_apply_castAdd]
  · have hi : i = Fin.natAdd m (0 : Fin 1) := Fin.ext (by simp only [Fin.val_natAdd]; omega)
    rw [hi, snocPt_apply_last, pair_apply_natAdd]

theorem mem_graphOn_pair {m : ℕ} {f : Space m → ℝ} {X : Space m} {u : Space 1} :
    pair X u ∈ graphOn f ↔ f X = u 0 := by
  simp only [graphOn, mem_ofPred_eq, init_pair_one, lastCoord_pair_one]

theorem mem_graphOn_snocPt {m : ℕ} {f : Space m → ℝ} {x : Space m} {u : ℝ} :
    snocPt x u ∈ graphOn f ↔ f x = u := by
  rw [snocPt_eq_pair]
  exact mem_graphOn_pair

/-! ## 2. The bad body in the form used below -/

/-- The bad body of the ε-δ formula: `0 < e`, `0 < d`, `y` in the `d`-box of `x`, the graph points
`(x,u)` and `(y,v)`, and `|v - u| ≥ e`. -/
def body0 (n : ℕ) (G : Set (Space (n + 1))) : Set (Space (PB n + n)) :=
  {q | 0 < q (pcbE n)} ∩ {q | 0 < q (bD n)} ∩
    {q | ∀ i : Fin n, |q (bY n i) - q (bX n i)| < q (bD n)} ∩
      {q | coordMap (bodyXU n) q ∈ G} ∩ {q | coordMap (bodyYV n) q ∈ G} ∩
        {q | |q (bV n) - q (bU n)| < q (pcbE n)}ᶜ

theorem mem_body0 {n : ℕ} {G : Set (Space (n + 1))} {q : Space (PB n + n)} :
    q ∈ body0 n G ↔
      0 < q (pcbE n) ∧ 0 < q (bD n) ∧
        (∀ i : Fin n, |q (bY n i) - q (bX n i)| < q (bD n)) ∧
          coordMap (bodyXU n) q ∈ G ∧ coordMap (bodyYV n) q ∈ G ∧
            ¬ (|q (bV n) - q (bU n)| < q (pcbE n)) := by
  simp only [body0, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
  tauto

/-- The box condition `∀ i, |y i - x i| < d` is definable. -/
theorem definable_box (n N : ℕ) (a b : Fin n → Fin N) (c : Fin N) :
    S.Definable N {q : Space N | ∀ i : Fin n, |q (a i) - q (b i)| < q c} := by
  have hb := definable_biInter S (Finset.univ : Finset (Fin n))
    (fun i => {q : Space N | |q (a i) - q (b i)| < q c})
    (fun i _ => definable_abs_sub_lt S (a i) (b i) c)
  convert hb using 2
  ext q
  simp

theorem definable_body0 {n : ℕ} {G : Set (Space (n + 1))} (hG : S.Definable (n + 1) G) :
    S.Definable (PB n + n) (body0 n G) := by
  have h1 : S.Definable (PB n + n) {q : Space (PB n + n) | 0 < q (pcbE n)} :=
    definable_pos_coord (S := S) (pcbE n)
  have h2 : S.Definable (PB n + n) {q : Space (PB n + n) | 0 < q (bD n)} :=
    definable_pos_coord (S := S) (bD n)
  have h3 : S.Definable (PB n + n)
      {q : Space (PB n + n) | ∀ i : Fin n, |q (bY n i) - q (bX n i)| < q (bD n)} :=
    definable_box n (PB n + n) (bY n) (bX n) (bD n)
  have h4 : S.Definable (PB n + n) {q : Space (PB n + n) | coordMap (bodyXU n) q ∈ G} :=
    definable_coordMap_preimage S (bodyXU n) hG
  have h5 : S.Definable (PB n + n) {q : Space (PB n + n) | coordMap (bodyYV n) q ∈ G} :=
    definable_coordMap_preimage S (bodyYV n) hG
  have h6 : S.Definable (PB n + n)
      ({q : Space (PB n + n) | |q (bV n) - q (bU n)| < q (pcbE n)})ᶜ :=
    S.definable_compl _ (definable_abs_sub_lt S (bV n) (bU n) (pcbE n))
  have h12 := lemma_3_1_i_proof S h1 h2
  have h123 := lemma_3_1_i_proof S h12 h3
  have h1234 := lemma_3_1_i_proof S h123 h4
  have h12345 := lemma_3_1_i_proof S h1234 h5
  exact lemma_3_1_i_proof S h12345 h6

/-- `y` eliminated. -/
def bodyY (n : ℕ) (G : Set (Space (n + 1))) : Set (Space (PB n)) :=
  {q | ∃ z : Space n, pair q z ∈ body0 n G}

theorem definable_bodyY {n : ℕ} {G : Set (Space (n + 1))} (hG : S.Definable (n + 1) G) :
    S.Definable (PB n) (bodyY n G) :=
  definable_projLast S n (definable_body0 (S := S) hG)

theorem coordMap_bodyXU_pair {n : ℕ} (q : Space (PB n)) (z : Space n) :
    coordMap (bodyXU n) (pair q z) = coordMap (pcXU n) q := by
  funext i
  rw [coordMap_apply, bodyXU, pair_apply_castAdd, coordMap_apply]

theorem coordMap_bodyYV_pair {n : ℕ} (q : Space (PB n)) (z : Space n) :
    coordMap (bodyYV n) (pair q z) = pair z (fun _ : Fin 1 => q (cV n)) := by
  funext i
  refine Fin.addCases (m := n) (n := 1) (fun j => ?_) (fun k => ?_) i
  · rw [coordMap_apply, bodyYV_castAdd, pair_apply_natAdd, pair_apply_castAdd]
  · rw [coordMap_apply, bodyYV_natAdd, pair_apply_castAdd, pair_apply_natAdd]

/-- Membership in `bodyY`, in readable form. -/
theorem mem_bodyY {n : ℕ} {G : Set (Space (n + 1))} {q : Space (PB n)} :
    q ∈ bodyY n G ↔
      0 < q (pcE n) ∧ 0 < q (pcD n) ∧ coordMap (pcXU n) q ∈ G ∧
        ∃ z : Space n, (∀ i : Fin n, |z i - q (pcX n i)| < q (pcD n)) ∧
          pair z (fun _ : Fin 1 => q (cV n)) ∈ G ∧
            ¬ (|q (cV n) - q (cU n)| < q (pcE n)) := by
  have e1 : ∀ z : Space n, (pair q z) (pcbE n) = q (pcE n) :=
    fun z => pair_apply_castAdd q z (pcE n)
  have e2 : ∀ z : Space n, (pair q z) (bD n) = q (pcD n) :=
    fun z => pair_apply_castAdd q z (pcD n)
  have e3 : ∀ z : Space n, (pair q z) (bU n) = q (cU n) :=
    fun z => pair_apply_castAdd q z (cU n)
  have e4 : ∀ z : Space n, (pair q z) (bV n) = q (cV n) :=
    fun z => pair_apply_castAdd q z (cV n)
  have e5 : ∀ (z : Space n) (i : Fin n), (pair q z) (bY n i) = z i :=
    fun z i => pair_apply_natAdd q z i
  have e6 : ∀ (z : Space n) (i : Fin n), (pair q z) (bX n i) = q (pcX n i) :=
    fun z i => pair_apply_castAdd q z (pcX n i)
  constructor
  · rintro ⟨z, hz⟩
    rw [mem_body0] at hz
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hz
    refine ⟨by rw [← e1 z]; exact h1, by rw [← e2 z]; exact h2, ?_, z, ?_, ?_, ?_⟩
    · rw [coordMap_bodyXU_pair] at h4; exact h4
    · intro i
      have hh := h3 i
      rw [e5 z i, e6 z i, e2 z] at hh
      exact hh
    · rw [coordMap_bodyYV_pair] at h5; exact h5
    · rw [← e3 z, ← e4 z, ← e1 z]
      exact h6
  · rintro ⟨h1, h2, h4, z, h3, h5, h6⟩
    refine ⟨z, ?_⟩
    rw [mem_body0]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e1 z]; exact h1
    · rw [e2 z]; exact h2
    · intro i
      rw [e5 z i, e6 z i, e2 z]
      exact h3 i
    · rw [coordMap_bodyXU_pair]; exact h4
    · rw [coordMap_bodyYV_pair]; exact h5
    · rw [e3 z, e4 z, e1 z]
      exact h6


/-! ## 3. Index maps at the successive levels -/

/-- The `x`-block at the level `(x, e, d, u)`. -/
def vX (n : ℕ) (i : Fin n) : Fin (((n + 1) + 1) + 1) :=
  ⟨(i : ℕ), by have := i.isLt; omega⟩

/-- The `e`-coordinate at the level `(x, e, d, u)`. -/
def vE (n : ℕ) : Fin (((n + 1) + 1) + 1) := ⟨n, by omega⟩

/-- The `d`-coordinate at the level `(x, e, d, u)`. -/
def vD (n : ℕ) : Fin (((n + 1) + 1) + 1) := ⟨n + 1, by omega⟩

/-- The `u`-coordinate at the level `(x, e, d, u)`. -/
def vU (n : ℕ) : Fin (((n + 1) + 1) + 1) := ⟨n + 2, by omega⟩

/-- The `(x, u)` index map at the level `(x, e, d, u)`. -/
def vXU (n : ℕ) : Fin (n + 1) → Fin (((n + 1) + 1) + 1) :=
  fun i => if h : (i : ℕ) < n then vX n ⟨(i : ℕ), h⟩ else vU n

/-- The `x`-block at the level `(x, e, d)`. -/
def uX (n : ℕ) (i : Fin n) : Fin ((n + 1) + 1) :=
  ⟨(i : ℕ), by have := i.isLt; omega⟩

/-- The `e`-coordinate at the level `(x, e, d)`. -/
def uE (n : ℕ) : Fin ((n + 1) + 1) := ⟨n, by omega⟩

/-- The `d`-coordinate at the level `(x, e, d)`. -/
def uD (n : ℕ) : Fin ((n + 1) + 1) := ⟨n + 1, by omega⟩

/-- The `x`-block at the level `(x, e)`. -/
def wX (n : ℕ) (i : Fin n) : Fin (n + 1) :=
  ⟨(i : ℕ), by have := i.isLt; omega⟩

/-- The `e`-coordinate at the level `(x, e)`. -/
def wE (n : ℕ) : Fin (n + 1) := ⟨n, by omega⟩

theorem vXU_castAdd (n : ℕ) (i : Fin n) : vXU n (Fin.castAdd 1 i) = vX n i := by
  have h : ((Fin.castAdd 1 i : Fin (n + 1)) : ℕ) < n := i.isLt
  simp only [vXU]
  rw [dif_pos h]
  exact congrArg (vX n) (Fin.ext rfl)

theorem vXU_natAdd (n : ℕ) (k : Fin 1) : vXU n (Fin.natAdd n k) = vU n := by
  have h : ¬ ((Fin.natAdd n k : Fin (n + 1)) : ℕ) < n := by
    simp only [Fin.val_natAdd]; omega
  simp only [vXU]
  rw [dif_neg h]

/-! ## 3b. Generic block manipulations of `pair` -/

theorem pair_apply_of_lt {m k : ℕ} (u : Space m) (z : Space k) (i : Fin (m + k))
    (h : (i : ℕ) < m) : (pair u z) i = u ⟨(i : ℕ), h⟩ := by
  conv_lhs => rw [show i = Fin.castAdd k ⟨(i : ℕ), h⟩ from Fin.ext rfl]
  exact pair_apply_castAdd u z _

theorem pair_apply_of_ge {m k : ℕ} (u : Space m) (z : Space k) (i : Fin (m + k))
    (h : m ≤ (i : ℕ)) : (pair u z) i = z ⟨(i : ℕ) - m, by omega⟩ := by
  conv_lhs => rw [show i = Fin.natAdd m ⟨(i : ℕ) - m, by omega⟩ from
    Fin.ext (by simp only [Fin.val_natAdd]; omega)]
  rw [pair_apply_natAdd]

theorem pair_apply_lt_eq {m k : ℕ} (u : Space m) (z : Space k) (i : Fin (m + k))
    (h : (i : ℕ) < m) (j : Fin m) (hj : (j : ℕ) = (i : ℕ)) : (pair u z) i = u j := by
  rw [pair_apply_of_lt u z i h]
  exact congrArg u (Fin.ext hj.symm)

theorem pair_apply_last {m : ℕ} (u : Space m) (z : Space 1) (i : Fin (m + 1))
    (h : m ≤ (i : ℕ)) : (pair u z) i = z 0 := by
  rw [pair_apply_of_ge u z i h]
  exact congrArg z (Fin.ext (by simp only [Fin.val_mk]; omega))

theorem coordMap_cXU_pair {n : ℕ} (q : Space (((n + 1) + 1) + 1)) (z : Space 1) :
    coordMap (pcXU n) (pair q z) = coordMap (vXU n) q := by
  funext i
  refine Fin.addCases (m := n) (n := 1) (fun j => ?_) (fun k => ?_) i
  · rw [coordMap_apply, cXU_castAdd,
      pair_apply_lt_eq q z (pcX n j) (by have := j.isLt; simp only [pcX, PB]; omega) (vX n j) rfl,
      coordMap_apply, vXU_castAdd]
  · rw [coordMap_apply, cXU_natAdd,
      pair_apply_lt_eq q z (cU n) (by simp only [cU, PB]; omega) (vU n) rfl,
      coordMap_apply, vXU_natAdd]

theorem coordMap_vX_pair {n : ℕ} (q : Space ((n + 1) + 1)) (z : Space 1) :
    coordMap (vX n) (pair q z) = coordMap (uX n) q := by
  funext i
  rw [coordMap_apply,
    pair_apply_lt_eq q z (vX n i) (by have := i.isLt; simp only [vX]; omega) (uX n i) rfl,
    coordMap_apply]

theorem coordMap_uX_pair {n : ℕ} (q : Space (n + 1)) (z : Space 1) (i : Fin n) :
    coordMap (uX n) (pair q z) i = q (wX n i) := by
  rw [coordMap_apply,
    pair_apply_lt_eq q z (uX n i) (by have := i.isLt; simp only [uX]; omega) (wX n i) rfl]

/-! ## 4. The remaining blocks: `v`, `u`, `d`, `e` -/

/-- `v` eliminated. -/
def bodyV (n : ℕ) (G : Set (Space (n + 1))) : Set (Space (((n + 1) + 1) + 1)) :=
  {q | ∃ z : Space 1, pair q z ∈ bodyY n G}

theorem definable_bodyV {n : ℕ} {G : Set (Space (n + 1))} (hG : S.Definable (n + 1) G) :
    S.Definable (((n + 1) + 1) + 1) (bodyV n G) :=
  definable_projLast S 1 (definable_bodyY (S := S) hG)

/-- `u` eliminated. -/
def bodyU (n : ℕ) (G : Set (Space (n + 1))) : Set (Space ((n + 1) + 1)) :=
  {q | ∃ z : Space 1, pair q z ∈ bodyV n G}

theorem definable_bodyU {n : ℕ} {G : Set (Space (n + 1))} (hG : S.Definable (n + 1) G) :
    S.Definable ((n + 1) + 1) (bodyU n G) :=
  definable_projLast S 1 (definable_bodyV (S := S) hG)

/-- `0 < d` and no admissible `y`. -/
def bodyD (n : ℕ) (G : Set (Space (n + 1))) : Set (Space ((n + 1) + 1)) :=
  {q | 0 < q (uD n)} ∩ (bodyU n G)ᶜ

theorem definable_bodyD {n : ℕ} {G : Set (Space (n + 1))} (hG : S.Definable (n + 1) G) :
    S.Definable ((n + 1) + 1) (bodyD n G) :=
  lemma_3_1_i_proof S (definable_pos_coord (S := S) (uD n))
    (S.definable_compl _ (definable_bodyU (S := S) hG))

/-- `d` eliminated. -/
def bodyE (n : ℕ) (G : Set (Space (n + 1))) : Set (Space (n + 1)) :=
  {q | ∃ z : Space 1, pair q z ∈ bodyD n G}

theorem definable_bodyE {n : ℕ} {G : Set (Space (n + 1))} (hG : S.Definable (n + 1) G) :
    S.Definable (n + 1) (bodyE n G) :=
  definable_projLast S 1 (definable_bodyD (S := S) hG)

/-- The set of admissible `e` (the inner formula of the ∀-block). -/
def goodA (n : ℕ) (G : Set (Space (n + 1))) : Set (Space (n + 1)) :=
  {q | ¬ (0 < q (wE n) ∧ q ∉ bodyE n G)}

theorem definable_goodA {n : ℕ} {G : Set (Space (n + 1))} (hG : S.Definable (n + 1) G) :
    S.Definable (n + 1) (goodA n G) :=
  S.definable_compl _ (lemma_3_1_i_proof S (definable_pos_coord (S := S) (wE n))
    (S.definable_compl _ (definable_bodyE (S := S) hG)))

/-- **The continuity locus** of `f`, as a definable subset of `Space n`: the points at which the
ε-δ formula holds. -/
def goodLocus (n : ℕ) (G : Set (Space (n + 1))) : Set (Space n) :=
  {x | ∀ z : Space 1, pair x z ∈ goodA n G}

theorem definable_goodLocus {n : ℕ} {G : Set (Space (n + 1))} (hG : S.Definable (n + 1) G) :
    S.Definable n (goodLocus n G) :=
  definable_forallBlock S 1 (definable_goodA (S := S) hG)

/-! ## 5. Membership in the peeled bodies, in readable form -/

theorem mem_bodyY_graphOn {n : ℕ} {f : Space n → ℝ} {q : Space (PB n)} :
    q ∈ bodyY n (graphOn f) ↔
      0 < q (pcE n) ∧ 0 < q (pcD n) ∧
        pair (coordMap (pcX n) q) (fun _ : Fin 1 => q (cU n)) ∈ graphOn f ∧
          ∃ y : Space n, (∀ i : Fin n, |y i - q (pcX n i)| < q (pcD n)) ∧
            pair y (fun _ : Fin 1 => q (cV n)) ∈ graphOn f ∧
              ¬ (|q (cV n) - q (cU n)| < q (pcE n)) := by
  rw [mem_bodyY]
  have h1 : coordMap (pcXU n) q = pair (coordMap (pcX n) q) (fun _ : Fin 1 => q (cU n)) := by
    funext i
    refine Fin.addCases (m := n) (n := 1) (fun j => ?_) (fun k => ?_) i
    · rw [coordMap_apply, cXU_castAdd, pair_apply_castAdd, coordMap_apply]
    · rw [coordMap_apply, cXU_natAdd, pair_apply_natAdd]
  rw [h1]

theorem mem_bodyV_graphOn {n : ℕ} {f : Space n → ℝ} {q : Space (((n + 1) + 1) + 1)} :
    q ∈ bodyV n (graphOn f) ↔
      0 < q (vE n) ∧ 0 < q (vD n) ∧
        pair (coordMap (vX n) q) (fun _ : Fin 1 => q (vU n)) ∈ graphOn f ∧
          ∃ y : Space n, (∀ i : Fin n, |y i - q (vX n i)| < q (vD n)) ∧
            ¬ (|f y - q (vU n)| < q (vE n)) := by
  constructor
  · rintro ⟨z, hz⟩
    rw [mem_bodyY_graphOn] at hz
    obtain ⟨h1, h2, h3, y, hy1, hy2, hy3⟩ := hz
    have e1 : (pair q z) (pcE n) = q (vE n) :=
      pair_apply_lt_eq q z (pcE n) (by simp only [pcE, PB]; omega) (vE n) rfl
    have e2 : (pair q z) (pcD n) = q (vD n) :=
      pair_apply_lt_eq q z (pcD n) (by simp only [pcD, PB]; omega) (vD n) rfl
    have e3 : (pair q z) (cU n) = q (vU n) :=
      pair_apply_lt_eq q z (cU n) (by simp only [cU, PB]; omega) (vU n) rfl
    have e4 : (pair q z) (cV n) = z 0 :=
      pair_apply_last q z (cV n) (by simp only [cV, PB]; omega)
    have e5 : ∀ i : Fin n, (pair q z) (pcX n i) = q (vX n i) := fun i =>
      pair_apply_lt_eq q z (pcX n i) (by have := i.isLt; simp only [pcX, PB]; omega) (vX n i) rfl
    have e6 : coordMap (pcX n) (pair q z) = coordMap (vX n) q := by
      funext i
      rw [coordMap_apply, e5 i, coordMap_apply]
    refine ⟨by rw [← e1]; exact h1, by rw [← e2]; exact h2, ?_, y, ?_, ?_⟩
    · rw [e6, e3] at h3; exact h3
    · intro i; rw [← e5 i, ← e2]; exact hy1 i
    · rw [show f y = (pair q z) (cV n) from mem_graphOn_pair.mp hy2, ← e3, ← e1]
      exact hy3
  · rintro ⟨h1, h2, h3, y, hy1, hy2⟩
    refine ⟨(fun _ : Fin 1 => f y), ?_⟩
    rw [mem_bodyY_graphOn]
    have e1 : (pair q (fun _ : Fin 1 => f y)) (pcE n) = q (vE n) :=
      pair_apply_lt_eq q _ (pcE n) (by simp only [pcE, PB]; omega) (vE n) rfl
    have e2 : (pair q (fun _ : Fin 1 => f y)) (pcD n) = q (vD n) :=
      pair_apply_lt_eq q _ (pcD n) (by simp only [pcD, PB]; omega) (vD n) rfl
    have e3 : (pair q (fun _ : Fin 1 => f y)) (cU n) = q (vU n) :=
      pair_apply_lt_eq q _ (cU n) (by simp only [cU, PB]; omega) (vU n) rfl
    have e4 : (pair q (fun _ : Fin 1 => f y)) (cV n) = f y := by
      rw [pair_apply_last q _ (cV n) (by simp only [cV, PB]; omega)]
    have e5 : ∀ i : Fin n, (pair q (fun _ : Fin 1 => f y)) (pcX n i) = q (vX n i) := fun i =>
      pair_apply_lt_eq q _ (pcX n i) (by have := i.isLt; simp only [pcX, PB]; omega) (vX n i) rfl
    have e6 : coordMap (pcX n) (pair q (fun _ : Fin 1 => f y)) = coordMap (vX n) q := by
      funext i
      rw [coordMap_apply, e5 i, coordMap_apply]
    refine ⟨by rw [e1]; exact h1, by rw [e2]; exact h2, ?_, y, ?_, ?_, ?_⟩
    · rw [e6, e3]; exact h3
    · intro i; rw [e5 i, e2]; exact hy1 i
    · rw [e4]; exact mem_graphOn_pair.mpr rfl
    · rw [e4, e3, e1]; exact hy2

theorem mem_bodyU_graphOn {n : ℕ} {f : Space n → ℝ} {q : Space ((n + 1) + 1)} :
    q ∈ bodyU n (graphOn f) ↔
      0 < q (uE n) ∧ 0 < q (uD n) ∧
        ∃ y : Space n, (∀ i : Fin n, |y i - q (uX n i)| < q (uD n)) ∧
          ¬ (|f y - f (coordMap (uX n) q)| < q (uE n)) := by
  constructor
  · rintro ⟨z, hz⟩
    rw [mem_bodyV_graphOn] at hz
    obtain ⟨h1, h2, h3, y, hy1, hy2⟩ := hz
    have e1 : (pair q z) (vE n) = q (uE n) :=
      pair_apply_lt_eq q z (vE n) (by simp only [vE]; omega) (uE n) rfl
    have e2 : (pair q z) (vD n) = q (uD n) :=
      pair_apply_lt_eq q z (vD n) (by simp only [vD]; omega) (uD n) rfl
    have e3 : (pair q z) (vU n) = z 0 :=
      pair_apply_last q z (vU n) (by simp only [vU]; omega)
    have e5 : ∀ i : Fin n, (pair q z) (vX n i) = q (uX n i) := fun i =>
      pair_apply_lt_eq q z (vX n i) (by have := i.isLt; simp only [vX]; omega) (uX n i) rfl
    have e6 : coordMap (vX n) (pair q z) = coordMap (uX n) q := by
      funext i
      rw [coordMap_apply, e5 i, coordMap_apply]
    have h3' : f (coordMap (uX n) q) = z 0 := by
      rw [← e6, ← e3]; exact mem_graphOn_pair.mp h3
    refine ⟨by rw [← e1]; exact h1, by rw [← e2]; exact h2, y, ?_, ?_⟩
    · intro i; rw [← e5 i, ← e2]; exact hy1 i
    · rw [e3, ← h3', e1] at hy2; exact hy2
  · rintro ⟨h1, h2, y, hy1, hy2⟩
    refine ⟨(fun _ : Fin 1 => f (coordMap (uX n) q)), ?_⟩
    rw [mem_bodyV_graphOn]
    have e1 : (pair q (fun _ : Fin 1 => f (coordMap (uX n) q))) (vE n) = q (uE n) :=
      pair_apply_lt_eq q _ (vE n) (by simp only [vE]; omega) (uE n) rfl
    have e2 : (pair q (fun _ : Fin 1 => f (coordMap (uX n) q))) (vD n) = q (uD n) :=
      pair_apply_lt_eq q _ (vD n) (by simp only [vD]; omega) (uD n) rfl
    have e3 : (pair q (fun _ : Fin 1 => f (coordMap (uX n) q))) (vU n)
        = f (coordMap (uX n) q) := by
      rw [pair_apply_last q _ (vU n) (by simp only [vU]; omega)]
    have e5 : ∀ i : Fin n,
        (pair q (fun _ : Fin 1 => f (coordMap (uX n) q))) (vX n i) = q (uX n i) := fun i =>
      pair_apply_lt_eq q _ (vX n i) (by have := i.isLt; simp only [vX]; omega) (uX n i) rfl
    have e6 : coordMap (vX n) (pair q (fun _ : Fin 1 => f (coordMap (uX n) q)))
        = coordMap (uX n) q := by
      funext i
      rw [coordMap_apply, e5 i, coordMap_apply]
    refine ⟨by rw [e1]; exact h1, by rw [e2]; exact h2, ?_, y, ?_, ?_⟩
    · rw [e6, e3]; exact mem_graphOn_pair.mpr rfl
    · intro i; rw [e5 i, e2]; exact hy1 i
    · rw [e3, e1]; exact hy2

/-! ## 6. The ε-δ characterisation -/

theorem continuousAt_iff_box {n : ℕ} {f : Space n → ℝ} {x : Space n} :
    ContinuousAt f x ↔ ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ y : Space n,
      (∀ i : Fin n, |y i - x i| < d) → |f y - f x| < e := by
  rw [Metric.continuousAt_iff]
  constructor
  · intro h e he
    obtain ⟨δ, hδ, hspec⟩ := h e he
    refine ⟨δ, hδ, fun y hy => ?_⟩
    have hd : dist y x < δ := by
      rw [dist_pi_lt_iff hδ]
      intro i
      rw [Real.dist_eq]
      exact hy i
    have := hspec hd
    rwa [Real.dist_eq] at this
  · intro h e he
    obtain ⟨d, hd, hspec⟩ := h e he
    refine ⟨d, hd, fun y hy => ?_⟩
    have hbox : ∀ i : Fin n, |y i - x i| < d := by
      intro i
      have h1 := (dist_pi_lt_iff hd).mp hy i
      rwa [Real.dist_eq] at h1
    have := hspec y hbox
    rwa [Real.dist_eq]

theorem space1_eq' (z : Space 1) : z = fun _ : Fin 1 => z 0 := by
  funext i
  rw [Subsingleton.elim i 0]

/-- The ∀-form of the continuity locus. -/
theorem mem_goodLocus_forall {n : ℕ} {G : Set (Space (n + 1))} {x : Space n} :
    x ∈ goodLocus n G ↔ ∀ z : Space 1, ¬ (0 < z 0 ∧ pair x z ∉ bodyE n G) := by
  constructor
  · intro h z
    have hz := h z
    rwa [goodA, mem_ofPred_eq, pair_apply_last x z (wE n) (by simp [wE])] at hz
  · intro h z
    rw [goodA, mem_ofPred_eq, pair_apply_last x z (wE n) (by simp [wE])]
    exact h z

/-- Membership in `bodyE` at the point `(x, e)`, in readable form. -/
theorem mem_bodyE_pair {n : ℕ} {f : Space n → ℝ} {x : Space n} {e : ℝ} :
    pair x (fun _ : Fin 1 => e) ∈ bodyE n (graphOn f) ↔
      ∃ d : ℝ, 0 < d ∧ ¬ (0 < e ∧ 0 < d ∧ ∃ y : Space n,
        (∀ i : Fin n, |y i - x i| < d) ∧ ¬ (|f y - f x| < e)) := by
  constructor
  · rintro ⟨dd, hdd⟩
    obtain ⟨h1, h2⟩ := hdd
    have e2 : (pair (pair x (fun _ : Fin 1 => e)) dd) (uD n) = dd 0 :=
      pair_apply_last _ dd (uD n) (by simp [uD])
    have e3 : ∀ i : Fin n, (pair (pair x (fun _ : Fin 1 => e)) dd) (uX n i) = x i := by
      intro i
      rw [pair_apply_lt_eq _ _ (uX n i) (by have := i.isLt; simp only [uX]; omega)
        (wX n i) rfl]
      exact pair_apply_lt_eq x (fun _ : Fin 1 => e) (wX n i)
        (by have := i.isLt; simp only [wX]; omega) i rfl
    have e4 : coordMap (uX n) (pair (pair x (fun _ : Fin 1 => e)) dd) = x := by
      funext i
      rw [coordMap_apply, e3 i]
    have e1 : (pair (pair x (fun _ : Fin 1 => e)) dd) (uE n) = e := by
      rw [pair_apply_lt_eq _ _ (uE n) (by simp only [uE]; omega) (wE n) rfl,
        pair_apply_last x (fun _ : Fin 1 => e) (wE n) (by simp [wE])]
    refine ⟨dd 0, by rw [← e2]; exact h1, ?_⟩
    rintro ⟨he, hd, y, hy, hny⟩
    apply h2
    rw [mem_bodyU_graphOn]
    exact ⟨by rw [e1]; exact he, by rw [e2]; exact hd, y,
      fun i => by rw [e3 i, e2]; exact hy i, by rw [e4, e1]; exact hny⟩
  · rintro ⟨d, hd, hbad⟩
    refine ⟨(fun _ : Fin 1 => d), ?_⟩
    have e2 : (pair (pair x (fun _ : Fin 1 => e)) (fun _ : Fin 1 => d)) (uD n) = d := by
      rw [pair_apply_last _ (fun _ : Fin 1 => d) (uD n) (by simp [uD])]
    have e3 : ∀ i : Fin n,
        (pair (pair x (fun _ : Fin 1 => e)) (fun _ : Fin 1 => d)) (uX n i) = x i := by
      intro i
      rw [pair_apply_lt_eq _ _ (uX n i) (by have := i.isLt; simp only [uX]; omega)
        (wX n i) rfl]
      exact pair_apply_lt_eq x (fun _ : Fin 1 => e) (wX n i)
        (by have := i.isLt; simp only [wX]; omega) i rfl
    have e4 : coordMap (uX n) (pair (pair x (fun _ : Fin 1 => e)) (fun _ : Fin 1 => d)) = x := by
      funext i
      rw [coordMap_apply, e3 i]
    have e1 : (pair (pair x (fun _ : Fin 1 => e)) (fun _ : Fin 1 => d)) (uE n) = e := by
      rw [pair_apply_lt_eq _ _ (uE n) (by simp only [uE]; omega) (wE n) rfl,
        pair_apply_last x (fun _ : Fin 1 => e) (wE n) (by simp [wE])]
    refine ⟨?_, ?_⟩
    · show 0 < (pair (pair x (fun _ : Fin 1 => e)) (fun _ : Fin 1 => d)) (uD n)
      rw [e2]; exact hd
    · intro hmem
      apply hbad
      have hmem' := hmem
      rw [mem_bodyU_graphOn] at hmem'
      obtain ⟨h1, h2, y, hy, hny⟩ := hmem'
      refine ⟨?_, ?_, y, ?_, ?_⟩
      · rw [← e1]; exact h1
      · rw [← e2]; exact h2
      · intro i
        have hh := hy i
        rw [e3 i, e2] at hh
        exact hh
      · have hh := hny
        rw [e4, e1] at hh
        exact hh

theorem mem_goodLocus_iff {n : ℕ} {f : Space n → ℝ} {x : Space n} :
    x ∈ goodLocus n (graphOn f) ↔ ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ y : Space n,
      (∀ i : Fin n, |y i - x i| < d) → |f y - f x| < e := by
  classical
  rw [mem_goodLocus_forall]
  constructor
  · intro h e he
    have hb : pair x (fun _ : Fin 1 => e) ∈ bodyE n (graphOn f) := by
      by_contra hc
      exact h (fun _ => e) ⟨he, hc⟩
    obtain ⟨d, hd, hbad⟩ := mem_bodyE_pair.mp hb
    refine ⟨d, hd, fun y hy => ?_⟩
    by_contra hcon
    exact hbad ⟨he, hd, y, hy, hcon⟩
  · intro h z hcon
    obtain ⟨hez, hnb⟩ := hcon
    obtain ⟨d, hd, hspec⟩ := h (z 0) hez
    have hz : (fun _ : Fin 1 => z 0) = z := (space1_eq' z).symm
    refine hnb ?_
    rw [← hz]
    refine mem_bodyE_pair.mpr ⟨d, hd, ?_⟩
    rintro ⟨-, -, y, hy, hny⟩
    exact hny (hspec y hy)

/-- **The continuity locus of a definable real-valued function is definable.** -/
theorem definable_continuousAt_locus {n : ℕ} {f : Space n → ℝ}
    (hf : S.Definable (n + 1) (graphOn f)) : S.Definable n {x : Space n | ContinuousAt f x} := by
  have h := definable_goodLocus (S := S) hf
  have hset : {x : Space n | ContinuousAt f x} = goodLocus n (graphOn f) := by
    ext x
    rw [mem_goodLocus_iff]
    exact continuousAt_iff_box
  rwa [hset]


/-! ## 7. The residual of the chart-free `PC` step, and the reduction -/

/-- **The residual of the chart-free piecewise-continuity step.**

Every cell of index `d < n` admits a sub-decomposition of the same ambient space `Space n` into
cells, each contained in it, on which an arbitrary definable real-valued function is continuous.

This is what the reference gets from its cell charts (`exists_definableContinuousBijectionWithInverse`,
which gives definable *pieces* on which continuity transfers from the cube) followed by a
re-decomposition adapted to the *family* of pieces.  The tree has neither the chart nor the
family-adapted decomposition (`CellDecompositionFam` is strictly stronger than
`CellDecomposition`), so the residual is stated as a hypothesis. -/
def CellRefine (S : OMinStructure) (n : ℕ) : Prop :=
  ∀ (C : Set (Space n)) (d : ℕ), IsCell S n C d → d < n →
    ∀ (g : Space n → ℝ), S.Definable (n + 1) (graphOn g) →
      ∃ D : Finset (Set (Space n)),
        (∀ C' ∈ D, ∃ e : ℕ, IsCell S n C' e ∧ C' ⊆ C) ∧
          (∀ C' ∈ D, ∀ C'' ∈ D, C' ≠ C'' → Disjoint C' C'') ∧
            (∀ p ∈ C, ∃ C' ∈ D, p ∈ C') ∧ ∀ C' ∈ D, ContinuousOn g C'

/-- **The piecewise-continuity step, reduced to `CellRefine`.**

`CD_n` (single set) + `OC_n` + `CellRefine n` give `PC_n`.  The proof decomposes `Space n` into
cells adapted to the continuity locus of `f`: a cell inside the locus is good, a cell disjoint
from it is lower dimensional (otherwise it is open and `OC_n` produces a continuity point inside
it), and the lower-dimensional cells are replaced wholesale by their `CellRefine` sub-family.  No
family-adapted decomposition is used. -/
theorem piecewiseContinuity_of_cellRefine {n : ℕ} (hcd : CellDecomposition S n)
    (hoc : OpenSubsetContinuityOC S n) (href : CellRefine S n) : PiecewiseContinuity S n := by
  classical
  intro f hf
  have hW : S.Definable n (goodLocus n (graphOn f)) := definable_goodLocus (S := S) hf
  obtain ⟨D, hD⟩ := hcd (goodLocus n (graphOn f)) hW
  have hcell : ∀ C ∈ D, ∃ d : ℕ, IsCell S n C d := fun C hC => hD.1 C hC
  have hdisj : ∀ C ∈ D, ∀ C' ∈ D, C ≠ C' → Disjoint C C' :=
    fun C hC C' hC' hne => hD.2.1 C hC C' hC' hne
  have hcover : ∀ p : Space n, ∃ C ∈ D, p ∈ C := fun p => hD.2.2.1 p
  have hpart : Partitions D (goodLocus n (graphOn f)) := hD.2.2.2
  have hloc : ∀ C ∈ D, ∃ E : Finset (Set (Space n)),
      (∀ C' ∈ E, ∃ e : ℕ, IsCell S n C' e ∧ C' ⊆ C) ∧
        (∀ C' ∈ E, ∀ C'' ∈ E, C' ≠ C'' → Disjoint C' C'') ∧
          (∀ p ∈ C, ∃ C' ∈ E, p ∈ C') ∧ ∀ C' ∈ E, ContinuousOn f C' := by
    intro C hC
    obtain ⟨d, hCd⟩ := hcell C hC
    rcases hpart C hC with hsub | hdis
    · refine ⟨{C}, ?_, ?_, ?_, ?_⟩
      · intro C' hC'
        rw [Finset.mem_singleton] at hC'
        subst hC'
        exact ⟨d, hCd, subset_rfl⟩
      · intro C' hC' C'' hC'' hne
        rw [Finset.mem_singleton] at hC' hC''
        subst hC'
        subst hC''
        exact absurd rfl hne
      · intro p hp
        exact ⟨C, Finset.mem_singleton_self C, hp⟩
      · intro C' hC'
        rw [Finset.mem_singleton] at hC'
        subst hC'
        exact continuousOn_of_forall_continuousAt fun x hx =>
          continuousAt_iff_box.mpr (mem_goodLocus_iff.mp (hsub hx))
    · have hdef : S.Definable n C := IsCell.definable S hCd
      have hdlt : d < n := by
        rcases isCell_dimension_dichotomy S hCd with ⟨hdn, hopen⟩ | ⟨hdlt, -⟩
        · exfalso
          obtain ⟨x, hx⟩ := IsCell.nonempty hCd
          obtain ⟨V, hVsub, hVdef, hVopen, hVne, hVcont⟩ :=
            hoc hdef (DRealOn.of_graphOn hdef hf) hopen ⟨x, hx⟩
          obtain ⟨v, hv⟩ := hVne
          have hvW : v ∈ goodLocus n (graphOn f) :=
            mem_goodLocus_iff.mpr ((continuousAt_iff_box).mp
              ((hVcont.continuousWithinAt hv).continuousAt (hVopen.mem_nhds hv)))
          exact disjoint_left.mp hdis (hVsub hv) hvW
        · exact hdlt
      exact href C d hCd hdlt f hf
  choose E hE using hloc
  set E' : Set (Space n) → Finset (Set (Space n)) :=
    fun C => if h : C ∈ D then E C h else ∅ with hE'def
  have hE' : ∀ C (hC : C ∈ D), E' C = E C hC := by
    intro C hC
    simp only [hE'def]
    rw [dif_pos hC]
  refine ⟨D.biUnion E', ?_, ?_, ?_, ?_⟩
  · intro C' hC'
    obtain ⟨C, hC, hCE⟩ := Finset.mem_biUnion.mp hC'
    rw [hE' C hC] at hCE
    obtain ⟨e, hce, -⟩ := (hE C hC).1 C' hCE
    exact ⟨e, hce⟩
  · intro C' hC' C'' hC'' hne
    obtain ⟨C1, hC1, h1⟩ := Finset.mem_biUnion.mp hC'
    obtain ⟨C2, hC2, h2⟩ := Finset.mem_biUnion.mp hC''
    rw [hE' C1 hC1] at h1
    rw [hE' C2 hC2] at h2
    by_cases hCC : C1 = C2
    · subst hCC
      exact (hE C1 hC1).2.1 C' h1 C'' h2 hne
    · have hd : Disjoint C1 C2 := hdisj C1 hC1 C2 hC2 hCC
      obtain ⟨-, -, hs1⟩ := (hE C1 hC1).1 C' h1
      obtain ⟨-, -, hs2⟩ := (hE C2 hC2).1 C'' h2
      exact hd.mono hs1 hs2
  · intro p
    obtain ⟨C, hC, hp⟩ := hcover p
    obtain ⟨C', hC', hp'⟩ := (hE C hC).2.2.1 p hp
    exact ⟨C', Finset.mem_biUnion.mpr ⟨C, hC, by rw [hE' C hC]; exact hC'⟩, hp'⟩
  · intro C' hC'
    obtain ⟨C, hC, hCE⟩ := Finset.mem_biUnion.mp hC'
    rw [hE' C hC] at hCE
    exact (hE C hC).2.2.2 C' hCE


/-- **The step in the shape the induction consumes**: `CD_{m+1}` (single set) and `OC_{m+1}`
give `PC_{m+1}` as soon as `CellRefine (m+1)` is available.

Note that, unlike the reference's `hasRecursivePiecewiseContinuity_of_lowerDimensions`, this needs
**no** piecewise continuity at lower levels: the lower-dimensional cells are handled wholesale by
`CellRefine`, which is where the charts went. -/
theorem piecewiseContinuity_succ_of_cellRefine {m : ℕ}
    (hcd : ∀ A : Set (Space (m + 1)), S.Definable (m + 1) A →
      ∃ D : Finset (Set (Space (m + 1))), IsCellPartitionAdapted S (m + 1) D A)
    (hoc : OpenSubsetContinuityOC S (m + 1)) (href : CellRefine S (m + 1)) :
    PiecewiseContinuity S (m + 1) :=
  piecewiseContinuity_of_cellRefine (S := S) (n := m + 1) hcd hoc href

/-- A set which is a subsingleton can be sub-decomposed trivially. -/
theorem cellRefine_of_subsingleton {n : ℕ} {C : Set (Space n)}
    (hsub : ∀ x ∈ C, ∀ y ∈ C, x = y) (g : Space n → ℝ) :
    ∃ D : Finset (Set (Space n)),
      (∀ C' ∈ D, C' = C) ∧ (∀ p ∈ C, ∃ C' ∈ D, p ∈ C') ∧ ∀ C' ∈ D, ContinuousOn g C' := by
  classical
  have hcont : ContinuousOn g C := by
    by_cases hne : C.Nonempty
    · obtain ⟨c, hc⟩ := hne
      have hCe : C = {c} := by
        ext y
        exact ⟨fun hy => mem_singleton_iff.mpr (hsub y hy c hc),
          fun hy => by rw [mem_singleton_iff] at hy; subst hy; exact hc⟩
      rw [hCe]
      exact continuousOn_singleton g c
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne]
      exact continuousOn_empty g
  exact ⟨{C}, fun C' hC' => by rw [Finset.mem_singleton] at hC'; exact hC',
    fun p hp => ⟨C, Finset.mem_singleton_self C, hp⟩,
    fun C' hC' => by rw [Finset.mem_singleton] at hC'; rwa [hC']⟩

/-! ## 8. Index-zero cells are points; `CellRefine 1`; the `m = 1` regression -/

theorem isCell_subsingleton_of_index_zero {n : ℕ} {C : Set (Space n)} {d : ℕ}
    (h : IsCell S n C d) (hd : d = 0) {x y : Space n} (hx : x ∈ C) (hy : y ∈ C) : x = y := by
  induction h with
  | point r =>
      funext i
      rw [Subsingleton.elim i 0]
      exact hx.trans hy.symm
  | interval a b hab => exact absurd hd (by simp)
  | graph hX hf hgr ih =>
      have h1 : init x = init y := ih hd hx.1 hy.1
      have h2 : lastCoord x = lastCoord y := by rw [hx.2, hy.2, h1]
      calc x = snocPt (init x) (lastCoord x) := (snocPt_init_lastCoord x).symm
        _ = snocPt (init y) (lastCoord y) := by rw [h1, h2]
        _ = y := snocPt_init_lastCoord y
  | ivl hX hf hg hfd hgd hfg ih => exact absurd hd (by simp)

/-- **`CellRefine` at `n = 1` holds outright**: the only cells of index `< 1` are points. -/
theorem cellRefine_one : CellRefine S 1 := by
  intro C d hC hd g hg
  have hd0 : d = 0 := by omega
  obtain ⟨c, hc⟩ := IsCell.nonempty hC
  have hCe : C = {c} := by
    ext y
    constructor
    · intro hy
      exact mem_singleton_iff.mpr (isCell_subsingleton_of_index_zero hC hd0 hy hc)
    · intro hy
      rw [mem_singleton_iff] at hy
      subst hy
      exact hc
  refine ⟨{C}, ?_, ?_, ?_, ?_⟩
  · intro C' hC'
    rw [Finset.mem_singleton] at hC'
    subst hC'
    exact ⟨d, hC, subset_rfl⟩
  · intro C' hC' C'' hC'' hne
    rw [Finset.mem_singleton] at hC' hC''
    subst hC'
    subst hC''
    exact absurd rfl hne
  · intro p hp
    exact ⟨C, Finset.mem_singleton_self C, hp⟩
  · intro C' hC'
    rw [Finset.mem_singleton] at hC'
    subst hC'
    rw [hCe]
    exact continuousOn_singleton g c

/-- **The `m = 1` regression**: the reduction reproduces the tree's `PiecewiseContinuity S 1`
from the tree's unconditional `CD_1` and `OC_1` plus `CellRefine 1`. -/
theorem piecewiseContinuity_one_via_cellRefine : PiecewiseContinuity S 1 :=
  piecewiseContinuity_of_cellRefine (S := S) (n := 1)
    (cd_of_cdFam (S := S) (m := 1) cellDecompositionFam_one)
    (openSubsetContinuityOC_one_via_refinedCD S) cellRefine_one



/-! ## 9. Attacking `CellRefine` by induction on the `IsCell` constructors

The constructors are `point`, `interval` (both in `Space 1`), `graph` and `ivl` (both lifting a cell
of `Space n` to `Space (n+1)`, the second increasing the index).  This section discharges `point`
(§8 above), `interval` and `graph` in general, and identifies `ivl` as the wall.
-/

/-- **The `interval` constructor, indeed every cell of `Space 1`**: any definable subset of
`Space 1` admits a sub-decomposition into cells on which a given definable function is continuous.
This is the tree's one-dimensional piecewise continuity in its adapted form. -/
theorem exists_subdecomp_one {A : Set (Space 1)} (hA : S.Definable 1 A)
    (g : Space 1 → ℝ) (hg : S.Definable 2 (graphOn g)) :
    ∃ D : Finset (Set (Space 1)),
      (∀ C' ∈ D, ∃ e : ℕ, IsCell S 1 C' e ∧ C' ⊆ A) ∧
        (∀ C' ∈ D, ∀ C'' ∈ D, C' ≠ C'' → Disjoint C' C'') ∧
          (∀ p ∈ A, ∃ C' ∈ D, p ∈ C') ∧ ∀ C' ∈ D, ContinuousOn g C' := by
  classical
  obtain ⟨D, hD, hcont⟩ := piecewise_continuous_one S hA hg
  have hcell : ∀ C ∈ D, ∃ e : ℕ, IsCell S 1 C e := fun C hC => hD.1 C hC
  have hdisj : ∀ C ∈ D, ∀ C' ∈ D, C ≠ C' → Disjoint C C' :=
    fun C hC C' hC' hne => hD.2.1 C hC C' hC' hne
  have hcov : ∀ p : Space 1, ∃ C ∈ D, p ∈ C := fun p => hD.2.2.1 p
  have hpart : Partitions D A := hD.2.2.2
  refine ⟨D.filter (fun C => decide (C ⊆ A)), ?_, ?_, ?_, ?_⟩
  · intro C hC
    rw [Finset.mem_filter] at hC
    obtain ⟨e, he⟩ := hcell C hC.1
    exact ⟨e, he, of_decide_eq_true hC.2⟩
  · intro C hC C' hC' hne
    rw [Finset.mem_filter] at hC hC'
    exact hdisj C hC.1 C' hC'.1 hne
  · intro p hp
    obtain ⟨C, hC, hpC⟩ := hcov p
    have hCA : C ⊆ A := by
      rcases hpart C hC with h | h
      · exact h
      · exact absurd hp (Set.disjoint_left.mp h hpC)
    exact ⟨C, Finset.mem_filter.mpr ⟨hC, decide_eq_true hCA⟩, hpC⟩
  · intro C hC
    rw [Finset.mem_filter] at hC
    exact hcont C hC.1


/-- Composition of a definable real-valued function with a definable map (the portable form of
m3's `definable_graphOn_comp`). -/
theorem definable_graphOn_comp' {d n : ℕ} {φ : Space d → Space n} {f : Space n → ℝ}
    (hφ : DMapOn S univ φ) (hf : S.Definable (n + 1) (graphOn f)) :
    S.Definable (d + 1) (graphOn fun u => f (φ u)) := by
  have hψ : DMapOn S univ (fun x : Space n => (fun _ : Fin 1 => f x)) :=
    dmapOn_univ_of_graphOf (isDefinableMap_fin1_of_graphOn (S := S) hf)
  have hcomp : DMapOn S univ (fun u : Space d => (fun _ : Fin 1 => f (φ u))) :=
    definableMap_comp S hφ hψ (fun u _ => trivial)
  rw [← graphOf_fin1_eq_graphOn]
  exact graphOf_of_dmapOn_univ (S := S) hcomp

/-- **The `graph` constructor**: if the base cell `X` admits sub-decompositions for every definable
function, then so does the graph cell over `X`, for every definable function on `Space (n+1)`.
The index is preserved, so this reduces `CellRefine` for graph cells to the base. -/
theorem subdecomp_graph {n : ℕ} {X : Set (Space n)} {f : Space n → ℝ}
    (hXdef : S.Definable n X) (hf : ContinuousOn f X)
    (hgr : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)})
    (hbase : ∀ (h : Space n → ℝ), S.Definable (n + 1) (graphOn h) →
      ∃ D : Finset (Set (Space n)),
        (∀ C' ∈ D, ∃ e : ℕ, IsCell S n C' e ∧ C' ⊆ X) ∧
          (∀ C' ∈ D, ∀ C'' ∈ D, C' ≠ C'' → Disjoint C' C'') ∧
            (∀ p ∈ X, ∃ C' ∈ D, p ∈ C') ∧ ∀ C' ∈ D, ContinuousOn h C')
    (g : Space (n + 1) → ℝ) (hg : S.Definable (n + 2) (graphOn g)) :
    ∃ D : Finset (Set (Space (n + 1))),
      (∀ C' ∈ D, ∃ e : ℕ, IsCell S (n + 1) C' e ∧
        C' ⊆ {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)}) ∧
        (∀ C' ∈ D, ∀ C'' ∈ D, C' ≠ C'' → Disjoint C' C'') ∧
          (∀ p ∈ {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)},
            ∃ C' ∈ D, p ∈ C') ∧ ∀ C' ∈ D, ContinuousOn g C' := by
  classical
  -- the global extension of `f` and the pullback `ĝ`
  have hD : DRealOn S n X f := by
    have hset : {p : Space (n + 1) | init p ∈ X ∧ f (init p) = lastCoord p}
        = {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)} := by
      ext p; simp only [mem_ofPred_eq]; tauto
    rw [DRealOn, hset]; exact hgr
  set f' := extendReal X f with hf'def
  have hf' : S.Definable (n + 1) (graphOn f') := definable_graphOn_extendReal hXdef hD
  have hgr' : S.Definable (n + 1)
      {p : Space (n + 1) | init p ∈ (univ : Set (Space n)) ∧ lastCoord p = f' (init p)} := by
    have hset : {p : Space (n + 1) | init p ∈ (univ : Set (Space n)) ∧ lastCoord p = f' (init p)}
        = graphOn f' := by
      ext p
      simp only [graphOn, mem_ofPred_eq, mem_univ, true_and]
      exact eq_comm
    rw [hset]; exact hf'
  have hφ : DMapOn S univ (fun x : Space n => snocPt x (f' x)) :=
    dmapOn_snocPt_graph (S := S) (definable_univ S n) hgr'
  set ĝ : Space n → ℝ := fun x => g (snocPt x (f' x)) with hĝdef
  have hĝ : S.Definable (n + 1) (graphOn ĝ) := definable_graphOn_comp' hφ hg
  obtain ⟨D, hcellD, hdisjD, hcovD, hcontD⟩ := hbase ĝ hĝ
  -- the lifted family
  set lift : Set (Space n) → Set (Space (n + 1)) :=
    fun E => {p : Space (n + 1) | init p ∈ E ∧ lastCoord p = f (init p)} with hlift
  have hinit_cont : Continuous (init : Space (n + 1) → Space n) :=
    continuous_pi (fun i => continuous_apply (Fin.castSucc i))
  refine ⟨D.image lift, ?_, ?_, ?_, ?_⟩
  · intro C' hC'
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hC'
    obtain ⟨e, hEcell, hEX⟩ := hcellD E hE
    have hEdef : S.Definable n E := IsCell.definable S hEcell
    have hcyl : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ E} := S.definable_cons n hEdef
    have hEgr : S.Definable (n + 1) {p : Space (n + 1) | init p ∈ E ∧ lastCoord p = f (init p)} := by
      have hset : {p : Space (n + 1) | init p ∈ E ∧ lastCoord p = f (init p)}
          = {p : Space (n + 1) | init p ∈ E} ∩
            {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)} := by
        ext p
        simp only [mem_inter_iff, mem_ofPred_eq]
        tauto
      rw [hset]
      exact lemma_3_1_i_proof S hcyl hgr
    refine ⟨e, IsCell.graph hEcell (hf.mono hEX) hEgr, ?_⟩
    intro p hp
    exact ⟨hEX hp.1, hp.2⟩
  · intro C' hC' C'' hC'' hne
    obtain ⟨E1, hE1, rfl⟩ := Finset.mem_image.mp hC'
    obtain ⟨E2, hE2, rfl⟩ := Finset.mem_image.mp hC''
    by_cases hEE : E1 = E2
    · subst hEE
      exact absurd rfl hne
    · rw [Set.disjoint_left]
      intro p hp1 hp2
      exact (Set.disjoint_left.mp (hdisjD E1 hE1 E2 hE2 hEE)) hp1.1 hp2.1
  · intro p hp
    obtain ⟨E, hE, hpE⟩ := hcovD (init p) hp.1
    exact ⟨lift E, Finset.mem_image.mpr ⟨E, hE, rfl⟩, hpE, hp.2⟩
  · intro C' hC'
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hC'
    obtain ⟨e, hEcell, hEX⟩ := hcellD E hE
    have hmaps : MapsTo (init : Space (n + 1) → Space n) (lift E) E := fun p hp => hp.1
    have hcomp : ContinuousOn (fun p : Space (n + 1) => ĝ (init p)) (lift E) :=
      ContinuousOn.comp (f := (init : Space (n + 1) → Space n)) (g := ĝ) (t := E)
        (hcontD E hE) hinit_cont.continuousOn hmaps
    refine hcomp.congr (fun p hp => ?_)
    have hpX : init p ∈ X := hEX hp.1
    have hfin : f' (init p) = f (init p) := extendReal_of_mem hpX
    have hp' : p = snocPt (init p) (f (init p)) := by
      rw [← hp.2]
      exact (snocPt_init_lastCoord p).symm
    show g p = ĝ (init p)
    show g p = g (snocPt (init p) (f' (init p)))
    conv_lhs => rw [hp']
    rw [hfin]


/-! ## 10. The `ivl` constructor with a singleton base -/

/-- `{q | q j = r}` is definable. -/
theorem definable_coord_eq_constPC {N : ℕ} (j : Fin N) (r : ℝ) :
    S.Definable N {q : Space N | q j = r} := by
  have h := definable_coordMap_preimage S (fun _ : Fin 1 => j) (S.definable_point r)
  convert h using 2
  ext q
  simp [coordMap]

/-- The height `↑(lastCoord p)` equals a prescribed extended real `a`, over the vertical line
through `c`. -/
theorem definable_height_ereal {n : ℕ} (c : Space n) (a : EReal) :
    S.Definable (n + 1) {p : Space (n + 1) | init p = c ∧ a = (lastCoord p : EReal)} := by
  have hc : S.Definable (n + 1) {p : Space (n + 1) | init p = c} := by
    have h := S.definable_cons n (definable_singleton S c)
    simpa using h
  have hl : ∀ r : ℝ, S.Definable (n + 1) {p : Space (n + 1) | lastCoord p = r} := by
    intro r
    have h := definable_coordMap_preimage S (N := 1) (N' := n + 1)
      (fun _ : Fin 1 => Fin.last n) (S.definable_point r)
    convert h using 2
    ext p
    simp [coordMap, lastCoord]
  rcases a with _ | a'
  · have hempty : {p : Space (n + 1) | init p = c ∧ (⊥ : EReal) = (lastCoord p : EReal)} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro p ⟨-, h⟩
      exact EReal.coe_ne_bot _ h.symm
    exact hempty ▸ S.definable_empty (n + 1)
  rcases a' with _ | r
  · have hempty : {p : Space (n + 1) | init p = c ∧ (⊤ : EReal) = (lastCoord p : EReal)} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro p ⟨-, h⟩
      exact EReal.coe_ne_top _ h.symm
    exact hempty ▸ S.definable_empty (n + 1)
  · have hset : {p : Space (n + 1) | init p = c ∧ ((r : ℝ) : EReal) = (lastCoord p : EReal)}
        = {p : Space (n + 1) | init p = c} ∩ {p : Space (n + 1) | lastCoord p = r} := by
      ext p
      simp only [mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        have hh := congrArg EReal.toReal h2
        simpa using hh.symm
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by rw [h2]⟩
    exact hset ▸ lemma_3_1_i_proof S hc (hl r)

/-- The vertical lift of a point cell. -/
theorem isCell_graph_lift {n : ℕ} {c : Space n} (hX : IsCell S n ({c} : Set (Space n)) 0) (r : ℝ) :
    IsCell S (n + 1) {p : Space (n + 1) | init p = c ∧ lastCoord p = r} 0 := by
  have hcont : ContinuousOn (fun _ : Space n => r) {c} := continuousOn_const
  have hd : S.Definable (n + 1)
      {p : Space (n + 1) | init p ∈ ({c} : Set (Space n)) ∧
        lastCoord p = (fun _ : Space n => r) (init p)} := by
    have h := definable_height_ereal (S := S) c ((r : ℝ) : EReal)
    have hset : {p : Space (n + 1) | init p ∈ ({c} : Set (Space n)) ∧
        lastCoord p = (fun _ : Space n => r) (init p)}
        = {p : Space (n + 1) | init p = c ∧ ((r : ℝ) : EReal) = (lastCoord p : EReal)} := by
      ext p
      simp only [mem_singleton_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by rw [h2]⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        have := congrArg EReal.toReal h2.symm
        simpa using this
    rw [hset]
    exact h
  exact IsCell.graph hX hcont hd

/-- The vertical lift of an interval cell. -/
theorem isCell_ivl_lift {n : ℕ} {c : Space n} (hX : IsCell S n ({c} : Set (Space n)) 0)
    {a' b' : EReal} (hab : a' < b') :
    IsCell S (n + 1) {p : Space (n + 1) | init p = c ∧ a' < (lastCoord p : EReal) ∧
      (lastCoord p : EReal) < b'} 1 := by
  have hcont_a : ContinuousOn (fun _ : Space n => a') {c} := continuousOn_const
  have hcont_b : ContinuousOn (fun _ : Space n => b') {c} := continuousOn_const
  have hfd : S.Definable (n + 1)
      {p : Space (n + 1) | init p ∈ ({c} : Set (Space n)) ∧
        (fun _ : Space n => a') (init p) = (lastCoord p : EReal)} := by
    have h := definable_height_ereal (S := S) c a'
    convert h using 2
    ext p
    simp [mem_singleton_iff]
  have hgd : S.Definable (n + 1)
      {p : Space (n + 1) | init p ∈ ({c} : Set (Space n)) ∧
        (fun _ : Space n => b') (init p) = (lastCoord p : EReal)} := by
    have h := definable_height_ereal (S := S) c b'
    convert h using 2
    ext p
    simp [mem_singleton_iff]
  have hfg : ∀ x ∈ ({c} : Set (Space n)), (fun _ : Space n => a') x < (fun _ : Space n => b') x :=
    fun x _ => hab
  have h := IsCell.ivl hX hcont_a hcont_b hfd hgd hfg
  convert h using 2
  ext p
  simp [mem_singleton_iff]


/-- The map `t ↦ (c, t)` from `Space 1` into the vertical line through `c` is a definable map. -/
theorem dmapOn_vertical (n : ℕ) (c : Space n) :
    DMapOn S univ (fun t : Space 1 => snocPt c (t 0)) := by
  classical
  have h1 : S.Definable (1 + (n + 1))
      {q : Space (1 + (n + 1)) | init (snd q) = c} := by
    have hb := definable_setOf_forall S
      (fun i : Fin n => {q : Space (1 + (n + 1)) | q (Fin.natAdd 1 (Fin.castSucc i)) = c i})
      (fun i => definable_coord_eq_constPC (S := S) (Fin.natAdd 1 (Fin.castSucc i)) (c i))
    have hset : (⋂ i : Fin n, {q : Space (1 + (n + 1)) | q (Fin.natAdd 1 (Fin.castSucc i)) = c i})
        = {q : Space (1 + (n + 1)) | init (snd q) = c} := by
      ext q
      simp only [mem_iInter, mem_ofPred_eq]
      constructor
      · intro h
        funext i
        exact h i
      · intro h i
        exact congrFun h i
    rw [← hset]
    exact hb
  have h2 : S.Definable (1 + (n + 1))
      {q : Space (1 + (n + 1)) | lastCoord (snd q) = (fst q) 0} := by
    have h := S.definable_eq (1 + (n + 1)) (Fin.natAdd 1 (Fin.last n)) (Fin.castAdd (n + 1) 0)
    have hset : {q : Space (1 + (n + 1)) | lastCoord (snd q) = (fst q) 0}
        = {x : Space (1 + (n + 1)) |
            x (Fin.natAdd 1 (Fin.last n)) = x (Fin.castAdd (n + 1) 0)} := by
      ext q
      simp [lastCoord, snd, fst]
    rw [hset]
    exact h
  have hset : {q : Space (1 + (n + 1)) | fst q ∈ (univ : Set (Space 1)) ∧
      snd q = snocPt c ((fst q) 0)} =
      {q : Space (1 + (n + 1)) | init (snd q) = c} ∩
        {q : Space (1 + (n + 1)) | lastCoord (snd q) = (fst q) 0} := by
    ext q
    simp only [mem_inter_iff, mem_ofPred_eq, mem_univ, true_and]
    constructor
    · intro h
      rw [h]
      exact ⟨init_snocPt c ((fst q) 0), lastCoord_snocPt c ((fst q) 0)⟩
    · rintro ⟨h1, h2⟩
      rw [← h1, ← h2]
      exact (snocPt_init_lastCoord (snd q)).symm
  show S.Definable (1 + (n + 1))
    {q : Space (1 + (n + 1)) | fst q ∈ (univ : Set (Space 1)) ∧ snd q = snocPt c ((fst q) 0)}
  rw [hset]
  exact lemma_3_1_i_proof S h1 h2

/-- The vertical lift of any cell of `Space 1` is a cell of `Space (n+1)` of the same index. -/
theorem isCell_liftV {n : ℕ} {c : Space n} (hX : IsCell S n ({c} : Set (Space n)) 0)
    {E : Set (Space 1)} {e : ℕ} (h : IsCell S 1 E e) :
    IsCell S (n + 1) {p : Space (n + 1) | init p = c ∧ (fun _ : Fin 1 => lastCoord p) ∈ E} e := by
  cases h with
  | point r => exact isCell_graph_lift hX r
  | interval a b hab => exact isCell_ivl_lift hX hab
  | graph hX' hf hd => exact (isCell_zero_false hX').elim
  | ivl hX' hf hg hfd hgd hfg => exact (isCell_zero_false hX').elim

/-- **The `ivl` constructor with a singleton base**: the cell is a vertical interval over a point,
so it reduces to the one-dimensional case of `exists_subdecomp_one`. -/
theorem subdecomp_ivl_point {n : ℕ} {c : Space n} (hX : IsCell S n ({c} : Set (Space n)) 0)
    {a b : EReal} (hab : a < b)
    (g : Space (n + 1) → ℝ) (hg : S.Definable (n + 2) (graphOn g)) :
    ∃ D : Finset (Set (Space (n + 1))),
      (∀ C' ∈ D, ∃ e : ℕ, IsCell S (n + 1) C' e ∧
        C' ⊆ {p : Space (n + 1) | init p ∈ ({c} : Set (Space n)) ∧
          a < (lastCoord p : EReal) ∧ (lastCoord p : EReal) < b}) ∧
        (∀ C' ∈ D, ∀ C'' ∈ D, C' ≠ C'' → Disjoint C' C'') ∧
          (∀ p ∈ {p : Space (n + 1) | init p ∈ ({c} : Set (Space n)) ∧
            a < (lastCoord p : EReal) ∧ (lastCoord p : EReal) < b}, ∃ C' ∈ D, p ∈ C') ∧
            ∀ C' ∈ D, ContinuousOn g C' := by
  classical
  -- the one-dimensional problem on the interval `(a,b)`
  have hJ : IsCell S 1 {t : Space 1 | a < (t 0 : EReal) ∧ (t 0 : EReal) < b} 1 :=
    IsCell.interval a b hab
  have hJdef : S.Definable 1 {t : Space 1 | a < (t 0 : EReal) ∧ (t 0 : EReal) < b} :=
    IsCell.definable S hJ
  have hφ : DMapOn S univ (fun t : Space 1 => snocPt c (t 0)) := dmapOn_vertical n c
  set G : Space 1 → ℝ := fun t => g (snocPt c (t 0)) with hGdef
  have hG : S.Definable 2 (graphOn G) := definable_graphOn_comp' hφ hg
  obtain ⟨D, hcells, hdisj, hcov, hcont⟩ := exists_subdecomp_one hJdef G hG
  -- the vertical lift of a one-dimensional cell
  set liftV : Set (Space 1) → Set (Space (n + 1)) :=
    fun E => {p : Space (n + 1) | init p = c ∧ (fun _ : Fin 1 => lastCoord p) ∈ E} with hlift
  refine ⟨D.image liftV, ?_, ?_, ?_, ?_⟩
  · -- each lift is a cell inside the vertical interval
    intro C' hC'
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hC'
    obtain ⟨e, hEcell, hEJ⟩ := hcells E hE
    have hsubJ : ∀ p : Space (n + 1), init p = c → (fun _ : Fin 1 => lastCoord p) ∈ E →
        a < (lastCoord p : EReal) ∧ (lastCoord p : EReal) < b := by
      intro p _ hpE
      exact hEJ hpE
    set C := {p : Space (n + 1) | init p ∈ ({c} : Set (Space n)) ∧
      a < (lastCoord p : EReal) ∧ (lastCoord p : EReal) < b} with hCdef
    have hsubJ : ∀ p : Space (n + 1), init p = c → (fun _ : Fin 1 => lastCoord p) ∈ E →
        a < (lastCoord p : EReal) ∧ (lastCoord p : EReal) < b := by
      intro p _ hpE
      exact hEJ hpE
    refine ⟨e, isCell_liftV hX hEcell, ?_⟩
    intro p hp
    exact ⟨mem_singleton_iff.mpr hp.1, hsubJ p hp.1 hp.2⟩
  · -- pairwise disjoint
    intro C' hC' C'' hC'' hne
    obtain ⟨E1, hE1, rfl⟩ := Finset.mem_image.mp hC'
    obtain ⟨E2, hE2, rfl⟩ := Finset.mem_image.mp hC''
    by_cases hEE : E1 = E2
    · subst hEE
      exact absurd rfl hne
    · rw [Set.disjoint_left]
      intro p hp1 hp2
      exact (Set.disjoint_left.mp (hdisj E1 hE1 E2 hE2 hEE)) hp1.2 hp2.2
  · -- covers the vertical interval
    intro p hp
    obtain ⟨hp1, hp2, hp3⟩ := hp
    have hJmem : (fun _ : Fin 1 => lastCoord p) ∈
        {t : Space 1 | a < (t 0 : EReal) ∧ (t 0 : EReal) < b} := ⟨hp2, hp3⟩
    obtain ⟨E, hE, hpE⟩ := hcov _ hJmem
    exact ⟨liftV E, Finset.mem_image.mpr ⟨E, hE, rfl⟩, hp1, hpE⟩
  · -- continuity transfers along the height projection
    intro C' hC'
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hC'
    have hmap : ContinuousOn (fun p : Space (n + 1) => (fun _ : Fin 1 => lastCoord p))
        (liftV E) :=
      (continuous_pi (fun _ => continuous_apply (Fin.last n))).continuousOn
    have hmaps : MapsTo (fun p : Space (n + 1) => (fun _ : Fin 1 => lastCoord p))
        (liftV E) E := fun p hp => hp.2
    have hcomp : ContinuousOn (fun p : Space (n + 1) => G (fun _ : Fin 1 => lastCoord p))
        (liftV E) :=
      ContinuousOn.comp (f := fun p : Space (n + 1) => (fun _ : Fin 1 => lastCoord p))
        (g := G) (t := E) (hcont E hE) hmap hmaps
    refine hcomp.congr (fun p hp => ?_)
    show g p = G (fun _ : Fin 1 => lastCoord p)
    show g p = g (snocPt c (lastCoord p))
    rw [show snocPt c (lastCoord p) = p from ?_]
    rw [← hp.1]
    exact snocPt_init_lastCoord p


/-- The `ivl` constructor when its base has index `0`: the cell is a vertical interval over a
point. -/
theorem subdecomp_ivl_of_index_zero {n d : ℕ} {X : Set (Space n)} {f g : Space n → EReal}
    (hX : IsCell S n X d) (hle : d + 1 ≤ 1) (hfg : ∀ x ∈ X, f x < g x)
    (g₀ : Space (n + 1) → ℝ) (hg₀ : S.Definable (n + 2) (graphOn g₀)) :
    ∃ D : Finset (Set (Space (n + 1))),
      (∀ C' ∈ D, ∃ e : ℕ, IsCell S (n + 1) C' e ∧
        C' ⊆ {p : Space (n + 1) | init p ∈ X ∧ f (init p) < (lastCoord p : EReal) ∧
          (lastCoord p : EReal) < g (init p)}) ∧
        (∀ C' ∈ D, ∀ C'' ∈ D, C' ≠ C'' → Disjoint C' C'') ∧
          (∀ p ∈ {p : Space (n + 1) | init p ∈ X ∧ f (init p) < (lastCoord p : EReal) ∧
            (lastCoord p : EReal) < g (init p)}, ∃ C' ∈ D, p ∈ C') ∧
            ∀ C' ∈ D, ContinuousOn g₀ C' := by
  have hd0 : d = 0 := by omega
  have hX0 : IsCell S n X 0 := hd0 ▸ hX
  obtain ⟨c, hc⟩ := IsCell.nonempty hX
  have hXe : X = {c} := by
    ext y
    refine ⟨fun hy => mem_singleton_iff.mpr (isCell_subsingleton_of_index_zero hX0 rfl hy hc), ?_⟩
    intro hy
    rw [mem_singleton_iff] at hy
    subst hy
    exact hc
  have hXc : IsCell S n ({c} : Set (Space n)) 0 := hXe ▸ hX0
  have hab : f c < g c := hfg c hc
  have hset : {p : Space (n + 1) | init p ∈ X ∧ f (init p) < (lastCoord p : EReal) ∧
      (lastCoord p : EReal) < g (init p)}
      = {p : Space (n + 1) | init p ∈ ({c} : Set (Space n)) ∧
          f c < (lastCoord p : EReal) ∧ (lastCoord p : EReal) < g c} := by
    rw [hXe]
    ext p
    constructor
    · rintro ⟨h1, h2, h3⟩
      rw [mem_singleton_iff] at h1
      exact ⟨h1, by rw [h1] at h2; exact h2, by rw [h1] at h3; exact h3⟩
    · rintro ⟨h1, h2, h3⟩
      rw [mem_singleton_iff] at h1
      exact ⟨h1, by rw [h1]; exact h2, by rw [h1]; exact h3⟩
  rw [hset]
  exact subdecomp_ivl_point hXc hab g₀ hg₀

/-- **`CellRefine` by induction on the `IsCell` constructors, for cells of index at most one.**

The four constructors are handled as follows:
* `point`: a cell of index `0` in `Space 1` is a singleton;
* `interval`: the whole of `Space 1` is covered by `exists_subdecomp_one` (one-dimensional
  piecewise continuity in adapted form);
* `graph`: the index is preserved, so the step reduces to the base cell (`subdecomp_graph`);
* `ivl`: the index increases by one, so `d + 1 ≤ 1` forces the base to be a cell of index `0`,
  i.e. a point, and the cell is a vertical interval: `subdecomp_ivl_point`.

The `ivl` constructor with a base of index `≥ 1` is *not* reached here, and is the wall: see
`CellRefine` above and the discussion in `README.md`. -/
theorem subdecomp_of_index_le_one :
    ∀ (n : ℕ) (C : Set (Space n)) (d : ℕ), IsCell S n C d → d ≤ 1 →
      ∀ (g : Space n → ℝ), S.Definable (n + 1) (graphOn g) →
        ∃ D : Finset (Set (Space n)),
          (∀ C' ∈ D, ∃ e : ℕ, IsCell S n C' e ∧ C' ⊆ C) ∧
            (∀ C' ∈ D, ∀ C'' ∈ D, C' ≠ C'' → Disjoint C' C'') ∧
              (∀ p ∈ C, ∃ C' ∈ D, p ∈ C') ∧ ∀ C' ∈ D, ContinuousOn g C' := by
  intro n C d hC
  induction hC with
  | point r =>
      intro _ g hg
      have hsub : ∀ x ∈ ({x : Space 1 | x 0 = r} : Set (Space 1)),
          ∀ y ∈ ({x : Space 1 | x 0 = r} : Set (Space 1)), x = y := by
        intro x hx y hy
        funext i
        rw [Subsingleton.elim i 0]
        exact hx.trans hy.symm
      obtain ⟨D, hD, hcov, hcont⟩ := cellRefine_of_subsingleton hsub g
      refine ⟨D, ?_, ?_, hcov, hcont⟩
      · intro C' hC'
        obtain rfl := hD C' hC'
        exact ⟨0, IsCell.point r, subset_rfl⟩
      · intro C' hC' C'' hC'' hne
        rw [hD C' hC', hD C'' hC''] at hne
        exact absurd rfl hne
  | interval a b hab =>
      intro _ g hg
      exact exists_subdecomp_one (IsCell.definable S (IsCell.interval a b hab)) g hg
  | graph hX hf hgr ih =>
      intro hd g hg
      exact subdecomp_graph (IsCell.definable S hX) hf hgr (ih hd) g hg
  | ivl hX hf hg' hfd hgd hfg ih =>
      intro hd g hg
      exact subdecomp_ivl_of_index_zero hX hd hfg g hg

/-- **`CellRefine` holds for every `n ≤ 2`**: at `n = 2` every cell of index `< 2` has index at
most one. -/
theorem cellRefine_two : CellRefine S 2 := by
  intro C d hC hd
  exact subdecomp_of_index_le_one 2 C d hC (by omega)

/-- `CD_2` from the tree: the `m = 1` refined base together with `UF_1`. -/
theorem cellDecomposition_two : CellDecomposition S 2 := by
  intro A hA
  exact cellDecomposition_succ_of_uniformFiniteness_all (S := S) (m := 1)
    (refinedBase_one (S := S)) (hasUniformFiniteness_one (S := S)) hA

/-- **`PC_2` from `OC_2` alone**: every definable function on `Space 2` is continuous on the cells
of a cell partition of `Space 2`.  (`CD_2` is unconditional in the tree, and `CellRefine 2` is
unconditional by `cellRefine_two`.) -/
theorem piecewiseContinuity_two (hoc : OpenSubsetContinuityOC S 2) : PiecewiseContinuity S 2 :=
  piecewiseContinuity_of_cellRefine (S := S) (n := 2) cellDecomposition_two hoc cellRefine_two

/-! ## 11. Axiom audit -/

#print axioms CountingOMinimal.definable_continuousAt_locus
#print axioms CountingOMinimal.piecewiseContinuity_of_cellRefine
#print axioms CountingOMinimal.mem_goodLocus_iff
#print axioms CountingOMinimal.continuousAt_iff_box
#print axioms CountingOMinimal.isCell_subsingleton_of_index_zero
#print axioms CountingOMinimal.cellRefine_one
#print axioms CountingOMinimal.piecewiseContinuity_one_via_cellRefine
#print axioms CountingOMinimal.piecewiseContinuity_succ_of_cellRefine
#print axioms CountingOMinimal.cellRefine_of_subsingleton
#print axioms CountingOMinimal.exists_subdecomp_one
#print axioms CountingOMinimal.subdecomp_graph
#print axioms CountingOMinimal.subdecomp_ivl_of_index_zero
#print axioms CountingOMinimal.subdecomp_of_index_le_one
#print axioms CountingOMinimal.cellRefine_two
#print axioms CountingOMinimal.cellDecomposition_two
#print axioms CountingOMinimal.piecewiseContinuity_two

end
end CountingOMinimal
