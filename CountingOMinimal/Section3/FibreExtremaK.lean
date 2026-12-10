/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Fibre extrema over a base of any dimension

Member `m5` of swarm `smxd8mulu`, direction `d11`.

`Section3/Peak.lean` proves that the set of points of a definable `A ⊆ ℝ²` that are maximal
(resp. minimal) in their vertical fibre is definable, over the *one-dimensional* base.  This file
is the general-`K` port: the witness sets `aboveBigK`, `belowBigK`, the extremal sets
`fibMaxSetK`, `fibMinSetK`, and the passage to the extremal *function* (`exists_fibMaxK`,
`exists_fibMinK`), which is `lean-OMIN`'s `Chapter2/FiberExtrema.lean`.

Everything is stated with `vfibK`, the general-`K` vertical fibre of `Section3/LevelStep.lean`,
so no file of `Section3/` is edited and none of its names is shadowed.

No `sorry`, no `axiom`, no `native_decide`; nothing from the statement layer.
-/
import CountingOMinimal.Section3.MapCalculus
import CountingOMinimal.Section3.LevelStep

open Set Function
open scoped Topology

namespace CountingOMinimal
noncomputable section

variable (S : OMinStructure)

/-! ## 1. Reading a point of `Space (K + 1 + 1)` as `(x, t, w)` -/

/-- The index map that reads the point `(init p, (z 0))` of `Space (K + 1)` off the point
`pair p z` of `Space (K + 1 + 1)`: the first `K` coordinates of `p` and the coordinate of `z`. -/
def idxFibExt (K : ℕ) (i : Fin (K + 1)) : Fin (K + 1 + 1) :=
  if h : (i : ℕ) < K then ⟨(i : ℕ), by omega⟩ else ⟨K + 1, by omega⟩

/-- `coordMap idxFibExt` reads `(init p, z 0)` off `pair p z`. -/
theorem coordMap_idxFibExt_pair {K : ℕ} (p : Space (K + 1)) (z : Space 1) :
    coordMap (idxFibExt K) (pair p z) = snocPt (init p) (z 0) := by
  funext i
  rw [coordMap_apply]
  by_cases h : (i : ℕ) < K
  · rw [idxFibExt, dite_eq_left h, snocPt, dite_eq_left h]
    show Fin.append p z (Fin.castAdd 1 ⟨(i : ℕ), by omega⟩) = p ⟨(i : ℕ), by omega⟩
    rw [Fin.append_left]
  · rw [idxFibExt, dite_eq_right h, snocPt, dite_eq_right h]
    show Fin.append p z (Fin.natAdd (K + 1) (0 : Fin 1)) = z 0
    rw [Fin.append_right]

/-- The same, for a general point of `Space (K + 1 + 1)`. -/
theorem coordMap_idxFibExt {K : ℕ} (q : Space (K + 1 + 1)) :
    coordMap (idxFibExt K) q = snocPt (init (fst q)) ((snd q) 0) := by
  funext i
  rw [coordMap_apply]
  by_cases h : (i : ℕ) < K
  · rw [idxFibExt, dite_eq_left h, snocPt, dite_eq_left h]
    rfl
  · rw [idxFibExt, dite_eq_right h, snocPt, dite_eq_right h]
    rfl

/-! ## 2. The witness sets of non-extremality -/

/-- The triples `(x, t, w)` with `(x, w) ∈ A` and `t < w`: the witness that `t` is *not* the
greatest element of the vertical fibre of `A` over `x`.  (`Section3/Peak.lean`'s `aboveBig`,
over a base of any dimension.) -/
def aboveBigK {K : ℕ} (A : Set (Space (K + 1))) : Set (Space (K + 1 + 1)) :=
  {q | snocPt (init (fst (m := K + 1) (n := 1) q)) ((snd (m := K + 1) (n := 1) q) 0) ∈ A ∧
    lastCoord (fst (m := K + 1) (n := 1) q) < (snd (m := K + 1) (n := 1) q) 0}

/-- The triples `(x, t, w)` with `(x, w) ∈ A` and `w < t`: the witness that `t` is *not* the
least element of the vertical fibre of `A` over `x`. -/
def belowBigK {K : ℕ} (A : Set (Space (K + 1))) : Set (Space (K + 1 + 1)) :=
  {q | snocPt (init (fst (m := K + 1) (n := 1) q)) ((snd (m := K + 1) (n := 1) q) 0) ∈ A ∧
    (snd (m := K + 1) (n := 1) q) 0 < lastCoord (fst (m := K + 1) (n := 1) q)}

/-- In coordinates, `aboveBigK` is the pair of the read-off point and the comparison of the two
last coordinates. -/
theorem aboveBigK_eq {K : ℕ} (A : Set (Space (K + 1))) :
    aboveBigK A = {q : Space (K + 1 + 1) | coordMap (idxFibExt K) q ∈ A ∧
      q (Fin.castAdd 1 (Fin.last K)) < q (Fin.natAdd (K + 1) 0)} := by
  ext q
  simp only [aboveBigK, mem_ofPred_eq, coordMap_idxFibExt]
  rfl

theorem belowBigK_eq {K : ℕ} (A : Set (Space (K + 1))) :
    belowBigK A = {q : Space (K + 1 + 1) | coordMap (idxFibExt K) q ∈ A ∧
      q (Fin.natAdd (K + 1) 0) < q (Fin.castAdd 1 (Fin.last K))} := by
  ext q
  simp only [belowBigK, mem_ofPred_eq, coordMap_idxFibExt]
  rfl

theorem definable_aboveBigK {K : ℕ} {A : Set (Space (K + 1))} (hA : S.Definable (K + 1) A) :
    S.Definable (K + 1 + 1) (aboveBigK A) := by
  rw [aboveBigK_eq]
  have h1 : S.Definable (K + 1 + 1) {q : Space (K + 1 + 1) | coordMap (idxFibExt K) q ∈ A} :=
    definable_coordMap_preimage S (idxFibExt K) hA
  have h2 : S.Definable (K + 1 + 1) {q : Space (K + 1 + 1) |
      q (Fin.castAdd 1 (Fin.last K)) < q (Fin.natAdd (K + 1) 0)} :=
    def_coord_lt S (Fin.castAdd 1 (Fin.last K)) (Fin.natAdd (K + 1) 0)
  exact lemma_3_1_i_proof S h1 h2

theorem definable_belowBigK {K : ℕ} {A : Set (Space (K + 1))} (hA : S.Definable (K + 1) A) :
    S.Definable (K + 1 + 1) (belowBigK A) := by
  rw [belowBigK_eq]
  have h1 : S.Definable (K + 1 + 1) {q : Space (K + 1 + 1) | coordMap (idxFibExt K) q ∈ A} :=
    definable_coordMap_preimage S (idxFibExt K) hA
  have h2 : S.Definable (K + 1 + 1) {q : Space (K + 1 + 1) |
      q (Fin.natAdd (K + 1) 0) < q (Fin.castAdd 1 (Fin.last K))} :=
    def_coord_lt S (Fin.natAdd (K + 1) 0) (Fin.castAdd 1 (Fin.last K))
  exact lemma_3_1_i_proof S h1 h2

/-! ## 3. The fibre-wise maximum and minimum -/

/-- The points of `A` that are greatest in their vertical fibre
(`Section3/Peak.lean`'s `fibMaxSetFE`). -/
def fibMaxSetK {K : ℕ} (A : Set (Space (K + 1))) : Set (Space (K + 1)) :=
  A ∩ {p : Space (K + 1) | ∀ z : Space 1, pair p z ∉ aboveBigK A}

/-- The points of `A` that are least in their vertical fibre
(`Section3/Peak.lean`'s `fibMinSetFE`). -/
def fibMinSetK {K : ℕ} (A : Set (Space (K + 1))) : Set (Space (K + 1)) :=
  A ∩ {p : Space (K + 1) | ∀ z : Space 1, pair p z ∉ belowBigK A}

theorem aboveBigK_pair_iff {K : ℕ} {A : Set (Space (K + 1))} {x : Space K} {t : ℝ}
    {z : Space 1} :
    pair (snocPt x t) z ∈ aboveBigK A ↔ (snocPt x (z 0) ∈ A ∧ t < z 0) := by
  rw [aboveBigK_eq, mem_ofPred_eq, coordMap_idxFibExt_pair, init_snocPt]
  have h1 : (pair (snocPt x t) z) (Fin.castAdd 1 (Fin.last K)) = t := by
    show Fin.append (snocPt x t) z (Fin.castAdd 1 (Fin.last K)) = t
    rw [Fin.append_left]
    simpa only [lastCoord] using lastCoord_snocPt (x := x) (t := t)
  have h2 : (pair (snocPt x t) z) (Fin.natAdd (K + 1) (0 : Fin 1)) = z 0 := by
    show Fin.append (snocPt x t) z (Fin.natAdd (K + 1) (0 : Fin 1)) = z 0
    rw [Fin.append_right]
  rw [h1, h2]

theorem belowBigK_pair_iff {K : ℕ} {A : Set (Space (K + 1))} {x : Space K} {t : ℝ}
    {z : Space 1} :
    pair (snocPt x t) z ∈ belowBigK A ↔ (snocPt x (z 0) ∈ A ∧ z 0 < t) := by
  rw [belowBigK_eq, mem_ofPred_eq, coordMap_idxFibExt_pair, init_snocPt]
  have h1 : (pair (snocPt x t) z) (Fin.castAdd 1 (Fin.last K)) = t := by
    show Fin.append (snocPt x t) z (Fin.castAdd 1 (Fin.last K)) = t
    rw [Fin.append_left]
    simpa only [lastCoord] using lastCoord_snocPt (x := x) (t := t)
  have h2 : (pair (snocPt x t) z) (Fin.natAdd (K + 1) (0 : Fin 1)) = z 0 := by
    show Fin.append (snocPt x t) z (Fin.natAdd (K + 1) (0 : Fin 1)) = z 0
    rw [Fin.append_right]
  rw [h1, h2]

/-- **Membership in `fibMaxSetK`, read in fibre coordinates.** -/
theorem mem_fibMaxSetK {K : ℕ} {A : Set (Space (K + 1))} {x : Space K} {t : ℝ} :
    snocPt x t ∈ fibMaxSetK A ↔ (snocPt x t ∈ A ∧ ∀ w, snocPt x w ∈ A → w ≤ t) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun w hw => ?_⟩
    by_contra hlt
    exact h2 (fun _ : Fin 1 => w) ((aboveBigK_pair_iff).mpr ⟨hw, not_le.mp hlt⟩)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun z hz => ?_⟩
    obtain ⟨hzw, hlt⟩ := (aboveBigK_pair_iff).mp hz
    exact absurd hlt (not_lt.mpr (h2 _ hzw))

/-- **Membership in `fibMinSetK`, read in fibre coordinates.** -/
theorem mem_fibMinSetK {K : ℕ} {A : Set (Space (K + 1))} {x : Space K} {t : ℝ} :
    snocPt x t ∈ fibMinSetK A ↔ (snocPt x t ∈ A ∧ ∀ w, snocPt x w ∈ A → t ≤ w) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun w hw => ?_⟩
    by_contra hlt
    exact h2 (fun _ : Fin 1 => w) ((belowBigK_pair_iff).mpr ⟨hw, not_le.mp hlt⟩)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun z hz => ?_⟩
    obtain ⟨hzw, hlt⟩ := (belowBigK_pair_iff).mp hz
    exact absurd hlt (not_lt.mpr (h2 _ hzw))

/-- The same membership, in the vocabulary of the fibre `vfibK`. -/
theorem mem_fibMaxSetK' {K : ℕ} {A : Set (Space (K + 1))} {x : Space K} {t : ℝ} :
    snocPt x t ∈ fibMaxSetK A ↔ (t ∈ vfibK A x ∧ ∀ w ∈ vfibK A x, w ≤ t) := by
  rw [mem_fibMaxSetK]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨mem_vfibK.mpr h1, fun w hw => h2 w (mem_vfibK.mp hw)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨mem_vfibK.mp h1, fun w hw => h2 w (mem_vfibK.mpr hw)⟩

/-- The same membership, in the vocabulary of the fibre `vfibK`. -/
theorem mem_fibMinSetK' {K : ℕ} {A : Set (Space (K + 1))} {x : Space K} {t : ℝ} :
    snocPt x t ∈ fibMinSetK A ↔ (t ∈ vfibK A x ∧ ∀ w ∈ vfibK A x, t ≤ w) := by
  rw [mem_fibMinSetK]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨mem_vfibK.mpr h1, fun w hw => h2 w (mem_vfibK.mp hw)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨mem_vfibK.mp h1, fun w hw => h2 w (mem_vfibK.mpr hw)⟩

/-- **The fibre-wise maximum of a definable family is definable.**  This is the set form of
`lean-OMIN`'s `definableFiberMax`. -/
theorem definable_fibMaxSetK {K : ℕ} {A : Set (Space (K + 1))} (hA : S.Definable (K + 1) A) :
    S.Definable (K + 1) (fibMaxSetK A) :=
  lemma_3_1_i_proof S hA
    (definable_forallBlock S 1 (S.definable_compl (K + 1 + 1) (definable_aboveBigK S hA)))

/-- **The fibre-wise minimum of a definable family is definable.**  This is the set form of
`lean-OMIN`'s `definableFiberMin`. -/
theorem definable_fibMinSetK {K : ℕ} {A : Set (Space (K + 1))} (hA : S.Definable (K + 1) A) :
    S.Definable (K + 1) (fibMinSetK A) :=
  lemma_3_1_i_proof S hA
    (definable_forallBlock S 1 (S.definable_compl (K + 1 + 1) (definable_belowBigK S hA)))

/-- The base points over which the vertical fibre of `A` is nonempty. -/
def fibProjK {K : ℕ} (A : Set (Space (K + 1))) : Set (Space K) :=
  {x | (vfibK A x).Nonempty}

theorem definable_fibProjK {K : ℕ} {A : Set (Space (K + 1))} (hA : S.Definable (K + 1) A) :
    S.Definable K (fibProjK A) := by
  have h := definable_projLast S 1 hA
  have hset : {x : Space K | ∃ z : Space 1, pair x z ∈ A} = fibProjK A := by
    ext x
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨z 0, ?_⟩
      show snocPt x (z 0) ∈ A
      simpa only [pair_eq_snocPt] using hz
    · rintro ⟨t, ht⟩
      refine ⟨fun _ : Fin 1 => t, ?_⟩
      rw [pair_eq_snocPt]
      exact ht
  rwa [hset] at h

/-! ## 4. The extremal function -/

/-- The fibre maximum, as a function: the greatest point of the vertical fibre when such exists
(which, for a finite fibre, is exactly when the fibre is nonempty), and `0` otherwise. -/
def fibMaxFunK {K : ℕ} (A : Set (Space (K + 1))) (x : Space K) : ℝ := by
  classical
  exact if h : ∃ t : ℝ, snocPt x t ∈ fibMaxSetK A then Classical.choose h else 0

/-- The fibre minimum, as a function. -/
def fibMinFunK {K : ℕ} (A : Set (Space (K + 1))) (x : Space K) : ℝ := by
  classical
  exact if h : ∃ t : ℝ, snocPt x t ∈ fibMinSetK A then Classical.choose h else 0

theorem fibMaxFunK_mem {K : ℕ} {A : Set (Space (K + 1))} {x : Space K}
    (hx : ∃ t : ℝ, snocPt x t ∈ fibMaxSetK A) :
    snocPt x (fibMaxFunK A x) ∈ fibMaxSetK A := by
  rw [fibMaxFunK, dite_eq_left hx]
  exact Classical.choose_spec hx

theorem fibMinFunK_mem {K : ℕ} {A : Set (Space (K + 1))} {x : Space K}
    (hx : ∃ t : ℝ, snocPt x t ∈ fibMinSetK A) :
    snocPt x (fibMinFunK A x) ∈ fibMinSetK A := by
  rw [fibMinFunK, dite_eq_left hx]
  exact Classical.choose_spec hx

/-- The fibre-extremal set determines the height. -/
theorem fibMaxSetK_unique {K : ℕ} {A : Set (Space (K + 1))} {x : Space K} {t₁ t₂ : ℝ}
    (h₁ : snocPt x t₁ ∈ fibMaxSetK A) (h₂ : snocPt x t₂ ∈ fibMaxSetK A) : t₁ = t₂ := by
  have h1 := (mem_fibMaxSetK').mp h₁
  have h2 := (mem_fibMaxSetK').mp h₂
  exact le_antisymm (h2.2 t₁ h1.1) (h1.2 t₂ h2.1)

theorem fibMinSetK_unique {K : ℕ} {A : Set (Space (K + 1))} {x : Space K} {t₁ t₂ : ℝ}
    (h₁ : snocPt x t₁ ∈ fibMinSetK A) (h₂ : snocPt x t₂ ∈ fibMinSetK A) : t₁ = t₂ := by
  have h1 := (mem_fibMinSetK').mp h₁
  have h2 := (mem_fibMinSetK').mp h₂
  exact le_antisymm (h1.2 t₂ h2.1) (h2.2 t₁ h1.1)

/-- **A finite nonempty fibre has a greatest element.** -/
theorem exists_fibMaxK {K : ℕ} {A : Set (Space (K + 1))}
    (hfin : ∀ x : Space K, (vfibK A x).Finite) {x : Space K} (hx : x ∈ fibProjK A) :
    ∃ t : ℝ, snocPt x t ∈ fibMaxSetK A := by
  obtain ⟨t₀, ht₀⟩ := hx
  refine ⟨((hfin x).toFinset).max' ((hfin x).toFinset_nonempty.mpr ⟨t₀, ht₀⟩), ?_⟩
  refine (mem_fibMaxSetK).mpr ⟨?_, ?_⟩
  · have h := Finset.max'_mem ((hfin x).toFinset) ((hfin x).toFinset_nonempty.mpr ⟨t₀, ht₀⟩)
    rwa [Set.Finite.mem_toFinset] at h
  · intro w hw
    exact Finset.le_max' _ w (by rwa [Set.Finite.mem_toFinset])

/-- **A finite nonempty fibre has a least element.** -/
theorem exists_fibMinK {K : ℕ} {A : Set (Space (K + 1))}
    (hfin : ∀ x : Space K, (vfibK A x).Finite) {x : Space K} (hx : x ∈ fibProjK A) :
    ∃ t : ℝ, snocPt x t ∈ fibMinSetK A := by
  obtain ⟨t₀, ht₀⟩ := hx
  refine ⟨((hfin x).toFinset).min' ((hfin x).toFinset_nonempty.mpr ⟨t₀, ht₀⟩), ?_⟩
  refine (mem_fibMinSetK).mpr ⟨?_, ?_⟩
  · have h := Finset.min'_mem ((hfin x).toFinset) ((hfin x).toFinset_nonempty.mpr ⟨t₀, ht₀⟩)
    rwa [Set.Finite.mem_toFinset] at h
  · intro w hw
    exact Finset.min'_le _ w (by rwa [Set.Finite.mem_toFinset])

/-- **The fibre maximum is a greatest element** (lean-OMIN's `definableFiberMax`, value form). -/
theorem fibMaxFunK_isGreatest {K : ℕ} {A : Set (Space (K + 1))}
    (hfin : ∀ x : Space K, (vfibK A x).Finite) {x : Space K} (hx : x ∈ fibProjK A) :
    IsGreatest (vfibK A x) (fibMaxFunK A x) :=
  (mem_fibMaxSetK').mp (fibMaxFunK_mem (exists_fibMaxK hfin hx))

/-- **The fibre minimum is a least element** (lean-OMIN's `definableFiberMin`, value form). -/
theorem fibMinFunK_isLeast {K : ℕ} {A : Set (Space (K + 1))}
    (hfin : ∀ x : Space K, (vfibK A x).Finite) {x : Space K} (hx : x ∈ fibProjK A) :
    IsLeast (vfibK A x) (fibMinFunK A x) :=
  (mem_fibMinSetK').mp (fibMinFunK_mem (exists_fibMinK hfin hx))

/-- **The graph of the fibre maximum is the fibre-extremal set**, so the graph is definable. -/
theorem graph_fibMaxFunK {K : ℕ} {A : Set (Space (K + 1))}
    (hfin : ∀ x : Space K, (vfibK A x).Finite) :
    {q : Space (K + 1) | init q ∈ fibProjK A ∧ fibMaxFunK A (init q) = lastCoord q}
      = fibMaxSetK A := by
  ext q
  constructor
  · rintro ⟨hx, hval⟩
    have hmem := fibMaxFunK_mem (exists_fibMaxK hfin hx)
    rw [hval] at hmem
    rwa [snocPt_init_last] at hmem
  · intro hq
    have hx : init q ∈ fibProjK A := ⟨lastCoord q, by
      show snocPt (init q) (lastCoord q) ∈ A
      rw [snocPt_init_last]
      exact hq.1⟩
    refine ⟨hx, ?_⟩
    have hq' : snocPt (init q) (lastCoord q) ∈ fibMaxSetK A := by
      rwa [snocPt_init_last]
    exact fibMaxSetK_unique (fibMaxFunK_mem (exists_fibMaxK hfin hx)) hq'

/-- **The graph of the fibre minimum is the fibre-extremal set**. -/
theorem graph_fibMinFunK {K : ℕ} {A : Set (Space (K + 1))}
    (hfin : ∀ x : Space K, (vfibK A x).Finite) :
    {q : Space (K + 1) | init q ∈ fibProjK A ∧ fibMinFunK A (init q) = lastCoord q}
      = fibMinSetK A := by
  ext q
  constructor
  · rintro ⟨hx, hval⟩
    have hmem := fibMinFunK_mem (exists_fibMinK hfin hx)
    rw [hval] at hmem
    rwa [snocPt_init_last] at hmem
  · intro hq
    have hx : init q ∈ fibProjK A := ⟨lastCoord q, by
      show snocPt (init q) (lastCoord q) ∈ A
      rw [snocPt_init_last]
      exact hq.1⟩
    refine ⟨hx, ?_⟩
    have hq' : snocPt (init q) (lastCoord q) ∈ fibMinSetK A := by
      rwa [snocPt_init_last]
    exact fibMinSetK_unique (fibMinFunK_mem (exists_fibMinK hfin hx)) hq'

/-! ## 5. Graphs of a real-valued function over a base set -/

/-- The graph of `f` over the base set `B`, as a subset of `Space (K + 1)`. -/
def graphOnB {K : ℕ} (B : Set (Space K)) (f : Space K → ℝ) : Set (Space (K + 1)) :=
  {p | init p ∈ B ∧ lastCoord p = f (init p)}

/-- The cylinder `B × ℝ`. -/
theorem definable_cylSet {K : ℕ} {B : Set (Space K)} (hB : S.Definable K B) :
    S.Definable (K + 1) {p : Space (K + 1) | init p ∈ B} :=
  S.definable_cons K hB

theorem snocPt_sm_zero (a t : ℝ) : (snocPt (fun _ : Fin 1 => a) t) 0 = a := by
  rw [snocPt, dite_eq_left (by omega : ((0 : Fin 2) : ℕ) < 1)]

theorem snocPt_sm_one (a t : ℝ) : (snocPt (fun _ : Fin 1 => a) t) 1 = t := by
  rw [snocPt, dite_eq_right (by omega : ¬ (((1 : Fin 2) : ℕ) < 1))]

/-! ## 6. The band below and above a definable height -/

/-- **The band `height < β x` is definable** for a definable height function `β`. -/
theorem definable_bandBelow {K : ℕ} {β : Space K → ℝ}
    (hβ : S.Definable (K + 1) {p : Space (K + 1) | lastCoord p = β (init p)}) :
    S.Definable (K + 1) {p : Space (K + 1) | lastCoord p < β (init p)} := by
  have hφ : S.Definable (K + 1) (graphOf (fun x : Space K => (fun _ : Fin 1 => β x))) := by
    rw [graphOf_space_one_eq]
    exact hβ
  have hG : S.Definable 2 {q : Space 2 | q 1 < q 0} := def_coord_lt S (1 : Fin 2) (0 : Fin 2)
  have h := definable_substitution (S := S) (d := K) (n := 1) hG hφ
  convert h using 2
  ext p
  simp only [Set.mem_ofPred_eq, snocPt_sm_zero, snocPt_sm_one]
  rfl

/-- **The band `β x < height` is definable** for a definable height function `β`. -/
theorem definable_bandAbove {K : ℕ} {β : Space K → ℝ}
    (hβ : S.Definable (K + 1) {p : Space (K + 1) | lastCoord p = β (init p)}) :
    S.Definable (K + 1) {p : Space (K + 1) | β (init p) < lastCoord p} := by
  have hφ : S.Definable (K + 1) (graphOf (fun x : Space K => (fun _ : Fin 1 => β x))) := by
    rw [graphOf_space_one_eq]
    exact hβ
  have hG : S.Definable 2 {q : Space 2 | q 0 < q 1} := def_coord_lt S (0 : Fin 2) (1 : Fin 2)
  have h := definable_substitution (S := S) (d := K) (n := 1) hG hφ
  convert h using 2
  ext p
  simp only [Set.mem_ofPred_eq, snocPt_sm_zero, snocPt_sm_one]
  rfl

/-- The graph of `x ↦ β x - 1` is definable over `B`. -/
theorem definable_graph_sub_one {K : ℕ} {β : Space K → ℝ}
    (hβ : S.Definable (K + 1) {p : Space (K + 1) | lastCoord p = β (init p)}) :
    S.Definable (K + 1) {p : Space (K + 1) | lastCoord p = β (init p) - 1} := by
  have hφ : S.Definable (K + 1) (graphOf (fun x : Space K => (fun _ : Fin 1 => β x))) := by
    rw [graphOf_space_one_eq]
    exact hβ
  have hG : S.Definable 2 {q : Space 2 | q 1 = q 0 - 1} := by
    have h := S.semialgebraic 2 (IsSemialgebraic.zero
      (MvPolynomial.X 1 - MvPolynomial.X 0 + MvPolynomial.C 1 : MvPolynomial (Fin 2) ℝ))
    convert h using 2
    ext q
    simp only [MvPolynomial.eval_add, MvPolynomial.eval_sub, MvPolynomial.eval_X,
      MvPolynomial.eval_C]
    constructor <;> intro hq <;> linarith
  have h := definable_substitution (S := S) (d := K) (n := 1) hG hφ
  convert h using 2
  ext p
  simp only [Set.mem_ofPred_eq, snocPt_sm_zero, snocPt_sm_one]
  rfl

/-- The graph of `x ↦ β x + 1` is definable. -/
theorem definable_graph_add_one {K : ℕ} {β : Space K → ℝ}
    (hβ : S.Definable (K + 1) {p : Space (K + 1) | lastCoord p = β (init p)}) :
    S.Definable (K + 1) {p : Space (K + 1) | lastCoord p = β (init p) + 1} := by
  have hφ : S.Definable (K + 1) (graphOf (fun x : Space K => (fun _ : Fin 1 => β x))) := by
    rw [graphOf_space_one_eq]
    exact hβ
  have hG : S.Definable 2 {q : Space 2 | q 1 = q 0 + 1} := by
    have h := S.semialgebraic 2 (IsSemialgebraic.zero
      (MvPolynomial.X 1 - MvPolynomial.X 0 - MvPolynomial.C 1 : MvPolynomial (Fin 2) ℝ))
    convert h using 2
    ext q
    simp only [MvPolynomial.eval_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
    constructor <;> intro hq <;> linarith
  have h := definable_substitution (S := S) (d := K) (n := 1) hG hφ
  convert h using 2
  ext p
  simp only [Set.mem_ofPred_eq, snocPt_sm_zero, snocPt_sm_one]
  rfl

/-! ## 7. The fibre neighbours of a definable height -/

/-- The real-valued piecewise function `x ↦ if x ∈ D then f x else g x`. -/
def piecewiseFun {K : ℕ} (D : Set (Space K)) (f g : Space K → ℝ) : Space K → ℝ := by
  classical
  exact fun x => if x ∈ D then f x else g x

theorem piecewiseFun_of_mem {K : ℕ} {D : Set (Space K)} {f g : Space K → ℝ} {x : Space K}
    (h : x ∈ D) : piecewiseFun D f g x = f x := by
  classical
  have h' : piecewiseFun D f g x = (if x ∈ D then f x else g x) := rfl
  rw [h', ite_eq_left h]

theorem piecewiseFun_of_not_mem {K : ℕ} {D : Set (Space K)} {f g : Space K → ℝ} {x : Space K}
    (h : x ∉ D) : piecewiseFun D f g x = g x := by
  classical
  have h' : piecewiseFun D f g x = (if x ∈ D then f x else g x) := rfl
  rw [h', ite_eq_right h]

/-- **The fibre neighbours of a definable height** (`lean-OMIN`'s `definableFiberNeighbors`,
`Chapter2/FiberNeighbors.lean`), over a base of any dimension.

Given a definable `A ⊆ ℝ^{K+1}` with finite vertical fibres, a definable base set `B` and a
definable height function `β` on `B`, there are definable functions `lo`, `hi` on `B` with
`lo x < β x < hi x` and with every fibre point other than `β x` below `lo x` or above `hi x`.

The two functions are the greatest fibre point below `β` (`fibMaxFunK` of the band below `β`)
and the least fibre point above `β`; on the sets where those fibre points do not exist the
values `β x - 1` and `β x + 1` are used, exactly as in the reference. -/
theorem definableFiberNeighborsK {K : ℕ} {A : Set (Space (K + 1))} {B : Set (Space K)}
    {β : Space K → ℝ} (hA : S.Definable (K + 1) A) (hB : S.Definable K B)
    (hβ : S.Definable (K + 1) {p : Space (K + 1) | lastCoord p = β (init p)})
    (hfin : ∀ x : Space K, (vfibK A x).Finite) :
    ∃ lo hi : Space K → ℝ,
      S.Definable (K + 1) (graphOnB B lo) ∧ S.Definable (K + 1) (graphOnB B hi) ∧
      ∀ x ∈ B, lo x < β x ∧ β x < hi x ∧
        ∀ t, snocPt x t ∈ A → t ≠ β x → t ≤ lo x ∨ hi x ≤ t := by
  classical
  -- the two bands and the two sub-families
  have hbandLo : S.Definable (K + 1)
      {p : Space (K + 1) | init p ∈ B ∧ lastCoord p < β (init p)} :=
    lemma_3_1_i_proof S (definable_cylSet S hB) (definable_bandBelow S hβ)
  have hbandHi : S.Definable (K + 1)
      {p : Space (K + 1) | init p ∈ B ∧ β (init p) < lastCoord p} :=
    lemma_3_1_i_proof S (definable_cylSet S hB) (definable_bandAbove S hβ)
  set Lb : Set (Space (K + 1)) :=
    A ∩ {p : Space (K + 1) | init p ∈ B ∧ lastCoord p < β (init p)} with hLb
  set Lh : Set (Space (K + 1)) :=
    A ∩ {p : Space (K + 1) | init p ∈ B ∧ β (init p) < lastCoord p} with hLh
  have hLbdef : S.Definable (K + 1) Lb := lemma_3_1_i_proof S hA hbandLo
  have hLhdef : S.Definable (K + 1) Lh := lemma_3_1_i_proof S hA hbandHi
  set DL : Set (Space K) := fibProjK Lb with hDL
  set DR : Set (Space K) := fibProjK Lh with hDR
  have hDLdef : S.Definable K DL := definable_fibProjK S hLbdef
  have hDRdef : S.Definable K DR := definable_fibProjK S hLhdef
  -- membership
  have hmemLb : ∀ (x : Space K) (t : ℝ), snocPt x t ∈ Lb ↔ (snocPt x t ∈ A ∧ x ∈ B ∧ t < β x) := by
    intro x t
    simp only [hLb, mem_inter_iff, mem_ofPred_eq, init_snocPt, lastCoord_snocPt]
  have hmemLh : ∀ (x : Space K) (t : ℝ), snocPt x t ∈ Lh ↔ (snocPt x t ∈ A ∧ x ∈ B ∧ β x < t) := by
    intro x t
    simp only [hLh, mem_inter_iff, mem_ofPred_eq, init_snocPt, lastCoord_snocPt]
  have hDLsub : DL ⊆ B := by
    rintro x ⟨t, ht⟩
    exact ((hmemLb x t).mp ht).2.1
  have hDRsub : DR ⊆ B := by
    rintro x ⟨t, ht⟩
    exact ((hmemLh x t).mp ht).2.1
  -- finite fibres of the two sub-families
  have hfinLb : ∀ x : Space K, (vfibK Lb x).Finite := fun x =>
    (hfin x).subset (fun t ht => ((hmemLb x t).mp (mem_vfibK.mp ht)).1)
  have hfinLh : ∀ x : Space K, (vfibK Lh x).Finite := fun x =>
    (hfin x).subset (fun t ht => ((hmemLh x t).mp (mem_vfibK.mp ht)).1)
  -- the extremal sets are the graphs of the extremal functions
  have hGM : ∀ (x : Space K) (t : ℝ),
      snocPt x t ∈ fibMaxSetK Lb ↔ (x ∈ DL ∧ fibMaxFunK Lb x = t) := by
    intro x t
    have h := graph_fibMaxFunK (A := Lb) hfinLb
    rw [← h]
    simp only [mem_ofPred_eq, init_snocPt, lastCoord_snocPt, hDL]
  have hGm : ∀ (x : Space K) (t : ℝ),
      snocPt x t ∈ fibMinSetK Lh ↔ (x ∈ DR ∧ fibMinFunK Lh x = t) := by
    intro x t
    have h := graph_fibMinFunK (A := Lh) hfinLh
    rw [← h]
    simp only [mem_ofPred_eq, init_snocPt, lastCoord_snocPt, hDR]
  -- the two neighbours
  set lo : Space K → ℝ := piecewiseFun DL (fibMaxFunK Lb) (fun x => β x - 1) with hlo
  set hi : Space K → ℝ := piecewiseFun DR (fibMinFunK Lh) (fun x => β x + 1) with hhi
  have hlo_mem : ∀ x ∈ DL, lo x = fibMaxFunK Lb x := fun x hx =>
    piecewiseFun_of_mem (f := fibMaxFunK Lb) (g := fun x => β x - 1) hx
  have hlo_not : ∀ x ∉ DL, lo x = β x - 1 := fun x hx =>
    piecewiseFun_of_not_mem (f := fibMaxFunK Lb) (g := fun x => β x - 1) hx
  have hhi_mem : ∀ x ∈ DR, hi x = fibMinFunK Lh x := fun x hx =>
    piecewiseFun_of_mem (f := fibMinFunK Lh) (g := fun x => β x + 1) hx
  have hhi_not : ∀ x ∉ DR, hi x = β x + 1 := fun x hx =>
    piecewiseFun_of_not_mem (f := fibMinFunK Lh) (g := fun x => β x + 1) hx
  -- definability of the two graphs
  have hnotDL : S.Definable (K + 1) {p : Space (K + 1) | init p ∉ DL} :=
    S.definable_compl (K + 1) (definable_cylSet S hDLdef)
  have hnotDR : S.Definable (K + 1) {p : Space (K + 1) | init p ∉ DR} :=
    S.definable_compl (K + 1) (definable_cylSet S hDRdef)
  have hshiftLo : S.Definable (K + 1)
      {p : Space (K + 1) | init p ∈ B ∧ init p ∉ DL ∧ lastCoord p = β (init p) - 1} := by
    exact lemma_3_1_i_proof S (definable_cylSet S hB)
      (lemma_3_1_i_proof S hnotDL (definable_graph_sub_one S hβ))
  have hshiftHi : S.Definable (K + 1)
      {p : Space (K + 1) | init p ∈ B ∧ init p ∉ DR ∧ lastCoord p = β (init p) + 1} := by
    exact lemma_3_1_i_proof S (definable_cylSet S hB)
      (lemma_3_1_i_proof S hnotDR (definable_graph_add_one S hβ))
  have hgraphLo : S.Definable (K + 1) (graphOnB B lo) := by
    have hset : graphOnB B lo = fibMaxSetK Lb ∪
        {p : Space (K + 1) | init p ∈ B ∧ init p ∉ DL ∧ lastCoord p = β (init p) - 1} := by
      ext p
      set x := init p with hxdef
      set t := lastCoord p with htdef
      have hp : p = snocPt x t := by rw [hxdef, htdef]; exact (snocPt_init_last p).symm
      rw [hp]
      have hL : (snocPt x t ∈ graphOnB B lo) ↔ (x ∈ B ∧ t = lo x) := by
        simp only [graphOnB, mem_ofPred_eq, init_snocPt, lastCoord_snocPt]
      have hR : (snocPt x t ∈ fibMaxSetK Lb ∪
          {p : Space (K + 1) | init p ∈ B ∧ init p ∉ DL ∧ lastCoord p = β (init p) - 1})
          ↔ (snocPt x t ∈ fibMaxSetK Lb ∨ (x ∈ B ∧ x ∉ DL ∧ t = β x - 1)) := by
        simp only [mem_union, mem_ofPred_eq, init_snocPt, lastCoord_snocPt]
      rw [hL, hR]
      by_cases hx : x ∈ DL
      · have hval : lo x = fibMaxFunK Lb x := hlo_mem x hx
        rw [hval]
        constructor
        · rintro ⟨-, ht⟩
          exact Or.inl ((hGM x t).mpr ⟨hx, ht.symm⟩)
        · rintro (h | ⟨-, hnot, -⟩)
          · exact ⟨hDLsub hx, ((hGM x t).mp h).2.symm⟩
          · exact absurd hx hnot
      · have hval : lo x = β x - 1 := hlo_not x hx
        rw [hval]
        constructor
        · rintro ⟨hb, ht⟩
          exact Or.inr ⟨hb, hx, ht⟩
        · rintro (h | ⟨hb, -, ht⟩)
          · exact absurd ((hGM x t).mp h).1 hx
          · exact ⟨hb, ht⟩
    rw [hset]
    exact S.definable_union (K + 1) (definable_fibMaxSetK S hLbdef) hshiftLo
  have hgraphHi : S.Definable (K + 1) (graphOnB B hi) := by
    have hset : graphOnB B hi = fibMinSetK Lh ∪
        {p : Space (K + 1) | init p ∈ B ∧ init p ∉ DR ∧ lastCoord p = β (init p) + 1} := by
      ext p
      set x := init p with hxdef
      set t := lastCoord p with htdef
      have hp : p = snocPt x t := by rw [hxdef, htdef]; exact (snocPt_init_last p).symm
      rw [hp]
      have hL : (snocPt x t ∈ graphOnB B hi) ↔ (x ∈ B ∧ t = hi x) := by
        simp only [graphOnB, mem_ofPred_eq, init_snocPt, lastCoord_snocPt]
      have hR : (snocPt x t ∈ fibMinSetK Lh ∪
          {p : Space (K + 1) | init p ∈ B ∧ init p ∉ DR ∧ lastCoord p = β (init p) + 1})
          ↔ (snocPt x t ∈ fibMinSetK Lh ∨ (x ∈ B ∧ x ∉ DR ∧ t = β x + 1)) := by
        simp only [mem_union, mem_ofPred_eq, init_snocPt, lastCoord_snocPt]
      rw [hL, hR]
      by_cases hx : x ∈ DR
      · have hval : hi x = fibMinFunK Lh x := hhi_mem x hx
        rw [hval]
        constructor
        · rintro ⟨-, ht⟩
          exact Or.inl ((hGm x t).mpr ⟨hx, ht.symm⟩)
        · rintro (h | ⟨-, hnot, -⟩)
          · exact ⟨hDRsub hx, ((hGm x t).mp h).2.symm⟩
          · exact absurd hx hnot
      · have hval : hi x = β x + 1 := hhi_not x hx
        rw [hval]
        constructor
        · rintro ⟨hb, ht⟩
          exact Or.inr ⟨hb, hx, ht⟩
        · rintro (h | ⟨hb, -, ht⟩)
          · exact absurd ((hGm x t).mp h).1 hx
          · exact ⟨hb, ht⟩
    rw [hset]
    exact S.definable_union (K + 1) (definable_fibMinSetK S hLhdef) hshiftHi
  refine ⟨lo, hi, hgraphLo, hgraphHi, ?_⟩
  intro x hx
  have hloLt : lo x < β x := by
    by_cases hxD : x ∈ DL
    · have hm := (mem_fibMaxSetK').mp (fibMaxFunK_mem (exists_fibMaxK hfinLb hxD))
      have hmem : snocPt x (fibMaxFunK Lb x) ∈ Lb := mem_vfibK.mp hm.1
      have := ((hmemLb x (fibMaxFunK Lb x)).mp hmem).2.2
      rwa [hlo_mem x hxD]
    · rw [hlo_not x hxD]; linarith
  have hhiGt : β x < hi x := by
    by_cases hxD : x ∈ DR
    · have hm := (mem_fibMinSetK').mp (fibMinFunK_mem (exists_fibMinK hfinLh hxD))
      have hmem : snocPt x (fibMinFunK Lh x) ∈ Lh := mem_vfibK.mp hm.1
      have := ((hmemLh x (fibMinFunK Lh x)).mp hmem).2.2
      rwa [hhi_mem x hxD]
    · rw [hhi_not x hxD]; linarith
  refine ⟨hloLt, hhiGt, ?_⟩
  intro t ht hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left
    have hxL : x ∈ DL := ⟨t, (hmemLb x t).mpr ⟨ht, hx, hlt⟩⟩
    have hm := (mem_fibMaxSetK').mp (fibMaxFunK_mem (exists_fibMaxK hfinLb hxL))
    have hle : t ≤ fibMaxFunK Lb x := hm.2 t (mem_vfibK.mpr ((hmemLb x t).mpr ⟨ht, hx, hlt⟩))
    rwa [hlo_mem x hxL]
  · right
    have hxR : x ∈ DR := ⟨t, (hmemLh x t).mpr ⟨ht, hx, hgt⟩⟩
    have hm := (mem_fibMinSetK').mp (fibMinFunK_mem (exists_fibMinK hfinLh hxR))
    have hle : fibMinFunK Lh x ≤ t := hm.2 t (mem_vfibK.mpr ((hmemLh x t).mpr ⟨ht, hx, hgt⟩))
    rwa [hhi_mem x hxR]

/-! ## 9. Indicators, piecewise functions, and the `0/1` constancy step -/

/-- The `0/1` indicator of a set. -/
def indicatorFun {K : ℕ} (D : Set (Space K)) : Space K → ℝ := by
  classical
  exact fun x => if x ∈ D then 1 else 0

theorem indicatorFun_of_mem {K : ℕ} {D : Set (Space K)} {x : Space K} (h : x ∈ D) :
    indicatorFun D x = 1 := by
  classical
  have h' : indicatorFun D x = (if x ∈ D then 1 else 0) := rfl
  rw [h', ite_eq_left h]

theorem indicatorFun_of_not_mem {K : ℕ} {D : Set (Space K)} {x : Space K} (h : x ∉ D) :
    indicatorFun D x = 0 := by
  classical
  have h' : indicatorFun D x = (if x ∈ D then 1 else 0) := rfl
  rw [h', ite_eq_right h]

/-- The constant horizontal slice `lastCoord = c` is definable. -/
theorem definable_lastCoord_eqFE {K : ℕ} (c : ℝ) :
    S.Definable (K + 1) {p : Space (K + 1) | lastCoord p = c} := by
  have h1 : S.Definable (K + 1) {p : Space (K + 1) | ¬ (p (Fin.last K) < c)} :=
    S.definable_compl (K + 1) (def_coord_lt_const S (Fin.last K) c)
  have h2 : S.Definable (K + 1) {p : Space (K + 1) | ¬ (c < p (Fin.last K))} :=
    S.definable_compl (K + 1) (def_coord_const_lt S c (Fin.last K))
  have h := lemma_3_1_i_proof S h1 h2
  have hset : ({p : Space (K + 1) | ¬ (p (Fin.last K) < c)} ∩
      {p : Space (K + 1) | ¬ (c < p (Fin.last K))}) = {p : Space (K + 1) | lastCoord p = c} := by
    ext p
    simp only [mem_inter_iff, mem_ofPred_eq, not_lt, lastCoord]
    constructor
    · rintro ⟨h1, h2⟩; linarith
    · intro h; exact ⟨by linarith, by linarith⟩
  rwa [hset] at h

/-- **The graph of the indicator of a definable set is definable.** -/
theorem definable_graphOnB_indicator {K : ℕ} {D : Set (Space K)} (hD : S.Definable K D) :
    S.Definable (K + 1) (graphOnB univ (indicatorFun D)) := by
  have hone : S.Definable (K + 1)
      {p : Space (K + 1) | init p ∈ D ∧ lastCoord p = (1 : ℝ)} :=
    lemma_3_1_i_proof S (definable_cylSet S hD) (definable_lastCoord_eqFE S 1)
  have hzero : S.Definable (K + 1)
      {p : Space (K + 1) | init p ∈ Dᶜ ∧ lastCoord p = (0 : ℝ)} :=
    lemma_3_1_i_proof S (definable_cylSet S (S.definable_compl K hD))
      (definable_lastCoord_eqFE S 0)
  have hset : graphOnB univ (indicatorFun D) =
      ({p : Space (K + 1) | init p ∈ D ∧ lastCoord p = (1 : ℝ)} ∪
        {p : Space (K + 1) | init p ∈ Dᶜ ∧ lastCoord p = (0 : ℝ)}) := by
    ext p
    simp only [graphOnB, mem_ofPred_eq, mem_univ, true_and, mem_union, mem_compl_iff]
    by_cases hx : init p ∈ D
    · rw [show indicatorFun D (init p) = 1 from indicatorFun_of_mem hx]
      constructor
      · intro h; exact Or.inl ⟨hx, h⟩
      · rintro (⟨-, h⟩ | ⟨hx', -⟩)
        · exact h
        · exact absurd hx hx'
    · rw [show indicatorFun D (init p) = 0 from indicatorFun_of_not_mem hx]
      constructor
      · intro h; exact Or.inr ⟨hx, h⟩
      · rintro (⟨hx', -⟩ | ⟨-, h⟩)
        · exact absurd hx' hx
        · exact h
  rw [hset]
  exact S.definable_union (K + 1) hone hzero

/-- **The graph of a piecewise function is definable.** -/
theorem definable_graphOnB_piecewise {K : ℕ} {D B : Set (Space K)} {f g : Space K → ℝ}
    (hD : S.Definable K D) (hf : S.Definable (K + 1) (graphOnB B f))
    (hg : S.Definable (K + 1) (graphOnB B g)) :
    S.Definable (K + 1) (graphOnB B (piecewiseFun D f g)) := by
  have h1 : S.Definable (K + 1) (graphOnB (B ∩ D) f) := by
    have h := lemma_3_1_i_proof S hf (definable_cylSet S hD)
    convert h using 2
    ext p
    simp only [graphOnB, mem_ofPred_eq, mem_inter_iff, Set.mem_inter_iff]
    tauto
  have h2 : S.Definable (K + 1) (graphOnB (B ∩ Dᶜ) g) := by
    have h := lemma_3_1_i_proof S hg (definable_cylSet S (S.definable_compl K hD))
    convert h using 2
    ext p
    simp only [graphOnB, mem_ofPred_eq, mem_inter_iff, Set.mem_inter_iff, mem_compl_iff]
    tauto
  have hset : graphOnB B (piecewiseFun D f g) =
      (graphOnB (B ∩ D) f ∪ graphOnB (B ∩ Dᶜ) g) := by
    ext p
    simp only [graphOnB, mem_ofPred_eq, mem_union, mem_inter_iff, Set.mem_inter_iff,
      mem_compl_iff]
    by_cases hx : init p ∈ D
    · rw [show piecewiseFun D f g (init p) = f (init p) from piecewiseFun_of_mem hx]
      tauto
    · rw [show piecewiseFun D f g (init p) = g (init p) from piecewiseFun_of_not_mem hx]
      tauto
  rw [hset]
  exact S.definable_union (K + 1) h1 h2

/-- **`0/1`-valued functions equal on a small ball are equal.**  The step that turns continuity of
the indicator in the reference's `dense_goodFiberLocus` into constancy of the value. -/
theorem zero_one_eq_of_mem_ball {a b : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (h : a ∈ Metric.ball b (1 / 2)) : a = b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rfl
  · exact absurd h (by rw [Metric.mem_ball, Real.dist_eq]; norm_num)
  · exact absurd h (by rw [Metric.mem_ball, Real.dist_eq]; norm_num)
  · rfl


/-! ## 8. The interior of a definable set, at any dimension -/

/-- The index of `x i` in the nest `pair (pair x e) y` of `Space ((n + 1) + n)`. -/
def idxXIn (n : ℕ) (i : Fin n) : Fin ((n + 1) + n) := Fin.castAdd n (Fin.castAdd 1 i)

/-- The index of `e 0` in the nest `pair (pair x e) y` of `Space ((n + 1) + n)`. -/
def idxEIn (n : ℕ) : Fin ((n + 1) + n) := Fin.castAdd n (Fin.last n)

/-- The index of `y i` in the nest `pair (pair x e) y` of `Space ((n + 1) + n)`. -/
def idxYIn (n : ℕ) (i : Fin n) : Fin ((n + 1) + n) := Fin.natAdd (n + 1) i

theorem pair_pair_coord_x {n : ℕ} (x : Space n) (e : Space 1) (y : Space n) (i : Fin n) :
    (pair (pair x e) y) (idxXIn n i) = x i := by
  simp only [pair, idxXIn]
  rw [Fin.append_left, Fin.append_left]

theorem pair_pair_coord_e {n : ℕ} (x : Space n) (e : Space 1) (y : Space n) :
    (pair (pair x e) y) (idxEIn n) = e 0 := by
  simp only [pair, idxEIn]
  rw [Fin.append_left]
  show Fin.append x e (Fin.natAdd n (0 : Fin 1)) = e 0
  rw [Fin.append_right]

theorem pair_pair_coord_y {n : ℕ} (x : Space n) (e : Space 1) (y : Space n) (i : Fin n) :
    (pair (pair x e) y) (idxYIn n i) = y i := by
  simp only [pair, idxYIn]
  rw [Fin.append_right]

/-- The box condition `∀ i, |y i - x i| < e 0` in the nest `((x, e), y)`. -/
theorem definable_boxBody {n : ℕ} :
    S.Definable ((n + 1) + n)
      {q : Space ((n + 1) + n) |
        ∀ i : Fin n, |q (idxYIn n i) - q (idxXIn n i)| < q (idxEIn n)} := by
  have h : ∀ i : Fin n, S.Definable ((n + 1) + n)
      {q : Space ((n + 1) + n) | |q (idxYIn n i) - q (idxXIn n i)| < q (idxEIn n)} :=
    fun i => definable_abs_sub_lt S (idxYIn n i) (idxXIn n i) (idxEIn n)
  have hb := definable_biInter S (Finset.univ : Finset (Fin n))
    (fun i => {q : Space ((n + 1) + n) | |q (idxYIn n i) - q (idxXIn n i)| < q (idxEIn n)})
    (fun i _ => h i)
  convert hb using 2
  ext q
  simp

/-- The set whose projection is the interior of `A`: the parameters `(x, e)` with `e 0 > 0` and
the box of radius `e 0` around `x` contained in `A`. -/
theorem definable_interiorBody {n : ℕ} {A : Set (Space n)} (hA : S.Definable n A) :
    S.Definable (n + 1) {q : Space (n + 1) | 0 < lastCoord q ∧
      ∀ y : Space n, pair q y ∈ {r : Space ((n + 1) + n) |
        (∀ i : Fin n, |r (idxYIn n i) - r (idxXIn n i)| < r (idxEIn n)) →
          (fun i : Fin n => r (idxYIn n i)) ∈ A}} := by
  have hbox := definable_boxBody (S := S) (n := n)
  have hA' : S.Definable ((n + 1) + n)
      {r : Space ((n + 1) + n) | (fun i : Fin n => r (idxYIn n i)) ∈ A} :=
    definable_coordMap_preimage S (idxYIn n) hA
  have hbody : S.Definable ((n + 1) + n)
      {r : Space ((n + 1) + n) |
        (∀ i : Fin n, |r (idxYIn n i) - r (idxXIn n i)| < r (idxEIn n)) →
          (fun i : Fin n => r (idxYIn n i)) ∈ A} := by
    have hbodyEq : {r : Space ((n + 1) + n) |
        (∀ i : Fin n, |r (idxYIn n i) - r (idxXIn n i)| < r (idxEIn n)) →
          (fun i : Fin n => r (idxYIn n i)) ∈ A}
        = ({q : Space ((n + 1) + n) |
              ∀ i : Fin n, |q (idxYIn n i) - q (idxXIn n i)| < q (idxEIn n)}ᶜ
            ∪ {r : Space ((n + 1) + n) | (fun i : Fin n => r (idxYIn n i)) ∈ A}) := by
      ext r
      simp only [mem_union, mem_compl_iff, Set.mem_ofPred_eq]
      tauto
    rw [hbodyEq]
    exact S.definable_union ((n + 1) + n) (S.definable_compl ((n + 1) + n) hbox) hA'
  have hfa := definable_forallBlock S n hbody
  have hpos : S.Definable (n + 1) {q : Space (n + 1) | 0 < lastCoord q} := by
    have h := def_coord_const_lt S (0 : ℝ) (Fin.last n)
    convert h using 2
    ext q
    rfl
  have h := lemma_3_1_i_proof S hpos hfa
  convert h using 2
  ext q
  exact Iff.rfl

/-- The last coordinate of `pair x z` is the single coordinate of `z`. -/
theorem lastCoord_pair {n : ℕ} (x : Space n) (z : Space 1) : lastCoord (pair x z) = z 0 := by
  simp only [lastCoord, pair]
  rw [show Fin.last n = Fin.natAdd n (0 : Fin 1) from Fin.ext (by simp), Fin.append_right]

/-- **The interior of a definable set is definable**, at any dimension. -/
theorem definable_interior_set {n : ℕ} {A : Set (Space n)} (hA : S.Definable n A) :
    S.Definable n (interior A) := by
  have h := definable_projLast S 1 (definable_interiorBody S hA)
  have hset : interior A = {x : Space n | ∃ z : Space 1,
      pair x z ∈ {q : Space (n + 1) | 0 < lastCoord q ∧
        ∀ y : Space n, pair q y ∈ {r : Space ((n + 1) + n) |
          (∀ i : Fin n, |r (idxYIn n i) - r (idxXIn n i)| < r (idxEIn n)) →
            (fun i : Fin n => r (idxYIn n i)) ∈ A}}} := by
    ext x
    constructor
    · intro hx
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      refine ⟨fun _ : Fin 1 => r, ?_, fun y => ?_⟩
      · simp only [mem_ofPred_eq, lastCoord_pair]
        exact hr
      · simp only [mem_ofPred_eq, pair_pair_coord_x, pair_pair_coord_e, pair_pair_coord_y]
        intro hbox
        have hb : y ∈ Metric.ball x r := by
          rw [Metric.mem_ball, dist_comm, dist_pi_lt_iff hr]
          intro i
          rw [Real.dist_eq, abs_sub_comm]
          exact hbox i
        exact interior_subset (hball hb)
    · rintro ⟨z, hz, huniv⟩
      have hzpos : 0 < z 0 := by simpa only [lastCoord_pair] using hz
      have hsub : {y : Space n | ∀ i : Fin n, |y i - x i| < z 0} ⊆ A := by
        intro y hy
        have hbody := huniv y
        rw [show pair (pair x z) y ∈ {r : Space ((n + 1) + n) |
            (∀ i : Fin n, |r (idxYIn n i) - r (idxXIn n i)| < r (idxEIn n)) →
              (fun i : Fin n => r (idxYIn n i)) ∈ A} ↔
            ((∀ i : Fin n, |y i - x i| < z 0) → y ∈ A) from ?_] at hbody
        · exact hbody hy
        · simp only [mem_ofPred_eq, pair_pair_coord_x, pair_pair_coord_e, pair_pair_coord_y]
      have hopen : IsOpen {y : Space n | ∀ i : Fin n, |y i - x i| < z 0} := by
        have hset2 : {y : Space n | ∀ i : Fin n, |y i - x i| < z 0}
            = ⋂ i : Fin n, {y : Space n | |y i - x i| < z 0} := by
          ext y
          simp
        rw [hset2]
        refine isOpen_iInter_of_finite fun i => ?_
        have hpre := (isOpen_Ioo (a := x i - z 0) (b := x i + z 0)).preimage
          (continuous_apply i : Continuous (fun y : Space n => y i))
        have hset3 : ((fun y : Space n => y i) ⁻¹' Set.Ioo (x i - z 0) (x i + z 0))
            = {y : Space n | |y i - x i| < z 0} := by
          ext y
          simp only [mem_preimage, mem_ofPred_eq, Set.mem_Ioo, abs_lt]
          constructor <;> intro h <;> constructor <;> linarith
        rwa [hset3] at hpre
      have hmem : x ∈ {y : Space n | ∀ i : Fin n, |y i - x i| < z 0} := by
        intro i
        simpa using hzpos
      exact interior_maximal hsub hopen hmem
  rw [hset]
  exact h

/-! ## 10. Unique existence over one real coordinate -/

/-- The index map reading the block `(init (init q), q ⟨n,_⟩)` off `q : Space (n + 2)`. -/
def idxFirstOfTwo (n : ℕ) (i : Fin (n + 1)) : Fin (n + 2) :=
  if h : (i : ℕ) < n then ⟨(i : ℕ), by omega⟩ else ⟨n, by omega⟩

/-- The index map reading the block `(init (init q), q ⟨n+1,_⟩)` off `q : Space (n + 2)`. -/
def idxSecondOfTwo (n : ℕ) (i : Fin (n + 1)) : Fin (n + 2) :=
  if h : (i : ℕ) < n then ⟨(i : ℕ), by omega⟩ else ⟨n + 1, by omega⟩

theorem coordMap_idxFirstOfTwo {n : ℕ} (q : Space (n + 2)) :
    coordMap (idxFirstOfTwo n) q = snocPt (init (init q)) (q ⟨n, by omega⟩) := by
  funext i
  rw [coordMap_apply]
  by_cases h : (i : ℕ) < n
  · rw [idxFirstOfTwo, dite_eq_left h, snocPt, dite_eq_left h]
    exact congrArg q (Fin.ext rfl)
  · rw [idxFirstOfTwo, dite_eq_right h, snocPt, dite_eq_right h]

theorem coordMap_idxSecondOfTwo {n : ℕ} (q : Space (n + 2)) :
    coordMap (idxSecondOfTwo n) q = snocPt (init (init q)) (q ⟨n + 1, by omega⟩) := by
  funext i
  rw [coordMap_apply]
  by_cases h : (i : ℕ) < n
  · rw [idxSecondOfTwo, dite_eq_left h, snocPt, dite_eq_left h]
    exact congrArg q (Fin.ext rfl)
  · rw [idxSecondOfTwo, dite_eq_right h, snocPt, dite_eq_right h]

theorem init_init_pair {n : ℕ} (x : Space n) (z : Space 2) :
    init (init (pair (m := n) (n := 2) x z)) = x := by
  funext i
  rw [show (init (init (pair (m := n) (n := 2) x z))) i
      = (pair (m := n) (n := 2) x z) (Fin.castAdd 2 i) from rfl]
  show Fin.append x z (Fin.castAdd 2 i) = x i
  rw [Fin.append_left]

theorem pair_two_coord_zero {n : ℕ} (x : Space n) (z : Space 2) :
    (pair x z) ⟨n, by omega⟩ = z 0 := by
  show Fin.append x z (Fin.natAdd n (0 : Fin 2)) = z 0
  rw [Fin.append_right]

theorem pair_two_coord_one {n : ℕ} (x : Space n) (z : Space 2) :
    (pair x z) ⟨n + 1, by omega⟩ = z 1 := by
  show Fin.append x z (Fin.natAdd n (1 : Fin 2)) = z 1
  rw [Fin.append_right]

/-- **Unique existence over one real coordinate is definable.**  (lean-OMIN's
`definable_existsUniqueReal`, which `NormalDefinable.lean` uses for the uniqueness in
`normalSlab`.) -/
theorem definable_existsUnique_real {n : ℕ} {P : Set (Space (n + 1))} (hP : S.Definable (n + 1) P) :
    S.Definable n {x : Space n | ∃! u : ℝ, snocPt x u ∈ P} := by
  have hex : S.Definable n {x : Space n | ∃ u : ℝ, snocPt x u ∈ P} := by
    have h := definable_projLast S 1 hP
    have hset : {x : Space n | ∃ z : Space 1, pair x z ∈ P}
        = {x : Space n | ∃ u : ℝ, snocPt x u ∈ P} := by
      ext x
      constructor
      · rintro ⟨z, hz⟩
        exact ⟨z 0, by rwa [pair_eq_snocPt] at hz⟩
      · rintro ⟨u, hu⟩
        refine ⟨fun _ : Fin 1 => u, ?_⟩
        rwa [pair_eq_snocPt]
    rwa [hset] at h
  have huniq : S.Definable n {x : Space n |
      ∀ u u' : ℝ, snocPt x u ∈ P → snocPt x u' ∈ P → u = u'} := by
    have hbody : S.Definable (n + 2)
        {q : Space (n + 2) | coordMap (idxFirstOfTwo n) q ∈ P →
          coordMap (idxSecondOfTwo n) q ∈ P → q ⟨n, by omega⟩ = q ⟨n + 1, by omega⟩} := by
      have h1 : S.Definable (n + 2) {q : Space (n + 2) | coordMap (idxFirstOfTwo n) q ∈ P} :=
        definable_coordMap_preimage S (idxFirstOfTwo n) hP
      have h2 : S.Definable (n + 2) {q : Space (n + 2) | coordMap (idxSecondOfTwo n) q ∈ P} :=
        definable_coordMap_preimage S (idxSecondOfTwo n) hP
      have h3 : S.Definable (n + 2)
          {q : Space (n + 2) | q ⟨n, by omega⟩ = q ⟨n + 1, by omega⟩} :=
        S.definable_eq (n + 2) ⟨n, by omega⟩ ⟨n + 1, by omega⟩
      have hun : S.Definable (n + 2)
          ({q : Space (n + 2) | coordMap (idxFirstOfTwo n) q ∈ P}ᶜ ∪
            ({q : Space (n + 2) | coordMap (idxSecondOfTwo n) q ∈ P}ᶜ ∪
              {q : Space (n + 2) | q ⟨n, by omega⟩ = q ⟨n + 1, by omega⟩})) :=
        S.definable_union (n + 2) (S.definable_compl (n + 2) h1)
          (S.definable_union (n + 2) (S.definable_compl (n + 2) h2) h3)
      have hbodyEq : {q : Space (n + 2) | coordMap (idxFirstOfTwo n) q ∈ P →
          coordMap (idxSecondOfTwo n) q ∈ P → q ⟨n, by omega⟩ = q ⟨n + 1, by omega⟩}
          = ({q : Space (n + 2) | coordMap (idxFirstOfTwo n) q ∈ P}ᶜ ∪
            ({q : Space (n + 2) | coordMap (idxSecondOfTwo n) q ∈ P}ᶜ ∪
              {q : Space (n + 2) | q ⟨n, by omega⟩ = q ⟨n + 1, by omega⟩})) := by
        ext q
        simp only [mem_union, mem_compl_iff, Set.mem_ofPred_eq]
        tauto
      rw [hbodyEq]
      exact hun
    have hfa := definable_forallBlock S 2 hbody
    have hset : {x : Space n | ∀ z : Space 2, pair x z ∈
        {q : Space (n + 2) | coordMap (idxFirstOfTwo n) q ∈ P →
          coordMap (idxSecondOfTwo n) q ∈ P → q ⟨n, by omega⟩ = q ⟨n + 1, by omega⟩}}
        = {x : Space n | ∀ u u' : ℝ, snocPt x u ∈ P → snocPt x u' ∈ P → u = u'} := by
      ext x
      constructor
      · intro h u u'
        have hz := h (fun j : Fin 2 => if j = 0 then u else u')
        rw [mem_ofPred_eq, coordMap_idxFirstOfTwo, coordMap_idxSecondOfTwo, init_init_pair,
          pair_two_coord_zero, pair_two_coord_one] at hz
        simpa using hz
      · intro h z
        have hz := h (z 0) (z 1)
        rw [mem_ofPred_eq, coordMap_idxFirstOfTwo, coordMap_idxSecondOfTwo, init_init_pair,
          pair_two_coord_zero, pair_two_coord_one]
        exact hz
    rwa [hset] at hfa
  have hset2 : {x : Space n | ∃! u : ℝ, snocPt x u ∈ P}
      = ({x : Space n | ∃ u : ℝ, snocPt x u ∈ P} ∩
          {x : Space n | ∀ u u' : ℝ, snocPt x u ∈ P → snocPt x u' ∈ P → u = u'}) := by
    ext x
    constructor
    · rintro ⟨u, hu, huniq'⟩
      exact ⟨⟨u, hu⟩, fun u₁ u₂ h1 h2 => (huniq' u₁ h1).trans (huniq' u₂ h2).symm⟩
    · rintro ⟨⟨u, hu⟩, huniq'⟩
      exact ⟨u, hu, fun u' hu' => huniq' u' u hu' hu⟩
  rw [hset2]
  exact lemma_3_1_i_proof S hex huniq

/-! ## 12. The closure of a definable set, at any dimension -/

/-- The set whose `∀ δ`-projection is the closure of `A`: the parameters `(x, δ)` with some point
of `A` in the box of radius `δ` around `x`. -/
theorem definable_closureBody {n : ℕ} {A : Set (Space n)} (hA : S.Definable n A) :
    S.Definable (n + 1) {q : Space (n + 1) | 0 < lastCoord q →
      ∃ y : Space n, pair q y ∈ {r : Space ((n + 1) + n) |
        (∀ i : Fin n, |r (idxYIn n i) - r (idxXIn n i)| < r (idxEIn n)) ∧
          (fun i : Fin n => r (idxYIn n i)) ∈ A}} := by
  have hbox := definable_boxBody (S := S) (n := n)
  have hA' : S.Definable ((n + 1) + n)
      {r : Space ((n + 1) + n) | (fun i : Fin n => r (idxYIn n i)) ∈ A} :=
    definable_coordMap_preimage S (idxYIn n) hA
  have hboth : S.Definable ((n + 1) + n)
      {r : Space ((n + 1) + n) |
        (∀ i : Fin n, |r (idxYIn n i) - r (idxXIn n i)| < r (idxEIn n)) ∧
          (fun i : Fin n => r (idxYIn n i)) ∈ A} :=
    lemma_3_1_i_proof S hbox hA'
  have hproj := definable_projLast S n hboth
  have hpos : S.Definable (n + 1) {q : Space (n + 1) | 0 < lastCoord q} := by
    have h := def_coord_const_lt S (0 : ℝ) (Fin.last n)
    convert h using 2
    ext q
    rfl
  have himp : S.Definable (n + 1) {q : Space (n + 1) | 0 < lastCoord q →
      q ∈ {x : Space (n + 1) | ∃ y : Space n, pair x y ∈
        {r : Space ((n + 1) + n) |
          (∀ i : Fin n, |r (idxYIn n i) - r (idxXIn n i)| < r (idxEIn n)) ∧
            (fun i : Fin n => r (idxYIn n i)) ∈ A}}} := by
    have h := S.definable_union (n + 1) (S.definable_compl (n + 1) hpos) hproj
    have hEq : {q : Space (n + 1) | 0 < lastCoord q →
        q ∈ {x : Space (n + 1) | ∃ y : Space n, pair x y ∈
          {r : Space ((n + 1) + n) |
            (∀ i : Fin n, |r (idxYIn n i) - r (idxXIn n i)| < r (idxEIn n)) ∧
              (fun i : Fin n => r (idxYIn n i)) ∈ A}}}
        = ({q : Space (n + 1) | 0 < lastCoord q}ᶜ ∪
          {x : Space (n + 1) | ∃ y : Space n, pair x y ∈
            {r : Space ((n + 1) + n) |
              (∀ i : Fin n, |r (idxYIn n i) - r (idxXIn n i)| < r (idxEIn n)) ∧
                (fun i : Fin n => r (idxYIn n i)) ∈ A}}) := by
      ext q
      constructor
      · intro hq
        by_cases hlt : 0 < lastCoord q
        · exact Or.inr (hq hlt)
        · exact Or.inl hlt
      · intro hq hlt
        rcases hq with h1 | h2
        · exact absurd hlt h1
        · exact h2
    rw [hEq]
    exact h
  exact himp

/-- **The closure of a definable set is definable**, at any dimension. -/
theorem definable_closure_set {n : ℕ} {A : Set (Space n)} (hA : S.Definable n A) :
    S.Definable n (closure A) := by
  have h := definable_forallBlock S 1 (definable_closureBody S hA)
  have hset : {x : Space n | ∀ z : Space 1, pair x z ∈ {q : Space (n + 1) | 0 < lastCoord q →
      ∃ y : Space n, pair q y ∈ {r : Space ((n + 1) + n) |
        (∀ i : Fin n, |r (idxYIn n i) - r (idxXIn n i)| < r (idxEIn n)) ∧
          (fun i : Fin n => r (idxYIn n i)) ∈ A}}} = closure A := by
    ext x
    constructor
    · intro hx
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hz := hx (fun _ : Fin 1 => ε)
      have hlt : 0 < lastCoord (pair x (fun _ : Fin 1 => ε)) := by
        rw [lastCoord_pair]; exact hε
      obtain ⟨y, hy⟩ := hz hlt
      have hb := (mem_ofPred_eq.mp hy).1
      have hyA := (mem_ofPred_eq.mp hy).2
      refine ⟨y, ?_, ?_⟩
      · simpa only [pair_pair_coord_y] using hyA
      · rw [dist_comm, dist_pi_lt_iff hε]
        intro i
        rw [Real.dist_eq]
        have hi := hb i
        rw [pair_pair_coord_x, pair_pair_coord_y, pair_pair_coord_e] at hi
        simpa only [abs_sub_comm] using hi
    · intro hx z hz
      have hzpos : 0 < z 0 := by
        rwa [lastCoord_pair] at hz
      obtain ⟨y, hyA, hd⟩ := Metric.mem_closure_iff.mp hx (z 0) hzpos
      refine ⟨y, ?_⟩
      rw [mem_ofPred_eq]
      refine ⟨fun i => ?_, ?_⟩
      · rw [pair_pair_coord_x, pair_pair_coord_y, pair_pair_coord_e]
        have hdi := (dist_pi_lt_iff hzpos).mp hd i
        rw [Real.dist_eq] at hdi
        simpa only [abs_sub_comm] using hdi
      · simpa only [pair_pair_coord_y] using hyA
  rw [← hset]
  exact h

/-! ## 13. Axiom audit -/

#print axioms CountingOMinimal.definable_fibMaxSetK
#print axioms CountingOMinimal.definable_fibMinSetK
#print axioms CountingOMinimal.exists_fibMaxK
#print axioms CountingOMinimal.exists_fibMinK
#print axioms CountingOMinimal.fibMaxFunK_isGreatest
#print axioms CountingOMinimal.fibMinFunK_isLeast
#print axioms CountingOMinimal.graph_fibMaxFunK
#print axioms CountingOMinimal.graph_fibMinFunK
#print axioms CountingOMinimal.definable_fibProjK
#print axioms CountingOMinimal.definable_bandBelow
#print axioms CountingOMinimal.definable_bandAbove
#print axioms CountingOMinimal.definable_graph_sub_one
#print axioms CountingOMinimal.definable_graph_add_one
#print axioms CountingOMinimal.definableFiberNeighborsK
#print axioms CountingOMinimal.definable_lastCoord_eqFE
#print axioms CountingOMinimal.definable_graphOnB_indicator
#print axioms CountingOMinimal.definable_graphOnB_piecewise
#print axioms CountingOMinimal.zero_one_eq_of_mem_ball
#print axioms CountingOMinimal.definable_interior_set
#print axioms CountingOMinimal.definable_existsUnique_real
#print axioms CountingOMinimal.definable_closure_set

end
end CountingOMinimal
