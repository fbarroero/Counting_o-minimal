/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# The level-function machinery over a `k`-dimensional base

Member m8 of swarm `smxd6bnni`, direction d5.

`Section3/Planar.lean` proves cell decomposition of `ℝ²` from a uniform bound on the vertical
fibres of a definable `A ⊆ ℝ²`, over the *one-dimensional* base `ℝ`.  The whole of that
construction — the fibre-count sublevel sets, the definable simultaneous enumeration of the
fibres, the level functions and the definability of their graphs, and the gluing of the
cylindrical pieces — makes sense over a base `Space K` of *any* dimension.  This file is the
general-`K` port.  It is the layer the `m = 3` step of Theorem 3.6 consumes: with `K = 2` the
base is the two-dimensional `ℝ²`.

The only place where `Planar.lean` uses `K = 1` in an essential way is the *continuity* of the
level functions on a cell of the base decomposition, which it obtains from one-dimensional
o-minimality (a cell of `ℝ` is a point or an interval, and an interval cannot lie inside the
finite set of discontinuities of a function of one variable).  That step is not available over
a `k`-dimensional base, and it is the exact content of `RefinedCD` in `Step3.lean`.
-/
import CountingOMinimal.Section3.Planar
import CountingOMinimal.Section3.MapCalculus
import CountingOMinimal.Section3.Step36
import CountingOMinimal.Section3.UniformFiniteness

open Set Function

namespace CountingOMinimal
noncomputable section

variable (S : OMinStructure)

/-! ## 1. The vertical fibre over a `k`-dimensional base -/

/-- The vertical fibre of `A ⊆ ℝ^{K+1}` over `x ∈ ℝ^K`, as a set of reals. -/
def vfibK {K : ℕ} (A : Set (Space (K + 1))) (x : Space K) : Set ℝ :=
  {y : ℝ | snocPt x y ∈ A}

theorem mem_vfibK {K : ℕ} {A : Set (Space (K + 1))} {x : Space K} {y : ℝ} :
    y ∈ vfibK A x ↔ snocPt x y ∈ A := Iff.rfl

/-! ## 2. The fibre-count sublevel sets -/

/-- "The fibre over `x` has fewer than `N` points". -/
def countLtK {K : ℕ} (A : Set (Space (K + 1))) (N : ℕ) : Set (Space K) :=
  {x | ¬ ∃ z : Space N,
    (∀ i, snocPt x (z i) ∈ A) ∧ (∀ i j : Fin N, i ≠ j → z i ≠ z j)}

/-- **The sublevel set of the fibre cardinality is definable**, over a base of any dimension. -/
theorem definable_countLtK {K : ℕ} {A : Set (Space (K + 1))} (hA : S.Definable (K + 1) A)
    (N : ℕ) : S.Definable K (countLtK A N) := by
  have hbig := fiberBig_definable (S := S) (k := K) (N := N) (Z := A) hA
  have hproj := definable_projLast (S := S) N hbig
  have hset : (countLtK A N) = {x : Space K | ∃ z : Space N, pair x z ∈
      {p : Space (K + N) |
        (∀ i : Fin N, snocPt (fst p) (snd p i) ∈ A) ∧
          (∀ i j : Fin N, i ≠ j → snd p i ≠ snd p j)}}ᶜ := by
    ext x
    simp only [countLtK, Set.mem_ofPred_eq, Set.mem_compl_iff, not_exists, fst_pair, snd_pair]
  rw [hset]
  exact S.definable_compl K hproj

/-- "The fibre over `x` has exactly `m` points". -/
def countEqK {K : ℕ} (A : Set (Space (K + 1))) (m : ℕ) : Set (Space K) :=
  countLtK A (m + 1) ∩ (countLtK A m)ᶜ

theorem countLtK_iff {K : ℕ} {A : Set (Space (K + 1))} {x : Space K}
    (hfin : (vfibK A x).Finite) (N : ℕ) :
    x ∈ countLtK A N ↔ (vfibK A x).ncard < N := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    obtain ⟨z, hz, hzm⟩ := exists_inj_of_ncard_le hfin hlt
    exact h ⟨z, hzm, fun i j hij heq => hij (hz heq)⟩
  · rintro h ⟨z, hzm, hz⟩
    have hle : (Set.range z).ncard ≤ (vfibK A x).ncard :=
      Set.ncard_le_ncard (Set.range_subset_iff.mpr hzm) hfin
    have hcard : (Set.range z).ncard = N := by
      have hrange : Set.range z = ((Finset.univ.image z : Finset ℝ) : Set ℝ) := by
        ext y; simp
      have hinj : Function.Injective z := fun i j heq => by
        by_contra hne
        exact hz i j hne heq
      rw [hrange, Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj,
        Finset.card_univ, Fintype.card_fin]
    omega

theorem countEqK_iff {K : ℕ} {A : Set (Space (K + 1))} {x : Space K}
    (hfin : (vfibK A x).Finite) (m : ℕ) :
    x ∈ countEqK A m ↔ (vfibK A x).ncard = m := by
  rw [countEqK, Set.mem_inter_iff, Set.mem_compl_iff, countLtK_iff hfin, countLtK_iff hfin]
  omega

end
end CountingOMinimal

namespace CountingOMinimal
noncomputable section

variable (S : OMinStructure)

/-! ## 3. Strictly increasing enumerations of the fibre, definably in the parameter -/

/-- The set of strictly increasing `m`-tuples in the fibre over the parameter, as a subset of
`ℝ^K × ℝ^m`. -/
def enumSetK {K m : ℕ} (A : Set (Space (K + 1))) : Set (Space (K + m)) :=
  {p | StrictMono (snd p) ∧ ∀ i : Fin m, snocPt (fst p) (snd p i) ∈ A}

/-- **The enumeration set is definable** (the `K`-dimensional generalisation of
`definable_enumSet`). -/
theorem definable_enumSetK {K m : ℕ} {A : Set (Space (K + 1))} (hA : S.Definable (K + 1) A) :
    S.Definable (K + m) (enumSetK (K := K) (m := m) A) := by
  classical
  have hmem : S.Definable (K + m)
      {p : Space (K + m) | ∀ i : Fin m, snocPt (fst p) (snd p i) ∈ A} := by
    have h := definable_biInter S (Finset.univ : Finset (Fin m))
      (fun i => {p : Space (K + m) | snocPt (fst p) (snd p i) ∈ A}) ?_
    · convert h using 2
      ext p
      simp
    · intro i _
      have hpre := definable_coordMap_preimage S (bigIdx K m i) hA
      convert hpre using 2
      ext p
      rw [coordMap_bigIdx]
  have hmono : S.Definable (K + m) {p : Space (K + m) | StrictMono (snd p)} := by
    have hset : {p : Space (K + m) | StrictMono (snd p)}
        = {p : Space (K + m) | ∀ i j : Fin m, i < j → snd p i < snd p j} := rfl
    rw [hset]
    have h := definable_biInter S (Finset.univ : Finset (Fin m × Fin m))
      (fun ij => {p : Space (K + m) | ij.1 < ij.2 → snd p ij.1 < snd p ij.2}) ?_
    · convert h using 2
      ext p
      simp [Set.mem_iInter]
    · intro ij _
      by_cases hlt : ij.1 < ij.2
      · have hset : {p : Space (K + m) | ij.1 < ij.2 → snd p ij.1 < snd p ij.2}
            = {p : Space (K + m) | p (Fin.natAdd K ij.1) < p (Fin.natAdd K ij.2)} := by
          ext p
          simp [hlt, snd]
        rw [hset]
        exact def_coord_lt S (Fin.natAdd K ij.1) (Fin.natAdd K ij.2)
      · have hset : {p : Space (K + m) | ij.1 < ij.2 → snd p ij.1 < snd p ij.2} = univ := by
          ext p
          simp [hlt]
        rw [hset]
        exact definable_univ S (K + m)
  exact lemma_3_1_i_proof S hmono hmem

/-- The projection of the enumeration set is the set of parameters whose fibre has (at least) `m`
points. -/
theorem mem_projSpace_enumSetK {K m : ℕ} {A : Set (Space (K + 1))} {x : Space K} :
    x ∈ projSpace (enumSetK (K := K) (m := m) A) ↔
      ∃ z : Space m, StrictMono z ∧ ∀ i : Fin m, snocPt x (z i) ∈ A := by
  constructor
  · rintro ⟨q, hq, hfst⟩
    refine ⟨snd q, hq.1, ?_⟩
    have h := hq.2
    rw [hfst] at h
    exact h
  · rintro ⟨z, hz, hzm⟩
    exact ⟨pair x z, ⟨by simpa using hz, by simpa using hzm⟩, by simp⟩

/-- **The enumeration of the fibre, uniformly in the parameter**: for every `m` there is a
definable map `Space K → Space m` which, over each parameter whose fibre has `m` points, strictly
increasingly enumerates that fibre.  (The `K`-dimensional generalisation of `exists_enum`.) -/
theorem exists_enumK {K m : ℕ} {A : Set (Space (K + 1))} (hA : S.Definable (K + 1) A) :
    ∃ zeta : Space K → Space m, S.IsDefinableMap zeta ∧
      ∀ x : Space K, (vfibK A x).Finite → (vfibK A x).ncard = m →
        StrictMono (zeta x) ∧ Set.range (zeta x) = vfibK A x := by
  obtain ⟨f, hfd, hfsec⟩ := Prop314.proposition_3_14_proof S (definable_enumSetK S hA)
  refine ⟨f, hfd, fun x hfin hm => ?_⟩
  have hne : x ∈ projSpace (enumSetK (K := K) (m := m) A) := by
    rw [mem_projSpace_enumSetK]
    obtain ⟨z, hz, hzm⟩ := exists_strictMono_enum hfin hm
    exact ⟨z, hz, fun i => mem_vfibK.mp (hzm i)⟩
  have hmem := hfsec x hne
  have hmono : StrictMono (f x) := by simpa using hmem.1
  have hmemA : ∀ i : Fin m, f x i ∈ vfibK A x := by
    intro i
    exact mem_vfibK.mpr (by simpa using hmem.2 i)
  exact ⟨hmono, range_eq_of_strictMono hfin hm hmono hmemA⟩

/-- The chosen enumeration map over a `K`-dimensional base. -/
def enumFunK {K : ℕ} {A : Set (Space (K + 1))} (hA : S.Definable (K + 1) A) (m : ℕ) :
    Space K → Space m :=
  (exists_enumK S hA (m := m)).choose

theorem enumFunK_definable {K : ℕ} {A : Set (Space (K + 1))} (hA : S.Definable (K + 1) A)
    (m : ℕ) : S.IsDefinableMap (enumFunK S hA m) :=
  (exists_enumK S hA (m := m)).choose_spec.1

theorem enumFunK_spec {K : ℕ} {A : Set (Space (K + 1))} (hA : S.Definable (K + 1) A)
    (m : ℕ) {x : Space K} (hfin : (vfibK A x).Finite) (hm : (vfibK A x).ncard = m) :
    StrictMono (enumFunK S hA m x) ∧ Set.range (enumFunK S hA m x) = vfibK A x :=
  (exists_enumK S hA (m := m)).choose_spec.2 x hfin hm

/-- The `j`-th level function over a `K`-dimensional base. -/
def levelFunK {K : ℕ} {A : Set (Space (K + 1))} (hA : S.Definable (K + 1) A) (m : ℕ)
    (j : Fin m) (x : Space K) : ℝ :=
  enumFunK S hA m x j

end
end CountingOMinimal

namespace CountingOMinimal
noncomputable section

variable (S : OMinStructure)

/-! ## 4. The fibre count over a set of parameters -/

/-- The number of points in the fibres over a set `C` of parameters (well defined, and equal to the
fibre cardinality, when `C` is a cell of a partition adapted to the level sets). -/
noncomputable def fibCountK {K : ℕ} (A : Set (Space (K + 1))) (M : ℕ) (C : Set (Space K)) : ℕ := by
  classical
  exact if h : ∃ m : ℕ, m ≤ M ∧ C ⊆ countLtK A (m + 1) then Nat.find h else 0

theorem fibCountK_spec {K : ℕ} {A : Set (Space (K + 1))} {M : ℕ} {C : Set (Space K)}
    (h : ∃ m : ℕ, m ≤ M ∧ C ⊆ countLtK A (m + 1)) :
    fibCountK A M C ≤ M ∧ C ⊆ countLtK A (fibCountK A M C + 1) := by
  classical
  unfold fibCountK
  rw [dite_eq_left h]
  exact Nat.find_spec h

theorem fibCountK_min {K : ℕ} {A : Set (Space (K + 1))} {M : ℕ} {C : Set (Space K)}
    (h : ∃ m : ℕ, m ≤ M ∧ C ⊆ countLtK A (m + 1)) {m : ℕ} (hm : m < fibCountK A M C) :
    ¬ (C ⊆ countLtK A (m + 1)) := by
  classical
  unfold fibCountK at hm
  rw [dite_eq_left h] at hm
  intro hCsub
  exact Nat.find_min h hm ⟨by have := (Nat.find_spec h).1; omega, hCsub⟩

/-- The `j`-th level function over the set `C` of parameters. -/
def cellLevK {K : ℕ} {A : Set (Space (K + 1))} (hA : S.Definable (K + 1) A) (M : ℕ)
    (C : Set (Space K)) (j : Fin (fibCountK A M C)) (x : Space K) : ℝ :=
  levelFunK S hA (fibCountK A M C) j x

/-! ## 5. `IsDefinableMap` and `DMapOn` on the whole space, and the graph of a level function -/

/-- A `Space n`-valued map is definable iff it is definable on the whole space. -/
theorem dmapOn_univ_iff {d n : ℕ} {φ : Space d → Space n} :
    DMapOn S univ φ ↔ S.IsDefinableMap φ := by
  have hset : {q : Space (d + n) | fst q ∈ (univ : Set (Space d)) ∧ snd q = φ (fst q)}
      = graphOf φ := by
    ext q
    simp only [Set.mem_ofPred_eq, mem_univ, true_and, graphOf]
    exact eq_comm
  show S.Definable (d + n) {q : Space (d + n) |
      fst q ∈ (univ : Set (Space d)) ∧ snd q = φ (fst q)} ↔ S.Definable (d + n) (graphOf φ)
  rw [hset]

/-- The `j`-th coordinate map `ℝ^m → ℝ` is definable. -/
theorem dmapOn_coord {m : ℕ} (j : Fin m) :
    DMapOn S univ (fun z : Space m => (fun _ : Fin 1 => z j)) := by
  have hset : {q : Space (m + 1) | fst q ∈ (univ : Set (Space m)) ∧
      snd q = (fun _ : Fin 1 => fst q j)}
      = {q : Space (m + 1) | q (Fin.natAdd m 0) = q (Fin.castAdd 1 j)} := by
    ext q
    constructor
    · rintro ⟨-, h⟩
      have h0 := congrFun h 0
      simpa [snd, fst] using h0
    · intro h
      exact ⟨mem_univ _, by
        funext i
        rw [Subsingleton.elim i 0]
        simpa [snd, fst] using h⟩
  rw [DMapOn, hset]
  exact S.definable_eq (m + 1) (Fin.natAdd m 0) (Fin.castAdd 1 j)

/-- `graphOf` of a `Space 1`-valued map, in the `init`/`lastCoord` spelling. -/
theorem graphOf_space_one_eq {K : ℕ} (g : Space K → ℝ) :
    graphOf (fun x : Space K => (fun _ : Fin 1 => g x))
      = {p : Space (K + 1) | lastCoord p = g (init p)} := by
  ext q
  simp only [graphOf, Set.mem_ofPred_eq, fst_eq_init', snd_eq_last']
  constructor
  · intro h
    have h0 := congrFun h 0
    simpa using h0.symm
  · intro h
    funext i
    exact h.symm

/-- **The level function of a definable family has a definable graph**, over a base of any
dimension.  This is the `K`-dimensional replacement of `Planar.definable_coordGraph`: it comes
from the definability of the enumeration map and the map calculus, with no index bookkeeping. -/
theorem levelFunK_graph_univ {K : ℕ} {A : Set (Space (K + 1))} (hA : S.Definable (K + 1) A)
    {m : ℕ} (j : Fin m) :
    S.Definable (K + 1) {p : Space (K + 1) | lastCoord p = levelFunK S hA m j (init p)} := by
  have hd : DMapOn S univ (fun x : Space K => (fun _ : Fin 1 => enumFunK S hA m x j)) :=
    definableMap_comp (S := S) (D := univ) (E := univ) (φ := enumFunK S hA m)
      (ψ := fun z : Space m => (fun _ : Fin 1 => z j))
      ((dmapOn_univ_iff S).mpr (enumFunK_definable S hA m)) (dmapOn_coord S j)
      (fun x _ => mem_univ x)
  have hd2 := (dmapOn_univ_iff S).mp hd
  have hd3 : S.Definable (K + 1)
      (graphOf (fun x : Space K => (fun _ : Fin 1 => enumFunK S hA m x j))) := hd2
  rw [graphOf_space_one_eq] at hd3
  simpa [levelFunK] using hd3

/-- The graph of a level function, over a definable base `C`. -/
theorem levelFunK_graph_definable {K : ℕ} {A : Set (Space (K + 1))} (hA : S.Definable (K + 1) A)
    {m : ℕ} (j : Fin m) {C : Set (Space K)} (hC : S.Definable K C) :
    S.Definable (K + 1)
      {p : Space (K + 1) | init p ∈ C ∧ lastCoord p = levelFunK S hA m j (init p)} :=
  lemma_3_1_i_proof S (definable_cylinder (S := S) hC) (levelFunK_graph_univ S hA j)

/-- The level function is a definable `Space 1`-valued map. -/
theorem levelFunK_definableMap {K : ℕ} {A : Set (Space (K + 1))} (hA : S.Definable (K + 1) A)
    {m : ℕ} (j : Fin m) :
    S.IsDefinableMap (fun x : Space K => (fun _ : Fin 1 => levelFunK S hA m j x)) := by
  show S.Definable (K + 1)
    (graphOf (fun x : Space K => (fun _ : Fin 1 => levelFunK S hA m j x)))
  rw [graphOf_space_one_eq]
  exact levelFunK_graph_univ S hA j

end
end CountingOMinimal

namespace CountingOMinimal
noncomputable section

variable (S : OMinStructure)

/-- **The refined base decomposition.**  Every finite family of definable subsets of `Space K`
and every finite family of definable real-valued functions on `Space K` is simultaneously adapted
by one cell decomposition of `Space K`: each cell is a cell, the cells cover and are pairwise
disjoint, each cell is inside or disjoint from each member of the set family, and each member of
the function family is continuous on each cell.

The functions are required to be continuous only on the cells that lie inside a designated
definable region `P` — this is exactly the shape of the reference's
`HasRecursivePiecewiseContinuity` (`c.carrier ⊆ A → ContinuousOn f c.carrier`), whose two
ingredients at `K = 2` are `HasRecursiveCellDecomposition 2` (a decomposition adapted to a finite
list of definable sets) and `HasRecursivePiecewiseContinuity 2`.

At `K = 1` this is provable from the one-dimensional theory (`theorem36_one_family` for the sets
and the finiteness of the discontinuity set of a definable function of one variable,
`finite_discontinuities`, for the functions): see `refinedCD_one`. -/
def RefinedCD (S : OMinStructure) (K : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (F : ι → Set (Space K)), (∀ i, S.Definable K (F i)) →
    ∀ (κ : Type) [Fintype κ] (g : κ → Space K → ℝ),
      (∀ i, S.IsDefinableMap (fun x => (fun _ : Fin 1 => g i x))) →
      ∀ (P : Set (Space K)), S.Definable K P →
      ∃ D : Finset (Set (Space K)),
        (∀ C ∈ D, ∃ d : ℕ, IsCell S K C d) ∧
        (∀ C ∈ D, ∀ C' ∈ D, C ≠ C' → Disjoint C C') ∧
        (∀ x : Space K, ∃ C ∈ D, x ∈ C) ∧
        (∀ i, ∀ C ∈ D, C ⊆ F i ∨ Disjoint C (F i)) ∧
        (∀ i, ∀ C ∈ D, C ⊆ P → ContinuousOn (g i) C)

/-! ## 6. The induction step of Theorem 3.6 in the level-function framework

Cell decomposition of `Space (K+1)` from a uniform bound on the vertical fibres over `Space K`
(`UF_K`) and the refined decomposition of the base `Space K` (`RefinedCD S K`).  At `K = 1` this
is `Planar.theorem36_two_of_fibre_bound`; at `K = 2` it is the `m = 3` step. -/

/-- **The induction step of Theorem 3.6**, conditional on

* a uniform bound `M` on the cardinalities of the vertical fibres over `Space K`, and
* the refined decomposition of the base (`RefinedCD S K`),

proved by the level-function construction of `Planar.theorem36_two_of_fibre_bound` with the base
`ℝ` replaced by `Space K`.  The level functions are `cellLevK`, the enumeration of the fibre
provided by the definable choice of `exists_enumK`; the only difference from the planar case is
that their continuity on a base cell is *assumed* rather than deduced from one-dimensional
o-minimality. -/
theorem cellDecomp_succ_of_fibreBound_refined {K : ℕ} (hR : RefinedCD S K)
    {A : Set (Space (K + 1))} (hA : S.Definable (K + 1) A)
    (hfin : ∀ x : Space K, (vfibK A x).Finite)
    {M : ℕ} (hM : ∀ x : Space K, (vfibK A x).ncard ≤ M) :
    ∃ D : Finset (Set (Space (K + 1))), IsCellPartitionAdapted S (K + 1) D A := by
  classical
  -- the whole base is covered by the last sublevel set
  have htop : countLtK A (M + 1) = univ := by
    ext x
    rw [countLtK_iff (hfin x) (M + 1)]
    simp [Nat.lt_succ_of_le (hM x)]
  have hEx : ∀ C : Set (Space K), ∃ m : ℕ, m ≤ M ∧ C ⊆ countLtK A (m + 1) := by
    intro C
    exact ⟨M, le_rfl, by rw [htop]; exact subset_univ C⟩
  -- the refined decomposition of the base, adapted to the sublevel sets and making the level
  -- functions continuous
  -- the region of interest: the projection of `A` onto the base
  have hPdef : S.Definable K {x : Space K | ∃ t : ℝ, snocPt x t ∈ A} :=
    S.definable_proj K hA
  obtain ⟨Db, hDbcell, hDbdisj, hDbcov, hDbad, hDbcont⟩ :=
    hR (Fin (M + 1)) (fun m => countLtK A ((m : ℕ) + 1))
      (fun m => definable_countLtK S hA ((m : ℕ) + 1))
      (Σ m : Fin (M + 1), Fin m) (fun p => levelFunK S hA ((p.1 : ℕ)) p.2)
      (fun p => levelFunK_definableMap S hA p.2)
      {x : Space K | ∃ t : ℝ, snocPt x t ∈ A} hPdef
  -- each cell of `Db` sits inside `countEq A (fibCountK A M C)`
  have hCEq : ∀ C ∈ Db, C ⊆ countEqK A (fibCountK A M C) := by
    intro C hC x hx
    refine ⟨(fibCountK_spec (hEx C)).2 hx, ?_⟩
    rcases Nat.eq_zero_or_pos (fibCountK A M C) with h0 | hpos
    · have hnil : countLtK A 0 = (∅ : Set (Space K)) := by
        ext y
        simp [countLtK]
      rw [h0, hnil]
      exact Set.notMem_empty x
    · obtain ⟨m, hm⟩ : ∃ m, fibCountK A M C = m + 1 := ⟨fibCountK A M C - 1, by omega⟩
      have hpart : C ⊆ countLtK A (m + 1) ∨ Disjoint C (countLtK A (m + 1)) :=
        hDbad ⟨m, by have := (fibCountK_spec (hEx C)).1; omega⟩ C hC
      have hmin : ¬ (C ⊆ countLtK A (m + 1)) :=
        fibCountK_min (hEx C) (m := m) (by omega)
      rw [hm]
      rcases hpart with hsub | hdis
      · exact absurd hsub hmin
      · exact fun hcon => Set.disjoint_left.mp hdis hx hcon
  -- the fibre cardinality over a cell
  have hcard : ∀ C ∈ Db, ∀ x ∈ C, (vfibK A x).ncard = fibCountK A M C := by
    intro C hC x hx
    exact (countEqK_iff (hfin x) (fibCountK A M C)).mp (hCEq C hC hx)
  -- strict monotonicity of the levels
  have hstrict : ∀ C ∈ Db, ∀ x ∈ C,
      StrictMono (fun j : Fin (fibCountK A M C) => cellLevK S hA M C j x) :=
    fun C hC x hx =>
      (enumFunK_spec S hA (fibCountK A M C) (hfin x) (hcard C hC x hx)).1
  -- the levels span the fibre
  have hrange : ∀ C ∈ Db, ∀ x ∈ C,
      Set.range (fun j : Fin (fibCountK A M C) => cellLevK S hA M C j x) = vfibK A x :=
    fun C hC x hx =>
      (enumFunK_spec S hA (fibCountK A M C) (hfin x) (hcard C hC x hx)).2
  -- a cell of positive fibre count lies inside the projection of `A`
  have hCsubP : ∀ C ∈ Db, 0 < fibCountK A M C → C ⊆ {x : Space K | ∃ t : ℝ, snocPt x t ∈ A} := by
    intro C hC hpos x hx
    have hnot : x ∉ countLtK A (fibCountK A M C) := (hCEq C hC hx).2
    have hex : ∃ z : Space (fibCountK A M C), (∀ i, snocPt x (z i) ∈ A) ∧
        (∀ i j : Fin (fibCountK A M C), i ≠ j → z i ≠ z j) := by
      by_contra hcon
      exact hnot hcon
    obtain ⟨z, hz, -⟩ := hex
    exact ⟨z ⟨0, hpos⟩, hz ⟨0, hpos⟩⟩
  -- the levels are continuous on a cell: from the refined base decomposition
  have hcont : ∀ C ∈ Db, ∀ j : Fin (fibCountK A M C), ContinuousOn (cellLevK S hA M C j) C := by
    intro C hC j
    have hpos : 0 < fibCountK A M C := Fin.pos j
    exact hDbcont ⟨⟨fibCountK A M C, by have := (fibCountK_spec (hEx C)).1; omega⟩, j⟩ C hC
      (hCsubP C hC hpos)
  -- definability of the graph pieces
  have hdefG : ∀ C ∈ Db, ∀ i : Fin (fibCountK A M C),
      S.Definable (K + 1) (cylGraph C (fun j => cellLevK S hA M C j) i) := by
    intro C hC i
    obtain ⟨d, hd⟩ := hDbcell C hC
    have hCdef : S.Definable K C := IsCell.definable S hd
    have hgraph := levelFunK_graph_definable S hA i hCdef
    convert hgraph using 2
    ext p
    simp [cylGraph, cellLevK]
  -- definability of the region boundaries
  have hdefL : ∀ C ∈ Db, ∀ j : Fin (fibCountK A M C + 1),
      S.Definable (K + 1) {p : Space (K + 1) | init p ∈ C ∧
        lvlL (fun i => cellLevK S hA M C i) j (init p) = (lastCoord p : EReal)} :=
    fun C hC => definable_lvlL (S := S) (X := C) (t := fun i => cellLevK S hA M C i)
      (hdefG C hC)
  have hdefR : ∀ C ∈ Db, ∀ j : Fin (fibCountK A M C + 1),
      S.Definable (K + 1) {p : Space (K + 1) | init p ∈ C ∧
        lvlR (fun i => cellLevK S hA M C i) j (init p) = (lastCoord p : EReal)} :=
    fun C hC => definable_lvlR (S := S) (X := C) (t := fun i => cellLevK S hA M C i)
      (hdefG C hC)
  -- the cylindrical partition over a cell is adapted to `A`
  have hpartP : ∀ C ∈ Db, Partitions (cylPieces C (fun j => cellLevK S hA M C j)) A := by
    intro C hC Q hQ
    rw [mem_cylPieces] at hQ
    rcases hQ with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · left
      rintro p ⟨hp1, hp2⟩
      have hmem : lastCoord p ∈ vfibK A (init p) := by
        rw [hp2, ← hrange C hC (init p) hp1]
        exact Set.mem_range_self i
      rw [← snocPt_init_lastCoord p]
      exact mem_vfibK.mp hmem
    · right
      rw [Set.disjoint_left]
      rintro p ⟨hp1, hp2⟩ hpA
      have hmem : lastCoord p ∈ Set.range (fun i => cellLevK S hA M C i (init p)) := by
        have hv : lastCoord p ∈ vfibK A (init p) := by
          rw [mem_vfibK, snocPt_init_lastCoord]
          exact hpA
        rwa [← hrange C hC (init p) hp1] at hv
      obtain ⟨i, hi⟩ := hmem
      have hgap : lastCoord p ∈ gapSetBC (fun i => cellLevK S hA M C i (init p)) j := hp2
      rw [← hi] at hgap
      exact gapSet_avoid_range (hstrict C hC (init p) hp1) j i hgap
  -- assemble
  refine ⟨Db.attach.biUnion (fun C => cylPieces (C : Set (Space K))
    (fun j => cellLevK S hA M (C : Set (Space K)) j)), ?_⟩
  refine glue_cellPartitions S (P := fun C => cylPieces C (fun j => cellLevK S hA M C j))
    hDbcell hDbdisj hDbcov ?_ ?_ ?_ ?_ hpartP
  · intro C hC Q hQ
    obtain ⟨d, hd⟩ := hDbcell C hC
    exact (cylinder_cellPartition S hd (hcont C hC) (hdefG C hC) (hdefL C hC) (hdefR C hC)
      (hstrict C hC)).1 Q hQ
  · intro C hC Q hQ Q' hQ' hne
    obtain ⟨d, hd⟩ := hDbcell C hC
    exact (cylinder_cellPartition S hd (hcont C hC) (hdefG C hC) (hdefL C hC) (hdefR C hC)
      (hstrict C hC)).2.1 Q hQ Q' hQ' hne
  · intro C hC p hp
    obtain ⟨d, hd⟩ := hDbcell C hC
    exact (cylinder_cellPartition S hd (hcont C hC) (hdefG C hC) (hdefL C hC) (hdefR C hC)
      (hstrict C hC)).2.2 p hp
  · intro C hC Q hQ p hp
    rw [mem_cylPieces] at hQ
    rcases hQ with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact hp.1
    · exact hp.1

/-- **The induction step from uniform finiteness plus the refined base decomposition.**  The
`m = 3` step is the case `K = 2`: its analytic input is `UF_2` (uniform finiteness over a
two-dimensional base) and its geometric input is `RefinedCD S 2`. -/
theorem cellDecomp_succ_of_uf_refined {K : ℕ}
    (hUF : ∀ Z : Set (Space (K + 1)), S.Definable (K + 1) Z →
      (∀ x : Space K, (vfibK Z x).Finite) →
        ∃ M : ℕ, ∀ x : Space K, (vfibK Z x).ncard ≤ M)
    (hR : RefinedCD S K) {A : Set (Space (K + 1))} (hA : S.Definable (K + 1) A)
    (hfin : ∀ x : Space K, (vfibK A x).Finite) :
    ∃ D : Finset (Set (Space (K + 1))), IsCellPartitionAdapted S (K + 1) D A := by
  obtain ⟨M, hM⟩ := hUF A hA hfin
  exact cellDecomp_succ_of_fibreBound_refined S hR hA hfin hM

end
end CountingOMinimal

namespace CountingOMinimal
noncomputable section

variable (S : OMinStructure)

/-! ## 7. The equivalence of the two targets -/

/-- The vertical fibre of `A ⊆ ℝ^{K+1}` as a set of reals is the image of its `Space 1` encoding. -/
theorem image_vfibK {K : ℕ} (A : Set (Space (K + 1))) (x : Space K) :
    (fun t : ℝ => (fun _ : Fin 1 => t)) '' (vfibK A x) = fiber A x := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    have h : snocPt x t ∈ A := mem_vfibK.mp ht
    rw [← pair_one_snocPt] at h
    exact h
  · intro hy
    have h : pair x y ∈ A := hy
    have h2 : snocPt x (y 0) ∈ A := by
      rw [← pair_one_snocPt, spaceOne_const y]
      exact h
    exact ⟨y 0, mem_vfibK.mpr h2, spaceOne_const y⟩

theorem finite_vfibK_iff {K : ℕ} (A : Set (Space (K + 1))) (x : Space K) :
    (vfibK A x).Finite ↔ (fiber A x).Finite := by
  rw [← image_vfibK A x]
  exact ⟨fun h => h.image _, fun h => h.of_finite_image
    (fun a _ b _ hab => by simpa using congrFun hab 0)⟩

theorem ncard_vfibK_eq {K : ℕ} (A : Set (Space (K + 1))) (x : Space K) :
    (vfibK A x).ncard = (fiber A x).ncard := by
  rw [← image_vfibK A x]
  exact (Set.ncard_image_of_injective _ (fun a b hab => by simpa using congrFun hab 0)).symm

/-- **Uniform finiteness over an `K`-dimensional base is equivalent to cell decomposition of
`Space (K+1)`** (for families with finite fibres), given the refined decomposition of the base.

One direction is `cellDecomp_succ_of_fibreBound_refined`; the other is the counting
`ncard_fiber_le_card_of_adapted` (the bound is the number of cells), which needs no uniform
finiteness at all.  So `UF_K` is not a weaker target than `CD_{K+1}`: it is exactly as hard.
At `K = 2` this says `UF_2 ↔ CD_3`. -/
theorem uf_iff_cd_succ {K : ℕ} (hK : 0 < K) (hR : RefinedCD S K) :
    (∀ Z : Set (Space (K + 1)), S.Definable (K + 1) Z →
        (∀ x : Space K, (vfibK Z x).Finite) →
          ∃ M : ℕ, ∀ x : Space K, (vfibK Z x).ncard ≤ M)
      ↔ (∀ A : Set (Space (K + 1)), S.Definable (K + 1) A →
          (∀ x : Space K, (vfibK A x).Finite) →
            ∃ D : Finset (Set (Space (K + 1))), IsCellPartitionAdapted S (K + 1) D A) := by
  constructor
  · intro hUF A hA hfin
    obtain ⟨M, hM⟩ := hUF A hA hfin
    exact cellDecomp_succ_of_fibreBound_refined S hR hA hfin hM
  · intro hCD Z hZ hfin
    obtain ⟨D, hcell, hdisj, hcov, hpart⟩ := hCD Z hZ hfin
    refine ⟨D.card, fun x => ?_⟩
    rw [ncard_vfibK_eq]
    exact ncard_fiber_le_card_of_adapted (S := S) hK
      (fun y => (finite_vfibK_iff Z y).mp (hfin y)) hcell hcov hpart x

end
end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.definable_countLtK
#print axioms CountingOMinimal.countLtK_iff
#print axioms CountingOMinimal.definable_enumSetK
#print axioms CountingOMinimal.mem_projSpace_enumSetK
#print axioms CountingOMinimal.exists_enumK
#print axioms CountingOMinimal.enumFunK_spec
#print axioms CountingOMinimal.dmapOn_coord
#print axioms CountingOMinimal.levelFunK_graph_univ
#print axioms CountingOMinimal.levelFunK_graph_definable
#print axioms CountingOMinimal.levelFunK_definableMap
#print axioms CountingOMinimal.fibCountK_spec
#print axioms CountingOMinimal.cellDecomp_succ_of_fibreBound_refined
#print axioms CountingOMinimal.cellDecomp_succ_of_uf_refined
#print axioms CountingOMinimal.uf_iff_cd_succ
#print axioms CountingOMinimal.ncard_vfibK_eq
#print axioms CountingOMinimal.RefinedCD

namespace CountingOMinimal
noncomputable section

variable (S : OMinStructure)

/-! ## 8. The refined decomposition hypothesis at `K = 1` is a theorem

`RefinedCD S 2` is the residual hypothesis of the `m = 3` step.  Its `K = 1` analogue is provable
outright, which shows that the hypothesis is the right shape: the sets and the functions are
adapted by *one* decomposition, the functions being handled through the finiteness of their
discontinuity sets (`finite_discontinuities`, one-dimensional o-minimality) plus the fact that a
cell of `Space 1` inside a finite set is a point. -/

/-- The graph of a definable `Space 1`-valued map, as a `graphF`. -/
theorem graphF_of_isDefinableMap {g : Space 1 → ℝ}
    (hg : S.IsDefinableMap (fun x : Space 1 => (fun _ : Fin 1 => g x))) :
    S.Definable 2 (graphF (fun t : ℝ => g (fun _ : Fin 1 => t))) := by
  have hset : graphF (fun t : ℝ => g (fun _ : Fin 1 => t))
      = graphOf (fun x : Space 1 => (fun _ : Fin 1 => g x)) := by
    ext p
    simp only [graphF, graphOf, Set.mem_ofPred_eq, fst_eq_init', snd_eq_last']
    constructor
    · intro h
      funext i
      rw [init_two, lastCoord_two]
      exact h.symm
    · intro h
      have h0 := congrFun h 0
      rw [init_two, lastCoord_two] at h0
      exact h0.symm
  rw [hset]
  exact hg

/-- **The refined base decomposition at `K = 1`.** -/
theorem refinedCD_one : RefinedCD S 1 := by
  intro ι _ F hF κ _ g hg
  classical
  -- the discontinuity set of each `g j`, as a subset of `Space 1`
  set Dg : κ → Set (Space 1) :=
    fun j => discPoints (fun t : ℝ => g j (fun _ : Fin 1 => t)) with hDg
  have hDgdef : ∀ j, S.Definable 1 (Dg j) :=
    fun j => definable_discPoints S (graphF_of_isDefinableMap S (hg j))
  -- one cut adapted to all the sets `F i` and all the discontinuity sets
  obtain ⟨D, hDcell, hDdisj, hDcov, hDpart⟩ :=
    theorem36_one_family S (Sum.elim F Dg)
      (fun p => by
        rcases p with i | j
        · exact hF i
        · exact hDgdef j)
  intro P hP
  refine ⟨D, hDcell, hDdisj, hDcov, ?_, ?_⟩
  · intro i C hC
    exact hDpart (Sum.inl i) C hC
  · intro j C hC _
    have hpart := hDpart (Sum.inr j) C hC
    obtain ⟨d, hd⟩ := hDcell C hC
    rcases isCell_one_cases hd with ⟨r, hr⟩ | ⟨l, u, hlu, hr⟩
    · -- a point cell: every function is continuous on a singleton
      have hsingle : C = {(fun _ : Fin 1 => r)} := by
        rw [hr]
        ext y
        simp only [singl, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · intro h
          funext i
          rw [Subsingleton.elim i 0]
          exact h
        · rintro rfl
          rfl
      rw [hsingle]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      exact hy ▸ continuousWithinAt_singleton
    · -- an interval cell: it cannot lie inside a finite discontinuity set
      have hdis : Disjoint C (Dg j) := by
        rcases hpart with hsub | hdis
        · exfalso
          have hsubI : {t : ℝ | l < (t : EReal) ∧ (t : EReal) < u} ⊆
              {t : ℝ | ¬ ContinuousAt (fun t : ℝ => g j (fun _ : Fin 1 => t)) t} := by
            intro t ht
            have hmem : (fun _ : Fin 1 => t) ∈ C := by rw [hr]; exact ht
            have hmemD : (fun _ : Fin 1 => t) ∈ Dg j := hsub hmem
            rw [hDg, mem_discPoints] at hmemD
            exact not_continuousAt_iff.mpr hmemD
          exact infinite_fiber_EReal hlu
            ((finite_discontinuities S (graphF_of_isDefinableMap S (hg j))).subset hsubI)
        · exact hdis
      intro x hx
      have hxD : x ∉ Dg j := fun h => Set.disjoint_left.mp hdis hx h
      rw [hDg, ← spaceOne_const x, mem_discPoints] at hxD
      have hcont : ContinuousAt (fun t : ℝ => g j (fun _ : Fin 1 => t)) (x 0) :=
        not_not.mp (fun h => hxD (not_continuousAt_iff.mp h))
      have hcomp : ContinuousAt (fun y : Space 1 =>
          (fun t : ℝ => g j (fun _ : Fin 1 => t)) (y 0)) x :=
        ContinuousAt.comp (f := fun y : Space 1 => y 0) (x := x) hcont
          (continuous_apply (0 : Fin 1)).continuousAt
      have hceq : g j = fun y : Space 1 =>
          (fun t : ℝ => g j (fun _ : Fin 1 => t)) (y 0) := by
        funext y
        rw [← spaceOne_const y]
      rw [hceq]
      exact hcomp.continuousWithinAt

/-- **Theorem 3.6 at `n = 2` rederived from the same interface**: `UF_1` (proved in the tree)
plus `RefinedCD S 1` (proved above) give cell decomposition of `ℝ²`.  This is the consistency
check for the `m = 3` step: the same construction, at `K = 1`, reproduces a theorem that is
already known. -/
theorem cellDecomp_two_via_refined
    (hUF : ∀ Z : Set (Space (1 + 1)), S.Definable (1 + 1) Z →
      (∀ x : Space 1, (vfibK Z x).Finite) →
        ∃ M : ℕ, ∀ x : Space 1, (vfibK Z x).ncard ≤ M)
    {A : Set (Space (1 + 1))} (hA : S.Definable (1 + 1) A)
    (hfin : ∀ x : Space 1, (vfibK A x).Finite) :
    ∃ D : Finset (Set (Space (1 + 1))), IsCellPartitionAdapted S (1 + 1) D A :=
  cellDecomp_succ_of_uf_refined S (K := 1) hUF (refinedCD_one S) hA hfin

end
end CountingOMinimal

namespace CountingOMinimal
noncomputable section

variable (S : OMinStructure)

/-- At `K = 1` the two spellings of the vertical fibre agree. -/
theorem vfibK_eq_vfib {A : Set (Space 2)} (x : Space 1) : vfibK A x = vfib A x := by
  ext y
  rw [mem_vfibK, mem_vfib]

/-- **Cell decomposition of `ℝ²` rederived unconditionally** from the tree's `u1_target`
(uniform finiteness over a one-dimensional base) and `refinedCD_one`, through the same induction
step that gives `ℝ³`.  This is the consistency check: at `K = 1` the interface reproduces a
theorem the tree already has, so `RefinedCD S 2` is the only new ingredient at `m = 3`. -/
theorem cellDecomp_two_via_refined_unconditional {A : Set (Space (1 + 1))}
    (hA : S.Definable (1 + 1) A) (hfin : ∀ x : Space 1, (vfibK A x).Finite) :
    ∃ D : Finset (Set (Space (1 + 1))), IsCellPartitionAdapted S (1 + 1) D A :=
  cellDecomp_succ_of_uf_refined S (K := 1)
    (fun Z hZ hf => by
      obtain ⟨M, hM⟩ := u1_target S Z hZ (fun x => by
        rw [← vfibK_eq_vfib x]
        exact hf x)
      exact ⟨M, fun x => by rw [vfibK_eq_vfib x]; exact hM x⟩)
    (refinedCD_one S) hA hfin

end
end CountingOMinimal

#print axioms CountingOMinimal.graphF_of_isDefinableMap
#print axioms CountingOMinimal.refinedCD_one
#print axioms CountingOMinimal.cellDecomp_two_via_refined
#print axioms CountingOMinimal.cellDecomp_two_via_refined_unconditional

namespace CountingOMinimal
noncomputable section

variable (S : OMinStructure)

/-! ## 9. The named targets at `m = 3`

`UF2` is the task's `UF_2`: families of real fibres over the two-dimensional base `ℝ²` are
uniformly bounded.  `CD3fin` is cell decomposition of `ℝ³` for families with finite fibres — the
finite-fibre half of `CD_3`, which is the half the repository's own `theorem36_two_unconditional`
covers at `n = 2`. -/

/-- **`UF_2`**: uniform finiteness of the vertical fibre cardinalities over `ℝ²`. -/
def UF2 (S : OMinStructure) : Prop :=
  ∀ Z : Set (Space 3), S.Definable 3 Z → (∀ x : Space 2, (vfibK Z x).Finite) →
    ∃ M : ℕ, ∀ x : Space 2, (vfibK Z x).ncard ≤ M

/-- **`CD_3` for finite fibres**: cell decomposition of `ℝ³` for every definable `A ⊆ ℝ³` whose
vertical fibres over `ℝ²` are finite. -/
def CD3fin (S : OMinStructure) : Prop :=
  ∀ A : Set (Space 3), S.Definable 3 A → (∀ x : Space 2, (vfibK A x).Finite) →
    ∃ D : Finset (Set (Space 3)), IsCellPartitionAdapted S 3 D A

/-- **Cell decomposition of `ℝ³` from `UF_2` and the refined decomposition of `ℝ²`.**
This is the `m = 3` step, with the two ingredients of the task made explicit: uniform finiteness
over the two-dimensional base, and piecewise continuity plus finite-family adaptation on it. -/
theorem cd3_of_uf2_refined (hR : RefinedCD S 2) (hUF : UF2 S) : CD3fin S :=
  fun _ hA hfin => cellDecomp_succ_of_uf_refined S (K := 2) hUF hR hA hfin

/-- **`UF_2` and `CD_3` (finite fibres) are equivalent**, given the refined decomposition of
`ℝ²`.  So `UF_2` is not a weaker target than the `m = 3` step: proving `UF_2` is exactly as hard
as proving `CD_3`. -/
theorem uf2_iff_cd3fin (hR : RefinedCD S 2) : UF2 S ↔ CD3fin S :=
  uf_iff_cd_succ S (K := 2) (by omega) hR

end
end CountingOMinimal

#print axioms CountingOMinimal.UF2
#print axioms CountingOMinimal.CD3fin
#print axioms CountingOMinimal.cd3_of_uf2_refined
#print axioms CountingOMinimal.uf2_iff_cd3fin
