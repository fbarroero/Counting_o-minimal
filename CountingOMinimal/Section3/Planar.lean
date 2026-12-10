/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

Member m5 of swarm smxd04pvv, direction d6.

Theorem 3.6 of Barroero--Widmer at `n = 2`, from a uniform bound on the vertical fibres.
-/
import CountingOMinimal.Section3.CellFibre
import CountingOMinimal.Section3.Continuity
import CountingOMinimal.Section3.FibreCard
import CountingOMinimal.Section3.Prop314
import CountingOMinimal.Section3.CellsDefinable
import CountingOMinimal.Section3.Obstructions

open Set Function

namespace CountingOMinimal
noncomputable section

variable (S : OMinStructure)

/-- `Fin 1` is a subsingleton, so a function depending only on `x 0` is `x`. -/
theorem spaceOne_const (x : Space 1) : (fun _ : Fin 1 => x 0) = x := by
  funext i
  exact congrArg x (Subsingleton.elim _ _)

/-! ## 1. The vertical fibre as a set of reals -/

/-- The vertical fibre of `A ⊆ ℝ²` over `x ∈ ℝ`. -/
def vfib (A : Set (Space 2)) (x : Space 1) : Set ℝ := fibSet (Z := A) (x 0)

theorem mem_vfib {A : Set (Space 2)} {x : Space 1} {y : ℝ} :
    y ∈ vfib A x ↔ snocPt x y ∈ A := by
  rw [vfib, fibSet, mem_ofPred_eq, spaceOne_const]

/-! ## 1'. The fibre-count sublevel sets -/

/-- "The fibre has fewer than `N` points". -/
def countLt (A : Set (Space 2)) (N : ℕ) : Set (Space 1) :=
  {x | ¬ ∃ z : Fin N → ℝ,
    (∀ i, z i ∈ vfib A x) ∧ (∀ i j : Fin N, i ≠ j → z i ≠ z j)}

theorem definable_countLt {A : Set (Space 2)} (hA : S.Definable 2 A) (N : ℕ) :
    S.Definable 1 (countLt A N) := by
  have h := fibSet_atMost_definable S hA N
  convert h using 2
  ext x
  simp only [countLt, vfib]

/-- "The fibre has exactly `m` points". -/
def countEq (A : Set (Space 2)) (m : ℕ) : Set (Space 1) :=
  countLt A (m + 1) ∩ (countLt A m)ᶜ

theorem definable_countEq {A : Set (Space 2)} (hA : S.Definable 2 A) (m : ℕ) :
    S.Definable 1 (countEq A m) :=
  lemma_3_1_i_proof S (definable_countLt S hA (m + 1))
    (S.definable_compl 1 (definable_countLt S hA m))

/-! ## 2. Finite-set preparation -/

/-- A finite set of reals with at least `N` points contains an injective `N`-tuple. -/
theorem exists_inj_of_ncard_le {F : Set ℝ} (hF : F.Finite) {N : ℕ} (hN : N ≤ F.ncard) :
    ∃ z : Fin N → ℝ, Function.Injective z ∧ ∀ i, z i ∈ F := by
  classical
  have hcard : hF.toFinset.card = F.ncard := (Set.ncard_eq_toFinset_card F hF).symm
  refine ⟨fun i => hF.toFinset.orderEmbOfFin hcard (Fin.castLE hN i), ?_, ?_⟩
  · intro i j hij
    have h2 : Fin.castLE hN i = Fin.castLE hN j :=
      (hF.toFinset.orderEmbOfFin hcard).injective hij
    exact Fin.ext (by simpa using congrArg Fin.val h2)
  · intro i
    exact hF.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ _ _)

/-- A finite set of reals of cardinality `m` has a strictly increasing enumeration by `Fin m`. -/
theorem exists_strictMono_enum {F : Set ℝ} (hF : F.Finite) {m : ℕ} (hm : F.ncard = m) :
    ∃ z : Fin m → ℝ, StrictMono z ∧ ∀ i, z i ∈ F := by
  classical
  have hcard : hF.toFinset.card = m := by rw [← hm]; exact (Set.ncard_eq_toFinset_card F hF).symm
  refine ⟨fun i => hF.toFinset.orderEmbOfFin hcard i,
    (hF.toFinset.orderEmbOfFin hcard).strictMono, ?_⟩
  intro i
  exact hF.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ _ _)

/-- A strictly increasing `m`-tuple of points of a finite set of cardinality `m` enumerates it. -/
theorem range_eq_of_strictMono {F : Set ℝ} (hF : F.Finite) {m : ℕ} (hm : F.ncard = m)
    {z : Fin m → ℝ} (hz : StrictMono z) (hzm : ∀ i, z i ∈ F) : Set.range z = F := by
  refine Set.eq_of_subset_of_ncard_le (Set.range_subset_iff.mpr hzm) ?_ hF
  have h1 : (Set.range z).ncard = m := by
    have hrange : Set.range z = ((Finset.univ.image z : Finset ℝ) : Set ℝ) := by
      ext y; simp
    rw [hrange, Set.ncard_coe_finset, Finset.card_image_of_injective _ hz.injective,
      Finset.card_univ, Fintype.card_fin]
  rw [h1, hm]

/-! ## 3. The fibre count and the sublevel sets -/

/-- `countLt A N` says: the fibre `A_x` has fewer than `N` points. -/
theorem countLt_iff {A : Set (Space 2)} {x : Space 1} (hfin : (vfib A x).Finite) (N : ℕ) :
    x ∈ countLt A N ↔ (vfib A x).ncard < N := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    obtain ⟨z, hz, hzm⟩ := exists_inj_of_ncard_le hfin hlt
    exact h ⟨z, hzm, fun i j hij heq => hij (hz heq)⟩
  · rintro h ⟨z, hzm, hz⟩
    have hle : (Set.range z).ncard ≤ (vfib A x).ncard :=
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

theorem countEq_iff {A : Set (Space 2)} {x : Space 1} (hfin : (vfib A x).Finite) (m : ℕ) :
    x ∈ countEq A m ↔ (vfib A x).ncard = m := by
  rw [countEq, Set.mem_inter_iff, Set.mem_compl_iff, countLt_iff hfin, countLt_iff hfin]
  omega

/-! ## 4. Strictly increasing enumerations of the fibre, definably in the parameter -/

/-- `init` of a point of `Space 2` is the constant function at its first coordinate. -/
theorem init_two (p : Space 2) : init p = fun _ : Fin 1 => p 0 := by
  funext i
  exact congrArg p (Fin.ext (by simp))

/-- The index map `Fin (1+m) → Fin (2+m)` inserting the fibre coordinate `1`:
`(p 0, z 0, …, z (m-1)) ↦ (p 0, p 1, z 0, …, z (m-1))`. -/
def insIdx (m : ℕ) : Fin (1 + m) → Fin (2 + m) :=
  fun i => if h : (i : ℕ) = 0 then ⟨0, by omega⟩ else ⟨(i : ℕ) + 1, by omega⟩

theorem fst_coordMap_insIdx {m : ℕ} (q : Space (2 + m)) :
    fst (coordMap (insIdx m) q) = fun _ : Fin 1 => q 0 := by
  funext i
  rw [Subsingleton.elim i 0]
  simp [fst, coordMap_apply, insIdx]

theorem snd_coordMap_insIdx {m : ℕ} (q : Space (2 + m)) :
    snd (coordMap (insIdx m) q) = fun j : Fin m => q (Fin.natAdd 2 j) := by
  funext j
  have h1 : insIdx m (Fin.natAdd 1 j) = Fin.natAdd 2 j := by
    rw [insIdx, dite_eq_right (by simp)]
    exact Fin.ext (by simp [Fin.natAdd]; omega)
  exact congrArg q h1

/-- The set of strictly increasing enumerations of the fibre `A_x`, as a subset of
`ℝ × ℝ^m = Space (1+m)`. -/
def enumSet (A : Set (Space 2)) (m : ℕ) : Set (Space (1 + m)) :=
  {p | StrictMono (snd p) ∧ ∀ i : Fin m, snocPt (fst p) (snd p i) ∈ A}

/-- `{(p,z) : (x,y) × ℝ^m : z is a strictly increasing enumeration of A_x}` is definable. -/
theorem definable_enumSet {A : Set (Space 2)} (hA : S.Definable 2 A) (m : ℕ) :
    S.Definable (1 + m) (enumSet A m) := by
  classical
  -- the "all entries in the fibre" part, as in `fiberBig_definable`
  have hmem : S.Definable (1 + m)
      {p : Space (1 + m) | ∀ i : Fin m, snocPt (fst p) (snd p i) ∈ A} := by
    have h := definable_biInter S (Finset.univ : Finset (Fin m))
      (fun i => {p : Space (1 + m) | snocPt (fst p) (snd p i) ∈ A}) ?_
    · convert h using 2
      ext p
      simp
    · intro i _
      have hpre := definable_coordMap_preimage S (bigIdx 1 m i) hA
      convert hpre using 2
      ext p
      rw [coordMap_bigIdx]
  -- the strict monotonicity part
  have hmono : S.Definable (1 + m) {p : Space (1 + m) | StrictMono (snd p)} := by
    have hset : {p : Space (1 + m) | StrictMono (snd p)}
        = {p : Space (1 + m) | ∀ i j : Fin m, i < j → snd p i < snd p j} := rfl
    rw [hset]
    have h := definable_biInter S (Finset.univ : Finset (Fin m × Fin m))
      (fun ij => {p : Space (1 + m) | ij.1 < ij.2 → snd p ij.1 < snd p ij.2}) ?_
    · convert h using 2
      ext p
      simp [Set.mem_iInter]
    · intro ij _
      by_cases hlt : ij.1 < ij.2
      · have hset : {p : Space (1 + m) | ij.1 < ij.2 → snd p ij.1 < snd p ij.2}
            = {p : Space (1 + m) | p (Fin.natAdd 1 ij.1) < p (Fin.natAdd 1 ij.2)} := by
          ext p
          simp [hlt, snd]
        rw [hset]
        exact def_coord_lt S (Fin.natAdd 1 ij.1) (Fin.natAdd 1 ij.2)
      · have hset : {p : Space (1 + m) | ij.1 < ij.2 → snd p ij.1 < snd p ij.2} = univ := by
          ext p
          simp [hlt]
        rw [hset]
        exact definable_univ S (1 + m)
  exact lemma_3_1_i_proof S hmono hmem

theorem mem_projSpace_enumSet {A : Set (Space 2)} {m : ℕ} {x : Space 1} :
    x ∈ projSpace (enumSet A m) ↔
      ∃ z : Space m, StrictMono z ∧ ∀ i : Fin m, snocPt x (z i) ∈ A := by
  constructor
  · intro hx
    obtain ⟨q, hq, hfst⟩ := hx
    refine ⟨snd q, hq.1, ?_⟩
    have h := hq.2
    rw [hfst] at h
    exact h
  · rintro ⟨z, hz, hzm⟩
    exact ⟨pair x z, ⟨by simpa using hz, by simpa using hzm⟩, by simp⟩

/-! ## 5. The level functions and the definability of their graphs -/

/-- The `j`-th coordinate of a definable map `Space 1 → Space m` has a definable graph. -/
theorem definable_coordGraph {m : ℕ} {zeta : Space 1 → Space m}
    (hzeta : S.IsDefinableMap zeta) (j : Fin m) :
    S.Definable 2 {p : Space 2 | lastCoord p = zeta (init p) j} := by
  classical
  have h1 : S.Definable (2 + m)
      {q : Space (2 + m) | coordMap (insIdx m) q ∈ graphOf zeta} :=
    definable_coordMap_preimage S (insIdx m) hzeta
  have h2 : S.Definable (2 + m)
      {q : Space (2 + m) | q (Fin.natAdd 2 j) = lastCoord (fst q)} := by
    have h := S.definable_eq (2 + m) (Fin.natAdd 2 j) (Fin.castAdd m (1 : Fin 2))
    convert h using 2
    ext q
    simp [lastCoord, fst]
  have hW : S.Definable (2 + m)
      {q : Space (2 + m) | coordMap (insIdx m) q ∈ graphOf zeta ∧
        q (Fin.natAdd 2 j) = lastCoord (fst q)} := by
    have h := lemma_3_1_i_proof S h1 h2
    convert h using 2
    ext q
    simp
  have hproj := definable_projLast S m hW
  have hset : {p : Space 2 | ∃ z : Space m, pair p z ∈
        {q : Space (2 + m) | coordMap (insIdx m) q ∈ graphOf zeta ∧
          q (Fin.natAdd 2 j) = lastCoord (fst q)}}
      = {p : Space 2 | lastCoord p = zeta (init p) j} := by
    ext p
    constructor
    · rintro ⟨z, h1, h2⟩
      simp only [mem_ofPred_eq]
      have hf : fst (coordMap (insIdx m) (pair p z)) = fun _ : Fin 1 => p 0 :=
        fst_coordMap_insIdx _
      have hs : snd (coordMap (insIdx m) (pair p z))
          = fun i : Fin m => (pair p z) (Fin.natAdd 2 i) := snd_coordMap_insIdx _
      have hg := h1
      simp only [graphOf, mem_ofPred_eq] at hg
      rw [hf, hs] at hg
      have e1 : (pair p z) (Fin.natAdd 2 j) = z j := by
        change Fin.append p z (Fin.natAdd 2 j) = z j
        exact Fin.append_right p z j
      have e2 : lastCoord (fst (pair p z)) = lastCoord p := by rw [fst_pair]
      have h4 : z j = lastCoord p := by rw [← e1, ← e2]; exact h2
      rw [init_two]
      calc lastCoord p = z j := h4.symm
        _ = (pair p z) (Fin.natAdd 2 j) := e1.symm
        _ = zeta (fun _ : Fin 1 => p 0) j := (congrFun hg j).symm
    · intro hp
      simp only [mem_ofPred_eq] at hp ⊢
      have hinit : init p = fun _ : Fin 1 => p 0 := init_two p
      refine ⟨zeta (fun _ : Fin 1 => p 0), ?_, ?_⟩
      · simp only [graphOf, mem_ofPred_eq]
        rw [fst_coordMap_insIdx, snd_coordMap_insIdx]
        funext i
        change zeta (fun _ : Fin 1 => p 0) i
          = Fin.append p (zeta (fun _ : Fin 1 => p 0)) (Fin.natAdd 2 i)
        exact (Fin.append_right p (zeta (fun _ : Fin 1 => p 0)) i).symm
      · have hp' : lastCoord p = zeta (fun _ : Fin 1 => p 0) j := by rwa [hinit] at hp
        rw [fst_pair]
        change Fin.append p (zeta (fun _ : Fin 1 => p 0)) (Fin.natAdd 2 j) = lastCoord p
        rw [Fin.append_right]
        exact hp'.symm
  rwa [hset] at hproj

/-- **The enumeration of the fibre, uniformly in the parameter**: for every `m` there is a
definable map `Space 1 → Space m` which, over each parameter whose fibre has `m` points,
strictly increasingly enumerates that fibre. -/
theorem exists_enum {A : Set (Space 2)} (hA : S.Definable 2 A) (m : ℕ) :
    ∃ zeta : Space 1 → Space m, S.IsDefinableMap zeta ∧
      ∀ x : Space 1, (vfib A x).Finite → (vfib A x).ncard = m →
        StrictMono (zeta x) ∧ Set.range (zeta x) = vfib A x := by
  obtain ⟨f, hfd, hfsec⟩ := Prop314.proposition_3_14_proof S (definable_enumSet S hA m)
  refine ⟨f, hfd, fun x hfin hm => ?_⟩
  have hne : x ∈ projSpace (enumSet A m) := by
    rw [mem_projSpace_enumSet]
    obtain ⟨z, hz, hzm⟩ := exists_strictMono_enum hfin hm
    exact ⟨z, hz, fun i => mem_vfib.mp (hzm i)⟩
  have hmem := hfsec x hne
  have hmono : StrictMono (f x) := by simpa using hmem.1
  have hmemA : ∀ i : Fin m, f x i ∈ vfib A x := by
    intro i
    exact mem_vfib.mpr (by simpa using hmem.2 i)
  exact ⟨hmono, range_eq_of_strictMono hfin hm hmono hmemA⟩

/-- The chosen enumeration map. -/
def enumFun {A : Set (Space 2)} (hA : S.Definable 2 A) (m : ℕ) : Space 1 → Space m :=
  (exists_enum S hA m).choose

theorem enumFun_definable {A : Set (Space 2)} (hA : S.Definable 2 A) (m : ℕ) :
    S.IsDefinableMap (enumFun S hA m) :=
  (exists_enum S hA m).choose_spec.1

theorem enumFun_spec {A : Set (Space 2)} (hA : S.Definable 2 A) (m : ℕ) {x : Space 1}
    (hfin : (vfib A x).Finite) (hm : (vfib A x).ncard = m) :
    StrictMono (enumFun S hA m x) ∧ Set.range (enumFun S hA m x) = vfib A x :=
  (exists_enum S hA m).choose_spec.2 x hfin hm

/-- The `j`-th level function. -/
def levelFun {A : Set (Space 2)} (hA : S.Definable 2 A) (m : ℕ) (j : Fin m) (x : Space 1) : ℝ :=
  enumFun S hA m x j

/-- The `j`-th level function, read as a function of one real variable. -/
def levelReal {A : Set (Space 2)} (hA : S.Definable 2 A) (m : ℕ) (j : Fin m) : ℝ → ℝ :=
  fun t => levelFun S hA m j (fun _ : Fin 1 => t)

theorem levelReal_graphF {A : Set (Space 2)} (hA : S.Definable 2 A) (m : ℕ) (j : Fin m) :
    graphF (levelReal S hA m j)
      = {p : Space 2 | lastCoord p = enumFun S hA m (init p) j} := by
  ext p
  have h1 : lastCoord p = p 1 := rfl
  simp only [graphF, mem_ofPred_eq, levelReal, levelFun, init_two, h1]

theorem levelReal_definable {A : Set (Space 2)} (hA : S.Definable 2 A) (m : ℕ) (j : Fin m) :
    S.Definable 2 (graphF (levelReal S hA m j)) := by
  rw [levelReal_graphF]
  exact definable_coordGraph S (enumFun_definable S hA m) j

theorem levelReal_finite_disc {A : Set (Space 2)} (hA : S.Definable 2 A) (m : ℕ) (j : Fin m) :
    {x : ℝ | ¬ ContinuousAt (levelReal S hA m j) x}.Finite :=
  finite_discontinuities S (levelReal_definable S hA m j)

/-! ## 5'. The vertical fibre in the `Space 1` encoding -/

/-- The `Space 1` encoding of the vertical fibre. -/
abbrev fib1 (A : Set (Space 2)) (x : Space 1) : Set (Space 1) := fiber (m := 1) (n := 1) A x

/-- The vertical fibre of `A` as a set of reals is the image of its `Space 1` encoding. -/
theorem image_vfib (A : Set (Space 2)) (x : Space 1) :
    (fun t : ℝ => (fun _ : Fin 1 => t)) '' (vfib A x) = fib1 A x := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    have h : snocPt x t ∈ A := mem_vfib.mp ht
    rw [← pair_one_snocPt] at h
    exact h
  · intro hy
    have h : pair x y ∈ A := hy
    have h2 : snocPt x (y 0) ∈ A := by
      rw [← pair_one_snocPt, spaceOne_const y]
      exact h
    exact ⟨y 0, mem_vfib.mpr h2, spaceOne_const y⟩

theorem finite_vfib_iff (A : Set (Space 2)) (x : Space 1) :
    (vfib A x).Finite ↔ (fib1 A x).Finite := by
  rw [← image_vfib A x]
  exact ⟨fun h => h.image _, fun h => h.of_finite_image
    (fun a _ b _ hab => by simpa using congrFun hab 0)⟩

theorem ncard_vfib_eq (A : Set (Space 2)) (x : Space 1) :
    (vfib A x).ncard = (fib1 A x).ncard := by
  rw [← image_vfib A x]
  exact (Set.ncard_image_of_injective _
    (fun a b hab => by simpa using congrFun hab 0)).symm

/-! ## 6. The cell decomposition of `ℝ²` -/

/-- `snocPt` of the initial coordinates and the last coordinate is the point itself. -/
theorem snocPt_init_lastCoord_m5 (p : Space 2) : snocPt (init p) (lastCoord p) = p := by
  rw [Prop314.snocPt_eq_iff]
  exact ⟨rfl, rfl⟩

/-- The finite family of definable subsets of the base to which the base partition is adapted:
the sublevel sets of the fibre cardinality and the discontinuity sets of the level functions. -/
def baseFam (S : OMinStructure) {A : Set (Space 2)} (hA : S.Definable 2 A) (M : ℕ) :
    (Fin (M + 1) ⊕ (Σ m : Fin (M + 1), Fin m)) → Set (Space 1) :=
  fun i => match i with
    | Sum.inl m => countLt A (m.val + 1)
    | Sum.inr p => {x : Space 1 | ¬ ContinuousAt (levelReal S hA p.1.val p.2) (x 0)}

/-- The number of points in the fibres over a set `C` of parameters (well defined, and equal to
the fibre cardinality, when `C` is a cell of a partition adapted to the level sets). -/
noncomputable def fibCount (A : Set (Space 2)) (M : ℕ) (C : Set (Space 1)) : ℕ := by
  classical
  exact if h : ∃ m : ℕ, m ≤ M ∧ C ⊆ countLt A (m + 1) then Nat.find h else 0

theorem fibCount_spec {A : Set (Space 2)} {M : ℕ} {C : Set (Space 1)}
    (h : ∃ m : ℕ, m ≤ M ∧ C ⊆ countLt A (m + 1)) :
    fibCount A M C ≤ M ∧ C ⊆ countLt A (fibCount A M C + 1) := by
  classical
  unfold fibCount
  rw [dite_eq_left h]
  exact Nat.find_spec h

theorem fibCount_min {A : Set (Space 2)} {M : ℕ} {C : Set (Space 1)}
    (h : ∃ m : ℕ, m ≤ M ∧ C ⊆ countLt A (m + 1)) {m : ℕ} (hm : m < fibCount A M C) :
    ¬ (C ⊆ countLt A (m + 1)) := by
  classical
  unfold fibCount at hm
  rw [dite_eq_left h] at hm
  intro hCsub
  exact Nat.find_min h hm ⟨by have := (Nat.find_spec h).1; omega, hCsub⟩

/-- The `j`-th level function over the set `C` of parameters. -/
def cellLev (S : OMinStructure) {A : Set (Space 2)} (hA : S.Definable 2 A) (M : ℕ)
    (C : Set (Space 1)) (j : Fin (fibCount A M C)) (x : Space 1) : ℝ :=
  levelFun S hA (fibCount A M C) j x

theorem cellLev_eq (S : OMinStructure) {A : Set (Space 2)} (hA : S.Definable 2 A) (M : ℕ)
    (C : Set (Space 1)) (j : Fin (fibCount A M C)) (x : Space 1) :
    cellLev S hA M C j x = enumFun S hA (fibCount A M C) x j := rfl

/-- **Theorem 3.6 at `n = 2`**, conditional on a uniform bound on the vertical fibres of `A`. -/
theorem theorem36_two_of_fibre_bound {A : Set (Space 2)} (hA : S.Definable 2 A)
    (hfin : ∀ x : Space 1, (vfib A x).Finite) {M : ℕ}
    (hM : ∀ x : Space 1, (vfib A x).ncard ≤ M) :
    ∃ D : Finset (Set (Space 2)), IsCellPartitionAdapted S 2 D A := by
  classical
  -- the finite family of definable subsets of the base to which the partition is adapted
  have hfamdef : ∀ i, S.Definable 1 (baseFam S hA M i) := by
    intro i
    rcases i with m | ⟨m, j⟩
    · have hval : baseFam S hA M (Sum.inl m) = countLt A (m.val + 1) := rfl
      rw [hval]
      exact definable_countLt S hA (m.val + 1)
    · have h := definable_discPoints S (levelReal_definable S hA m.val j)
      have hset : discPoints (levelReal S hA m.val j)
          = {x : Space 1 | ¬ ContinuousAt (levelReal S hA m.val j) (x 0)} := by
        ext z
        rw [← spaceOne_const z, mem_discPoints]
        simp only [Set.mem_ofPred_eq]
        rw [not_continuousAt_iff]
      rw [hset] at h
      exact h
  obtain ⟨Db, hDbcell, hDbdisj, hDbcov, hDbpart⟩ :=
    theorem36_one_family S (baseFam S hA M) hfamdef
  -- the whole base is covered by `countLt A (M+1)`
  have htop : countLt A (M + 1) = univ := by
    ext x
    rw [countLt_iff (hfin x) (M + 1)]
    exact iff_true_intro (Nat.lt_succ_of_le (hM x))
  have hEx : ∀ C : Set (Space 1), ∃ m : ℕ, m ≤ M ∧ C ⊆ countLt A (m + 1) := by
    intro C
    exact ⟨M, le_rfl, by rw [htop]; exact Set.subset_univ C⟩
  -- each cell of `Db` sits inside `countEq A (fibCount A M C)`
  have hCEq : ∀ C ∈ Db, C ⊆ countEq A (fibCount A M C) := by
    intro C hC x hx
    refine ⟨(fibCount_spec (hEx C)).2 hx, ?_⟩
    rcases Nat.eq_zero_or_pos (fibCount A M C) with h0 | hpos
    · have hnil : countLt A 0 = (∅ : Set (Space 1)) := by
        ext y
        simp [countLt]
      rw [h0, hnil]
      exact Set.notMem_empty x
    · obtain ⟨m, hm⟩ : ∃ m, fibCount A M C = m + 1 := ⟨fibCount A M C - 1, by omega⟩
      have hpart := hDbpart (Sum.inl ⟨m, by have := (fibCount_spec (hEx C)).1; omega⟩)
      have hfamval : baseFam S hA M (Sum.inl ⟨m,
          by have := (fibCount_spec (hEx C)).1; omega⟩) = countLt A (m + 1) := rfl
      rw [hfamval, ← hm] at hpart
      have hmin : ¬ (C ⊆ countLt A (fibCount A M C)) := by
        have h := fibCount_min (hEx C) (m := m) (by omega)
        rwa [← hm] at h
      rcases hpart C hC with hsub | hdis
      · exact absurd hsub hmin
      · exact fun hcon => Set.disjoint_left.mp hdis hx hcon
  -- fibre cardinality over a cell
  have hcard : ∀ C ∈ Db, ∀ x ∈ C, (vfib A x).ncard = fibCount A M C := by
    intro C hC x hx
    exact (countEq_iff (hfin x) (fibCount A M C)).mp (hCEq C hC hx)
  -- strict monotonicity of the levels
  have hstrict : ∀ C ∈ Db, ∀ x ∈ C, StrictMono (fun j : Fin (fibCount A M C) =>
      cellLev S hA M C j x) := by
    intro C hC x hx
    exact (enumFun_spec S hA (fibCount A M C) (hfin x) (hcard C hC x hx)).1
  -- the levels span the fibre
  have hrange : ∀ C ∈ Db, ∀ x ∈ C,
      Set.range (fun j : Fin (fibCount A M C) => cellLev S hA M C j x) = vfib A x := by
    intro C hC x hx
    have h := (enumFun_spec S hA (fibCount A M C) (hfin x) (hcard C hC x hx)).2
    have hfun : (fun j : Fin (fibCount A M C) => cellLev S hA M C j x)
        = enumFun S hA (fibCount A M C) x := rfl
    rw [hfun]
    exact h
  -- continuity of the levels on a cell
  have hcont : ∀ C ∈ Db, ∀ j : Fin (fibCount A M C), ContinuousOn (cellLev S hA M C j) C := by
    intro C hC j
    obtain ⟨d, hd⟩ := hDbcell C hC
    have hpart := hDbpart (Sum.inr ⟨⟨fibCount A M C,
      by have := (fibCount_spec (hEx C)).1; omega⟩, j⟩)
    have hsub := hpart C hC
    rcases isCell_one_cases hd with ⟨r, hr⟩ | ⟨l, u, hlu, hr⟩
    · intro x hx
      have hxr : x 0 = r := by rw [hr] at hx; exact hx
      have hCsub : C ⊆ {x} := by
        intro z hz
        rw [hr] at hz
        have hzr : z 0 = r := hz
        have hzx : z = x := by rw [← spaceOne_const z, ← spaceOne_const x, hzr, hxr]
        rw [hzx]
        exact Set.mem_singleton x
      exact (continuousWithinAt_singleton (f := cellLev S hA M C j) (x := x)).mono hCsub
    · have hdis : Disjoint C {x : Space 1 | ¬ ContinuousAt (levelReal S hA (fibCount A M C) j) (x 0)} := by
        rcases hsub with hsub | hdis
        · exfalso
          have hsubI : {t : ℝ | l < (t : EReal) ∧ (t : EReal) < u} ⊆ {t : ℝ | ¬ ContinuousAt
              (levelReal S hA (fibCount A M C) j) t} := by
            intro t ht
            have hmem : (fun _ : Fin 1 => t) ∈ C := by
              rw [hr]
              exact ht
            exact hsub hmem
          exact infinite_fiber_EReal hlu
            ((levelReal_finite_disc S hA (fibCount A M C) j).subset hsubI)
        · exact hdis
      intro x hx
      have hx' : x ∉ {x : Space 1 | ¬ ContinuousAt (levelReal S hA (fibCount A M C) j) (x 0)} :=
        fun h => Set.disjoint_left.mp hdis hx h
      have hc : ContinuousAt (levelReal S hA (fibCount A M C) j) (x 0) := not_not.mp hx'
      have hcomp : ContinuousAt (fun y : Space 1 => levelReal S hA (fibCount A M C) j (y 0)) x :=
        ContinuousAt.comp (f := fun y : Space 1 => y 0) (x := x) hc
          (continuous_apply (0 : Fin 1)).continuousAt
      have hceq : cellLev S hA M C j = fun y : Space 1 => levelReal S hA (fibCount A M C) j (y 0) := by
        funext y
        rw [← spaceOne_const y]
        rfl
      rw [hceq]
      exact hcomp.continuousWithinAt
  -- definability of the graph pieces
  have hdefG : ∀ C ∈ Db, ∀ i : Fin (fibCount A M C),
      S.Definable 2 (cylGraph C (fun j => cellLev S hA M C j) i) := by
    intro C hC i
    have hCdef : S.Definable 2 {p : Space 2 | init p ∈ C} := S.definable_cons 1 (IsCell.definable S (Classical.choose_spec (hDbcell C hC)))
    have hgraph : S.Definable 2 {p : Space 2 | lastCoord p = cellLev S hA M C i (init p)} := by
      have h := definable_coordGraph S (enumFun_definable S hA (fibCount A M C)) i
      convert h using 2
      ext p
      simp only [mem_ofPred_eq, cellLev, levelFun]
    have h := lemma_3_1_i_proof S hCdef hgraph
    convert h using 2
    ext p
    simp [cylGraph]
  -- definability of the left levels
  have hdefL : ∀ C ∈ Db, ∀ j : Fin (fibCount A M C + 1),
      S.Definable 2 {p : Space 2 | init p ∈ C ∧
        lvlL (fun i => cellLev S hA M C i) j (init p) = (lastCoord p : EReal)} := by
    intro C hC j
    have hCdef : S.Definable 2 {p : Space 2 | init p ∈ C} := S.definable_cons 1 (IsCell.definable S (Classical.choose_spec (hDbcell C hC)))
    by_cases hj : (j : ℕ) = 0
    · have hempty : {p : Space 2 | init p ∈ C ∧
          lvlL (fun i => cellLev S hA M C i) j (init p) = (lastCoord p : EReal)} = ∅ := by
        ext p
        refine iff_of_false ?_ (Set.notMem_empty p)
        rintro ⟨-, heq⟩
        rw [lvlL, decompEndLeft_eq_bot hj] at heq
        exact absurd heq (EReal.bot_ne_coe _)
      rw [hempty]
      exact S.definable_empty 2
    · obtain ⟨m, hm⟩ : ∃ m, (j : ℕ) = m + 1 := ⟨(j : ℕ) - 1, by omega⟩
      have hgraph : S.Definable 2 {p : Space 2 | lastCoord p =
          cellLev S hA M C ⟨m, by have := j.isLt; omega⟩ (init p)} := by
        have h := definable_coordGraph S (enumFun_definable S hA (fibCount A M C))
          ⟨m, by have := j.isLt; omega⟩
        convert h using 2
        ext p
        simp only [mem_ofPred_eq, cellLev, levelFun]
      have hset : {p : Space 2 | init p ∈ C ∧
            lvlL (fun i => cellLev S hA M C i) j (init p) = (lastCoord p : EReal)}
          = {p : Space 2 | init p ∈ C} ∩
            {p : Space 2 | lastCoord p = cellLev S hA M C ⟨m, by have := j.isLt; omega⟩ (init p)} := by
        ext p
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        rw [lvlL, decompEndLeft_eq_coe hm, EReal.coe_eq_coe_iff]
        exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩
      rw [hset]
      exact lemma_3_1_i_proof S hCdef hgraph
  -- definability of the right levels
  have hdefR : ∀ C ∈ Db, ∀ j : Fin (fibCount A M C + 1),
      S.Definable 2 {p : Space 2 | init p ∈ C ∧
        lvlR (fun i => cellLev S hA M C i) j (init p) = (lastCoord p : EReal)} := by
    intro C hC j
    have hCdef : S.Definable 2 {p : Space 2 | init p ∈ C} := S.definable_cons 1 (IsCell.definable S (Classical.choose_spec (hDbcell C hC)))
    by_cases hj : (j : ℕ) < fibCount A M C
    · have hgraph : S.Definable 2 {p : Space 2 | lastCoord p =
          cellLev S hA M C ⟨(j : ℕ), hj⟩ (init p)} := by
        have h := definable_coordGraph S (enumFun_definable S hA (fibCount A M C)) ⟨(j : ℕ), hj⟩
        convert h using 2
        ext p
        simp only [mem_ofPred_eq, cellLev, levelFun]
      have hset : {p : Space 2 | init p ∈ C ∧
            lvlR (fun i => cellLev S hA M C i) j (init p) = (lastCoord p : EReal)}
          = {p : Space 2 | init p ∈ C} ∩
            {p : Space 2 | lastCoord p = cellLev S hA M C ⟨(j : ℕ), hj⟩ (init p)} := by
        ext p
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        rw [lvlR, decompEndRight_eq_coe hj, EReal.coe_eq_coe_iff]
        exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩
      rw [hset]
      exact lemma_3_1_i_proof S hCdef hgraph
    · have hempty : {p : Space 2 | init p ∈ C ∧
          lvlR (fun i => cellLev S hA M C i) j (init p) = (lastCoord p : EReal)} = ∅ := by
        ext p
        refine iff_of_false ?_ (Set.notMem_empty p)
        rintro ⟨-, heq⟩
        rw [lvlR, decompEndRight_eq_top (by omega)] at heq
        exact absurd heq (EReal.top_ne_coe _)
      rw [hempty]
      exact S.definable_empty 2
  -- the partition of a cylinder is adapted to `A`
  have hpartP : ∀ C ∈ Db, Partitions (cylPieces C (fun j => cellLev S hA M C j)) A := by
    intro C hC Q hQ
    rw [mem_cylPieces] at hQ
    rcases hQ with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · left
      rintro p ⟨hp1, hp2⟩
      have hmem : lastCoord p ∈ vfib A (init p) := by
        rw [hp2, ← hrange C hC (init p) hp1]
        exact Set.mem_range_self i
      rw [← snocPt_init_lastCoord_m5 p]
      exact mem_vfib.mp hmem
    · right
      rw [Set.disjoint_left]
      rintro p ⟨hp1, hp2⟩ hpA
      have hmem : lastCoord p ∈ Set.range (fun i => cellLev S hA M C i (init p)) := by
        have hv : lastCoord p ∈ vfib A (init p) := by
          rw [mem_vfib, snocPt_init_lastCoord_m5]
          exact hpA
        rwa [← hrange C hC (init p) hp1] at hv
      obtain ⟨i, hi⟩ := hmem
      have hgap : lastCoord p ∈ gapSetBC (fun i => cellLev S hA M C i (init p)) j := hp2
      rw [← hi] at hgap
      exact gapSet_avoid_range (hstrict C hC (init p) hp1) j i hgap
  -- assemble
  refine ⟨Db.attach.biUnion (fun C => cylPieces (C : Set (Space 1))
    (fun j => cellLev S hA M (C : Set (Space 1)) j)), ?_⟩
  refine glue_cellPartitions S (P := fun C => cylPieces C (fun j => cellLev S hA M C j))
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

/-- **Theorem 3.6 at `n = 2`, unconditionally in the shape of an equivalence**: for a definable
`A ⊆ ℝ²` with finite vertical fibres, `A` has an adapted cell partition if and only if the fibre
cardinalities are uniformly bounded.  The forward direction is `ncard_fiber_le_card_of_adapted`
(the bound is the number of cells); the reverse direction is `theorem36_two_of_fibre_bound`.
So the *only* missing input of the induction step at `n = 2` is uniform finiteness of the
vertical fibre cardinality over the one-dimensional base. -/
theorem cellDecomp_two_iff_fibreBound {A : Set (Space 2)} (hA : S.Definable 2 A)
    (hfin : ∀ x : Space 1, (vfib A x).Finite) :
    (∃ D : Finset (Set (Space 2)), IsCellPartitionAdapted S 2 D A) ↔
      (∃ M : ℕ, ∀ x : Space 1, (vfib A x).ncard ≤ M) := by
  constructor
  · rintro ⟨D, hcell, hdisj, hcov, hpart⟩
    refine ⟨D.card, fun x => ?_⟩
    rw [ncard_vfib_eq]
    exact ncard_fiber_le_card_of_adapted S (by omega)
      (fun y => (finite_vfib_iff A y).mp (hfin y)) hcell hcov hpart x
  · rintro ⟨M, hM⟩
    exact theorem36_two_of_fibre_bound S hA hfin hM

/-- **The implication `I ⟹ U` at every dimension**: Theorem 3.6 at `k+1` bounds the fibre
cardinalities of every definable family `Z ⊆ ℝ^{k+1}` with finite fibres by the number of cells
of an adapted partition.  (This is `ncard_fiber_le_card_of_adapted` unwrapped; it is recorded
here so that the inventory of the three induction hypotheses is machine-checked in one place.) -/
theorem uniform_fin_of_theorem36 (h36 : Theorem36Hypothesis S) (k : ℕ) {Z : Set (Space (k + 1))}
    (hZ : S.Definable (k + 1) Z) (hfin : ∀ x : Space k, (fiber Z x).Finite) :
    ∃ M : ℕ, ∀ x : Space k, (fiber Z x).ncard ≤ M := by
  rcases k with _ | k
  · refine ⟨(fiber Z (fun i => i.elim0)).ncard, fun x => ?_⟩
    have hx : x = fun i => i.elim0 := by funext i; exact i.elim0
    rw [hx]
  · obtain ⟨D, hcell, hdisj, hcov, hpart⟩ := h36 (k + 1 + 1) (Nat.succ_pos _) Z hZ
    exact ⟨D.card, fun x => ncard_fiber_le_card_of_adapted S (Nat.succ_pos k)
      hfin hcell hcov hpart x⟩

/-! ## 7. The three equivalent formulations of the missing input at `n = 2` -/

/-- **Theorem 3.6 at `n = 2` from the component clause of Corollary 3.13.**  If every definable
family has uniformly bounded numbers of connected components in its fibres, then every definable
`A ⊆ ℝ²` has an adapted cell partition. -/
theorem theorem36_two_of_component_bound
    (H : ∀ {k : ℕ} {W : Set (Space (k + 1))}, S.Definable (k + 1) W →
      ∃ M : ℕ, ∀ a : Space k, ENat.card (ConnectedComponents ↥(fiber W a)) ≤ (M : ENat))
    {A : Set (Space 2)} (hA : S.Definable 2 A) (hfin : ∀ x : Space 1, (vfib A x).Finite) :
    ∃ D : Finset (Set (Space 2)), IsCellPartitionAdapted S 2 D A := by
  have hfin' : ∀ x : Space 1, (fib1 A x).Finite := fun x => (finite_vfib_iff A x).mp (hfin x)
  obtain ⟨M, hM⟩ := uf_of_uniform_component_bound S H (k := 1) hA hfin'
  refine theorem36_two_of_fibre_bound S hA hfin (M := M) (fun x => ?_)
  rw [ncard_vfib_eq]
  exact hM x

/-- Conversely, cell decomposition at `n = 2` gives the component clause of Corollary 3.13. -/
theorem componentBound_one_of_theorem36_two
    (h : ∀ A : Set (Space 2), S.Definable 2 A →
      ∃ D : Finset (Set (Space 2)), IsCellPartitionAdapted S 2 D A)
    {W : Set (Space 2)} (hW : S.Definable 2 W) :
    ∃ M : ℕ, ∀ a : Space 1, ENat.card (ConnectedComponents ↥(fib1 W a)) ≤ (M : ENat) := by
  obtain ⟨D, hcell, hdisj, hcov, hpart⟩ := h W hW
  exact ⟨D.card, uniform_component_bound_of_cellFamily (S := S) (k := 1) (W := W) D hcell
    (fun p _ => hcov p) hpart⟩

/-- **The `n = 2` slice of Theorem 3.6, from uniform finiteness over `ℝ¹`.**  This is the exact
interface a proof of `U₁` has to meet: whoever proves
`∀ Z ⊆ ℝ² definable with finite fibres, ∃ M, ∀ x, #(Z_x) ≤ M`
obtains Theorem 3.6 at `n = 2` for free. -/
theorem theorem36Hypothesis_two_of_uniform_fin
    (hU : ∀ Z : Set (Space 2), S.Definable 2 Z → (∀ x : Space 1, (vfib Z x).Finite) →
      ∃ M : ℕ, ∀ x : Space 1, (vfib Z x).ncard ≤ M) :
    ∀ A : Set (Space 2), S.Definable 2 A → (∀ x : Space 1, (vfib A x).Finite) →
      ∃ D : Finset (Set (Space 2)), IsCellPartitionAdapted S 2 D A := by
  intro A hA hfin
  obtain ⟨M, hM⟩ := hU A hA hfin
  exact theorem36_two_of_fibre_bound S hA hfin (M := M) hM

end
end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.theorem36_two_of_fibre_bound
#print axioms CountingOMinimal.cellDecomp_two_iff_fibreBound
#print axioms CountingOMinimal.exists_enum
#print axioms CountingOMinimal.definable_coordGraph
#print axioms CountingOMinimal.uniform_fin_of_theorem36
#print axioms CountingOMinimal.theorem36_two_of_component_bound
#print axioms CountingOMinimal.componentBound_one_of_theorem36_two
#print axioms CountingOMinimal.theorem36Hypothesis_two_of_uniform_fin