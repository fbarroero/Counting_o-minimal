/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# The Chapter-2 interface of lean-OMIN in our vocabulary: `OC`, `UF`, `PC`, `CD`, `HVE`

Member m5 of swarm `smxd6bnni`, direction `d2`.

lean-OMIN's `Chapter2` proves, by simultaneous induction on `m`,

* `OpenSubsetContinuityOC m`             (Coste, Exercise 2.13),
* `HasUniformFinitenessOC m`            (uniform bound on finite real fibres),
* `HasRecursiveCellDecompositionOC m`   (Theorem 3.6, cylindrical form),
* `HasRecursivePiecewiseContinuityOC m` (piecewise continuity of scalar maps),

and its m → m+1 step for the first goes through `HasVerticalEndpointsOC m`.  This file fixes the
five statements in *our* interface (`IsCell`, `IsCellPartitionAdapted`, `Definable`, ...), so that
the individual steps can be stated and proved against the tree's own material.

## Encoding

* A real-valued definable map is carried by its graph over the domain it is definable on:
  `DRealOn S m A f := S.Definable (m+1) {p | init p ∈ A ∧ f (init p) = lastCoord p}`.
  This is lean-OMIN's `S.DefinableMap A f` for scalar `f`, and it is strictly weaker than
  asking for a globally definable `graphOn f`, which is what the piecewise-continuity step wants.
* `CellDecompositionOC m` is `IsCellPartitionAdapted` for every definable `A ⊆ Space m`.
* `RecursivePiecewiseContinuity m` asks for a decomposition adapted to `A` on whose cells inside
  `A` the map is continuous — the cells need no chart, only `IsCell`.

No `sorry`, no `axiom`, no `native_decide`; nothing from the statement layer.
-/
import CountingOMinimal.Section3.FamilyContinuity
import CountingOMinimal.Section3.MapCalculus
import CountingOMinimal.Section3.Param
import CountingOMinimal.Section3.UniformFiniteness

open Set Function
namespace CountingOMinimal
noncomputable section

variable {S : OMinStructure}

/-! ## 1. Real-valued definable maps, carried by their graph over a domain -/

/-- `f` is definable on `A` (lean-OMIN's `S.DefinableMap A f` for scalar-valued `f`). -/
def DRealOn (S : OMinStructure) (m : ℕ) (A : Set (Space m)) (f : Space m → ℝ) : Prop :=
  S.Definable (m + 1) {p : Space (m + 1) | init p ∈ A ∧ f (init p) = lastCoord p}

theorem dRealOn_iff {m : ℕ} {A : Set (Space m)} {f : Space m → ℝ} :
    DRealOn S m A f ↔
      S.Definable (m + 1) {p : Space (m + 1) | init p ∈ A ∧ lastCoord p = f (init p)} := by
  have h : {p : Space (m + 1) | init p ∈ A ∧ f (init p) = lastCoord p}
      = {p : Space (m + 1) | init p ∈ A ∧ lastCoord p = f (init p)} := by
    ext p; simp only [mem_ofPred_eq]; tauto
  rw [DRealOn, h]

theorem DRealOn.restrict {m : ℕ} {A A' : Set (Space m)} {f : Space m → ℝ}
    (hf : DRealOn S m A f) (hA' : S.Definable m A') (hsub : A' ⊆ A) : DRealOn S m A' f := by
  have hcyl : S.Definable (m + 1) {p : Space (m + 1) | init p ∈ A'} := S.definable_cons m hA'
  have h := lemma_3_1_i_proof S hcyl hf
  have hset : ({p : Space (m + 1) | init p ∈ A'} ∩
      {p : Space (m + 1) | init p ∈ A ∧ f (init p) = lastCoord p})
      = {p : Space (m + 1) | init p ∈ A' ∧ f (init p) = lastCoord p} := by
    ext p
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, hsub h1, h2⟩
  rwa [hset] at h

/-- A globally definable `graphOn` is a definable map on every definable domain. -/
theorem DRealOn.of_graphOn {m : ℕ} {A : Set (Space m)} {f : Space m → ℝ}
    (hA : S.Definable m A) (hf : S.Definable (m + 1) (graphOn f)) : DRealOn S m A f := by
  have hcyl : S.Definable (m + 1) {p : Space (m + 1) | init p ∈ A} := S.definable_cons m hA
  have h := lemma_3_1_i_proof S hcyl hf
  have hset : ({p : Space (m + 1) | init p ∈ A} ∩ graphOn f)
      = {p : Space (m + 1) | init p ∈ A ∧ f (init p) = lastCoord p} := by
    ext p; exact Iff.rfl
  rwa [hset] at h

/-- **The domain of a real-valued definable map is definable.** -/
theorem definable_of_DRealOn {m : ℕ} {A : Set (Space m)} {f : Space m → ℝ}
    (hf : DRealOn S m A f) : S.Definable m A := by
  have hp := definable_projLast S 1 hf
  have hset : {x : Space m | ∃ z : Space 1,
        pair x z ∈ {p : Space (m + 1) | init p ∈ A ∧ f (init p) = lastCoord p}} = A := by
    ext x
    constructor
    · rintro ⟨z, h1, -⟩
      have h2 : init (pair x z) = x := init_pair_one x z
      rwa [h2] at h1
    · intro hx
      refine ⟨fun _ => f x, ?_, ?_⟩
      · simpa using hx
      · simp
  rwa [hset] at hp

/-! ## 2. Slices: fixing a block of parameters -/

/-- **Section of a definable set.**  Fixing the first `m` coordinates of a definable
`A ⊆ Space (m + k)` gives a definable subset of `Space k`. -/
theorem definable_section {m k : ℕ} {A : Set (Space (m + k))} (hA : S.Definable (m + k) A)
    (x : Space m) : S.Definable k {z : Space k | pair x z ∈ A} := by
  have hpair : S.Definable (m + k) {q : Space (m + k) | fst q = x} := by
    have h := definable_prod S (definable_singleton S x) (definable_univ S k)
    have hset : {q : Space (m + k) | fst q ∈ ({x} : Set (Space m)) ∧ snd q ∈ (univ : Set (Space k))}
        = {q : Space (m + k) | fst q = x} := by
      ext q; simp
    rwa [hset] at h
  have h := lemma_3_1_i_proof S hpair hA
  have hp := definable_projFirst (n := k) S h
  have hset : {z : Space k | ∃ y : Space m, pair y z ∈
      ({q : Space (m + k) | fst q = x} ∩ A)} = {z : Space k | pair x z ∈ A} := by
    ext z
    constructor
    · rintro ⟨y, h1, h2⟩
      simp only [mem_inter_iff, mem_ofPred_eq, fst_pair] at h1
      rwa [h1] at h2
    · intro hz
      refine ⟨x, ?_, hz⟩
      simp
  rwa [hset] at hp

/-- Splitting a point of `Space (m + 2)` as `(x, t, s)` with `snocPt`. -/
theorem pair_eq_snocPt_snocPt {m : ℕ} (x : Space m) (z : Space 2) :
    (pair x z : Space (m + 2)) = snocPt (snocPt x (z 0)) (z 1) := by
  funext i
  refine Fin.addCases (m := m) (n := 2) (fun j => ?_) (fun j => ?_) i
  · simp [pair, snocPt, Fin.append_left]
  · fin_cases j
    · simp [pair, snocPt, Fin.append_right, Fin.castSucc]
    · simp [pair, snocPt, Fin.append_right, Fin.castSucc, Fin.succ]

theorem init_pair_snocPt {m : ℕ} (x : Space m) (z : Space 2) :
    (init (pair x z : Space (m + 2))) = snocPt x (z 0) := by
  rw [pair_eq_snocPt_snocPt, init_snocPt]

theorem lastCoord_pair_two {m : ℕ} (x : Space m) (z : Space 2) :
    lastCoord (pair x z : Space (m + 2)) = z 1 := by
  rw [pair_eq_snocPt_snocPt, lastCoord_snocPt]

theorem init_two_eq {z : Space 2} : (init z : Space 1) = fun _ : Fin 1 => z 0 := by
  funext i; fin_cases i; rfl

theorem lastCoord_two_eq {z : Space 2} : lastCoord z = z 1 := rfl

/-- **The vertical slice of a real-valued definable map, as a definable map on its domain.** -/
theorem DRealOn.slice {m : ℕ} {A : Set (Space (m + 1))} {f : Space (m + 1) → ℝ}
    (hf : DRealOn S (m + 1) A f) (x : Space m) :
    DRealOn S 1 {u : Space 1 | snocPt x (u 0) ∈ A}
      (fun u : Space 1 => f (snocPt x (u 0))) := by
  have hsec : S.Definable 2 {z : Space 2 | pair x z ∈
      {p : Space ((m + 1) + 1) | init p ∈ A ∧ f (init p) = lastCoord p}} :=
    definable_section (k := 2) (m := m) hf x
  have hset : {z : Space 2 | pair x z ∈
      {p : Space ((m + 1) + 1) | init p ∈ A ∧ f (init p) = lastCoord p}}
      = {p : Space 2 | init p ∈ {u : Space 1 | snocPt x (u 0) ∈ A} ∧
          f (snocPt x ((init p) 0)) = lastCoord p} := by
    ext z
    simp only [mem_ofPred_eq, init_pair_snocPt, lastCoord_pair_two, init_two_eq, lastCoord_two_eq]
  rwa [hset] at hsec

/-! ## 3. Extending a definable-on-`A` map to a globally definable map -/

/-- Extend `f` by `0` off `A`. -/
def extendReal {m : ℕ} (A : Set (Space m)) (f : Space m → ℝ) : Space m → ℝ := by
  classical
  exact fun x => if x ∈ A then f x else 0

theorem extendReal_of_mem {m : ℕ} {A : Set (Space m)} {f : Space m → ℝ} {x : Space m}
    (hx : x ∈ A) : extendReal A f x = f x := by
  classical
  unfold extendReal
  exact if_pos hx

theorem extendReal_of_not_mem {m : ℕ} {A : Set (Space m)} {f : Space m → ℝ} {x : Space m}
    (hx : x ∉ A) : extendReal A f x = 0 := by
  classical
  unfold extendReal
  exact if_neg hx

/-- The graph of the `0`-extension of a definable-on-`A` map is definable. -/
theorem definable_graphOn_extendReal {m : ℕ} {A : Set (Space m)} {f : Space m → ℝ}
    (hA : S.Definable m A) (hf : DRealOn S m A f) :
    S.Definable (m + 1) (graphOn (extendReal A f)) := by
  classical
  have hcompl : S.Definable (m + 1) {p : Space (m + 1) | init p ∉ A} :=
    S.definable_compl (m + 1) (S.definable_cons m hA)
  have hzero : S.Definable (m + 1) {p : Space (m + 1) | lastCoord p = 0} := by
    have h := definable_coordMap_preimage S (N := 1) (N' := m + 1)
      (fun _ : Fin 1 => Fin.last m) (S.definable_point 0)
    have hset : {p : Space (m + 1) |
        coordMap (fun _ : Fin 1 => Fin.last m) p ∈ {x : Space 1 | x 0 = 0}}
        = {p : Space (m + 1) | lastCoord p = 0} := by
      ext p; simp [coordMap, lastCoord]
    rwa [hset] at h
  have hsecond := lemma_3_1_i_proof S hcompl hzero
  have hfirst : S.Definable (m + 1)
      {p : Space (m + 1) | init p ∈ A ∧ f (init p) = lastCoord p} := hf
  have hunion := S.definable_union (m + 1) hfirst hsecond
  have hset : ({p : Space (m + 1) | init p ∈ A ∧ f (init p) = lastCoord p} ∪
      ({p : Space (m + 1) | init p ∉ A} ∩ {p : Space (m + 1) | lastCoord p = 0}))
      = graphOn (extendReal A f) := by
    ext p
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq, graphOn, mem_setOf_eq]
    by_cases hp : init p ∈ A
    · rw [extendReal_of_mem hp]
      constructor
      · rintro (h | ⟨h, -⟩)
        · exact h.2
        · exact absurd hp h
      · intro h; exact Or.inl ⟨hp, h⟩
    · rw [extendReal_of_not_mem hp]
      constructor
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact absurd h hp
        · exact h.symm
      · intro h; exact Or.inr ⟨hp, h.symm⟩
  rwa [hset] at hunion

/-- The box `U × (a,b)` inside `Space (m+1)`, read with `init`/`lastCoord`. -/
def slab {m : ℕ} (U : Set (Space m)) (J : Set ℝ) : Set (Space (m + 1)) :=
  {p | init p ∈ U ∧ lastCoord p ∈ J}

theorem mem_slab {m : ℕ} {U : Set (Space m)} {J : Set ℝ} {p : Space (m + 1)} :
    p ∈ slab U J ↔ init p ∈ U ∧ lastCoord p ∈ J := Iff.rfl

theorem slab_definable {m : ℕ} {U : Set (Space m)} {J : Set ℝ}
    (hU : S.Definable m U) (hJ : S.Definable 1 {t : Space 1 | t 0 ∈ J}) :
    S.Definable (m + 1) (slab U J) := by
  have h1 : S.Definable (m + 1) {p : Space (m + 1) | init p ∈ U} := S.definable_cons m hU
  have h2 : S.Definable (m + 1) {p : Space (m + 1) | lastCoord p ∈ J} := by
    have h := definable_coordMap_preimage S (N := 1) (N' := m + 1)
      (fun _ : Fin 1 => Fin.last m) hJ
    have hset : {p : Space (m + 1) |
        coordMap (fun _ : Fin 1 => Fin.last m) p ∈ {t : Space 1 | t 0 ∈ J}}
        = {p : Space (m + 1) | lastCoord p ∈ J} := by
      ext p; simp [coordMap, lastCoord]
    rwa [hset] at h
  have h := lemma_3_1_i_proof S h1 h2
  have hset : ({p : Space (m + 1) | init p ∈ U} ∩ {p : Space (m + 1) | lastCoord p ∈ J})
      = slab U J := by
    ext p; exact Iff.rfl
  rwa [hset] at h

@[simp] theorem snocPt_mem_slab {m : ℕ} {U : Set (Space m)} {J : Set ℝ}
    (x : Space m) (t : ℝ) : snocPt x t ∈ slab U J ↔ x ∈ U ∧ t ∈ J := by
  simp [slab]


/-! ## 3b. A coordinate toolkit

`Space (a + b)` is the nested product `pair`.  The two `Fin.append` projections and the
`snocPt`-specialisations below are what makes every index computation in the later files a
`simp` step: `Fin.castAdd`/`Fin.natAdd` normal forms are the only shapes that occur.
-/

@[simp] theorem pair_apply_castAdd {a b : ℕ} (u : Space a) (z : Space b) (i : Fin a) :
    (pair u z) (Fin.castAdd b i) = u i := Fin.append_left u z i

@[simp] theorem pair_apply_natAdd {a b : ℕ} (u : Space a) (z : Space b) (j : Fin b) :
    (pair u z) (Fin.natAdd a j) = z j := Fin.append_right u z j

@[simp] theorem snocPt_apply_castAdd {n : ℕ} (x : Space n) (t : ℝ) (j : Fin n) :
    snocPt x t (Fin.castAdd 1 j) = x j := by
  simp [snocPt]

@[simp] theorem snocPt_apply_last {n : ℕ} (x : Space n) (t : ℝ) :
    snocPt x t (Fin.natAdd n (0 : Fin 1)) = t := lastCoord_snocPt x t

@[simp] theorem snocPt_apply_castAdd_two {m : ℕ} (q : Space (m + 1)) (t : ℝ) (i : Fin m) :
    snocPt q t (Fin.castAdd 2 i) = q (Fin.castAdd 1 i) := by
  have h2 : (Fin.castAdd 2 i : Fin (m + 2)) = Fin.castAdd 1 (Fin.castAdd 1 i) := Fin.ext rfl
  rw [h2, snocPt_apply_castAdd]

/-- The coordinate of `init p` at `i` is the coordinate of `p` at `Fin.castAdd 1 i`. -/
@[simp] theorem init_apply {n : ℕ} (p : Space (n + 1)) (i : Fin n) :
    init p i = p (Fin.castAdd 1 i) := rfl

/-- The last coordinate of `p : Space (n+1)`, as a coordinate of `p`. -/
@[simp] theorem lastCoord_eq_apply {n : ℕ} (p : Space (n + 1)) :
    lastCoord p = p (Fin.natAdd n (0 : Fin 1)) := rfl

/-- `coordMap` of a concatenated index map is the pair of the two `coordMap`s. -/
theorem coordMap_append {k k' N : ℕ} (a : Fin k → Fin N) (b : Fin k' → Fin N)
    (q : Space N) : coordMap (Fin.append a b) q = pair (coordMap a q) (coordMap b q) := by
  funext i
  refine Fin.addCases (m := k) (n := k') (fun j => ?_) (fun j => ?_) i <;> simp [coordMap, pair]

/-! ## 4. The five Chapter-2 statements -/

/-- **Coste's open-subset continuity** (lean-OMIN `OMinStructure.OpenSubsetContinuityOC`). -/
def OpenSubsetContinuityOC (S : OMinStructure) (m : ℕ) : Prop :=
  ∀ ⦃U : Set (Space m)⦄ ⦃f : Space m → ℝ⦄,
    S.Definable m U → DRealOn S m U f → IsOpen U → U.Nonempty →
      ∃ V : Set (Space m), V ⊆ U ∧ S.Definable m V ∧ IsOpen V ∧ V.Nonempty ∧ ContinuousOn f V

/-- **Uniform finiteness** of the real fibres of definable families over `Space m`. -/
def HasUniformFinitenessOC (S : OMinStructure) (m : ℕ) : Prop :=
  ∀ ⦃Z : Set (Space (m + 1))⦄, S.Definable (m + 1) Z →
    (∀ x : Space m, (fiber Z x).Finite) →
      ∃ M : ℕ, ∀ x : Space m, (fiber Z x).ncard ≤ M

/-- **Theorem 3.6 at `m`** in our vocabulary: every definable subset of `Space m` admits an
adapted cell partition. -/
def CellDecompositionOC (S : OMinStructure) (m : ℕ) : Prop :=
  ∀ A : Set (Space m), S.Definable m A →
    ∃ D : Finset (Set (Space m)), IsCellPartitionAdapted S m D A

/-- **Recursive piecewise continuity at `m`**: a real-valued definable map is continuous on each
cell of a decomposition adapted to its domain, restricted to the cells inside that domain. -/
def RecursivePiecewiseContinuity (S : OMinStructure) (m : ℕ) : Prop :=
  ∀ ⦃A : Set (Space m)⦄ ⦃f : Space m → ℝ⦄, S.Definable m A → DRealOn S m A f →
    ∃ D : Finset (Set (Space m)),
      IsCellPartitionAdapted S m D A ∧ ∀ C ∈ D, C ⊆ A → ContinuousOn f C

/-- **Definable vertical endpoints** (lean-OMIN `OMinStructure.HasVerticalEndpointsOC m`).

For a real-valued definable map on `U × (a,b)` there is a definable `e : Space m → ℝ` with
`a < e x ≤ b` such that the vertical section at every `x ∈ U` is continuous and monotone on each
initial interval `(a,c)`, `c < e x`. -/
def HasVerticalEndpointsOC (S : OMinStructure) (m : ℕ) : Prop :=
  ∀ ⦃U : Set (Space m)⦄ ⦃a b : ℝ⦄ ⦃f : Space (m + 1) → ℝ⦄,
    S.Definable m U → a < b → DRealOn S (m + 1) (slab U (Ioo a b)) f →
      ∃ e : Space m → ℝ, DRealOn S m U e ∧ ∀ x ∈ U,
        a < e x ∧ e x ≤ b ∧ ∀ c ∈ Ioo a (e x),
          ContinuousOn (fun t : ℝ => f (snocPt x t)) (Ioo a c) ∧
            (MonotoneOn (fun t : ℝ => f (snocPt x t)) (Ioo a c) ∨
              AntitoneOn (fun t : ℝ => f (snocPt x t)) (Ioo a c))

/-! ## 5. `OC_1` in this vocabulary -/

/-- **Coste's Exercise 2.13 in dimension one**, in the `DRealOn` form: the tree's
`openSubsetContinuity_one` asks for a globally definable `graphOn`, and the `0`-extension
`extendReal` supplies one. -/
theorem openSubsetContinuity_one' (S : OMinStructure) : OpenSubsetContinuityOC S 1 := by
  intro U f hU hf hUopen hUne
  obtain ⟨V, hVU, hVdef, hVopen, hVne, hcont⟩ :=
    openSubsetContinuity_one S hU hUopen hUne (definable_graphOn_extendReal hU hf)
  refine ⟨V, hVU, hVdef, hVopen, hVne, ?_⟩
  exact hcont.congr (fun x hx => (extendReal_of_mem (hVU hx)).symm)


/-! ## 3c. Coordinate comparisons -/

/-- `{q : Space N | 0 < q i}` is definable. -/
theorem definable_pos_coord {N : ℕ} (i : Fin N) : S.Definable N {q : Space N | 0 < q i} := by
  have h : S.Definable 1 {y : Space 1 |
      MvPolynomial.eval y (MvPolynomial.C 0 - MvPolynomial.X 0) < 0} :=
    definable_poly_lt (S := S) _
  have h' : {y : Space 1 | MvPolynomial.eval y (MvPolynomial.C 0 - MvPolynomial.X 0) < 0}
      = {y : Space 1 | 0 < y 0} := by
    ext y; simp [MvPolynomial.eval_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
  rw [h'] at h
  have hmain := definable_coordMap_preimage S (fun _ : Fin 1 => i) h
  have hset : {q : Space N | coordMap (fun _ : Fin 1 => i) q ∈ {y : Space 1 | 0 < y 0}}
      = {q : Space N | 0 < q i} := by
    ext q; simp [coordMap]
  rwa [hset] at hmain

/-- `{q : Space N | c < q i}` is definable. -/
theorem definable_lt_coord_const {N : ℕ} (c : ℝ) (i : Fin N) :
    S.Definable N {q : Space N | c < q i} := by
  have h : S.Definable 1 {y : Space 1 |
      MvPolynomial.eval y (MvPolynomial.C c - MvPolynomial.X 0) < 0} :=
    definable_poly_lt (S := S) _
  have h' : {y : Space 1 | MvPolynomial.eval y (MvPolynomial.C c - MvPolynomial.X 0) < 0}
      = {y : Space 1 | c < y 0} := by
    ext y; simp [MvPolynomial.eval_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
  rw [h'] at h
  have hmain := definable_coordMap_preimage S (fun _ : Fin 1 => i) h
  have hset : {q : Space N | coordMap (fun _ : Fin 1 => i) q ∈ {y : Space 1 | c < y 0}}
      = {q : Space N | c < q i} := by
    ext q; simp [coordMap]
  rwa [hset] at hmain

/-- `{q : Space N | q i < c}` is definable. -/
theorem definable_lt_const_coord {N : ℕ} (c : ℝ) (i : Fin N) :
    S.Definable N {q : Space N | q i < c} := by
  have h : S.Definable 1 {y : Space 1 |
      MvPolynomial.eval y (MvPolynomial.X 0 - MvPolynomial.C c) < 0} :=
    definable_poly_lt (S := S) _
  have h' : {y : Space 1 | MvPolynomial.eval y (MvPolynomial.X 0 - MvPolynomial.C c) < 0}
      = {y : Space 1 | y 0 < c} := by
    ext y; simp [MvPolynomial.eval_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
  rw [h'] at h
  have hmain := definable_coordMap_preimage S (fun _ : Fin 1 => i) h
  have hset : {q : Space N | coordMap (fun _ : Fin 1 => i) q ∈ {y : Space 1 | y 0 < c}}
      = {q : Space N | q i < c} := by
    ext q; simp [coordMap]
  rwa [hset] at hmain

/-- `{q : Space N | q i - q j < q k}` is definable. -/
theorem definable_coord_sub_lt {N : ℕ} (i j k : Fin N) :
    S.Definable N {q : Space N | q i - q j < q k} := by
  have h : S.Definable 3 {z : Space 3 |
      MvPolynomial.eval z (MvPolynomial.X 0 - MvPolynomial.X 1 - MvPolynomial.X 2) < 0} :=
    definable_poly_lt (S := S) _
  have h' : {z : Space 3 |
      MvPolynomial.eval z (MvPolynomial.X 0 - MvPolynomial.X 1 - MvPolynomial.X 2) < 0}
      = {z : Space 3 | z 0 - z 1 < z 2} := by
    ext z
    simp only [MvPolynomial.eval_sub, MvPolynomial.eval_X, mem_ofPred_eq]
    constructor <;> intro hz <;> linarith
  rw [h'] at h
  have hmain := definable_coordMap_preimage S
    (fun r : Fin 3 => if r = 0 then i else if r = 1 then j else k) h
  have hset : {q : Space N |
      coordMap (fun r : Fin 3 => if r = 0 then i else if r = 1 then j else k) q ∈
        {z : Space 3 | z 0 - z 1 < z 2}}
      = {q : Space N | q i - q j < q k} := by
    ext q; simp [coordMap]
  rwa [hset] at hmain

end
end CountingOMinimal
