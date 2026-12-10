/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# The map calculus of `lean-OMIN`'s `Ominimal/` layer, in our interface

Member `m4`, swarm `smxd4hr63`, direction `d12`.

`lean-OMIN` states its definable maps between `Rn d` and `Rn n` (their `DefinableMap A φ`,
`RnEncoding`-encoded) and closes them under composition, image, restriction, pairing and
preimage.  Our interface has `S.Definable n A` only, so a map into `Space n` has to be carried
by its graph.  This file does that and proves the closure properties, so that any ported file of
theirs which transports a definable family along a definable map goes through unchanged.

The encoding throughout:

```
DMapOn S D φ  :=  S.Definable (d + n) {q : Space (d + n) | fst q ∈ D ∧ snd q = φ (fst q)}
```

i.e. a point of `Space (d + n)` is read as `(x, φ x)` with `x : Space d` (`fst`) and
`φ x : Space n` (`snd`).  For `n = 1` this is exactly `DOn S D φ` of `OmNeighbours.lean`.

Main results (their names in brackets):

* `definable_of_DMapOn`                — the domain of a definable map is definable;
* `definableMap_restrict`              — `definable_restrict`;
* `definableMap_preimage`              — `definable_preimageOn`;
* `definableMap_image`                 — `definable_image`;
* `definableMap_comp`                  — `definable_comp`;
* `definable_preimage_coordEmb`        — `definable_preimage_coordinateEmbedding`;
* `definable_prod`                     — `definable_prod`;
* `definable_setOf_forall`             — `definable_setOf_forall`;
* `definableMap_piecewise`             — `definable_piecewise`;
* `definable_baseFiberPreimage`        — `definableBaseFiberPreimage`, the pullback of a
  real-fibre family along a definable map of bases, which is exactly what
  `hasUniformFiniteness_of_lowerDimensions` consumes when it handles a low-dimensional cell by
  pulling back along `exists_definableSurjection`;
* `fibR_baseFiberPreimage`, `ncard_baseFiberPreimage`, `baseFiberPreimage_card_le_iff` — their
  `baseFiberPreimage_card` / `_finite_iff` / `_card_le_iff`.

No `sorry`, no `axiom`, no `native_decide`; nothing from the statement layer.
-/
import CountingOMinimal.Section3.FibreCard
import CountingOMinimal.Section3.Lemma315
import CountingOMinimal.Section3.CellsDefinable

open Set Function
namespace CountingOMinimal
noncomputable section

variable (S : OMinStructure)

/-! ## 0. Block bookkeeping for `Space (a + b)` -/

/-! (`pair_fst_snd` already exists in `Section3/Elementary.lean`.) -/

/-! ## 1. `Space n`-valued definable maps -/

/-- `φ : Space d → Space n` is definable on `D`. -/
abbrev DMapOn (S : OMinStructure) {d n : ℕ} (D : Set (Space d)) (φ : Space d → Space n) : Prop :=
  S.Definable (d + n) {q : Space (d + n) | fst q ∈ D ∧ snd q = φ (fst q)}

theorem mem_DMapOn {d n : ℕ} {D : Set (Space d)} {φ : Space d → Space n} {x : Space d}
    {y : Space n} (hx : x ∈ D) : pair x y ∈ {q : Space (d + n) | fst q ∈ D ∧ snd q = φ (fst q)}
      ↔ y = φ x := by
  simp only [mem_ofPred_eq, fst_pair, snd_pair]
  exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

/-- **The domain of a definable map is definable.** -/
theorem definable_of_DMapOn {d n : ℕ} {D : Set (Space d)} {φ : Space d → Space n}
    (hφ : DMapOn S D φ) : S.Definable d D := by
  have hp := definable_projLast S n hφ
  have hset : {x : Space d | ∃ z : Space n,
        pair x z ∈ {q : Space (d + n) | fst q ∈ D ∧ snd q = φ (fst q)}} = D := by
    ext x
    constructor
    · rintro ⟨z, h1, -⟩
      rwa [fst_pair] at h1
    · intro hx
      refine ⟨φ x, ?_⟩
      show fst (pair x (φ x)) ∈ D ∧ snd (pair x (φ x)) = φ (fst (pair x (φ x)))
      rw [fst_pair, snd_pair]
      exact ⟨hx, rfl⟩
  rwa [hset] at hp

/-- **Restriction** (their `definable_restrict`). -/
theorem definableMap_restrict {d n : ℕ} {D D' : Set (Space d)} {φ : Space d → Space n}
    (hD' : S.Definable d D') (hφ : DMapOn S D φ) (h : D' ⊆ D) : DMapOn S D' φ := by
  have hcyl : S.Definable (d + n) {q : Space (d + n) | fst q ∈ D'} := by
    have hh := definable_cylFst S (N := d) n hD'
    exact hh
  have h' := lemma_3_1_i_proof S hcyl hφ
  have hset : ({q : Space (d + n) | fst q ∈ D'} ∩
      {q : Space (d + n) | fst q ∈ D ∧ snd q = φ (fst q)})
      = {q : Space (d + n) | fst q ∈ D' ∧ snd q = φ (fst q)} := by
    ext q
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h h1, h2⟩
  rwa [hset] at h'

/-- **Preimage of a definable set under a definable map** (their `definable_preimageOn`). -/
theorem definableMap_preimage {d n : ℕ} {D : Set (Space d)} {φ : Space d → Space n}
    {A : Set (Space n)} (hφ : DMapOn S D φ) (hA : S.Definable n A) :
    S.Definable d {x : Space d | x ∈ D ∧ φ x ∈ A} := by
  have hcyl : S.Definable (d + n) {q : Space (d + n) | snd q ∈ A} :=
    definable_cylSnd S (j := d) (N := n) hA
  have h := lemma_3_1_i_proof S hφ hcyl
  have hp := definable_projLast S n h
  have hset : {x : Space d | ∃ z : Space n,
        pair x z ∈ ({q : Space (d + n) | fst q ∈ D ∧ snd q = φ (fst q)} ∩
          {q : Space (d + n) | snd q ∈ A})}
      = {x : Space d | x ∈ D ∧ φ x ∈ A} := by
    ext x
    constructor
    · rintro ⟨z, h1, h2⟩
      simp only [mem_ofPred_eq, fst_pair, snd_pair] at h1 h2
      exact ⟨h1.1, h1.2 ▸ h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨φ x, ?_, ?_⟩
      · show fst (pair x (φ x)) ∈ D ∧ snd (pair x (φ x)) = φ (fst (pair x (φ x)))
        rw [fst_pair, snd_pair]
        exact ⟨h1, rfl⟩
      · show snd (pair x (φ x)) ∈ A
        rw [snd_pair]
        exact h2
  rwa [hset] at hp

/-- **Image of a definable set under a definable map** (their `definable_image`). -/
theorem definableMap_image {d n : ℕ} {D : Set (Space d)} {φ : Space d → Space n}
    {A : Set (Space d)} (hA : S.Definable d A) (hφ : DMapOn S D φ) :
    S.Definable n (φ '' (A ∩ D)) := by
  have hcyl : S.Definable (d + n) {q : Space (d + n) | fst q ∈ A} :=
    definable_cylFst S (N := d) n hA
  have h := lemma_3_1_i_proof S hcyl hφ
  have hp := definable_projFirst S (m := d) (n := n) h
  have hset : {y : Space n | ∃ z : Space d,
        pair z y ∈ ({q : Space (d + n) | fst q ∈ A} ∩
          {q : Space (d + n) | fst q ∈ D ∧ snd q = φ (fst q)})}
      = φ '' (A ∩ D) := by
    ext y
    constructor
    · rintro ⟨z, h1, h2⟩
      simp only [mem_ofPred_eq, fst_pair, snd_pair] at h1 h2
      exact ⟨z, ⟨h1, h2.1⟩, h2.2.symm⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, ?_, ?_⟩
      · show fst (pair x (φ x)) ∈ A
        rw [fst_pair]
        exact hx.1
      · show fst (pair x (φ x)) ∈ D ∧ snd (pair x (φ x)) = φ (fst (pair x (φ x)))
        rw [fst_pair, snd_pair]
        exact ⟨hx.2, rfl⟩
  rwa [hset] at hp

/-! ## 2. Block selectors for `Space ((a + b) + c)` -/

/-- `(x, y, z) ↦ (x, z)`: blocks 1 and 3 of `Space ((a + b) + c)`. -/
def idxFirstLast (a b c : ℕ) : Fin (a + c) → Fin ((a + b) + c) :=
  Fin.addCases (fun j : Fin a => (⟨j.val, by omega⟩ : Fin ((a + b) + c)))
    (fun j : Fin c => (⟨a + b + j.val, by omega⟩ : Fin ((a + b) + c)))

/-- `(x, y, z) ↦ (z, y)`: blocks 3 then 2 of `Space ((a + b) + c)`. -/
def idxLastSecond (a b c : ℕ) : Fin (c + b) → Fin ((a + b) + c) :=
  Fin.addCases (fun j : Fin c => (⟨a + b + j.val, by omega⟩ : Fin ((a + b) + c)))
    (fun j : Fin b => (⟨a + j.val, by omega⟩ : Fin ((a + b) + c)))

theorem idxFirstLast_castAdd {a b c : ℕ} (j : Fin a) :
    idxFirstLast a b c (Fin.castAdd c j) = (⟨j.val, by omega⟩ : Fin ((a + b) + c)) :=
  Fin.addCases_left j

theorem idxFirstLast_natAdd {a b c : ℕ} (j : Fin c) :
    idxFirstLast a b c (Fin.natAdd a j) = (⟨a + b + j.val, by omega⟩ : Fin ((a + b) + c)) :=
  Fin.addCases_right j

theorem idxLastSecond_castAdd {a b c : ℕ} (j : Fin c) :
    idxLastSecond a b c (Fin.castAdd b j) = (⟨a + b + j.val, by omega⟩ : Fin ((a + b) + c)) :=
  Fin.addCases_left j

theorem idxLastSecond_natAdd {a b c : ℕ} (j : Fin b) :
    idxLastSecond a b c (Fin.natAdd c j) = (⟨a + j.val, by omega⟩ : Fin ((a + b) + c)) :=
  Fin.addCases_right j

theorem coordMap_idxFirstLast {a b c : ℕ} (q : Space ((a + b) + c)) :
    coordMap (idxFirstLast a b c) q = pair (fst (fst q)) (snd q) := by
  funext i
  refine Fin.addCases (motive := fun i =>
    coordMap (idxFirstLast a b c) q i = pair (fst (fst q)) (snd q) i) (fun j => ?_) (fun j => ?_) i
  · rw [coordMap_apply, idxFirstLast_castAdd]
    rw [show pair (fst (fst q)) (snd q) (Fin.castAdd c j) = fst (fst q) j from
      Fin.append_left _ _ j]
    rfl
  · rw [coordMap_apply, idxFirstLast_natAdd]
    rw [show pair (fst (fst q)) (snd q) (Fin.natAdd a j) = snd q j from Fin.append_right _ _ j]
    rfl

theorem coordMap_idxLastSecond {a b c : ℕ} (q : Space ((a + b) + c)) :
    coordMap (idxLastSecond a b c) q = pair (snd q) (snd (fst q)) := by
  funext i
  refine Fin.addCases (motive := fun i =>
    coordMap (idxLastSecond a b c) q i = pair (snd q) (snd (fst q)) i) (fun j => ?_) (fun j => ?_) i
  · rw [coordMap_apply, idxLastSecond_castAdd]
    rw [show pair (snd q) (snd (fst q)) (Fin.castAdd b j) = snd q j from
      Fin.append_left _ _ j]
    rfl
  · rw [coordMap_apply, idxLastSecond_natAdd]
    rw [show pair (snd q) (snd (fst q)) (Fin.natAdd c j) = snd (fst q) j from
      Fin.append_right _ _ j]
    rfl

/-! ## 3. Composition -/

/-- **Composition** (their `definable_comp`).  The witness block `Space n` is laid out *last* in
`Space ((d + k) + n)`, so that `definable_projLast` can eliminate it. -/
theorem definableMap_comp {d n k : ℕ} {D : Set (Space d)} {E : Set (Space n)}
    {φ : Space d → Space n} {ψ : Space n → Space k}
    (hφ : DMapOn S D φ) (hψ : DMapOn S E ψ) (hmap : ∀ x ∈ D, φ x ∈ E) :
    DMapOn S D (fun x => ψ (φ x)) := by
  have h1 : S.Definable ((d + k) + n) {q : Space ((d + k) + n) |
      coordMap (idxFirstLast d k n) q ∈
        {p : Space (d + n) | fst p ∈ D ∧ snd p = φ (fst p)}} :=
    definable_coordMap_preimage S (idxFirstLast d k n) hφ
  have h2 : S.Definable ((d + k) + n) {q : Space ((d + k) + n) |
      coordMap (idxLastSecond d k n) q ∈
        {p : Space (n + k) | fst p ∈ E ∧ snd p = ψ (fst p)}} :=
    definable_coordMap_preimage S (idxLastSecond d k n) hψ
  have h := lemma_3_1_i_proof S h1 h2
  have hp := definable_projLast S n h
  have hset : {w : Space (d + k) | ∃ y : Space n,
        pair w y ∈ ({q : Space ((d + k) + n) |
            coordMap (idxFirstLast d k n) q ∈
              {p : Space (d + n) | fst p ∈ D ∧ snd p = φ (fst p)}} ∩
          {q : Space ((d + k) + n) |
            coordMap (idxLastSecond d k n) q ∈
              {p : Space (n + k) | fst p ∈ E ∧ snd p = ψ (fst p)}})}
      = {q : Space (d + k) | fst q ∈ D ∧ snd q = ψ (φ (fst q))} := by
    ext w
    constructor
    · rintro ⟨y, h1', h2'⟩
      simp only [mem_ofPred_eq, coordMap_idxFirstLast, coordMap_idxLastSecond, fst_pair,
        snd_pair] at h1' h2'
      exact ⟨h1'.1, by rw [← h1'.2]; exact h2'.2⟩
    · rintro ⟨hD, hval⟩
      refine ⟨φ (fst w), ?_, ?_⟩
      · show coordMap (idxFirstLast d k n) (pair w (φ (fst w))) ∈
          {p : Space (d + n) | fst p ∈ D ∧ snd p = φ (fst p)}
        rw [coordMap_idxFirstLast]
        simp only [mem_ofPred_eq, fst_pair, snd_pair]
        exact ⟨hD, trivial⟩
      · show coordMap (idxLastSecond d k n) (pair w (φ (fst w))) ∈
          {p : Space (n + k) | fst p ∈ E ∧ snd p = ψ (fst p)}
        rw [coordMap_idxLastSecond]
        simp only [mem_ofPred_eq, fst_pair, snd_pair]
        exact ⟨hmap _ hD, hval⟩
  rwa [hset] at hp

/-! ## 4. The remaining closure properties -/

/-- **Preimage under a coordinate map** (their `definable_preimage_coordinateEmbedding`). -/
theorem definable_preimage_coordEmb {k n : ℕ} (e : Fin k → Fin n) {A : Set (Space k)}
    (hA : S.Definable k A) : S.Definable n {x : Space n | coordMap e x ∈ A} :=
  definable_coordMap_preimage S e hA

/-- **Products** (their `definable_prod`). -/
theorem definable_prod {a b : ℕ} {A : Set (Space a)} {B : Set (Space b)}
    (hA : S.Definable a A) (hB : S.Definable b B) :
    S.Definable (a + b) {q : Space (a + b) | fst q ∈ A ∧ snd q ∈ B} :=
  lemma_3_1_i_proof S (definable_cylFst S b hA) (definable_cylSnd S (j := a) (N := b) hB)

/-- **Finite universal quantification** (their `definable_setOf_forall`). -/
theorem definable_setOf_forall {k : ℕ} {ι : Type*} [Fintype ι] (p : ι → Set (Space k))
    (h : ∀ i, S.Definable k (p i)) : S.Definable k (⋂ i, p i) := by
  classical
  have h' := definable_biInter S (Finset.univ : Finset ι) p (fun i _ => h i)
  rwa [show (⋂ i ∈ (Finset.univ : Finset ι), p i) = ⋂ i, p i from by
    ext x; simp] at h'

/-- The piecewise map `x ↦ if x ∈ D then φ x else ψ x`. -/
def piecewiseMap {k n : ℕ} (D : Set (Space k)) (φ ψ : Space k → Space n) : Space k → Space n := by
  classical
  exact fun x => if x ∈ D then φ x else ψ x

@[simp]
theorem piecewiseMap_of_mem {k n : ℕ} {D : Set (Space k)} {φ ψ : Space k → Space n} {x : Space k}
    (h : x ∈ D) : piecewiseMap D φ ψ x = φ x := by
  classical
  unfold piecewiseMap
  exact if_pos h

@[simp]
theorem piecewiseMap_of_not_mem {k n : ℕ} {D : Set (Space k)} {φ ψ : Space k → Space n}
    {x : Space k} (h : x ∉ D) : piecewiseMap D φ ψ x = ψ x := by
  classical
  unfold piecewiseMap
  exact if_neg h

/-- **Piecewise gluing of two definable maps** (their `definable_piecewise`). -/
theorem definableMap_piecewise {k n : ℕ} {D : Set (Space k)} {φ ψ : Space k → Space n}
    (hφ : DMapOn S D φ) (hψ : DMapOn S Dᶜ ψ) :
    DMapOn S univ (piecewiseMap D φ ψ) := by
  classical
  have h := S.definable_union _ hφ hψ
  have hset : ({q : Space (k + n) | fst q ∈ D ∧ snd q = φ (fst q)} ∪
      {q : Space (k + n) | fst q ∈ Dᶜ ∧ snd q = ψ (fst q)})
      = {q : Space (k + n) | fst q ∈ (univ : Set (Space k)) ∧
          snd q = piecewiseMap D φ ψ (fst q)} := by
    ext q
    simp only [mem_union, mem_ofPred_eq, mem_univ, true_and]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rw [piecewiseMap_of_mem h1]; exact h2
      · rw [piecewiseMap_of_not_mem h1]; exact h2
    · intro h
      by_cases h1 : fst q ∈ D
      · rw [piecewiseMap_of_mem h1] at h; exact Or.inl ⟨h1, h⟩
      · rw [piecewiseMap_of_not_mem h1] at h; exact Or.inr ⟨h1, h⟩
  rwa [hset] at h

/-! ## 5. The pullback of a real-fibre family along a map of bases

This is `Chapter2/BaseFiberTransport.lean`: `hasUniformFiniteness_of_lowerDimensions` handles a
low-dimensional cell `c ⊆ Space m` by taking a definable surjection `φ : Space c.dim → Space m`
onto it (`DefinableCellCharts.exists_definableSurjection`), pulling the family `A ⊆ Space (m+1)`
back along `φ`, and applying uniform finiteness in the *lower* base dimension `c.dim`.  The
pullback `{(p,t) : p ∈ D ∧ (φ p, t) ∈ A}` is the one place where the map calculus is used. -/

/-- The real fibre of `A ⊆ ℝ^{m+1}` over `x`, as a set of reals. -/
def preFibR {m : ℕ} (A : Set (Space (m + 1))) (x : Space m) : Set ℝ :=
  {t | snocPt x t ∈ A}

/-- The pullback of a real-fibre family along a map of bases, fibre coordinate untouched. -/
def baseFiberPreimage {m n : ℕ} (D : Set (Space n)) (φ : Space n → Space m)
    (A : Set (Space (m + 1))) : Set (Space (n + 1)) :=
  {w | fst w ∈ D ∧ pair (φ (fst w)) (snd w) ∈ A}

/-- **The pullback is definable** (their `definableBaseFiberPreimage`). -/
theorem definable_baseFiberPreimage {m n : ℕ} {D : Set (Space n)} {φ : Space n → Space m}
    {A : Set (Space (m + 1))} (hφ : DMapOn S D φ) (hA : S.Definable (m + 1) A) :
    S.Definable (n + 1) (baseFiberPreimage D φ A) := by
  have h1 : S.Definable ((n + 1) + m) {q : Space ((n + 1) + m) |
      coordMap (idxFirstLast n 1 m) q ∈
        {p : Space (n + m) | fst p ∈ D ∧ snd p = φ (fst p)}} :=
    definable_coordMap_preimage S (idxFirstLast n 1 m) hφ
  have h2 : S.Definable ((n + 1) + m) {q : Space ((n + 1) + m) |
      coordMap (idxLastSecond n 1 m) q ∈ A} :=
    definable_coordMap_preimage S (idxLastSecond n 1 m) hA
  have h := lemma_3_1_i_proof S h1 h2
  have hp := definable_projLast S m h
  have hset : {w : Space (n + 1) | ∃ y : Space m,
        pair w y ∈ ({q : Space ((n + 1) + m) |
            coordMap (idxFirstLast n 1 m) q ∈
              {p : Space (n + m) | fst p ∈ D ∧ snd p = φ (fst p)}} ∩
          {q : Space ((n + 1) + m) | coordMap (idxLastSecond n 1 m) q ∈ A})}
      = baseFiberPreimage D φ A := by
    ext w
    constructor
    · rintro ⟨y, h1', h2'⟩
      simp only [mem_ofPred_eq, coordMap_idxFirstLast, coordMap_idxLastSecond, fst_pair,
        snd_pair] at h1' h2'
      exact ⟨h1'.1, h1'.2 ▸ h2'⟩
    · rintro ⟨hD, hA'⟩
      refine ⟨φ (fst w), ?_, ?_⟩
      · show coordMap (idxFirstLast n 1 m) (pair w (φ (fst w))) ∈
          {p : Space (n + m) | fst p ∈ D ∧ snd p = φ (fst p)}
        rw [coordMap_idxFirstLast]
        simp only [mem_ofPred_eq, fst_pair, snd_pair]
        exact ⟨hD, trivial⟩
      · show coordMap (idxLastSecond n 1 m) (pair w (φ (fst w))) ∈ A
        rw [coordMap_idxLastSecond]
        simp only [fst_pair, snd_pair]
        exact hA'
  rw [hset] at hp
  exact hp

/-! ## 6. Transporting the fibres

The fibres of the pullback over `p ∈ D` and of `A` over `φ p` are *the same set of reals*, so
finiteness, `ncard` and uniform bounds transport with no work at all. -/

theorem fst_eq_init' {k : ℕ} (q : Space (k + 1)) : fst (m := k) (n := 1) q = init q := by
  funext i
  exact congrArg q (Fin.ext rfl)

theorem snd_eq_last' {k : ℕ} (q : Space (k + 1)) :
    snd (m := k) (n := 1) q = fun _ : Fin 1 => lastCoord q := by
  funext i
  rw [Subsingleton.elim i 0]
  exact congrArg q (Fin.ext rfl)

theorem fst_snocPt' {k : ℕ} (p : Space k) (t : ℝ) :
    fst (m := k) (n := 1) (snocPt p t) = p := by
  rw [fst_eq_init', init_snocPt]

theorem snd_snocPt' {k : ℕ} (p : Space k) (t : ℝ) :
    snd (m := k) (n := 1) (snocPt p t) = fun _ : Fin 1 => t := by
  rw [snd_eq_last', lastCoord_snocPt]

/-- **The fibre of the pullback over `p` is the fibre of `A` over `φ p`.** -/
theorem preFibR_baseFiberPreimage {m n : ℕ} {D : Set (Space n)} {φ : Space n → Space m}
    {A : Set (Space (m + 1))} {p : Space n} (hp : p ∈ D) :
    preFibR (baseFiberPreimage D φ A) p = preFibR A (φ p) := by
  ext t
  show snocPt p t ∈ baseFiberPreimage D φ A ↔ snocPt (φ p) t ∈ A
  constructor
  · rintro ⟨h1, h2⟩
    rw [fst_snocPt'] at h1 h2
    rw [snd_snocPt'] at h2
    rwa [pair_one_snocPt] at h2
  · intro h2
    refine ⟨?_, ?_⟩
    · rw [fst_snocPt']; exact hp
    · rw [fst_snocPt', snd_snocPt', pair_one_snocPt]
      exact h2

/-- Off `D` the pullback has empty fibres. -/
theorem preFibR_baseFiberPreimage_eq_empty {m n : ℕ} {D : Set (Space n)}
    {φ : Space n → Space m} {A : Set (Space (m + 1))} {p : Space n} (hp : p ∉ D) :
    preFibR (baseFiberPreimage D φ A) p = ∅ := by
  ext t
  constructor
  · rintro ⟨h1, -⟩
    exact absurd (by rwa [fst_snocPt'] at h1) hp
  · intro h
    exact absurd h (by simp)

theorem ncard_baseFiberPreimage {m n : ℕ} {D : Set (Space n)} {φ : Space n → Space m}
    {A : Set (Space (m + 1))} {p : Space n} (hp : p ∈ D) :
    (preFibR (baseFiberPreimage D φ A) p).ncard = (preFibR A (φ p)).ncard := by
  rw [preFibR_baseFiberPreimage hp]

/-- **Finiteness transports** (their `finite_baseFiberPreimage`). -/
theorem finite_baseFiberPreimage {m n : ℕ} {D : Set (Space n)} {φ : Space n → Space m}
    {A : Set (Space (m + 1))} (h : ∀ x ∈ D, (preFibR A (φ x)).Finite) (x : Space n) :
    (preFibR (baseFiberPreimage D φ A) x).Finite := by
  by_cases hx : x ∈ D
  · rw [preFibR_baseFiberPreimage hx]; exact h x hx
  · rw [preFibR_baseFiberPreimage_eq_empty hx]; exact Set.finite_empty

/-- **A uniform bound transports across a surjection onto the cell** (their
`baseFiberPreimage_card_le_iff`). -/
theorem baseFiberPreimage_card_le_iff {m n : ℕ} {D : Set (Space n)} {C : Set (Space m)}
    {φ : Space n → Space m} {A : Set (Space (m + 1))}
    (hmap : ∀ x ∈ D, φ x ∈ C) (hsurj : ∀ y ∈ C, ∃ x ∈ D, φ x = y) (k : ℕ) :
    (∀ x : Space n, (preFibR (baseFiberPreimage D φ A) x).ncard ≤ k) ↔
      ∀ y ∈ C, (preFibR A y).ncard ≤ k := by
  constructor
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := hsurj y hy
    rw [← ncard_baseFiberPreimage hx]
    exact h x
  · intro h x
    by_cases hx : x ∈ D
    · rw [ncard_baseFiberPreimage hx]
      exact h (φ x) (hmap x hx)
    · rw [preFibR_baseFiberPreimage_eq_empty hx, Set.ncard_empty]
      exact Nat.zero_le k

/-- **The low-dimensional cell case of `hasUniformFiniteness_of_lowerDimensions`.**

This is the step that needs the map calculus.  Given a definable surjection `φ : Space d → C`
from a *strictly lower* base dimension `d < m` onto a definable cell `C ⊆ Space m`, uniform
finiteness at dimension `d` bounds the fibre count on `C`: pull the family back along `φ`
(`definable_baseFiberPreimage`), bound the pullback by the induction hypothesis at `d`, and
transport the bound across the surjection (`baseFiberPreimage_card_le_iff`). -/
theorem exists_uniformBound_of_definableSurjection {m : ℕ}
    (hlower : ∀ d, d < m → ∀ (B : Set (Space (d + 1))), S.Definable (d + 1) B →
      (∀ p : Space d, (preFibR B p).Finite) → ∃ k : ℕ, ∀ p : Space d, (preFibR B p).ncard ≤ k)
    {A : Set (Space (m + 1))} (hA : S.Definable (m + 1) A)
    {C : Set (Space m)} {d : ℕ} (hd : d < m) {φ : Space d → Space m}
    (hφ : DMapOn S univ φ) (hmap : ∀ x : Space d, φ x ∈ C)
    (hsurj : ∀ y ∈ C, ∃ x : Space d, φ x = y)
    (hmsg : ∀ y ∈ C, (preFibR A y).Finite) :
    ∃ k : ℕ, ∀ y ∈ C, (preFibR A y).ncard ≤ k := by
  have hfin : ∀ x : Space d, (preFibR (baseFiberPreimage univ φ A) x).Finite :=
    fun x => finite_baseFiberPreimage (D := univ) (fun y _ => hmsg (φ y) (hmap y)) x
  obtain ⟨k, hk⟩ := hlower d hd (baseFiberPreimage univ φ A)
    (definable_baseFiberPreimage S hφ hA) hfin
  refine ⟨k, fun y hy => (baseFiberPreimage_card_le_iff (D := univ) (C := C)
    (fun x _ => hmap x) ?_ k).mp hk y hy⟩
  rintro y hy
  obtain ⟨x, rfl⟩ := hsurj y hy
  exact ⟨x, trivial, rfl⟩

/-- **Finite cover assembly** (their private `exists_uniform_cell_bound`): a bound on each
member of a finite cover of the base gives a bound everywhere. -/
theorem exists_uniformBound_of_finite_cover {m : ℕ} {A : Set (Space (m + 1))}
    (C : Finset (Set (Space m))) (hcov : ∀ x : Space m, ∃ c ∈ C, x ∈ c)
    (hb : ∀ c ∈ C, ∃ k : ℕ, ∀ x ∈ c, (preFibR A x).ncard ≤ k) :
    ∃ M : ℕ, ∀ x : Space m, (preFibR A x).ncard ≤ M := by
  classical
  choose k hk using hb
  refine ⟨C.sup (fun c => if h : c ∈ C then k c h else 0), fun x => ?_⟩
  obtain ⟨c, hc, hxc⟩ := hcov x
  have hval : (if h : c ∈ C then k c h else 0) = k c hc := dite_eq_left hc
  refine le_trans (hk c hc x hxc) ?_
  rw [← hval]
  exact Finset.le_sup (f := fun c => if h : c ∈ C then k c h else 0) hc

end
end CountingOMinimal

#print axioms CountingOMinimal.definable_of_DMapOn
#print axioms CountingOMinimal.exists_uniformBound_of_definableSurjection
#print axioms CountingOMinimal.definableMap_restrict
#print axioms CountingOMinimal.definableMap_preimage
#print axioms CountingOMinimal.definableMap_image
#print axioms CountingOMinimal.coordMap_idxFirstLast
#print axioms CountingOMinimal.coordMap_idxLastSecond
#print axioms CountingOMinimal.definableMap_comp
#print axioms CountingOMinimal.definable_preimage_coordEmb
#print axioms CountingOMinimal.definable_prod
#print axioms CountingOMinimal.definable_setOf_forall
#print axioms CountingOMinimal.definableMap_piecewise
#print axioms CountingOMinimal.definable_baseFiberPreimage
#print axioms CountingOMinimal.preFibR_baseFiberPreimage
#print axioms CountingOMinimal.finite_baseFiberPreimage
#print axioms CountingOMinimal.baseFiberPreimage_card_le_iff
#print axioms CountingOMinimal.exists_uniformBound_of_finite_cover
