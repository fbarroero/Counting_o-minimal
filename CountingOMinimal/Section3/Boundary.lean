/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Definability of the boundary family of a definable family of subsets of `ℝ`

For a definable family `Z ⊆ ℝ^{k+1}` of subsets of `ℝ` (fibres `Z_a ⊆ ℝ`), the set of
pairs `(a,t)` with `t` in the boundary of `Z_a` is definable.  This is Lemma 3.15 of

  F. Barroero, M. Widmer, *Counting Lattice Points and O-Minimal Structures*,
  Int. Math. Res. Notices 2014 (18), 4932--4957,

in the one-dimensional fibre case `n = 1` that Corollary 3.13's component clause needs
(`CountingOMinimal.Statement.lemma_3_15_bd`).  Only the abstract interface
`CountingOMinimal.OMinStructure` is used; in particular no cell decomposition.

The boundary is written in *order* form, which avoids `+`, `-` and the Euclidean metric:

  `t ∈ bdSet T ↔ ∀ l < t, ∀ u > t, (∃ s ∈ T, l < s < u) ∧ (∃ s ∉ T, l < s < u)`

(`mem_frontier_iff_Ioo` in `Components.lean` identifies this with `frontier` for
`T ⊆ ℝ`).  Definability then follows the interface's clauses: two coordinate inequalities
(`definable_lt`, transported along index maps via `definable_coordMap_preimage`), one
preimage of `Z`, then three projections (`definable_proj`), two intersections and a
complement.
-/
import CountingOMinimal.Section3.Frontier
import CountingOMinimal.Section3.Elementary

open Set Function
open scoped Topology

namespace CountingOMinimal
noncomputable section

/-! ## 1. The real fibre and the order boundary of a family -/

/-- The fibre of `Z ⊆ ℝ^{k+1}` at `a ∈ ℝ^k`, as a subset of `ℝ`. -/
def fibreReal {k : ℕ} (Z : Set (Space (k + 1))) (a : Space k) : Set ℝ :=
  {t : ℝ | snocPt a t ∈ Z}

theorem mem_fibreReal {k : ℕ} {Z : Set (Space (k + 1))} {a : Space k} {t : ℝ} :
    t ∈ fibreReal Z a ↔ snocPt a t ∈ Z := Iff.rfl

/-- The order boundary of a subset of `ℝ`: every open interval around `t` meets `T` and
`Tᶜ`. -/
def bdSet (T : Set ℝ) : Set ℝ :=
  {t : ℝ | ∀ l u : ℝ, l < t → t < u →
    (∃ s ∈ T, l < s ∧ s < u) ∧ (∃ s ∉ T, l < s ∧ s < u)}

theorem mem_bdSet {T : Set ℝ} {t : ℝ} :
    t ∈ bdSet T ↔ ∀ l u : ℝ, l < t → t < u →
      (∃ s ∈ T, l < s ∧ s < u) ∧ (∃ s ∉ T, l < s ∧ s < u) := Iff.rfl

/-- **The boundary family** of `Z ⊆ ℝ^{k+1}`: `{(a,t) : t ∈ bd(Z_a)}`. -/
def bdFam {k : ℕ} (Z : Set (Space (k + 1))) : Set (Space (k + 1)) :=
  {p : Space (k + 1) | lastCoord p ∈ bdSet (fibreReal Z (init p))}

theorem mem_bdFam {k : ℕ} {Z : Set (Space (k + 1))} {p : Space (k + 1)} :
    p ∈ bdFam Z ↔ lastCoord p ∈ bdSet (fibreReal Z (init p)) := Iff.rfl

/-! ## 2. Coordinate inequalities in definable form

Two patterns suffice: "the coordinate `N` positions from the end is below the last one" and
"the last coordinate is below the previous one". -/

theorem definable_initInitLt (S : OMinStructure) (N : ℕ) :
    S.Definable (N + 3) {q : Space (N + 3) | lastCoord (init (init q)) < lastCoord q} := by
  set e : Fin 2 → Fin (N + 3) :=
    fun b => if b = 0 then Fin.castSucc (Fin.castSucc (Fin.last N)) else Fin.last (N + 2) with he
  have h := definable_coordMap_preimage S e S.definable_lt
  have hset : {q : Space (N + 3) | coordMap e q ∈ {y : Space 2 | y 0 < y 1}}
      = {q : Space (N + 3) | lastCoord (init (init q)) < lastCoord q} := by
    ext q
    have h0 : e 0 = Fin.castSucc (Fin.castSucc (Fin.last N)) := by simp [he]
    have h1 : e 1 = Fin.last (N + 2) := by simp [he]
    show coordMap e q 0 < coordMap e q 1 ↔ _
    rw [coordMap_apply, coordMap_apply, h0, h1]
    rfl
  rwa [hset] at h

theorem definable_lastLt_init (S : OMinStructure) (N : ℕ) :
    S.Definable (N + 2) {q : Space (N + 2) | lastCoord q < lastCoord (init q)} := by
  set e : Fin 2 → Fin (N + 2) :=
    fun b => if b = 0 then Fin.last (N + 1) else Fin.castSucc (Fin.last N) with he
  have h := definable_coordMap_preimage S e S.definable_lt
  have hset : {q : Space (N + 2) | coordMap e q ∈ {y : Space 2 | y 0 < y 1}}
      = {q : Space (N + 2) | lastCoord q < lastCoord (init q)} := by
    ext q
    have h0 : e 0 = Fin.last (N + 1) := by simp [he]
    have h1 : e 1 = Fin.castSucc (Fin.last N) := by simp [he]
    show coordMap e q 0 < coordMap e q 1 ↔ _
    rw [coordMap_apply, coordMap_apply, h0, h1]
    rfl
  rwa [hset] at h

/-- The fibre atom `(init p, s) ∈ Z`, in the coordinates `(p,l,u,s)` of `ℝ^{k+4}`. -/
theorem definable_fibreAtom (S : OMinStructure) {k : ℕ} {Z : Set (Space (k + 1))}
    (hZ : S.Definable (k + 1) Z) :
    S.Definable (k + 4) {q : Space (k + 4) |
      snocPt (init (init (init (init q)))) (lastCoord q) ∈ Z} := by
  set e : Fin (k + 1) → Fin (k + 4) :=
    fun i => if i = Fin.last k then Fin.last (k + 3) else Fin.castLE (by omega) i with he
  have h := definable_coordMap_preimage S e hZ
  have hfun : ∀ q : Space (k + 4),
      coordMap e q = snocPt (init (init (init (init q)))) (lastCoord q) := by
    intro q
    funext i
    have hne : ∀ j : Fin k, (Fin.castSucc j : Fin (k + 1)) ≠ Fin.last k := by
      intro j hcon
      have hv := congrArg Fin.val hcon
      simp at hv
      omega
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | hlast
    · simp [coordMap_apply, he, hne j, snocPt, init]
      exact congrArg q (Fin.ext rfl)
    · subst hlast
      simp [coordMap_apply, he, snocPt, init, lastCoord]
  have hset : {q : Space (k + 4) | coordMap e q ∈ Z}
      = {q : Space (k + 4) | snocPt (init (init (init (init q)))) (lastCoord q) ∈ Z} := by
    simp only [hfun]
  rwa [hset] at h

/-! ## 3. Definability of the boundary family -/

/-- **Lemma 3.15 (boundary), `n = 1`.**  The boundary family of a definable family of
subsets of `ℝ` is definable. -/
theorem definable_bdFam (S : OMinStructure) {k : ℕ} {Z : Set (Space (k + 1))}
    (hZ : S.Definable (k + 1) Z) : S.Definable (k + 1) (bdFam Z) := by
  classical
  -- ### stage A: `ℝ^{k+1} × ℝ × ℝ × ℝ`, coordinates `(p,l,u,s)`
  have hAtom : ∀ {Z' : Set (Space (k + 1))}, S.Definable (k + 1) Z' →
      S.Definable (k + 4) {q : Space (k + 4) |
        snocPt (init (init (init (init q)))) (lastCoord q) ∈ Z' ∧
          lastCoord (init (init q)) < lastCoord q ∧ lastCoord q < lastCoord (init q)} := by
    intro Z' hZ'
    exact lemma_3_1_i_proof S (definable_fibreAtom S hZ')
      (lemma_3_1_i_proof S (definable_initInitLt S (k + 1)) (definable_lastLt_init S (k + 2)))
  -- ### stage B: eliminate `s` — `ℝ^{k+1} × ℝ × ℝ`, coordinates `(p,l,u)`
  have hB : ∀ {Z' : Set (Space (k + 1))}, S.Definable (k + 1) Z' →
      S.Definable (k + 3) {x : Space (k + 3) |
        ∃ s : ℝ, snocPt (init (init (init x))) s ∈ Z' ∧
          lastCoord (init x) < s ∧ s < lastCoord x} := by
    intro Z' hZ'
    set A : Set (Space (k + 4)) := {q : Space (k + 4) |
      snocPt (init (init (init (init q)))) (lastCoord q) ∈ Z' ∧
        lastCoord (init (init q)) < lastCoord q ∧ lastCoord q < lastCoord (init q)} with hA
    have h := S.definable_proj (k + 3) (hAtom hZ')
    have hset : {x : Space (k + 3) | ∃ t : ℝ, snocPt x t ∈ A}
        = {x : Space (k + 3) | ∃ s : ℝ, snocPt (init (init (init x))) s ∈ Z' ∧
          lastCoord (init x) < s ∧ s < lastCoord x} := by
      ext x
      simp only [hA, mem_ofPred_eq, init_snocPt, lastCoord_snocPt]
    rw [hset] at h
    exact h
  -- ### stage C: eliminate `u` from the complement — `ℝ^{k+1} × ℝ`, coordinates `(p,l)`
  have hC : S.Definable (k + 2) {y : Space (k + 2) | ∃ u : ℝ,
      lastCoord (init y) < u ∧
        ¬ ((∃ s : ℝ, snocPt (init (init y)) s ∈ Z ∧ lastCoord y < s ∧ s < u) ∧
           (∃ s : ℝ, snocPt (init (init y)) s ∉ Z ∧ lastCoord y < s ∧ s < u))} := by
    have hneg : S.Definable (k + 3) {x : Space (k + 3) |
        ¬ ((∃ s : ℝ, snocPt (init (init (init x))) s ∈ Z ∧ lastCoord (init x) < s ∧
              s < lastCoord x) ∧
           (∃ s : ℝ, snocPt (init (init (init x))) s ∉ Z ∧ lastCoord (init x) < s ∧
              s < lastCoord x))} :=
      S.definable_compl (k + 3) (lemma_3_1_i_proof S (hB hZ) (hB (S.definable_compl (k + 1) hZ)))
    set A : Set (Space (k + 3)) := {x : Space (k + 3) |
        ¬ ((∃ s : ℝ, snocPt (init (init (init x))) s ∈ Z ∧ lastCoord (init x) < s ∧
              s < lastCoord x) ∧
           (∃ s : ℝ, snocPt (init (init (init x))) s ∉ Z ∧ lastCoord (init x) < s ∧
              s < lastCoord x))} with hA
    have hnegA : S.Definable (k + 3) A := hneg
    have hup : S.Definable (k + 3)
        {x : Space (k + 3) | lastCoord (init (init x)) < lastCoord x} :=
      definable_initInitLt S k
    have h := S.definable_proj (k + 2) (lemma_3_1_i_proof S hup hnegA)
    have hset : {y : Space (k + 2) | ∃ t : ℝ, snocPt y t ∈
        ({x : Space (k + 3) | lastCoord (init (init x)) < lastCoord x} ∩ A)}
        = {y : Space (k + 2) | ∃ u : ℝ, lastCoord (init y) < u ∧
          ¬ ((∃ s : ℝ, snocPt (init (init y)) s ∈ Z ∧ lastCoord y < s ∧ s < u) ∧
             (∃ s : ℝ, snocPt (init (init y)) s ∉ Z ∧ lastCoord y < s ∧ s < u))} := by
      ext y
      simp only [hA, mem_ofPred_eq, mem_inter_iff, init_snocPt, lastCoord_snocPt]
    rw [hset] at h
    exact h
  -- ### stage D: eliminate `l` — `ℝ^{k+1}`, coordinates `p`
  have hD : S.Definable (k + 1) {p : Space (k + 1) | ∃ l : ℝ,
      (∃ u : ℝ, lastCoord p < u ∧
        ¬ ((∃ s : ℝ, snocPt (init p) s ∈ Z ∧ l < s ∧ s < u) ∧
           (∃ s : ℝ, snocPt (init p) s ∉ Z ∧ l < s ∧ s < u))) ∧
      l < lastCoord p} := by
    have hlow : S.Definable (k + 2) {y : Space (k + 2) | lastCoord y < lastCoord (init y)} :=
      definable_lastLt_init S k
    set A : Set (Space (k + 2)) := {y : Space (k + 2) |
        (∃ u : ℝ, lastCoord (init y) < u ∧
          ¬ ((∃ s : ℝ, snocPt (init (init y)) s ∈ Z ∧ lastCoord y < s ∧ s < u) ∧
             (∃ s : ℝ, snocPt (init (init y)) s ∉ Z ∧ lastCoord y < s ∧ s < u)))} with hA
    have hCA : S.Definable (k + 2) A := hC
    have h := S.definable_proj (k + 1) (lemma_3_1_i_proof S hCA hlow)
    have hset : {p : Space (k + 1) | ∃ t : ℝ, snocPt p t ∈
        (A ∩ {y : Space (k + 2) | lastCoord y < lastCoord (init y)})}
        = {p : Space (k + 1) | ∃ l : ℝ,
          (∃ u : ℝ, lastCoord p < u ∧
            ¬ ((∃ s : ℝ, snocPt (init p) s ∈ Z ∧ l < s ∧ s < u) ∧
               (∃ s : ℝ, snocPt (init p) s ∉ Z ∧ l < s ∧ s < u))) ∧
          l < lastCoord p} := by
      ext p
      simp only [hA, mem_ofPred_eq, mem_inter_iff, init_snocPt, lastCoord_snocPt]
    rw [hset] at h
    exact h
  -- ### the complement of `hD` is the boundary family
  have heq : bdFam Z = {p : Space (k + 1) | ∃ l : ℝ,
      (∃ u : ℝ, lastCoord p < u ∧
        ¬ ((∃ s : ℝ, snocPt (init p) s ∈ Z ∧ l < s ∧ s < u) ∧
           (∃ s : ℝ, snocPt (init p) s ∉ Z ∧ l < s ∧ s < u))) ∧
      l < lastCoord p}ᶜ := by
    ext p
    constructor
    · intro h hB
      obtain ⟨l, ⟨u, hu, hnu⟩, hl⟩ := hB
      exact hnu (h l u hl hu)
    · intro h l u hl hu
      by_contra hc
      exact h ⟨l, ⟨u, hu, hc⟩, hl⟩
  rw [heq]
  exact S.definable_compl (k + 1) hD

end
end CountingOMinimal

namespace CountingOMinimal
noncomputable section

/-- The order closure of a subset of `ℝ`. -/
def clSet (T : Set ℝ) : Set ℝ :=
  {t : ℝ | ∀ l u : ℝ, l < t → t < u → ∃ s ∈ T, l < s ∧ s < u}

theorem mem_clSet {T : Set ℝ} {t : ℝ} :
    t ∈ clSet T ↔ ∀ l u : ℝ, l < t → t < u → ∃ s ∈ T, l < s ∧ s < u := Iff.rfl

/-- The order interior of a subset of `ℝ`. -/
def intSet (T : Set ℝ) : Set ℝ :=
  {t : ℝ | ∃ l u : ℝ, l < t ∧ t < u ∧ ∀ s : ℝ, l < s → s < u → s ∈ T}

theorem mem_intSet {T : Set ℝ} {t : ℝ} :
    t ∈ intSet T ↔ ∃ l u : ℝ, l < t ∧ t < u ∧ ∀ s : ℝ, l < s → s < u → s ∈ T := Iff.rfl

/-- The closure family of `Z ⊆ ℝ^{k+1}`: `{(a,t) : t ∈ cl(Z_a)}`. -/
def clFam {k : ℕ} (Z : Set (Space (k + 1))) : Set (Space (k + 1)) :=
  {p : Space (k + 1) | lastCoord p ∈ clSet (fibreReal Z (init p))}

/-- The interior family of `Z ⊆ ℝ^{k+1}`: `{(a,t) : t ∈ int(Z_a)}`. -/
def intFam {k : ℕ} (Z : Set (Space (k + 1))) : Set (Space (k + 1)) :=
  {p : Space (k + 1) | lastCoord p ∈ intSet (fibreReal Z (init p))}

theorem clSet_eq_closure (T : Set ℝ) : clSet T = closure T :=
  Set.ext fun _ => mem_closure_iff_Ioo.symm

theorem intSet_eq_interior (T : Set ℝ) : intSet T = interior T := by
  ext x
  rw [mem_intSet, mem_interior_iff_Ioo]
  constructor
  · rintro ⟨l, u, hl, hu, hsub⟩
    exact ⟨l, u, hl, hu, fun y hy => hsub y hy.1 hy.2⟩
  · rintro ⟨l, u, hl, hu, hsub⟩
    exact ⟨l, u, hl, hu, fun s h1 h2 => hsub ⟨h1, h2⟩⟩

/-! ## 4. Definability of the closure family -/

theorem definable_clFam (S : OMinStructure) {k : ℕ} {Z : Set (Space (k + 1))}
    (hZ : S.Definable (k + 1) Z) : S.Definable (k + 1) (clFam Z) := by
  classical
  have hAtom : ∀ {Z' : Set (Space (k + 1))}, S.Definable (k + 1) Z' →
      S.Definable (k + 4) {q : Space (k + 4) |
        snocPt (init (init (init (init q)))) (lastCoord q) ∈ Z' ∧
          lastCoord (init (init q)) < lastCoord q ∧ lastCoord q < lastCoord (init q)} := by
    intro Z' hZ'
    exact lemma_3_1_i_proof S (definable_fibreAtom S hZ')
      (lemma_3_1_i_proof S (definable_initInitLt S (k + 1)) (definable_lastLt_init S (k + 2)))
  have hB : S.Definable (k + 3) {x : Space (k + 3) |
      ∃ s : ℝ, snocPt (init (init (init x))) s ∈ Z ∧
        lastCoord (init x) < s ∧ s < lastCoord x} := by
    set A : Set (Space (k + 4)) := {q : Space (k + 4) |
      snocPt (init (init (init (init q)))) (lastCoord q) ∈ Z ∧
        lastCoord (init (init q)) < lastCoord q ∧ lastCoord q < lastCoord (init q)} with hA
    have h := S.definable_proj (k + 3) (hAtom hZ)
    have hset : {x : Space (k + 3) | ∃ t : ℝ, snocPt x t ∈ A}
        = {x : Space (k + 3) | ∃ s : ℝ, snocPt (init (init (init x))) s ∈ Z ∧
          lastCoord (init x) < s ∧ s < lastCoord x} := by
      ext x
      simp only [hA, mem_ofPred_eq, init_snocPt, lastCoord_snocPt]
    rw [hset] at h
    exact h
  have hC : S.Definable (k + 2) {y : Space (k + 2) | ∃ u : ℝ,
      lastCoord (init y) < u ∧
        ¬ (∃ s : ℝ, snocPt (init (init y)) s ∈ Z ∧ lastCoord y < s ∧ s < u)} := by
    have hneg : S.Definable (k + 3) {x : Space (k + 3) |
        ¬ (∃ s : ℝ, snocPt (init (init (init x))) s ∈ Z ∧ lastCoord (init x) < s ∧
            s < lastCoord x)} :=
      S.definable_compl (k + 3) hB
    set A : Set (Space (k + 3)) := {x : Space (k + 3) |
        ¬ (∃ s : ℝ, snocPt (init (init (init x))) s ∈ Z ∧ lastCoord (init x) < s ∧
            s < lastCoord x)} with hA
    have hnegA : S.Definable (k + 3) A := hneg
    have hup : S.Definable (k + 3)
        {x : Space (k + 3) | lastCoord (init (init x)) < lastCoord x} :=
      definable_initInitLt S k
    have h := S.definable_proj (k + 2) (lemma_3_1_i_proof S hup hnegA)
    have hset : {y : Space (k + 2) | ∃ t : ℝ, snocPt y t ∈
        ({x : Space (k + 3) | lastCoord (init (init x)) < lastCoord x} ∩ A)}
        = {y : Space (k + 2) | ∃ u : ℝ, lastCoord (init y) < u ∧
          ¬ (∃ s : ℝ, snocPt (init (init y)) s ∈ Z ∧ lastCoord y < s ∧ s < u)} := by
      ext y
      simp only [hA, mem_ofPred_eq, mem_inter_iff, init_snocPt, lastCoord_snocPt]
    rw [hset] at h
    exact h
  have hD : S.Definable (k + 1) {p : Space (k + 1) | ∃ l : ℝ,
      (∃ u : ℝ, lastCoord p < u ∧
        ¬ (∃ s : ℝ, snocPt (init p) s ∈ Z ∧ l < s ∧ s < u)) ∧
      l < lastCoord p} := by
    have hlow : S.Definable (k + 2) {y : Space (k + 2) | lastCoord y < lastCoord (init y)} :=
      definable_lastLt_init S k
    set A : Set (Space (k + 2)) := {y : Space (k + 2) | ∃ u : ℝ,
        lastCoord (init y) < u ∧
          ¬ (∃ s : ℝ, snocPt (init (init y)) s ∈ Z ∧ lastCoord y < s ∧ s < u)} with hA
    have hCA : S.Definable (k + 2) A := hC
    have h := S.definable_proj (k + 1) (lemma_3_1_i_proof S hCA hlow)
    have hset : {p : Space (k + 1) | ∃ t : ℝ, snocPt p t ∈
        (A ∩ {y : Space (k + 2) | lastCoord y < lastCoord (init y)})}
        = {p : Space (k + 1) | ∃ l : ℝ,
          (∃ u : ℝ, lastCoord p < u ∧
            ¬ (∃ s : ℝ, snocPt (init p) s ∈ Z ∧ l < s ∧ s < u)) ∧
          l < lastCoord p} := by
      ext p
      simp only [hA, mem_ofPred_eq, mem_inter_iff, init_snocPt, lastCoord_snocPt]
    rw [hset] at h
    exact h
  have heq : clFam Z = {p : Space (k + 1) | ∃ l : ℝ,
      (∃ u : ℝ, lastCoord p < u ∧
        ¬ (∃ s : ℝ, snocPt (init p) s ∈ Z ∧ l < s ∧ s < u)) ∧
      l < lastCoord p}ᶜ := by
    ext p
    constructor
    · intro h hB
      obtain ⟨l, ⟨u, hu, hnu⟩, hl⟩ := hB
      obtain ⟨s, hs, hls, hsu⟩ := h l u hl hu
      exact hnu ⟨s, hs, hls, hsu⟩
    · intro h l u hl hu
      by_contra hc
      exact h ⟨l, ⟨u, hu, fun ⟨s, hs, hls, hsu⟩ => hc ⟨s, hs, hls, hsu⟩⟩, hl⟩
  rw [heq]
  exact S.definable_compl (k + 1) hD

/-! ## 5. Definability of the interior family -/

theorem definable_intFam (S : OMinStructure) {k : ℕ} {Z : Set (Space (k + 1))}
    (hZ : S.Definable (k + 1) Z) : S.Definable (k + 1) (intFam Z) := by
  classical
  have hAtom : ∀ {Z' : Set (Space (k + 1))}, S.Definable (k + 1) Z' →
      S.Definable (k + 4) {q : Space (k + 4) |
        snocPt (init (init (init (init q)))) (lastCoord q) ∈ Z' ∧
          lastCoord (init (init q)) < lastCoord q ∧ lastCoord q < lastCoord (init q)} := by
    intro Z' hZ'
    exact lemma_3_1_i_proof S (definable_fibreAtom S hZ')
      (lemma_3_1_i_proof S (definable_initInitLt S (k + 1)) (definable_lastLt_init S (k + 2)))
  -- the complement of the fibre atom inside the box
  have hB : S.Definable (k + 3) {x : Space (k + 3) |
      ∃ s : ℝ, snocPt (init (init (init x))) s ∉ Z ∧
        lastCoord (init x) < s ∧ s < lastCoord x} := by
    set A : Set (Space (k + 4)) := {q : Space (k + 4) |
      snocPt (init (init (init (init q)))) (lastCoord q) ∈ (Zᶜ) ∧
        lastCoord (init (init q)) < lastCoord q ∧ lastCoord q < lastCoord (init q)} with hA
    have h := S.definable_proj (k + 3) (hAtom (S.definable_compl (k + 1) hZ))
    have hset : {x : Space (k + 3) | ∃ t : ℝ, snocPt x t ∈ A}
        = {x : Space (k + 3) | ∃ s : ℝ, snocPt (init (init (init x))) s ∉ Z ∧
          lastCoord (init x) < s ∧ s < lastCoord x} := by
      ext x
      simp only [hA, mem_ofPred_eq, init_snocPt, lastCoord_snocPt, mem_compl_iff]
    rw [hset] at h
    exact h
  have hC : S.Definable (k + 2) {y : Space (k + 2) | ∃ u : ℝ,
      lastCoord (init y) < u ∧
        ∀ s : ℝ, lastCoord y < s → s < u → snocPt (init (init y)) s ∈ Z} := by
    have hneg : S.Definable (k + 3) {x : Space (k + 3) |
        ¬ (∃ s : ℝ, snocPt (init (init (init x))) s ∉ Z ∧ lastCoord (init x) < s ∧
            s < lastCoord x)} :=
      S.definable_compl (k + 3) hB
    set A : Set (Space (k + 3)) := {x : Space (k + 3) |
        ¬ (∃ s : ℝ, snocPt (init (init (init x))) s ∉ Z ∧ lastCoord (init x) < s ∧
            s < lastCoord x)} with hA
    have hnegA : S.Definable (k + 3) A := hneg
    have hup : S.Definable (k + 3)
        {x : Space (k + 3) | lastCoord (init (init x)) < lastCoord x} :=
      definable_initInitLt S k
    have h := S.definable_proj (k + 2) (lemma_3_1_i_proof S hup hnegA)
    have hset : {y : Space (k + 2) | ∃ t : ℝ, snocPt y t ∈
        ({x : Space (k + 3) | lastCoord (init (init x)) < lastCoord x} ∩ A)}
        = {y : Space (k + 2) | ∃ u : ℝ, lastCoord (init y) < u ∧
          ∀ s : ℝ, lastCoord y < s → s < u → snocPt (init (init y)) s ∈ Z} := by
      ext y
      simp only [hA, mem_ofPred_eq, mem_inter_iff, init_snocPt, lastCoord_snocPt,
        not_exists, not_and]
      constructor
      · rintro ⟨t, ht, H⟩
        exact ⟨t, ht, fun s hQs hst => by
          by_contra hP
          exact H s hP hQs hst⟩
      · rintro ⟨u, hu, H⟩
        exact ⟨u, hu, fun x hP hQx hxu => hP (H x hQx hxu)⟩
    rw [hset] at h
    exact h
  have hD : S.Definable (k + 1) {p : Space (k + 1) | ∃ l : ℝ,
      (∃ u : ℝ, lastCoord p < u ∧
        ∀ s : ℝ, l < s → s < u → snocPt (init p) s ∈ Z) ∧
      l < lastCoord p} := by
    have hlow : S.Definable (k + 2) {y : Space (k + 2) | lastCoord y < lastCoord (init y)} :=
      definable_lastLt_init S k
    set A : Set (Space (k + 2)) := {y : Space (k + 2) | ∃ u : ℝ,
        lastCoord (init y) < u ∧
          ∀ s : ℝ, lastCoord y < s → s < u → snocPt (init (init y)) s ∈ Z} with hA
    have hCA : S.Definable (k + 2) A := hC
    have h := S.definable_proj (k + 1) (lemma_3_1_i_proof S hCA hlow)
    have hset : {p : Space (k + 1) | ∃ t : ℝ, snocPt p t ∈
        (A ∩ {y : Space (k + 2) | lastCoord y < lastCoord (init y)})}
        = {p : Space (k + 1) | ∃ l : ℝ,
          (∃ u : ℝ, lastCoord p < u ∧
            ∀ s : ℝ, l < s → s < u → snocPt (init p) s ∈ Z) ∧
          l < lastCoord p} := by
      ext p
      simp only [hA, mem_ofPred_eq, mem_inter_iff, init_snocPt, lastCoord_snocPt]
    rw [hset] at h
    exact h
  have heq : intFam Z = {p : Space (k + 1) | ∃ l : ℝ,
      (∃ u : ℝ, lastCoord p < u ∧
        ∀ s : ℝ, l < s → s < u → snocPt (init p) s ∈ Z) ∧
      l < lastCoord p} := by
    ext p
    constructor
    · rintro ⟨l, u, hl, hu, hsub⟩
      exact ⟨l, ⟨u, hu, hsub⟩, hl⟩
    · rintro ⟨l, ⟨u, hu, hsub⟩, hl⟩
      exact ⟨l, u, hl, hu, hsub⟩
  rw [heq]
  exact hD

end
end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.definable_initInitLt
#print axioms CountingOMinimal.definable_lastLt_init
#print axioms CountingOMinimal.definable_fibreAtom
#print axioms CountingOMinimal.definable_bdFam
#print axioms CountingOMinimal.definable_clFam
#print axioms CountingOMinimal.definable_intFam
