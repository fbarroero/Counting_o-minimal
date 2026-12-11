/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Lemma 3.15 of Barroero--Widmer: the fibre-wise interior, closure and boundary are definable

Machine-checked proof of Lemma 3.15 of

  F. Barroero, M. Widmer, *Counting Lattice Points and O-Minimal Structures*,
  Int. Math. Res. Notices 2014 (18), 4932--4957,

against the abstract interface `CountingOMinimal.OMinStructure` of
`CountingOMinimal/Basic.lean`, in the exact shape of the statement-layer item
`lemma_3_15` of `CountingOMinimal/Section3.lean`, which is proved from this file:

  if `Z ⊆ ℝ^{m+n}` is definable, then so are
  `intFamily Z = {(T,x) : x ∈ int(Z_T)}`,
  `clFamily Z  = {(T,x) : x ∈ cl(Z_T)}`,
  `bdFamily Z  = {(T,x) : x ∈ bd(Z_T)}`.

No o-minimality, monotonicity, cell decomposition or choice is used: the three sets are
first-order definable in the structure, and the proof is the quantifier/coordinate calculus
of `CountingOMinimal/Section3/Elementary.lean` (`definable_coordMap_preimage`,
`definable_projLast`, `definable_biInter`, ...) applied to the `ε`-characterisation of
closure in the sup metric on `ℝⁿ = Fin n → ℝ`:

  `x ∈ closure A ↔ ∀ ε > 0, ∃ y ∈ A, dist x y < ε`,   `dist f g < ε ↔ ∀ i, |f i - g i| < ε`.

The work is in the *block calculus*: the ambient space `ℝ^{m+n+1+n}` of `(T, x, ε, x')` is
reached through the index maps `idxT`, `idxX`, `idxE`, `idxX'`; the `x'` block is eliminated
existentially (`definable_projLast`) and the `ε` coordinate *universally*
(`definable_forallBlock`), which is the shape of the closure condition.

Axiom printouts are at the end of the file.
-/
import CountingOMinimal.Section3.Elementary

open Set Function
namespace CountingOMinimal
noncomputable section

variable (S : OMinStructure)

/-! ## 0. An elementary real lemma -/

/-- For `c > 0`, `|a| < c ↔ a² < c²`. -/
theorem abs_sq_lt_sq {a c : ℝ} (hc : 0 < c) : (|a| < c ↔ a ^ 2 < c ^ 2) := by
  rw [sq_lt_sq, abs_of_pos hc]

/-! ## 1. Eliminating a block of coordinates universally -/

/-- `definable_projLast` with a universal instead of an existential quantifier. -/
theorem definable_forallBlock (j : ℕ) {m : ℕ} {A : Set (Space (m + j))}
    (hA : S.Definable (m + j) A) : S.Definable m {x : Space m | ∀ z : Space j, pair x z ∈ A} := by
  have hc : S.Definable (m + j) Aᶜ := S.definable_compl (m + j) hA
  have hp := definable_projLast S j hc
  have heq : {x : Space m | ∀ z : Space j, pair x z ∈ A}
      = {x : Space m | ∃ z : Space j, pair x z ∈ Aᶜ}ᶜ := by
    ext x
    simp
  rw [heq]
  exact S.definable_compl m hp

/-! ## 2. The coordinate calculus for `ℝ^{m+n+1+n}`

`ℝ^{m+n+1+n}` is the nest `((ℝ^m × ℝⁿ) × ℝ) × ℝⁿ` of `(T, x, ε, x')`: the point whose
closure condition is written below is `pair (pair (pair T x) e) x'`, and `definable_projLast`
removes first the `x'` block, while `definable_forallBlock` removes the `ε` coordinate. -/

/-- Index of the `i`-th parameter coordinate in `ℝ^{m+n+1+n}`. -/
def idxT (m n : ℕ) (i : Fin m) : Fin (m + n + 1 + n) :=
  Fin.castAdd n (Fin.castAdd 1 (Fin.castAdd n i))

/-- Index of the `i`-th point coordinate `x i` in `ℝ^{m+n+1+n}`. -/
def idxX (m n : ℕ) (i : Fin n) : Fin (m + n + 1 + n) :=
  Fin.castAdd n (Fin.castAdd 1 (Fin.natAdd m i))

/-- Index of the radius coordinate `ε` in `ℝ^{m+n+1+n}`. -/
def idxE (m n : ℕ) : Fin (m + n + 1 + n) :=
  Fin.castAdd n (Fin.last (m + n))

/-- Index of the `i`-th probe coordinate `x' i` in `ℝ^{m+n+1+n}`. -/
def idxX' (m n : ℕ) (i : Fin n) : Fin (m + n + 1 + n) :=
  Fin.natAdd (m + n + 1) i

theorem pt_idxT {m n : ℕ} (T : Space m) (x : Space n) (e : Space 1) (x' : Space n)
    (i : Fin m) : pair (pair (pair T x) e) x' (idxT m n i) = T i := by
  simp [idxT, pair]

theorem pt_idxX {m n : ℕ} (T : Space m) (x : Space n) (e : Space 1) (x' : Space n)
    (i : Fin n) : pair (pair (pair T x) e) x' (idxX m n i) = x i := by
  simp [idxX, pair]

theorem pt_idxE {m n : ℕ} (T : Space m) (x : Space n) (e : Space 1) (x' : Space n) :
    pair (pair (pair T x) e) x' (idxE m n) = e 0 := by
  have hlast : (Fin.last (m + n) : Fin (m + n + 1)) = Fin.natAdd (m + n) (0 : Fin 1) := by
    ext
    simp [Fin.natAdd]
  simp [idxE, pair, hlast]

theorem pt_idxX' {m n : ℕ} (T : Space m) (x : Space n) (e : Space 1) (x' : Space n)
    (i : Fin n) : pair (pair (pair T x) e) x' (idxX' m n i) = x' i := by
  simp [idxX', pair]

/-- The last coordinate of `(T, x, ε)` in `ℝ^{m+n+1}`, i.e. `ε`. -/
theorem pt_lastE {m n : ℕ} (T : Space m) (x : Space n) (e : Space 1) :
    pair (pair T x) e (Fin.last (m + n)) = e 0 := by
  have hlast : (Fin.last (m + n) : Fin (m + n + 1)) = Fin.natAdd (m + n) (0 : Fin 1) := by
    ext
    simp [Fin.natAdd]
  simp [pair, hlast]

/-! ## 3. The body of the closure formula and its definability -/

/-- The set of `(T, x, ε, x') ∈ ℝ^{m+n+1+n}` with `(x'_i - x_i)² < ε²` for all `i` and
`(T, x') ∈ Z`.  Together with `ε > 0` this is `dist x' x < ε ∧ (T,x') ∈ Z`. -/
def clBody {m n : ℕ} (Z : Set (Space (m + n))) : Set (Space (m + n + 1 + n)) :=
  {q | (∀ i : Fin n, (q (idxX' m n i) - q (idxX m n i)) ^ 2 < (q (idxE m n)) ^ 2) ∧
    pair (coordMap (idxT m n) q) (coordMap (idxX' m n) q) ∈ Z}

/-- Membership in `clBody` in the coordinates `(T, x, ε, x')`. -/
theorem mem_clBody_iff {m n : ℕ} {Z : Set (Space (m + n))} {T : Space m} {x : Space n}
    {e : Space 1} {x' : Space n} :
    pair (pair (pair T x) e) x' ∈ clBody Z ↔
      (∀ i : Fin n, (x' i - x i) ^ 2 < (e 0) ^ 2) ∧ pair T x' ∈ Z := by
  have hT : coordMap (idxT m n) (pair (pair (pair T x) e) x') = T := by
    funext i
    exact pt_idxT T x e x' i
  have hX' : coordMap (idxX' m n) (pair (pair (pair T x) e) x') = x' := by
    funext i
    exact pt_idxX' T x e x' i
  simp only [clBody, mem_ofPred_eq, pt_idxE, pt_idxX, pt_idxX', hT, hX']

/-- `clBody Z` is definable. -/
theorem definable_clBody {m n : ℕ} {Z : Set (Space (m + n))} (hZ : S.Definable (m + n) Z) :
    S.Definable (m + n + 1 + n) (clBody Z) := by
  -- `(x'_i - x_i)² < ε²`
  have h2 : S.Definable (m + n + 1 + n)
      {q : Space (m + n + 1 + n) |
        ∀ i : Fin n, (q (idxX' m n i) - q (idxX m n i)) ^ 2 < (q (idxE m n)) ^ 2} := by
    have hset : {q : Space (m + n + 1 + n) |
        ∀ i : Fin n, (q (idxX' m n i) - q (idxX m n i)) ^ 2 < (q (idxE m n)) ^ 2}
        = ⋂ i ∈ (Finset.univ : Finset (Fin n)),
            {q : Space (m + n + 1 + n) |
              (q (idxX' m n i) - q (idxX m n i)) ^ 2 < (q (idxE m n)) ^ 2} := by
      ext q
      simp
    rw [hset]
    refine definable_biInter S _ _ (fun i _ => ?_)
    refine S.semialgebraic _ ?_
    have hp := IsSemialgebraic.lt (n := m + n + 1 + n)
      ((MvPolynomial.X (idxX' m n i) - MvPolynomial.X (idxX m n i)) ^ 2 -
        MvPolynomial.X (idxE m n) ^ 2 : MvPolynomial (Fin (m + n + 1 + n)) ℝ)
    have hset2 : {q : Space (m + n + 1 + n) |
        MvPolynomial.eval q ((MvPolynomial.X (idxX' m n i) - MvPolynomial.X (idxX m n i)) ^ 2 -
          MvPolynomial.X (idxE m n) ^ 2) < 0}
        = {q : Space (m + n + 1 + n) |
            (q (idxX' m n i) - q (idxX m n i)) ^ 2 < (q (idxE m n)) ^ 2} := by
      ext q
      simp
    rwa [hset2] at hp
  -- `(T, x') ∈ Z`
  have h3 : S.Definable (m + n + 1 + n)
      {q : Space (m + n + 1 + n) |
        pair (coordMap (idxT m n) q) (coordMap (idxX' m n) q) ∈ Z} := by
    have hmap := definable_coordMap_preimage S (Fin.append (idxT m n) (idxX' m n)) hZ
    have hcm : ∀ q : Space (m + n + 1 + n),
        coordMap (Fin.append (idxT m n) (idxX' m n)) q
          = pair (coordMap (idxT m n) q) (coordMap (idxX' m n) q) := by
      intro q
      funext i
      refine Fin.addCases (motive := fun i => coordMap (Fin.append (idxT m n) (idxX' m n)) q i
        = pair (coordMap (idxT m n) q) (coordMap (idxX' m n) q) i)
        (fun l => ?_) (fun r => ?_) i
      · simp [coordMap, pair]
      · simp [coordMap, pair]
    have hset3 : {q : Space (m + n + 1 + n) |
          coordMap (Fin.append (idxT m n) (idxX' m n)) q ∈ Z}
        = {q : Space (m + n + 1 + n) |
            pair (coordMap (idxT m n) q) (coordMap (idxX' m n) q) ∈ Z} := by
      ext q
      simp only [mem_ofPred_eq]
      rw [hcm q]
    rwa [hset3] at hmap
  have h23 := lemma_3_1_i_proof S h2 h3
  have hset : clBody Z
      = ({q : Space (m + n + 1 + n) |
          ∀ i : Fin n, (q (idxX' m n i) - q (idxX m n i)) ^ 2 < (q (idxE m n)) ^ 2}) ∩
        {q : Space (m + n + 1 + n) |
          pair (coordMap (idxT m n) q) (coordMap (idxX' m n) q) ∈ Z} := rfl
  rw [hset]
  exact h23

/-! ## 4. The fibre-wise closure is definable -/

/-- The `ε`-characterisation of closure, in the shape produced by the block calculus: one
existential elimination of the probe `x'` and one universal elimination of the radius `ε`. -/
theorem clFamily_eq {m n : ℕ} (Z : Set (Space (m + n))) :
    {x : Space (m + n) | ∀ z : Space 1,
        pair x z ∈ {p : Space (m + n + 1) | ¬ (0 < p (Fin.last (m + n))) ∨
          ∃ z' : Space n, pair p z' ∈ clBody Z}}
      = clFamily Z := by
  ext x
  simp only [mem_ofPred_eq, clFamily]
  constructor
  · intro H
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    rcases H (fun _ : Fin 1 => ε) with hneg | ⟨x', hx'⟩
    · -- the `ε ≤ 0` branch is impossible
      exact absurd hε (by
        rw [← pt_lastE (m := m) (n := n) (fst (m := m) (n := n) x)
          (snd (m := m) (n := n) x) (fun _ : Fin 1 => ε)]
        rw [← pair_fst_snd (p := x)] at hneg
        exact hneg)
    · rw [show pair (pair x (fun _ : Fin 1 => ε)) x'
          = pair (pair (pair (fst (m := m) (n := n) x) (snd (m := m) (n := n) x))
              (fun _ : Fin 1 => ε)) x' from by rw [pair_fst_snd]] at hx'
      obtain ⟨hball, hZ⟩ := mem_clBody_iff.1 hx'
      refine ⟨x', hZ, ?_⟩
      rw [dist_comm, dist_pi_lt_iff hε]
      intro i
      rw [Real.dist_eq]
      exact abs_sq_lt_sq hε |>.2 (hball i)
  · intro hclo z
    by_cases hz : 0 < pair x z (Fin.last (m + n))
    · right
      have hz0 : 0 < z 0 := by
        have h2 : pair x z (Fin.last (m + n)) = z 0 := by
          rw [← pair_fst_snd (p := x)]
          exact pt_lastE (fst (m := m) (n := n) x) (snd (m := m) (n := n) x) z
        rwa [h2] at hz
      obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 hclo (z 0) hz0
      refine ⟨y, ?_⟩
      rw [show pair (pair x z) y
          = pair (pair (pair (fst (m := m) (n := n) x) (snd (m := m) (n := n) x)) z) y
          from by rw [pair_fst_snd]]
      refine mem_clBody_iff.2 ⟨fun i => ?_, hy⟩
      refine (abs_sq_lt_sq hz0).1 ?_
      rw [← Real.dist_eq]
      exact dist_pi_lt_iff hz0 |>.1 (by rw [dist_comm]; exact hd) i
    · exact Or.inl hz

/-- **Lemma 3.15, closure claim.**  `{(T,x) : x ∈ cl(Z_T)}` is definable. -/
theorem definable_clFamily {m n : ℕ} {Z : Set (Space (m + n))} (hZ : S.Definable (m + n) Z) :
    S.Definable (m + n) (clFamily Z) := by
  have hA := definable_clBody S hZ
  have hp1 : S.Definable (m + n + 1)
      {p : Space (m + n + 1) | ∃ z : Space n, pair p z ∈ clBody Z} :=
    definable_projLast S n hA
  have hneg : S.Definable (m + n + 1)
      {p : Space (m + n + 1) | ¬ (0 < p (Fin.last (m + n)))} := by
    have hpos : S.Definable (m + n + 1)
        {p : Space (m + n + 1) | 0 < p (Fin.last (m + n))} := by
      refine S.semialgebraic _ ?_
      have hp := IsSemialgebraic.lt (n := m + n + 1)
        (- MvPolynomial.X (Fin.last (m + n)) : MvPolynomial (Fin (m + n + 1)) ℝ)
      have hset : {p : Space (m + n + 1) |
          MvPolynomial.eval p (- MvPolynomial.X (Fin.last (m + n))) < 0}
          = {p : Space (m + n + 1) | 0 < p (Fin.last (m + n))} := by
        ext p
        simp
      rwa [hset] at hp
    exact S.definable_compl (m + n + 1) hpos
  have hp2 : S.Definable (m + n + 1)
      {p : Space (m + n + 1) | ¬ (0 < p (Fin.last (m + n))) ∨
        ∃ z : Space n, pair p z ∈ clBody Z} := by
    have hset : {p : Space (m + n + 1) | ¬ (0 < p (Fin.last (m + n))) ∨
          ∃ z : Space n, pair p z ∈ clBody Z}
        = {p : Space (m + n + 1) | ¬ (0 < p (Fin.last (m + n)))} ∪
          {p : Space (m + n + 1) | ∃ z : Space n, pair p z ∈ clBody Z} := by
      ext p
      simp
    rw [hset]
    exact S.definable_union (m + n + 1) hneg hp1
  have hp3 : S.Definable (m + n)
      {x : Space (m + n) | ∀ z : Space 1,
        pair x z ∈ {p : Space (m + n + 1) | ¬ (0 < p (Fin.last (m + n))) ∨
          ∃ z' : Space n, pair p z' ∈ clBody Z}} :=
    definable_forallBlock S 1 hp2
  rw [← clFamily_eq Z]
  exact hp3

end
end CountingOMinimal

namespace CountingOMinimal
noncomputable section

variable (S : OMinStructure)

/-! ## 5. The fibre-wise interior and boundary -/

theorem fiber_compl {m n : ℕ} (Z : Set (Space (m + n))) (T : Space m) :
    (fiber Z T)ᶜ = fiber Zᶜ T := by
  ext x
  simp [fiber]

/-- The fibre-wise interior is the complement of the fibre-wise closure of the complement. -/
theorem intFamily_eq {m n : ℕ} (Z : Set (Space (m + n))) :
    intFamily Z = (clFamily Zᶜ)ᶜ := by
  ext p
  simp only [intFamily, clFamily, mem_ofPred_eq, mem_compl_iff]
  rw [interior_eq_compl_closure_compl, fiber_compl]
  simp

/-- The fibre-wise boundary is the intersection of the fibre-wise closures of `Z` and `Zᶜ`. -/
theorem bdFamily_eq {m n : ℕ} (Z : Set (Space (m + n))) :
    bdFamily Z = clFamily Z ∩ clFamily Zᶜ := by
  ext p
  simp only [bdFamily, clFamily, mem_ofPred_eq, mem_inter_iff]
  rw [frontier_eq_closure_inter_closure, fiber_compl]
  simp

/-- **Lemma 3.15, interior claim.**  `{(T,x) : x ∈ int(Z_T)}` is definable. -/
theorem definable_intFamily {m n : ℕ} {Z : Set (Space (m + n))} (hZ : S.Definable (m + n) Z) :
    S.Definable (m + n) (intFamily Z) := by
  rw [intFamily_eq]
  exact S.definable_compl (m + n)
    (definable_clFamily S (S.definable_compl (m + n) hZ))

/-- **Lemma 3.15, boundary claim.**  `{(T,x) : x ∈ bd(Z_T)}` is definable. -/
theorem definable_bdFamily {m n : ℕ} {Z : Set (Space (m + n))} (hZ : S.Definable (m + n) Z) :
    S.Definable (m + n) (bdFamily Z) := by
  rw [bdFamily_eq]
  exact lemma_3_1_i_proof S (definable_clFamily S hZ)
    (definable_clFamily S (S.definable_compl (m + n) hZ))

/-- **Lemma 3.15** (Barroero--Widmer).  If `Z ⊆ ℝ^{m+n}` is definable then so are the
fibre-wise interior, closure and boundary families.

This is the statement of `CountingOMinimal.Statement.lemma_3_15`, unweakened. -/
theorem lemma_3_15_proof {m n : ℕ} {Z : Set (Space (m + n))} (hZ : S.IsDefinableFamily Z) :
    S.IsDefinableFamily (intFamily Z) ∧ S.IsDefinableFamily (clFamily Z) ∧
      S.IsDefinableFamily (bdFamily Z) :=
  ⟨definable_intFamily S hZ, definable_clFamily S hZ, definable_bdFamily S hZ⟩

/-! ## 6. Statement check

The paper item of `CountingOMinimal/Section3.lean`, re-derived verbatim, so that
nothing above is weakened.  (The three separate claims are `lemma_3_15_int`, `_cl`, `_bd`
there.) -/

example (S : OMinStructure) {m n : ℕ} {Z : Set (Space (m + n))}
    (hZ : S.IsDefinableFamily Z) :
    S.IsDefinableFamily (intFamily Z) ∧ S.IsDefinableFamily (clFamily Z) ∧
      S.IsDefinableFamily (bdFamily Z) :=
  lemma_3_15_proof S hZ

example (S : OMinStructure) {m n : ℕ} {Z : Set (Space (m + n))}
    (hZ : S.IsDefinableFamily Z) : S.IsDefinableFamily (intFamily Z) :=
  (lemma_3_15_proof S hZ).1

example (S : OMinStructure) {m n : ℕ} {Z : Set (Space (m + n))}
    (hZ : S.IsDefinableFamily Z) : S.IsDefinableFamily (clFamily Z) :=
  (lemma_3_15_proof S hZ).2.1

example (S : OMinStructure) {m n : ℕ} {Z : Set (Space (m + n))}
    (hZ : S.IsDefinableFamily Z) : S.IsDefinableFamily (bdFamily Z) :=
  (lemma_3_15_proof S hZ).2.2

end
end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.definable_forallBlock
#print axioms CountingOMinimal.definable_clBody
#print axioms CountingOMinimal.definable_clFamily
#print axioms CountingOMinimal.definable_intFamily
#print axioms CountingOMinimal.definable_bdFamily
#print axioms CountingOMinimal.lemma_3_15_proof
