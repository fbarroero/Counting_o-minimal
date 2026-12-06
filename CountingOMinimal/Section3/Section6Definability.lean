/-
Copyright: TBD (the repository has no licence or copyright holder yet).

# §6 of Barroero--Widmer: the definability layer ("A Geometric Inequality")

Machine-checked proofs of the two *unnumbered* facts that §6 states and uses in the proof of
Lemma 6.2:

1. `orthogonalGroup_isDefinable_proof` — `O_n(ℝ) ⊆ ℝ^{n²}` is semialgebraic, hence definable
   ("it is defined by polynomial equalities"), the statement `orthogonalGroup_isDefinable` of
   `CountingOMinimal/Statement/Section6.lean`;
2. `definableSet_6_2_proof` — the set
   `S = {(φ, T, y) ∈ ℝ^{n²+m+n} : φ ∈ O_n(ℝ), y ∈ φ(Z_T)}`
   is definable, the statement `definableSet_6_2` of the same file.

Both are pure first-order/semialgebraic facts: no o-minimality, no measure theory, no cell
decomposition.  Only the definition layer of `Statement/Basic.lean` is used (`End`, `toMatrix`,
`endApply`, `orthogonalGroup`, `fiber`), together with the coordinate calculus of
`CountingOMinimal/Section3/Elementary.lean`.

Axiom printouts are at the end of the file.
-/
import CountingOMinimal.Section3.Elementary

open Set Function
namespace CountingOMinimal
noncomputable section

variable (S : OMinStructure)

/-! ## 1. `O_n(ℝ)` is semialgebraic

`A ∈ O_n(ℝ) ↔ A * Aᵀ = 1`, i.e. `∑_k A_{ik} A_{jk} = δ_{ij}` for all `i, j`: finitely many
polynomial equations in the entries of `A`. -/

/-- The polynomial `∑_k X_{ik} X_{jk} - δ_{ij}` whose vanishing set picks out one entry of
`A Aᵀ - 1`. -/
def orthPoly (n : ℕ) (ij : Fin n × Fin n) : MvPolynomial (Fin (n * n)) ℝ :=
  (∑ k : Fin n, MvPolynomial.X (finProdFinEquiv (ij.1, k)) *
      MvPolynomial.X (finProdFinEquiv (ij.2, k))) -
    MvPolynomial.C (if ij.1 = ij.2 then 1 else 0)

theorem eval_orthPoly (n : ℕ) (ij : Fin n × Fin n) (q : Space (n * n)) :
    MvPolynomial.eval q (orthPoly n ij) =
      (toMatrix q * Matrix.transpose (toMatrix q)) ij.1 ij.2 - (1 : Matrix (Fin n) (Fin n) ℝ) ij.1 ij.2 := by
  simp [orthPoly, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
    toMatrix, ite_apply]

theorem mem_orthogonalGroup_iff_matrix {n : ℕ} {q : End n} :
    q ∈ orthogonalGroup n ↔ toMatrix q * Matrix.transpose (toMatrix q) = 1 :=
  Matrix.mem_orthogonalGroup_iff (Fin n) ℝ

/-- **§6, unnumbered: `O_n(ℝ)` is definable.** -/
theorem orthogonalGroup_isDefinable_proof (n : ℕ) : S.Definable (n * n) (orthogonalGroup n) := by
  have hterm : ∀ ij : Fin n × Fin n, S.Definable (n * n)
      {q : Space (n * n) | MvPolynomial.eval q (orthPoly n ij) = 0} :=
    fun ij => S.semialgebraic _ (IsSemialgebraic.zero (orthPoly n ij))
  have h := definable_biInter S (Finset.univ : Finset (Fin n × Fin n))
    (fun ij => {q : Space (n * n) | MvPolynomial.eval q (orthPoly n ij) = 0})
    (fun ij _ => hterm ij)
  have hset : orthogonalGroup n
      = ⋂ ij ∈ (Finset.univ : Finset (Fin n × Fin n)),
          {q : Space (n * n) | MvPolynomial.eval q (orthPoly n ij) = 0} := by
    ext q
    simp only [mem_iInter, Finset.mem_univ, true_implies, mem_ofPred_eq,
      eval_orthPoly]
    constructor
    · intro hq ij
      have hm : toMatrix q * Matrix.transpose (toMatrix q) = 1 :=
        mem_orthogonalGroup_iff_matrix.mp hq
      rw [hm]
      simp
    · intro hq
      refine mem_orthogonalGroup_iff_matrix.mpr (Matrix.ext ?_)
      intro i j
      exact sub_eq_zero.mp (hq (i, j))
  rw [hset]
  exact h

end
end CountingOMinimal

namespace CountingOMinimal
noncomputable section

variable (S : OMinStructure)

/-! ## 2. The set `S = {(φ,T,y) : φ ∈ O_n(ℝ), y ∈ φ(Z_T)}` is definable

Layout in `ℝ^{n²+m+n+n}`: `(φ, T, y, z)`, i.e. the nest `pair (pair (pair φ T) y) z`; the last
block `z` is eliminated. -/

/-- Index of the `φ` block in `ℝ^{n²+m+n+n}`. -/
def iPhi (n m : ℕ) (k : Fin (n * n)) : Fin (n * n + m + n + n) :=
  Fin.castAdd n (Fin.castAdd n (Fin.castAdd m k))

/-- Index of the `T` block in `ℝ^{n²+m+n+n}`. -/
def iT (n m : ℕ) (j : Fin m) : Fin (n * n + m + n + n) :=
  Fin.castAdd n (Fin.castAdd n (Fin.natAdd (n * n) j))

/-- Index of the `y` block in `ℝ^{n²+m+n+n}`. -/
def iY (n m : ℕ) (i : Fin n) : Fin (n * n + m + n + n) :=
  Fin.castAdd n (Fin.natAdd (n * n + m) i)

/-- Index of the `z` block in `ℝ^{n²+m+n+n}`. -/
def iZ (n m : ℕ) (j : Fin n) : Fin (n * n + m + n + n) :=
  Fin.natAdd (n * n + m + n) j

theorem set6_phi {m n : ℕ} (φ : End n) (T : Space m) (y z : Space n) (k : Fin (n * n)) :
    pair (pair (pair φ T) y) z (iPhi n m k) = φ k := by
  simp [iPhi, pair]

theorem set6_T {m n : ℕ} (φ : End n) (T : Space m) (y z : Space n) (j : Fin m) :
    pair (pair (pair φ T) y) z (iT n m j) = T j := by
  simp [iT, pair]

theorem set6_Y {m n : ℕ} (φ : End n) (T : Space m) (y z : Space n) (i : Fin n) :
    pair (pair (pair φ T) y) z (iY n m i) = y i := by
  simp [iY, pair]

theorem set6_Z {m n : ℕ} (φ : End n) (T : Space m) (y z : Space n) (j : Fin n) :
    pair (pair (pair φ T) y) z (iZ n m j) = z j := by
  simp [iZ, pair]

/-- The `i`-th row equation of `y = φ z`. -/
def rowPoly (n m : ℕ) (i : Fin n) : MvPolynomial (Fin (n * n + m + n + n)) ℝ :=
  MvPolynomial.X (iY n m i) -
    ∑ j : Fin n, MvPolynomial.X (iPhi n m (finProdFinEquiv (i, j))) * MvPolynomial.X (iZ n m j)

theorem eval_rowPoly {m n : ℕ} (i : Fin n) (q : Space (n * n + m + n + n)) :
    MvPolynomial.eval q (rowPoly n m i) =
      q (iY n m i) - ∑ j : Fin n, q (iPhi n m (finProdFinEquiv (i, j))) * q (iZ n m j) := by
  simp [rowPoly]

end
end CountingOMinimal

namespace CountingOMinimal
noncomputable section

variable (S : OMinStructure)

/-- Coordinate identity: reading the `φ`-block. -/
theorem coord_phi_block {m n : ℕ} (p : Space (n * n + m + n)) (z : Space n) :
    coordMap (iPhi n m) (pair p z)
      = fst (m := n * n) (n := m) (fst (m := n * n + m) (n := n) p) := by
  funext k
  simp [coordMap, iPhi, pair, fst]

/-- Coordinate identity: reading the `(T, z)` block. -/
theorem coord_Tz_block {m n : ℕ} (p : Space (n * n + m + n)) (z : Space n) :
    coordMap (Fin.append (iT n m) (iZ n m)) (pair p z)
      = pair (snd (m := n * n) (n := m) (fst (m := n * n + m) (n := n) p)) z := by
  funext k
  refine Fin.addCases (motive := fun k => coordMap (Fin.append (iT n m) (iZ n m)) (pair p z) k
    = pair (snd (m := n * n) (n := m) (fst (m := n * n + m) (n := n) p)) z k)
    (fun l => ?_) (fun r => ?_) k
  · simp [coordMap, pair, iT, fst, snd]
  · simp [coordMap, pair, iZ, snd]

/-- Coordinate identity: the `y`-block. -/
theorem coord_y_block {m n : ℕ} (p : Space (n * n + m + n)) (z : Space n) (i : Fin n) :
    pair p z (iY n m i) = snd (m := n * n + m) (n := n) p i := by
  simp [pair, iY, snd]

/-- The `i`-th row equation, read at `(φ,T,y,z)`: `eval` vanishes iff `y i = (φ z) i`. -/
theorem row_iff {m n : ℕ} (φ : End n) (T : Space m) (y z : Space n) (i : Fin n) :
    MvPolynomial.eval (pair (pair (pair φ T) y) z) (rowPoly n m i) = 0 ↔
      y i = endApply φ z i := by
  rw [eval_rowPoly]
  have h1 : pair (pair (pair φ T) y) z (iY n m i) = y i := set6_Y φ T y z i
  have h2 : ∀ j : Fin n, pair (pair (pair φ T) y) z (iPhi n m (finProdFinEquiv (i, j)))
      * pair (pair (pair φ T) y) z (iZ n m j)
      = φ (finProdFinEquiv (i, j)) * z j := by
    intro j
    rw [set6_phi, set6_Z]
  rw [h1, Finset.sum_congr rfl (fun j _ => h2 j)]
  simp only [endApply, toMatrix, Matrix.mulVec, dotProduct]
  constructor <;> intro h <;> linarith

/-- **§6, unnumbered: the set `S` of Lemma 6.2 is definable.** -/
theorem definableSet_6_2_proof (m n : ℕ) {Z : Set (Space (m + n))} (hZ : S.IsDefinableFamily Z) :
    S.Definable (n * n + m + n)
      {p : Space (n * n + m + n) |
        ∃ (φ : End n) (T : Space m) (y : Space n),
          p = pair (pair φ T) y ∧ φ ∈ orthogonalGroup n ∧ y ∈ endApply φ '' fiber Z T} := by
  classical
  have hφ : S.Definable (n * n + m + n + n)
      {q : Space (n * n + m + n + n) | coordMap (iPhi n m) q ∈ orthogonalGroup n} :=
    definable_coordMap_preimage S (iPhi n m) (orthogonalGroup_isDefinable_proof S n)
  have hZq : S.Definable (n * n + m + n + n)
      {q : Space (n * n + m + n + n) |
        coordMap (Fin.append (iT n m) (iZ n m)) q ∈ Z} :=
    definable_coordMap_preimage S (Fin.append (iT n m) (iZ n m)) hZ
  have hrow : ∀ i : Fin n, S.Definable (n * n + m + n + n)
      {q : Space (n * n + m + n + n) | MvPolynomial.eval q (rowPoly n m i) = 0} :=
    fun i => S.semialgebraic _ (IsSemialgebraic.zero (rowPoly n m i))
  have hrows : S.Definable (n * n + m + n + n)
      (⋂ i ∈ (Finset.univ : Finset (Fin n)),
        {q : Space (n * n + m + n + n) | MvPolynomial.eval q (rowPoly n m i) = 0}) :=
    definable_biInter S _ _ (fun i _ => hrow i)
  have hAll : S.Definable (n * n + m + n + n)
      (({q : Space (n * n + m + n + n) | coordMap (iPhi n m) q ∈ orthogonalGroup n} ∩
        {q : Space (n * n + m + n + n) |
          coordMap (Fin.append (iT n m) (iZ n m)) q ∈ Z}) ∩
        ⋂ i ∈ (Finset.univ : Finset (Fin n)),
          {q : Space (n * n + m + n + n) | MvPolynomial.eval q (rowPoly n m i) = 0}) :=
    lemma_3_1_i_proof S (lemma_3_1_i_proof S hφ hZq) hrows
  have hproj := definable_projLast S n hAll
  have hset : {p : Space (n * n + m + n) | ∃ z : Space n, pair p z ∈
      (({q : Space (n * n + m + n + n) | coordMap (iPhi n m) q ∈ orthogonalGroup n} ∩
        {q : Space (n * n + m + n + n) |
          coordMap (Fin.append (iT n m) (iZ n m)) q ∈ Z}) ∩
        ⋂ i ∈ (Finset.univ : Finset (Fin n)),
          {q : Space (n * n + m + n + n) | MvPolynomial.eval q (rowPoly n m i) = 0})}
      = {p : Space (n * n + m + n) |
        ∃ (φ : End n) (T : Space m) (y : Space n),
          p = pair (pair φ T) y ∧ φ ∈ orthogonalGroup n ∧ y ∈ endApply φ '' fiber Z T} := by
    ext p
    constructor
    · rintro ⟨z, ⟨h1, h2⟩, h3⟩
      simp only [mem_iInter, Finset.mem_univ, true_implies, mem_ofPred_eq] at h3
      have hpeq : p = pair (pair (fst (m := n * n) (n := m) (fst (m := n * n + m) (n := n) p))
          (snd (m := n * n) (n := m) (fst (m := n * n + m) (n := n) p)))
          (snd (m := n * n + m) (n := n) p) := by
        rw [pair_fst_snd, pair_fst_snd]
      have h3'' : ∀ i : Fin n, MvPolynomial.eval
          (pair (pair (pair (fst (m := n * n) (n := m) (fst (m := n * n + m) (n := n) p))
            (snd (m := n * n) (n := m) (fst (m := n * n + m) (n := n) p)))
            (snd (m := n * n + m) (n := n) p)) z) (rowPoly n m i) = 0 := by
        intro i
        rw [← hpeq]
        exact h3 i
      refine ⟨_, _, _, hpeq, ?_, ?_⟩
      · simp only [mem_ofPred_eq] at h1 ⊢
        rwa [coord_phi_block] at h1
      · simp only [mem_ofPred_eq] at h2 ⊢
        rw [coord_Tz_block] at h2
        exact ⟨z, h2, funext fun i => ((row_iff _ _ _ z i).mp (h3'' i)).symm⟩
    · rintro ⟨φ, T, y, rfl, hO, z, hz, hzy⟩
      refine ⟨z, ⟨?_, ?_⟩, ?_⟩
      · simp only [mem_ofPred_eq]
        rw [coord_phi_block]
        simpa using hO
      · simp only [mem_ofPred_eq]
        rw [coord_Tz_block]
        simpa using hz
      · simp only [mem_iInter, Finset.mem_univ, true_implies, mem_ofPred_eq]
        intro i
        exact (row_iff φ T y z i).mpr (by rw [hzy])
  rw [hset] at hproj
  exact hproj

end
end CountingOMinimal

namespace CountingOMinimal
noncomputable section

variable (S : OMinStructure)

/-! ## 3. The fibres of `S`: `S_{(φ,T)} = φ(Z_T)` (6.4) -/

/-- **§6, (6.4)**: the fibre of the definable set `S` over `(φ,T)` is the image of `Z_T` under
`φ`, for `φ ∈ O_n(ℝ)`.  (For `φ ∉ O_n(ℝ)` the fibre is empty.) -/
theorem fiber_set_6_2 (m n : ℕ) (Z : Set (Space (m + n))) (φ : End n) (T : Space m)
    (hφ : φ ∈ orthogonalGroup n) :
    fiber (setOf fun p : Space (n * n + m + n) =>
        ∃ (φ : End n) (T : Space m) (y : Space n),
          p = pair (pair φ T) y ∧ φ ∈ orthogonalGroup n ∧ y ∈ endApply φ '' fiber Z T)
      (pair φ T) = endApply φ '' fiber Z T := by
  ext y
  constructor
  · rintro ⟨φ', T', y', heq, hO, hy⟩
    simp only [pair] at heq
    -- `pair (pair φ' T') y' = pair (pair φ T) y` forces `φ' = φ`, `T' = T`, `y' = y`
    have h1 : φ' = φ := by
      funext k
      have := congrFun heq (Fin.castAdd n (Fin.castAdd m k))
      simpa [pair] using this.symm
    have hT : T' = T := by
      funext j
      have := congrFun heq (Fin.castAdd n (Fin.natAdd (n * n) j))
      simpa [pair] using this.symm
    have h2 : y' = y := by
      funext i
      have := congrFun heq (Fin.natAdd (n * n + m) i)
      simpa [pair] using this.symm
    rw [h2, h1, hT] at hy
    exact hy
  · intro hy
    exact ⟨φ, T, y, rfl, hφ, hy⟩

end
end CountingOMinimal

/-! ## 4. Statement check

The two items of `CountingOMinimal/Statement/Section6.lean`, re-derived verbatim, so that nothing
above is weakened. -/

namespace CountingOMinimal

noncomputable section

example (S : OMinStructure) (n : ℕ) : S.Definable (n * n) (orthogonalGroup n) :=
  orthogonalGroup_isDefinable_proof S n

example (S : OMinStructure) (m n : ℕ) (Z : Set (Space (m + n)))
    (hZ : S.IsDefinableFamily Z) :
    S.Definable (n * n + m + n)
      {p : Space (n * n + m + n) |
        ∃ (φ : End n) (T : Space m) (y : Space n),
          p = pair (pair φ T) y ∧ φ ∈ orthogonalGroup n ∧ y ∈ endApply φ '' fiber Z T} :=
  definableSet_6_2_proof S m n hZ

end
end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.orthogonalGroup_isDefinable_proof
#print axioms CountingOMinimal.definableSet_6_2_proof
#print axioms CountingOMinimal.row_iff
#print axioms CountingOMinimal.fiber_set_6_2
