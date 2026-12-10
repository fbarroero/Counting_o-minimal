/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Products of cells

For `n ≥ 1`, the product `C × D ⊆ ℝ^{m+n}` of a cell `C ⊆ ℝ^m` of index `d` and a cell
`D ⊆ ℝ^n` of index `e` is a cell of index `d + e`, where `C × D` is `image2 pair C D`
(Lemma 3.1 (ii)'s encoding of `ℝ^m × ℝ^n` in `ℝ^{m+n}`).

The index is additive — the cell-level multiplicativity of the dimension index.  The proof is
an induction on the cell `D`: over the base cell `C × D'` of a graph/region cell, the defining
function is the old one composed with the projection `snd`, which stays continuous and
definable; the two base cases `n = 1` (a point, an interval) are the graph of a constant and
the region between two constant (possibly infinite) `EReal` functions over `C`.

The hypothesis `0 < n` is necessary: `Space 0` has no cells (`IsCell.zero_false`).
-/
import CountingOMinimal.Section3.CellsDefinable
import CountingOMinimal.Section3.Derived

open Set Function
namespace CountingOMinimal
noncomputable section

variable (S : OMinStructure)

/-! ## 1. Coordinate bookkeeping between `ℝ^{m+(n+1)}` and `ℝ^{(m+n)+1}` -/

/-- The first `m` coordinates of `init p` are those of `p`. -/
theorem fst_init {m n : ℕ} (p : Space (m + (n + 1))) : fst (init p) = fst p := by
  funext i
  show p (Fin.castSucc (Fin.castAdd n i)) = p (Fin.castAdd (n + 1) i)
  rw [show (Fin.castSucc (Fin.castAdd n i) : Fin ((m + n) + 1)) = Fin.castAdd (n + 1) i
    from Fin.ext (by simp)]

/-- The last `n` coordinates of `init p` are the first `n` coordinates of `snd p`. -/
theorem snd_init {m n : ℕ} (p : Space (m + (n + 1))) : snd (init p) = init (snd p) := by
  funext j
  show p (Fin.castSucc (Fin.natAdd m j)) = p (Fin.natAdd m (Fin.castSucc j))
  rw [show (Fin.castSucc (Fin.natAdd m j) : Fin ((m + n) + 1)) = Fin.natAdd m (Fin.castSucc j)
    from Fin.ext (by simp)]

/-- The first `m+n` coordinates of `p : Space (m+(n+1))` are `(fst p, init (snd p))`. -/
theorem init_eq_pair_fst_init_snd {m n : ℕ} (p : Space (m + (n + 1))) :
    init p = pair (fst p) (init (snd p)) := by
  funext i
  refine Fin.addCases (m := m) (fun l => ?_) (fun r => ?_) i
  · show p (Fin.castSucc (Fin.castAdd n l)) = pair (fst p) (init (snd p)) (Fin.castAdd n l)
    rw [pair, Fin.append_left, fst]
    exact congrArg p (Fin.ext (by simp))
  · show p (Fin.castSucc (Fin.natAdd m r)) = pair (fst p) (init (snd p)) (Fin.natAdd m r)
    rw [pair, Fin.append_right]
    show p (Fin.castSucc (Fin.natAdd m r)) = snd p (Fin.castSucc r)
    rw [snd]
    exact congrArg p (Fin.ext (by simp))

/-- `p : Space (m+(n+1))` is `pair (fst p) (snocPt (init (snd p)) (lastCoord p))`. -/
theorem eq_pair_fst_snocPt {m n : ℕ} (p : Space (m + (n + 1))) :
    p = pair (fst p) (snocPt (init (snd (m := m) (n := n + 1) p)) (lastCoord p)) := by
  rw [pair_snocPt, ← init_eq_pair_fst_init_snd p]
  exact (snocPt_init_last p).symm

/-! ## 2. Constant `EReal` graphs over a definable set are definable -/

/-- `{p : ℝ^{m+1} | init p ∈ C ∧ c = lastCoord p}` for a constant `c : EReal`. -/
theorem definable_const_eq {m : ℕ} {C : Set (Space m)} (hC : S.Definable m C) (c : EReal) :
    S.Definable (m + 1) {p : Space (m + 1) | init p ∈ C ∧ c = (lastCoord p : EReal)} := by
  rcases ereal_trichotomy c with h | ⟨r, rfl⟩ | h
  · subst h
    have hset : {p : Space (m + 1) | init p ∈ C ∧ (⊥ : EReal) = (lastCoord p : EReal)} = ∅ := by
      ext p
      simp
    rw [hset]
    exact S.definable_empty (m + 1)
  · have hE : {p : Space (m + 1) | init p ∈ C ∧ ((r : EReal) = (lastCoord p : EReal))}
        = image2 pair C {x : Space 1 | x 0 = r} := by
      ext p
      constructor
      · rintro ⟨hp, hr⟩
        have hr' : r = lastCoord p := (EReal.coe_eq_coe_iff).mp hr
        refine ⟨init p, hp, fun _ : Fin 1 => r, by simp, ?_⟩
        rw [hr', ← snocPt_eq_pair_one]
        exact snocPt_init_last p
      · rintro ⟨c, hc, x, hx, rfl⟩
        have hx' : x = fun _ : Fin 1 => r := by
          funext i
          rw [Fin.fin_one_eq_zero i]
          exact hx
        subst hx'
        refine ⟨?_, ?_⟩
        · rw [init_pair_one_cell]
          exact hc
        · rw [lastCoord_pair_one_cell, ← hx]
    rw [hE]
    exact lemma_3_1_ii_proof S hC (S.definable_point r)
  · subst h
    have hset : {p : Space (m + 1) | init p ∈ C ∧ (⊤ : EReal) = (lastCoord p : EReal)} = ∅ := by
      ext p
      simp
    rw [hset]
    exact S.definable_empty (m + 1)

/-! ## 3. Products with graph and region cells

The product of `C` with the graph of `f` over `X` is the graph of `f ∘ snd` over `C × X`; the
product with the region between `f` and `g` over `X` is the region between `f ∘ snd` and
`g ∘ snd` over `C × X`. -/

theorem init_pair_cp {m n : ℕ} (c : Space m) (d : Space (n + 1)) :
    init (n := m + n) (pair (m := m) (n := n + 1) c d) = pair c (init d) := by
  rw [init_eq_pair_fst_init_snd, fst_pair, snd_pair]

theorem lastCoord_pair_gen {m n : ℕ} (c : Space m) (d : Space (n + 1)) :
    lastCoord (pair (m := m) (n := n + 1) c d) = lastCoord d := by
  show pair (m := m) (n := n + 1) c d (Fin.last (m + n)) = d (Fin.last n)
  rw [pair, show (Fin.last (m + n) : Fin (m + (n + 1))) = Fin.natAdd m (Fin.last n)
    from Fin.ext (by simp), Fin.append_right]

/-- The three bookkeeping facts for a point `q` whose `init` is `pair c x`. -/
theorem fst_of_init_eq {m n : ℕ} {q : Space (m + (n + 1))} {c : Space m} {x : Space n}
    (hqx : pair c x = init q) : fst q = c := by
  rw [← fst_init q, ← hqx, fst_pair]

theorem init_snd_of_init_eq {m n : ℕ} {q : Space (m + (n + 1))} {c : Space m} {x : Space n}
    (hqx : pair c x = init q) : init (snd (m := m) (n := n + 1) q) = x := by
  rw [← snd_init q, ← hqx, snd_pair]

theorem snd_of_init_eq {m n : ℕ} {q : Space (m + (n + 1))} {c : Space m} {x : Space n}
    (hqx : pair c x = init q) : snd (m := m) (n := n) (init q) = x := by
  rw [← hqx, snd_pair]

theorem eq_pair_of_init_eq {m n : ℕ} {q : Space (m + (n + 1))} {c : Space m} {x : Space n}
    (hqx : pair c x = init q) : q = pair c (snocPt x (lastCoord q)) := by
  conv_lhs => rw [eq_pair_fst_snocPt q]
  rw [fst_of_init_eq hqx, init_snd_of_init_eq hqx]

theorem image2_pair_graph {m n : ℕ} (C : Set (Space m)) (X : Set (Space n))
    (f : Space n → ℝ) :
    image2 pair C {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)}
      = {q : Space (m + (n + 1)) | init q ∈ image2 pair C X ∧
          lastCoord q = f (snd (m := m) (n := n) (init q))} := by
  ext q
  constructor
  · rintro ⟨c, hc, d, ⟨hdX, hdf⟩, rfl⟩
    refine ⟨⟨c, hc, init d, hdX, (init_pair_cp c d).symm⟩, ?_⟩
    rw [init_pair_cp c d, snd_pair, lastCoord_pair_gen]
    exact hdf
  · rintro ⟨⟨c, hc, x, hx, hqx⟩, hlast⟩
    have hq := eq_pair_of_init_eq hqx
    refine ⟨c, hc, snocPt x (lastCoord q), ⟨?_, ?_⟩, hq.symm⟩
    · rw [init_snocPt]; exact hx
    · rw [init_snocPt, lastCoord_snocPt, ← snd_of_init_eq hqx]; exact hlast

theorem image2_pair_graphEReal {m n : ℕ} (C : Set (Space m)) (X : Set (Space n))
    (f : Space n → EReal) :
    image2 pair C {p : Space (n + 1) | init p ∈ X ∧ f (init p) = (lastCoord p : EReal)}
      = {q : Space (m + (n + 1)) | init q ∈ image2 pair C X ∧
          f (snd (m := m) (n := n) (init q)) = (lastCoord q : EReal)} := by
  ext q
  constructor
  · rintro ⟨c, hc, d, ⟨hdX, hdf⟩, rfl⟩
    refine ⟨⟨c, hc, init d, hdX, (init_pair_cp c d).symm⟩, ?_⟩
    rw [init_pair_cp c d, snd_pair, lastCoord_pair_gen]
    exact hdf
  · rintro ⟨⟨c, hc, x, hx, hqx⟩, hlast⟩
    have hq := eq_pair_of_init_eq hqx
    refine ⟨c, hc, snocPt x (lastCoord q), ⟨?_, ?_⟩, hq.symm⟩
    · rw [init_snocPt]; exact hx
    · rw [init_snocPt, lastCoord_snocPt, ← snd_of_init_eq hqx]; exact hlast

theorem image2_pair_ivl {m n : ℕ} (C : Set (Space m)) (X : Set (Space n))
    (f g : Space n → EReal) :
    image2 pair C {p : Space (n + 1) | init p ∈ X ∧ f (init p) < (lastCoord p : EReal) ∧
        (lastCoord p : EReal) < g (init p)}
      = {q : Space (m + (n + 1)) | init q ∈ image2 pair C X ∧
          f (snd (m := m) (n := n) (init q)) < (lastCoord q : EReal) ∧
            (lastCoord q : EReal) < g (snd (m := m) (n := n) (init q))} := by
  ext q
  constructor
  · rintro ⟨c, hc, d, ⟨hdX, hdf, hdg⟩, rfl⟩
    refine ⟨⟨c, hc, init d, hdX, (init_pair_cp c d).symm⟩, ?_, ?_⟩
    · rw [init_pair_cp, snd_pair, lastCoord_pair_gen]; exact hdf
    · rw [init_pair_cp, snd_pair, lastCoord_pair_gen]; exact hdg
  · rintro ⟨⟨c, hc, x, hx, hqx⟩, h1, h2⟩
    have hq := eq_pair_of_init_eq hqx
    refine ⟨c, hc, snocPt x (lastCoord q), ⟨?_, ?_, ?_⟩, hq.symm⟩
    · rw [init_snocPt]; exact hx
    · rw [init_snocPt, lastCoord_snocPt, ← snd_of_init_eq hqx]; exact h1
    · rw [init_snocPt, lastCoord_snocPt, ← snd_of_init_eq hqx]; exact h2

/-! ## 4. The product of two cells is a cell -/

/-- There are no cells in `Space 0`. -/
theorem isCell_zero_false {C : Set (Space 0)} {d : ℕ} (h : IsCell S 0 C d) : False := by
  cases h

/-- The coordinate projection `snd : ℝ^{m+n} → ℝ^n` is continuous. -/
theorem continuous_snd_coord {m n : ℕ} : Continuous (snd (m := m) (n := n)) :=
  continuous_pi (fun j => continuous_apply _)

/-- `C × {r}` is the graph of the constant `r` over `C`. -/
theorem image2_pair_point {m : ℕ} (C : Set (Space m)) (r : ℝ) :
    image2 pair C {x : Space 1 | x 0 = r}
      = {p : Space (m + 1) | init p ∈ C ∧ lastCoord p = r} := by
  ext p
  constructor
  · rintro ⟨c, hc, x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [init_pair_one_cell]; exact hc
    · rw [lastCoord_pair_one_cell]; exact hx
  · rintro ⟨hc, hr⟩
    refine ⟨init p, hc, fun _ : Fin 1 => r, by simp, ?_⟩
    rw [← hr, ← snocPt_eq_pair_one]
    exact snocPt_init_last p

/-- `C × (a,b)` is the region between the constant `EReal` functions `a`, `b` over `C`. -/
theorem image2_pair_interval {m : ℕ} (C : Set (Space m)) (a b : EReal) :
    image2 pair C {x : Space 1 | a < (x 0 : EReal) ∧ (x 0 : EReal) < b}
      = {p : Space (m + 1) | init p ∈ C ∧ a < (lastCoord p : EReal) ∧
          (lastCoord p : EReal) < b} := by
  ext p
  constructor
  · rintro ⟨c, hc, x, hx, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [init_pair_one_cell]; exact hc
    · rw [lastCoord_pair_one_cell]; exact hx.1
    · rw [lastCoord_pair_one_cell]; exact hx.2
  · rintro ⟨hc, h1, h2⟩
    refine ⟨init p, hc, fun _ : Fin 1 => lastCoord p, ⟨h1, h2⟩, ?_⟩
    rw [← snocPt_eq_pair_one]
    exact snocPt_init_last p

/-- **The product of two cells is a cell**, and the index is additive. -/
theorem isCell_prod_aux : ∀ {n e : ℕ} {D : Set (Space n)}, IsCell S n D e → ∀ {m d : ℕ}
    {C : Set (Space m)}, IsCell S m C d → 0 < n →
      IsCell S (m + n) (image2 pair C D) (d + e)
  | _, _, _, .point r, m, d, C, hC, _ => by
    have hCd : S.Definable m C := IsCell.definable S hC
    have hdef : S.Definable (m + 1) {p : Space (m + 1) | init p ∈ C ∧ lastCoord p = r} := by
      rw [← image2_pair_point C r]
      exact lemma_3_1_ii_proof S hCd (S.definable_point r)
    rw [image2_pair_point C r]
    exact IsCell.graph (d := d) hC continuous_const.continuousOn hdef
  | _, _, _, .interval a b hab, m, d, C, hC, _ => by
    have hCd : S.Definable m C := IsCell.definable S hC
    have hdef : S.Definable (m + 1)
        {p : Space (m + 1) | init p ∈ C ∧ a < (lastCoord p : EReal) ∧
          (lastCoord p : EReal) < b} := by
      rw [← image2_pair_interval C a b]
      exact lemma_3_1_ii_proof S hCd (IsCell.definable S (IsCell.interval a b hab))
    rw [image2_pair_interval C a b]
    exact IsCell.ivl (d := d) (f := fun _ : Space m => a) (g := fun _ : Space m => b) hC
      continuous_const.continuousOn continuous_const.continuousOn
      (definable_const_eq S hCd a) (definable_const_eq S hCd b) (fun _ _ => hab)
  | _, _, _, @IsCell.graph _ n X e' f hX hf hd, m, d, C, hC, hn => by
    have hCd : S.Definable m C := IsCell.definable S hC
    have hDd : S.Definable (n + 1)
        {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)} := hd
    have hzero : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        exact absurd hX (isCell_zero_false S)
      · exact h0
    have ih : IsCell S (m + n) (image2 pair C X) (d + e') :=
      isCell_prod_aux (D := X) hX (C := C) (m := m) (d := d) hC hzero
    have hmt : MapsTo (snd (m := m) (n := n)) (image2 pair C X) X := by
      rintro q ⟨c, hc, x, hx, rfl⟩
      rw [snd_pair]
      exact hx
    have hcont : ContinuousOn (fun q : Space (m + n) => f (snd q)) (image2 pair C X) :=
      hf.comp' continuous_snd_coord.continuousOn hmt
    have hdef : S.Definable ((m + n) + 1)
        {q : Space ((m + n) + 1) | init q ∈ image2 pair C X ∧
          lastCoord q = (fun q : Space (m + n) => f (snd q)) (init q)} := by
      rw [show {q : Space (m + n + 1) | init q ∈ image2 pair C X ∧
            lastCoord q = (fun q : Space (m + n) => f (snd q)) (init q)}
          = image2 pair C {p : Space (n + 1) | init p ∈ X ∧ lastCoord p = f (init p)}
          from (image2_pair_graph C X f).symm]
      exact lemma_3_1_ii_proof S hCd hDd
    convert IsCell.graph (d := d + e') ih hcont hdef using 2
    funext p
    rw [image2_pair_graph C X f]
  | _, _, _, @IsCell.ivl _ n X e' f g hX hf hg hfd hgd hfg, m, d, C, hC, hn => by
    have hCd : S.Definable m C := IsCell.definable S hC
    have hDd : S.Definable (n + 1)
        {p : Space (n + 1) | init p ∈ X ∧ f (init p) < (lastCoord p : EReal) ∧
          (lastCoord p : EReal) < g (init p)} :=
      IsCell.definable S (IsCell.ivl hX hf hg hfd hgd hfg)
    have hzero : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        exact absurd hX (isCell_zero_false S)
      · exact h0
    have ih : IsCell S (m + n) (image2 pair C X) (d + e') :=
      isCell_prod_aux (D := X) hX (C := C) (m := m) (d := d) hC hzero
    have hmt : MapsTo (snd (m := m) (n := n)) (image2 pair C X) X := by
      rintro q ⟨c, hc, x, hx, rfl⟩
      rw [snd_pair]
      exact hx
    have hcontf : ContinuousOn (fun q : Space (m + n) => f (snd q)) (image2 pair C X) :=
      hf.comp' continuous_snd_coord.continuousOn hmt
    have hcontg : ContinuousOn (fun q : Space (m + n) => g (snd q)) (image2 pair C X) :=
      hg.comp' continuous_snd_coord.continuousOn hmt
    have hdef_f : S.Definable ((m + n) + 1)
        {q : Space ((m + n) + 1) | init q ∈ image2 pair C X ∧
          (fun q : Space (m + n) => f (snd q)) (init q) = (lastCoord q : EReal)} := by
      rw [show {q : Space (m + n + 1) | init q ∈ image2 pair C X ∧
            (fun q : Space (m + n) => f (snd q)) (init q) = (lastCoord q : EReal)}
          = image2 pair C {p : Space (n + 1) | init p ∈ X ∧ f (init p) = (lastCoord p : EReal)}
          from (image2_pair_graphEReal C X f).symm]
      exact lemma_3_1_ii_proof S hCd hfd
    have hdef_g : S.Definable ((m + n) + 1)
        {q : Space ((m + n) + 1) | init q ∈ image2 pair C X ∧
          (fun q : Space (m + n) => g (snd q)) (init q) = (lastCoord q : EReal)} := by
      rw [show {q : Space (m + n + 1) | init q ∈ image2 pair C X ∧
            (fun q : Space (m + n) => g (snd q)) (init q) = (lastCoord q : EReal)}
          = image2 pair C {p : Space (n + 1) | init p ∈ X ∧ g (init p) = (lastCoord p : EReal)}
          from (image2_pair_graphEReal C X g).symm]
      exact lemma_3_1_ii_proof S hCd hgd
    have hlt : ∀ q ∈ image2 pair C X, (fun q : Space (m + n) => f (snd q)) q <
        (fun q : Space (m + n) => g (snd q)) q := by
      rintro q hq
      exact hfg (snd q) (hmt hq)
    convert IsCell.ivl (d := d + e') ih hcontf hcontg hdef_f hdef_g hlt using 2
    funext p
    rw [image2_pair_ivl C X f g]

/-- **The product of two cells is a cell**, in the exact form of the statement. -/
theorem isCell_prod {m n d e : ℕ} {C : Set (Space m)} {D : Set (Space n)}
    (hC : IsCell S m C d) (hD : IsCell S n D e) (hn : 0 < n) :
    IsCell S (m + n) (image2 pair C D) (d + e) :=
  isCell_prod_aux (S := S) (D := D) hD (C := C) hC hn

#print axioms isCell_prod
#print axioms isCell_prod_aux

end
end CountingOMinimal
