/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Coordinates, fibres and graphs

Families use the first coordinates for parameters and the last coordinates for points.
Boundedness is required separately for each fibre. The bound may depend on the parameter.
-/

namespace CountingOMinimal

noncomputable section

/-! ## The Euclidean spaces and the coordinate bookkeeping -/

/-- `Space n` is the paper's `ℝⁿ`. -/
abbrev Space (n : ℕ) : Type := Fin n → ℝ

/-- The first `m` coordinates of a point of `ℝ^{m+n}`. -/
def fst {m n : ℕ} (p : Space (m + n)) : Space m := fun i => p (Fin.castAdd n i)

/-- The last `n` coordinates of a point of `ℝ^{m+n}`. -/
def snd {m n : ℕ} (p : Space (m + n)) : Space n := fun j => p (Fin.natAdd m j)

/-- The point `(T, x)` of `ℝ^{m+n}` attached to `T ∈ ℝ^m` and `x ∈ ℝⁿ`, the paper's
notation `(T, x)`. -/
def pair {m n : ℕ} (T : Space m) (x : Space n) : Space (m + n) := Fin.append T x

@[simp]
theorem fst_pair {m n : ℕ} (T : Space m) (x : Space n) : fst (pair T x) = T := by
  funext i
  exact Fin.append_left T x i

@[simp]
theorem snd_pair {m n : ℕ} (T : Space m) (x : Space n) : snd (pair T x) = x := by
  funext j
  exact Fin.append_right T x j

/-- The first `n` coordinates of a point of `ℝⁿ⁺¹`, the projection `ℝⁿ⁺¹ → ℝⁿ` of
Definitions 3.3 and 3.5. -/
def init {n : ℕ} (p : Space (n + 1)) : Space n := fun i => p (Fin.castSucc i)

/-- The last coordinate of a point of `ℝⁿ⁺¹`. -/
def lastCoord {n : ℕ} (p : Space (n + 1)) : ℝ := p (Fin.last n)

/-- The point `(x, t)` of `ℝⁿ⁺¹` attached to `x ∈ ℝⁿ` and `t ∈ ℝ`. -/
def snocPt {n : ℕ} (x : Space n) (t : ℝ) : Space (n + 1) :=
  fun i => if h : (i : ℕ) < n then x ⟨i, h⟩ else t

@[simp]
theorem init_snocPt {n : ℕ} (x : Space n) (t : ℝ) : init (snocPt x t) = x := by
  funext i
  simp only [init, snocPt, Fin.val_castSucc, dite_eq_left i.isLt]

@[simp]
theorem lastCoord_snocPt {n : ℕ} (x : Space n) (t : ℝ) : lastCoord (snocPt x t) = t := by
  simp only [lastCoord, snocPt, Fin.val_last, dite_eq_right (Nat.lt_irrefl n)]

/-- The fiber `Z_T = {x ∈ ℝⁿ : (T, x) ∈ Z}` of the family `Z ⊆ ℝ^{m+n}` (paper §1). -/
def fiber {m n : ℕ} (Z : Set (Space (m + n))) (T : Space m) : Set (Space n) :=
  {x | pair T x ∈ Z}

@[simp]
theorem mem_fiber {m n : ℕ} {Z : Set (Space (m + n))} {T : Space m} {x : Space n} :
    x ∈ fiber Z T ↔ pair T x ∈ Z := Iff.rfl

/-- The paper's hypothesis that the fibers `Z_T` of a family `Z ⊆ ℝ^{m+n}` are bounded. -/
def BoundedFibers {m n : ℕ} (Z : Set (Space (m + n))) : Prop :=
  ∀ T : Space m, Bornology.IsBounded (fiber Z T)

/-- The graph of `f : ℝⁿ → ℝᵏ` as a subset of `ℝ^{n+k}`: the last `k` coordinates are the
values (paper Definition 3.2). -/
def graphOf {n k : ℕ} (f : Space n → Space k) : Set (Space (n + k)) :=
  {p | f (fst p) = snd p}

/-- The graph of a real-valued function as a subset of `ℝⁿ⁺¹` (paper Definition 3.3: the last
coordinate is the value). -/
def graphOn {n : ℕ} (f : Space n → ℝ) : Set (Space (n + 1)) :=
  {p | f (init p) = lastCoord p}

end

end CountingOMinimal
