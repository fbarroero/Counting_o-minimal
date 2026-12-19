/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.
-/
import Mathlib.Algebra.Module.ZLattice.Covolume
import CountingOMinimal.Basic.Space
import CountingOMinimal.Davenport.Defs

/-!
# Lattices and the error term of Theorem 1.3

`Lattice.ofSubmodule` accepts a discrete submodule with Mathlib’s `IsZLattice` instance.
The product in the summand indexed by `i : Fin n` uses exactly `i.val` minima.
-/

namespace CountingOMinimal

open MeasureTheory Set Function

open scoped ENNReal

noncomputable section

/-! ## Geometry of numbers: lattices, successive minima, covolume (§1, §2) -/

/-- The Euclidean norm on `ℝⁿ`, the paper's `|·|`. The default norm on `Space n` is the sup norm. -/
def eucNorm {n : ℕ} (x : Space n) : ℝ := √(∑ i : Fin n, (x i) ^ 2)

/-- `B_j`, the volume of the `j`-dimensional Euclidean unit ball (paper Lemma 2.2). -/
def unitBallVolume (j : ℕ) : ℝ := volume.real {x : Space j | eucNorm x ≤ 1}

/-- A lattice `Λ ⊆ ℝⁿ` (paper §1): a discrete `ℤ`-submodule of `ℝⁿ` of full rank (so `Λ` is
closed, and its covolume `det Λ` is finite and positive). -/
structure Lattice (n : ℕ) where
  /-- The underlying `ℤ`-submodule of `ℝⁿ`. -/
  toSubmodule : Submodule ℤ (Space n)
  /-- `Λ` is discrete. -/
  discrete : DiscreteTopology toSubmodule
  /-- `Λ` has full rank: it spans `ℝⁿ` over `ℝ`. -/
  span_top : Submodule.span ℝ (toSubmodule : Set (Space n)) = ⊤
  /-- Positivity follows from Mathlib's lattice theorem. The default preserves the
  original constructor while allowing callers to supply just discreteness and full rank. -/
  covol_pos : 0 < ZLattice.covolume toSubmodule :=
    letI := discrete
    letI : IsZLattice ℝ toSubmodule := ⟨span_top⟩
    ZLattice.covolume_pos toSubmodule

attribute [instance] Lattice.discrete

/-- A `Lattice` in the sense of §1 is a `ℤ`-lattice in the sense of Mathlib's `ZLattice`
(discrete and of full rank, `Lattice.discrete` and `Lattice.span_top`). -/
instance Lattice.instIsZLattice {n : ℕ} (Λ : Lattice n) : IsZLattice ℝ Λ.toSubmodule where
  span_top := Λ.span_top

namespace Lattice

variable {n : ℕ}

/-- Bundle a Mathlib lattice for use with the counting theorem. -/
def ofSubmodule (L : Submodule ℤ (Space n)) [DiscreteTopology L] [IsZLattice ℝ L] :
    Lattice n where
  toSubmodule := L
  discrete := inferInstance
  span_top := IsZLattice.span_top (K := ℝ) (L := L)

/-- The covolume `det Λ` of a lattice, the paper's `det Λ` (§1, §2). -/
def covol (Λ : Lattice n) : ℝ := ZLattice.covolume Λ.toSubmodule

/-- The underlying set of the lattice, for the intersections `Λ ∩ Z_T`. -/
def carrier (Λ : Lattice n) : Set (Space n) := Λ.toSubmodule

/-- `|Λ ∩ D|`, the number `|Z_T ∩ Λ|` of points of the lattice in `D` (paper Theorem 1.3).
By the convention for `Set.ncard`, an infinite intersection has count zero. -/
def count (Λ : Lattice n) (D : Set (Space n)) : ℕ := (D ∩ Λ.carrier).ncard

/-- The `i`-th successive minimum `λ_{i+1}` of `Λ` with respect to the zero-centred Euclidean
unit ball (paper §1): the infimum of the `λ` such that `B_0(λ) ∩ Λ` contains `i + 1` linearly
independent vectors.  (Indexed by `Fin n`, so `successiveMin Λ i` is the paper's `λ_{i+1}`.) -/
def successiveMin (Λ : Lattice n) (i : Fin n) : ℝ :=
  sInf {lam : ℝ | ∃ v : Fin (i.val + 1) → Space n,
    (∀ k, v k ∈ Λ.toSubmodule) ∧ LinearIndependent ℝ v ∧ ∀ k, eucNorm (v k) ≤ lam}

/-- The product `λ_1 ⋯ λ_j` of the first `j` successive minima, indexed by `Fin n` so that
`lambdaProd Λ i` is `λ_1 ⋯ λ_{i.val}`; for `i = 0` it is the empty product `1`. -/
def lambdaProd (Λ : Lattice n) (i : Fin n) : ℝ :=
  ∏ k : Fin i.val, successiveMin Λ (Fin.castLE (Nat.le_of_lt i.isLt) k)

end Lattice

/-! ## The volumes `V_j` and `V'_j` (Theorem 1.1, Definition 2.3) -/

/-- `V_j(D)`: the sum of the `j`-dimensional volumes of the orthogonal projections of `D` onto
the `j`-dimensional coordinate subspaces of `ℝⁿ` (paper Theorem 1.1), with the paper's
convention `V_0(D) = 1`.

This is Davenport's `projVolume` — the sum over `s : Finset (Fin n)` with `#s = j` of the volume
of the coordinate projection `s.restrict '' D` — with the value at `j = 0` replaced by the
paper's convention (Davenport's `projVolume D 0` is `1` for nonempty `D` and `0` for empty
`D`). -/
def V (n : ℕ) (D : Set (Space n)) (j : ℕ) : ℝ :=
  if j = 0 then 1 else Davenport.projVolume D j

/-- An orthonormal system of `j` vectors in `ℝⁿ`: the data of a `j`-dimensional linear subspace
of `ℝⁿ` together with an orthonormal basis of it.  Every `j`-dimensional subspace is the span
of such a system. -/
def OrthonormalSystem (j n : ℕ) (e : Fin j → Space n) : Prop :=
  ∀ k l : Fin j, (∑ i : Fin n, e k i * e l i) = if k = l then 1 else 0

/-- The coefficient vector of the orthogonal projection of `x` onto the span of the
orthonormal system `e`. -/
def projCoeff {j n : ℕ} (e : Fin j → Space n) (x : Space n) : Space j :=
  fun k => ∑ i : Fin n, e k i * x i

/-- **Definition 2.3.** `V'_j(D)`: the supremum of the volumes of the orthogonal projections of
`D` onto the `j`-dimensional linear subspaces of `ℝⁿ`, and `V'_0(D) = 1`.

The supremum is taken over orthonormal systems `e : Fin j → ℝⁿ`, i.e. over orthonormal bases of
the `j`-dimensional subspaces; the `j`-volume of the orthogonal projection onto the span of `e`
is the Lebesgue volume in `ℝ^j` of the coefficient vectors `projCoeff e x`, `x ∈ D`, which does
not depend on the choice of orthonormal basis. -/
def V' (n : ℕ) (D : Set (Space n)) (j : ℕ) : ℝ :=
  if j = 0 then 1 else
    sSup {t : ℝ | ∃ e : Fin j → Space n, OrthonormalSystem j n e ∧
      t = volume.real (projCoeff e '' D)}

/-- The error term of Theorem 1.3: `∑_{j=0}^{n-1} V_j(Z_T) / (λ_1 ⋯ λ_j)`, indexed by `Fin n`
(`V D 0 = 1` and `lambdaProd Λ 0 = 1` give the term `1` for `j = 0`). -/
def mainSum {n : ℕ} (Λ : Lattice n) (D : Set (Space n)) : ℝ :=
  ∑ i : Fin n, V n D i.val / Lattice.lambdaProd Λ i

/-! ## Davenport constants (§4) -/

/-- The paper's §4 terminology: `h` is a *Davenport constant* for `D ⊆ ℝⁿ` if `D` satisfies
conditions (1) and (2) of Theorem 1.1 with `h` intervals (Davenport's `Conditions`). -/
def IsDavenportConstant {n : ℕ} (h : ℕ) (D : Set (Space n)) : Prop :=
  Davenport.Conditions h D

end

end CountingOMinimal
