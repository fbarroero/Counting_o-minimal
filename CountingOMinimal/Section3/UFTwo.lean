/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# Uniform finiteness at base dimension 2, unconditionally

Member of swarm `smxdajm59`; see `docs/plan.md` §5o-bis, §5o-ter.
-/
import CountingOMinimal.Section3.Regress2
import CountingOMinimal.Section3.OCStep

open Set Function
open CountingOMinimal.GFD
open scoped Topology

namespace CountingOMinimal
noncomputable section

variable {S : OMinStructure}

/-- **The good locus is definable, for every structure** — it is the complement of
`GFD.badLocus`, which m6's density file proves definable.  (This is d2's S4 observation; proved
here so that the file does not depend on their file.) -/
theorem goodLocusDefinableAll_free : GoodLocusDefinableAll S := by
  intro m B hB
  have hset : {x : Space m | ∀ t ∈ Set.Icc (-1 : ℝ) 1, GFD.NormalHeightG B x t}
      = (GFD.badLocus B)ᶜ := by
    ext x
    rw [Set.mem_compl_iff]
    exact GFD.not_bad_iff.symm
  rw [hset]
  exact S.definable_compl m (GFD.definable_badLocus (S := S) (m := m) hB)

/-- **`OCStep S`** at every level, from d4's `openSubsetContinuityOC_succ_all`
(`OpenSubsetContinuityOC S m → CellDecomposition S (m+1) → OpenSubsetContinuityOC S (m+1)`);
`CellDecomposition S (m+1)` is definitionally the middle hypothesis of `OCStep`. -/
theorem ocStep_free : OCStep S :=
  openSubsetContinuityOC_succ_all S

/-- **The density chain at level 2, unconditionally.** -/
theorem denseLocConstChain_two_free : DenseLocConstChain S 2 :=
  denseLocConstChain_of (S := S) 2 (oc_two_of_steps (S := S) ocStep_free)
    (fun {B} hB => goodLocusDefinableAll_free (S := S) 2 B hB) (cd_two (S := S))

/-- **`UF_2`, unconditionally**: uniform finiteness over a two-dimensional base. -/
theorem hasUniformFiniteness_two_free : HasUniformFiniteness S 2 :=
  uf_two_of_steps (S := S) ocStep_free goodLocusDefinableAll_free

/-- The same, through the general consumer of `Regress2` §10 — a second route to the same
statement. -/
theorem hasUniformFiniteness_two_free' : HasUniformFiniteness S 2 :=
  uf_two_via_general (S := S) ocStep_free goodLocusDefinableAll_free

/-- `OpenSubsetContinuityOC S 2`, for the record (d4's result). -/
theorem oc_two_free : OpenSubsetContinuityOC S 2 :=
  openSubsetContinuityOC_two (S := S)

end
end CountingOMinimal

/-! ## Axiom audit -/

#print axioms CountingOMinimal.goodLocusDefinableAll_free
#print axioms CountingOMinimal.ocStep_free
#print axioms CountingOMinimal.denseLocConstChain_two_free
#print axioms CountingOMinimal.hasUniformFiniteness_two_free
#print axioms CountingOMinimal.hasUniformFiniteness_two_free'
#print axioms CountingOMinimal.oc_two_free
