/-
Copyright (c) 2026 Fabrizio Barroero. Released under the Apache 2.0 license; see the LICENSE file.

# The axiom check run by CI

Run after `lake build`, from the repository root:

    lake env lean --run scripts/CheckAxioms.lean

For the paper alone, run after `lake build CountingOMinimal`:

    lake env lean --run scripts/CheckAxioms.lean --paper

This selects the main library and Tau Ceti. Both modes check the same headline declarations.

It fails, with exit code 1, if

1. a headline declaration (`headline` below) depends, through everything it uses, on an axiom
   other than `propext`, `Classical.choice` and `Quot.sound`. A `sorry` anywhere below it would
   appear here as `sorryAx`, and `native_decide` as `Lean.ofReduceBool`. This part loads the root
   module `CountingOMinimal`, which imports every headline declaration;
2. a declaration of any module under `CountingOMinimal/`, `Extras/` or `TauCeti/`, the modules no
   other module imports included, uses such an axiom directly, or is itself an axiom. The one exception is
   `sorryAx` in `CountingOMinimal.PilaWilkie`, the two Pila–Wilkie statements that are not
   formalized. A `sorry` in a proof makes the declaration that contains it (or an auxiliary
   declaration of the same module) refer to `sorryAx` directly, so this catches a new `sorry` in any
   file, used or not. The modules are read one by one from their compiled `.olean` files rather than
   loaded together: some of the files outside the root module's imports restate declarations of
   others under the same names, so they cannot all be imported at once;
3. a headline declaration does not exist, e.g. after a rename: update `headline` then.
-/
import Lean

open Lean

/-- The three axioms of Lean's standard foundations. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The module whose declarations may use `sorry`. -/
def sorryModule : Name := `CountingOMinimal.PilaWilkie

/-- The declarations whose full axiom set is checked: the paper's results as the README lists
them, and the two that make the semialgebraic sets an o-minimal structure. -/
def headline : List Name := [
  `CountingOMinimal.theorem_1_3,
  `CountingOMinimal.theorem_1_3_unconditional,
  `CountingOMinimal.exists_countingBound,
  `CountingOMinimal.Statement.exists_section2_bound,
  `CountingOMinimal.Statement.lemma_2_1,
  `CountingOMinimal.Statement.lemma_2_2,
  `CountingOMinimal.Statement.lemma_2_4,
  `CountingOMinimal.Statement.exists_cassels_basis,
  `CountingOMinimal.section2_mainSum_bound_unconditional,
  `CountingOMinimal.theorem_3_6,
  `CountingOMinimal.corollary_3_13,
  `CountingOMinimal.lemma_4_1,
  `CountingOMinimal.lemma_5_1,
  `CountingOMinimal.proposition_5_2,
  `CountingOMinimal.lemma_5_3,
  `CountingOMinimal.lemma_5_4,
  `CountingOMinimal.theorem_5_7,
  `CountingOMinimal.lemma_5_8,
  `CountingOMinimal.lemma_6_2,
  `CountingOMinimal.proposition_6_1,
  `Davenport.abs_latticeCount_sub_volume_le,
  `Davenport.abs_latticeCount_sub_volume_le',
  `CountingOMinimal.isSemialgebraic_proj,
  `CountingOMinimal.semialgebraicStructure]

/-- The `.lean` files below `dir`, recursively. -/
partial def leanFiles (dir : System.FilePath) : IO (Array System.FilePath) := do
  let mut out := #[]
  for e in ← dir.readDir do
    if ← e.path.isDir then
      out := out ++ (← leanFiles e.path)
    else if e.path.extension == some "lean" then
      out := out.push e.path
  return out

/-- `CountingOMinimal/Section2/Chain.lean` ↦ `CountingOMinimal.Section2.Chain`. -/
def moduleName (p : System.FilePath) : Name :=
  (p.withExtension "").components.foldl (fun n c => if c == "." then n else .str n c) .anonymous

/-- The declarations of module `mod`, read from its compiled files: for a file of Lean's module
system (`TauCeti/`) the last of `.olean`, `.olean.server`, `.olean.private`, which holds them all. -/
def moduleConstants (mod : Name) : IO (Array ConstantInfo) := do
  let base ← findOLean mod
  let mut parts := #[base]
  for ext in ["server", "private"] do
    let p := base.addExtension ext
    if ← p.pathExists then parts := parts.push p
  let data ← readModuleDataParts parts
  let some (last, _) := data.back? | throw <| IO.userError s!"no data for module {mod}"
  return last.constants

def main (args : List String) : IO UInt32 := do
  let dirs ← match args with
    | [] => pure ["CountingOMinimal", "Extras", "TauCeti"]
    | ["--paper"] => pure ["CountingOMinimal", "TauCeti"]
    | _ =>
      IO.eprintln "usage: lake env lean --run scripts/CheckAxioms.lean [--paper]"
      return 1
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `CountingOMinimal }] {} (trustLevel := 1024)
  let mut mods : Array Name := #[`CountingOMinimal]
  for dir in dirs do
    mods := mods ++ (← leanFiles dir).map moduleName
  let mut failures : Array String := #[]
  -- 2. Direct uses, module by module. An axiom is one the root module's environment knows
  -- (Lean's own, such as `sorryAx` and `Lean.ofReduceBool`, included) or one a module declares.
  let mut perModule : Array (Name × Array ConstantInfo) := #[]
  let mut declared : NameSet := {}
  for mod in mods do
    let cs ← moduleConstants mod
    perModule := perModule.push (mod, cs)
    for ci in cs do
      if ci matches ConstantInfo.axiomInfo _ then
        declared := declared.insert ci.name
        failures := failures.push s!"{ci.name} is an axiom (module {mod})"
  let isAxiom (n : Name) : Bool := declared.contains n || match env.find? n with
    | some (.axiomInfo _) => true
    | _ => false
  let mut checked := 0
  let mut sorries := 0
  for (mod, cs) in perModule do
    for ci in cs do
      checked := checked + 1
      for c in ci.getUsedConstantsAsSet do
        if isAxiom c && !allowedAxioms.contains c then
          if c == ``sorryAx && mod == sorryModule then
            sorries := sorries + 1
          else
            failures := failures.push s!"{ci.name} uses {c} (module {mod})"
  IO.println s!"direct check: {checked} declarations in {mods.size} modules; \
    {sorries} uses of sorryAx, all in {sorryModule}"
  -- 1 and 3. Full axiom sets of the headline declarations.
  let ctx : Core.Context := { fileName := "<CheckAxioms>", fileMap := default }
  for n in headline do
    if env.find? n |>.isNone then
      failures := failures.push s!"headline declaration {n} does not exist"
      continue
    let (axs, _) ← (collectAxioms n : CoreM (Array Name)).toIO ctx { env }
    let bad := axs.filter (!allowedAxioms.contains ·)
    if bad.isEmpty then
      IO.println s!"ok  {n}: {axs.toList}"
    else
      failures := failures.push s!"{n} depends on {bad.toList}"
  if failures.isEmpty then
    IO.println "axiom check passed"
    return 0
  for f in failures do IO.eprintln s!"FAIL {f}"
  return 1
