import Lean
import Lean.Replay

/-! Run with lake env lean --run Replay.lean after building.
The external dependencies are imported into a fresh environment. Project
declarations are then replayed by the Lean kernel in dependency order. -/
open Lean

def projectMod (n : Name) : Bool := (`EFX).isPrefixOf n

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let root := (args.headD "EFX").toName
  let full ← importModules #[{module := root}] {}
  let mut libs : Array Import := #[]
  let mut units := 0
  let mut batches : Array (Std.HashMap Name ConstantInfo) := #[]
  let mut seen : Std.HashMap Name ConstantInfo := {}
  let mut decls := 0
  let mut thms := 0
  let mut skipped := 0
  for mod in full.header.modules, md in full.header.moduleData do
    if !projectMod mod.module then continue
    units := units + 1
    for lib in md.imports do
      if !projectMod lib.module && !libs.any (fun a => a.module == lib.module) then
        libs := libs.push lib
    let mut data : Std.HashMap Name ConstantInfo := {}
    for ci in md.constants do
      if ci.isUnsafe || ci.isPartial then
        IO.println s!"Generated code outside the proofs: {ci.name}"
        skipped := skipped + 1
        continue
      if ci matches .axiomInfo _ then throw <| IO.userError s!"Axiom in project: {ci.name}"
      if ci matches .thmInfo _ then thms := thms + 1
      if ci.getUsedConstantsAsSet.contains `sorryAx then
        throw <| IO.userError s!"Placeholder in {ci.name}"
      -- The same equation lemma may be generated in several modules.
      if let some earlier := seen[ci.name]? then
        if earlier.type != ci.type || earlier.value? != ci.value? then
          throw <| IO.userError s!"Inconsistent copies of {ci.name}"
        continue
      seen := seen.insert ci.name ci
      data := data.insert ci.name ci
    decls := decls + data.size
    batches := batches.push data
  if units == 0 || thms == 0 then throw <| IO.userError "No project proofs to check"
  let base ← importModules libs {}
  if base.header.modules.any (fun m => projectMod m.module) then
    throw <| IO.userError "Base environment contains project modules"
  IO.println s!"Project modules {units}, checked declarations {decls}, theorem entries {thms}."
  IO.println s!"Skipped partial or unsafe generated entries {skipped}."
  -- A fresh elaborator table for each module keeps private declarations
  -- in distinct scopes. The kernel environment is carried across intact.
  let mut checked := base
  for data in batches do
    let updated ← checked.replay data
    checked := Environment.ofKernelEnv updated.toKernelEnv
    for (n, _) in data do
      unless (checked.toKernelEnv.find? n).isSome do throw <| IO.userError s!"Missing declaration {n}"
  if root == `EFX then
    for n in [`EFX.three_types, `EFX.requested, `EFX.exists_complete_efx] do
      unless (checked.toKernelEnv.find? n).isSome do throw <| IO.userError s!"Missing {n}"
      IO.println s!"Kernel accepted {n}"
  IO.println s!"Kernel replay succeeded for {root}."
