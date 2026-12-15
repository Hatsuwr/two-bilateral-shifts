import Lean
import Lean.Replay

/-!
Run with `lake env lean -s65536 --run KernelReplay.lean` after building Shifts.
Start with only the external imports in the environment, then recheck the
project declarations with the Lean kernel. The input is the compiled project.
-/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut pending : List Name := [`Shifts]
  let mut seen : NameSet := {}
  let mut libraries : NameSet := {}
  let mut modules : NameMap ModuleData := {}
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let (data, _) ← readModuleData (← findOLean n)
    modules := modules.insert n data
    for imp in data.imports do
      if (`Shifts).isPrefixOf imp.module then
        pending := imp.module :: pending
      else libraries := libraries.insert imp.module
  let imports : Array Import := libraries.toList.toArray.map fun n => {module := n}
  IO.println s!"Modules including Shifts: {seen.toList.length}, external entry points: {imports.size}"
  let clean ← importModules imports {} 0
  if clean.contains `Shifts.two_bilateral_shifts then throw <| IO.userError "project already imported"
  let mut checked := clean
  let mut total := 0
  let mut skipped := 0
  let mut theorems := 0
  let mut copies := 0
  let mut done : NameSet := {}
  pending := [`Shifts]
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    if done.contains n then continue
    let some data := modules.find? n | throw <| IO.userError s!"missing module {n}"
    let needed := data.imports.toList.filterMap fun imp =>
      if seen.contains imp.module && !done.contains imp.module then some imp.module else none
    if !needed.isEmpty then
      pending := needed ++ (n :: pending)
      continue
    let mut cs : Std.HashMap Name ConstantInfo := {}
    for c in data.constants do
      if c.isUnsafe || c.isPartial then
        skipped := skipped + 1
        continue
      if c matches .axiomInfo _ then throw <| IO.userError s!"project axiom: {c.name}"
      if c matches .thmInfo _ then theorems := theorems + 1
      if let some prev := checked.toKernelEnv.constants.find? c.name then
        unless prev.type == c.type && prev.levelParams == c.levelParams && prev.value? == c.value? do
          throw <| IO.userError s!"different definitions for {c.name} in {n}"
        copies := copies + 1
        continue
      cs := cs.insert c.name c
    -- Preserve the kernel state between modules. Reset the elaborator's
    -- per-file private-name index, since different modules can use the same
    -- local spelling for distinct private lemmas.
    checked ← (Environment.ofKernelEnv checked.toKernelEnv).replay cs
    for (name, _) in cs.toList do
      unless checked.toKernelEnv.constants.contains name do
        throw <| IO.userError s!"missing after replay: {name}"
      total := total + 1
    done := done.insert n
  unless done.toList.length == seen.toList.length do throw <| IO.userError "missing modules"
  IO.println s!"Kernel replay passed for {total} unique logical declarations."
  IO.println s!"Theorem entries: {theorems}, identical repeated declarations: {copies}."
  IO.println s!"No new logical axioms. Excluded {skipped} unsafe or partial compiler entries."
  for name in [`Shifts.multiplicity_descent, `Shifts.phaseB6_countable, `Shifts.shiftSeparation,
      `Shifts.prescribed_shift, `Shifts.two_bilateral_shifts, `Shifts.weaklyClosed_separation_unconditional, `Shifts.fixed_shift_threshold, `Shifts.rosenthal_prescribed_bilateral] do
    unless !clean.contains name && checked.toKernelEnv.constants.contains name do
      throw <| IO.userError s!"missing endpoint: {name}"
    IO.println s!"OK {name}"
