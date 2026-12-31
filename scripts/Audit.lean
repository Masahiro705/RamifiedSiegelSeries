import RamifiedSiegelSeries

/-! Enumerate the declarations actually loaded from the project's modules.
Check all transitive axiom sets, including local helper lemmas. -/

open Lean

run_cmd do
  let env ← getEnv
  let mut total := 0
  let mut seen : NameSet := {}
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for modName in env.header.moduleNames do
    unless (`RamifiedSiegelSeries).isPrefixOf modName do continue
    IO.println s!"MODULE {modName}"
    let some idx := env.getModuleIdx? modName | throwError "unknown module {modName}"
    for n in env.header.moduleData[idx.toNat]!.constNames do
      -- Generated equation lemmas can occur in more than one module.
      if seen.contains n then continue
      seen := seen.insert n
      let some decl := env.find? n | throwError "missing declaration {n}"
      if decl.isUnsafe || decl.isPartial then
        throwError "non-total declaration {n}"
      let kind ← match decl with
        | .thmInfo _ => pure "thm"
        | .defnInfo _ => pure "def"
        | .inductInfo _ => pure "inductive"
        | .ctorInfo _ => pure "ctor"
        | .recInfo _ => pure "rec"
        | _ => throwError "unexpected declaration kind for {n}"
      let axioms ← collectAxioms n
      for a in axioms do
        unless allowed.contains a do throwError "{n} uses {a}"
      IO.println s!"ROOT {kind} {n} {axioms}"
      total := total + 1
  if total == 0 then throwError "no local declarations"
  IO.println s!"Checked {total} local declarations"
