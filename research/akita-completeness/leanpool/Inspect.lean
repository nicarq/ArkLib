open Lean

run_cmd do
  let header := (← getEnv).header
  let mut owners : NameMap Name := {}
  let mut localNames : NameSet := {}
  let mut items := #[]
  for (mod, data) in header.moduleNames.zip header.moduleData do
    if mod == `Statement || (`Pool).isPrefixOf mod then
      for imp in data.imports do
        unless imp.module == `Init || imp.module == `Statement || (`Pool).isPrefixOf imp.module ||
            (`Mathlib).isPrefixOf imp.module do
          throwError "forbidden import {imp.module} in {mod}"
      for n in data.constNames do
        localNames := localNames.insert n
        let found ← collectAxioms n
        for ax in found do
          unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
            throwError "unexpected dependency {ax} in {n}"
        if n.isInternalDetail || n.hasMacroScopes then continue
        if let some other := owners.find? n then
          throwError "{n} already declared in {other}, repeated in {mod}"
        owners := owners.insert n mod
  let used := fun (e : Expr) =>
    (e.getUsedConstants.filter localNames.contains).map Name.toString
  for (mod, data) in header.moduleNames.zip header.moduleData do
    if mod == `Statement || (`Pool).isPrefixOf mod then
      for ci in data.constants do
        let typ ← Elab.Command.liftTermElabM do
          return (← Meta.ppExpr ci.type).pretty 1000
        let body := match ci with
          | .thmInfo v => used v.value
          | .defnInfo v => used v.value
          | .opaqueInfo v => used v.value
          | _ => #[]
        items := items.push (Json.mkObj [
          ("module", toJson mod.toString), ("name", toJson ci.name.toString),
          ("type", toJson typ), ("signature", toJson (used ci.type)), ("body", toJson body)])
  IO.FS.writeFile "terms.json" (toJson items).compress
  IO.println s!"Axiom closures checked {items.size}"
