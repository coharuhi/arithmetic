import Lean
import FiniteBasis

open Lean Elab Command

/-! Resolve source ranges and print the types actually stored in the environment. -/

run_cmd do
  let env ← getEnv
  for (name, info) in env.constants.toList do
    unless (`FiniteBasis).isPrefixOf (privateToUserName? name |>.getD name) do continue
    let some r ← findDeclarationRanges? name | continue
    let row ← liftTermElabM do
      let ty := (← PrettyPrinter.ppExpr info.type).pretty 95
      pure <| Json.mkObj [
        ("uses", toJson (info.type.getUsedConstants.map Name.toString)),
        ("name", toJson name.toString), ("theorem", toJson info.isTheorem),
        ("type", toJson ty), ("start", toJson r.range.pos.line), ("stop", toJson r.range.endPos.line),
        ("column", toJson r.range.pos.column), ("endColumn", toJson r.range.endPos.column)]
    IO.println row.compress
