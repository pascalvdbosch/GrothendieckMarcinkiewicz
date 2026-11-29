import GrothendieckMarcinkiewicz
open Lean

/-! Prints, for every declaration of the project, the project declarations it uses
(value and type), as JSON lines `{"n": name, "m": module, "u": [names]}`.
Run: `lake env lean scripts/DepGraph.lean > deps.jsonl`. -/

def projectModule (env : Environment) (c : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? c
  let m := env.header.moduleNames[idx.toNat]!
  if (`GrothendieckMarcinkiewicz).isPrefixOf m then some m else none

#eval show CoreM Unit from do
  let env ← getEnv
  let mut out := ""
  for (c, info) in env.constants.toList do
    let some m := projectModule env c | continue
    let value? := match info with
      | .thmInfo t => some t.value
      | .defnInfo d => some d.value
      | .opaqueInfo o => some o.value
      | _ => none
    let used := info.type.getUsedConstants ++ (value?.map Expr.getUsedConstants).getD #[]
    let used := used.filter fun d => d != c && (projectModule env d).isSome
    let used := used.toList.eraseDups
    let j := Json.mkObj [("n", toJson c.toString), ("m", toJson m.toString),
      ("u", toJson (used.map Name.toString))]
    out := out ++ j.compress ++ "\n"
  IO.FS.writeFile "deps.jsonl" out
