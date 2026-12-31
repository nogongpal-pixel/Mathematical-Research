import MirrorPeriods
import Lean

/- Inspect the most private view of each imported module. The other audit path uses
   LeanExport directly and checks the records actually presented to the kernel. -/
open Lean

private def tag : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "thm"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "induct"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"

private def atoms : Name → Array Json
  | .anonymous => #[]
  | .str n s => (atoms n).push (toJson s)
  | .num n i => (atoms n).push (toJson i)

run_cmd do
  let env ← getEnv
  let mut seen : NameMap (Expr × Option Expr) := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`MirrorPeriods).isPrefixOf mod then
      IO.println s!"module {mod}"
      unless data.constants.size == data.constNames.size do
        throwError "Mismatched constants in {mod}"
      for decl in data.constants, n in data.constNames do
        unless decl.name == n do
          throwError "Mismatched name {n} in {mod}"
        if let some old := seen.find? n then
          unless old == (decl.type, decl.value?) do
            throwError "Duplicate with different type or proof {n} in {mod}"
        seen := seen.insert n (decl.type, decl.value?)
        if decl.isPartial then
          let .str base "_unsafe_rec" := n | throwError "Unexpected partial {n}"
          let some original := env.find? base | throwError "No logical version for {n}"
          unless !original.isPartial && !original.isUnsafe && original.type == decl.type do
            throwError "Mismatched logical version for {n}"
        let axs ← collectAxioms n
        let vis := if isPrivateName n then "private" else if n.isInternal then "internal" else "public"
        let row := Json.mkObj [("module",toJson mod.toString),("kind",toJson (tag decl)),
          ("name",toJson n.toString),("parts",toJson (atoms n)),("visibility",toJson vis),
          ("axioms",toJson (axs.map Name.toString)),("unsafe",toJson decl.isUnsafe),
          ("partial",toJson decl.isPartial),("roundtrip",toJson (Syntax.decodeNameLit ("`" ++ n.toString) == some n))]
        IO.println row.compress
