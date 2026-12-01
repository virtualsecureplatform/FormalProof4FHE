module
import all FormalProof4FHE.HasteBoots.NativeGoldRadixBinding
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.Config' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.Config

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.configEquiv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.configEquiv

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.configCodec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.configCodec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.count

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.Input' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.Input

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.Geometry' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.Geometry

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.geometry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.geometry

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.shared' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.shared

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.originalSources' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.originalSources

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.payload' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.payload

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.append

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.Bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.Bound

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.binding' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.binding

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.config_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.config_prefix

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.geometry_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.geometry_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.binding_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.binding_origin

open Lean Elab Command Meta

private partial def constants (expression : Expr) (counts : Std.HashMap Name Nat := {}) : Std.HashMap Name Nat :=
  match expression with
  | .const name _ => counts.insert name (counts.getD name 0 + 1)
  | .app fn arg => constants arg (constants fn counts)
  | .lam _ type body _ | .forallE _ type body _ => constants body (constants type counts)
  | .letE _ type value body _ => constants body (constants value (constants type counts))
  | .mdata _ body | .proj _ _ body => constants body counts
  | _ => counts

private def body (name : Name) : CommandElabM Expr := do
  match ← getConstInfo name with
  | .defnInfo info => pure info.value
  | .thmInfo info => pure info.value
  | _ => throwError "native packed declaration has no inspectable body"

private def requires (name : Name) (dependencies : List Name) : CommandElabM Unit := do
  let scope := name.getPrefix
  let mut counts := constants (← body name)
  let mut pending := counts.toList.map Prod.fst
  let mut visited : List Name := [name]
  while !pending.isEmpty do
    let some helper := pending.head? | break
    pending := pending.tail!
    if (scope.isPrefixOf helper || helper.toString.contains (scope.toString ++ ".")) && !visited.contains helper then
      visited := helper :: visited
      let declaration ← getConstInfo helper
      let value := match declaration with
        | .defnInfo info => some info.value
        | .thmInfo info => some info.value
        | _ => none
      if let some expression := value then
        let added := constants expression
        for (dependency, count) in added.toList do
          counts := counts.insert dependency (counts.getD dependency 0 + count)
          pending := dependency :: pending
  for dependency in dependencies do
    unless counts.getD dependency 0 > 0 do
      throwError "{name} must derive its result through {dependency}"


run_cmd do
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.geometry
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.count,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.power]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.binding
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.shared,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.geometry,
     ``FormalProof4FHE.HasteBoots.NativeSharedLookupParent.contexts,
     ``FormalProof4FHE.HasteBoots.NativeBrakedownContext.context,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.append]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.payload
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.configCodec,
     ``FormalProof4FHE.HasteBoots.NativeByteCodec.bytes,
     ``FormalProof4FHE.HasteBoots.NativeUsizeMessage.encode]

namespace NativeGoldRadixCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases
open NativeGoldRadixBinding
private def cfg : NativeGoldRadixBinding.Config := ⟨8,2097152,1⟩
private def input : Input := ⟨cfg,⟨pp 3,digest⟩,pp 4,pp 5,NativeGoldPbsParameters.publicSources (pp 0) (roots 8)⟩
example : (geometry input).map (fun g => (g.digits.val,g.scalarVariables.val)) = some (8,21) := by decide +kernel
example : (geometry {input with helper := pp 4}).isNone = true := by decide +kernel
example : (geometry {input with digits := NativeGoldPbsParameters.publicSources (pp 0) (roots 7)}).isNone = true := by decide +kernel
example : count {cfg with bits := 0} = none := by decide +kernel
example : count {cfg with repetitions := 0} = none := by decide +kernel
example : configCodec.read (configCodec.encode cfg ++ [88]) = some (cfg,[88]) := config_prefix _ _
example : (OracleProgram.run (binding parent input) world).run.2.length = 11 := by decide +kernel
example : hashInputs (OracleProgram.run (binding parent input) world).run.2 =
    [NativeGoldPbsParameters.contextInput (pp 3)] ++ List.replicate 8 (NativeGoldPbsParameters.contextInput (pp 0)) ++
      [NativeGoldPbsParameters.contextInput (pp 4),NativeGoldPbsParameters.contextInput (pp 5)] := by decide +kernel
end NativeGoldRadixCases
