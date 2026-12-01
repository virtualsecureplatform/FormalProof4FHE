module
import all FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.Message' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.Message

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.messageCodec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.messageCodec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.label' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.label

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.payload' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.payload

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.append

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.counts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.counts

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.Output' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.Output

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.start

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.payload_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.payload_injective

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.append_input' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.append_input

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.start_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.start_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.initialized

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.same_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.same_frame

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.payload
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsSetupWire.bitsCodec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.messageCodec]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.messageCodec
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsSetupWire.setupCodec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsSetupWire.statementCodec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsSetupWire.sourceCodec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsSetupWire.rootsCodec]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.start
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.validate,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.decomposition,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.counts,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.contexts,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.append]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.start_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.contexts_origin]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.same_frame
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.payload_injective,
     ``FormalProof4FHE.HasteBoots.NativeCanonicalLookupWire.append_injective]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.initialized] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial, `MvPolynomial,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroProgress.Valid,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.Contract,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Trace,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized PBS prefix assumes an independent polynomial, geometry, draw, authentication or security certificate"
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativeGoldPackedZeroVerifier.execute,
        `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.returned] do
      unless counts.getD forbidden 0 = 0 do
        throwError "native PBS prefix substitutes initialized batch execution"

namespace NativeGoldPbsEntryBindingCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases
open NativeGoldPbsInnerBinding
private def bound := (OracleProgram.run (start pp setup statement sources parent) world).run.1
example : bound.isSome = true := by decide +kernel
example : (OracleProgram.run (start pp setup statement sources parent) world).run.2.length = 39 := by decide +kernel
example : bound.map (fun output => output.contexts.val.length) = some 17 := by decide +kernel
example : bound.map (fun output => output.parent.input) = some
    (parent.input ++ TranscriptFrame.encode ⟨1,label,payload (setup,roots 17,statement,sources)⟩) := by decide +kernel
example : payload (setup,roots 17,statement,sources) ≠
    payload (setup,roots 17,{statement with leftB := ⟨NativeFields.goldilocksModulus,by decide⟩},sources) := by decide +kernel
example : (OracleProgram.run (start pp setup statement {sources with coefficients := roots 16} parent) world).run.1.isNone = true := by decide +kernel
example : (OracleProgram.run (start pp setup statement {sources with coefficients := roots 16} parent) world).run.2.length = 22 := by decide +kernel
example : (OracleProgram.run (start pp setup statement {sources with finalAccumulator := words 2047} parent) world).run.1.isNone = true := by decide +kernel
end NativeGoldPbsEntryBindingCases
