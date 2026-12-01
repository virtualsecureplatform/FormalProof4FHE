module
import all FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.bits_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.bits_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.roots_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.roots_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.config_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.config_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.key_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.key_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.setup_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.setup_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.statement_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.statement_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.sources_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.sources_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.payload_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.payload_length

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.bits_length
    [``FormalProof4FHE.HasteBoots.NativeUsizeMessage.encode_length]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.roots_length
    [``FormalProof4FHE.HasteBoots.CheckedPcsMetadataSize.flatMap_length_le,
     ``FormalProof4FHE.HasteBoots.NativeUsizeMessage.encode_length]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.config_length
    [``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.bits_length,
     ``FormalProof4FHE.HasteBoots.NativeUsizeMessage.encode_length,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsSetupWire.config_encode]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.key_length
    [``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.bits_length,
     ``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.roots_length]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.setup_length
    [``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.config_length,
     ``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.key_length,
     ``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.roots_length,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsSetupWire.setup_encode]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.statement_length
    [``FormalProof4FHE.HasteBoots.CheckedPcsMetadataSize.row_length,
     ``FormalProof4FHE.HasteBoots.NativeUsizeMessage.encode_length,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsSetupWire.statement_encode]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.sources_length
    [``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.roots_length,
     ``FormalProof4FHE.HasteBoots.CheckedPcsMetadataSize.row_length]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.payload_length
    [``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.bits_length,
     ``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.setup_length,
     ``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.roots_length,
     ``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.statement_length,
     ``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.sources_length]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.bits_length,``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.roots_length,``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.config_length,``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.key_length,``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.setup_length,``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.statement_length,``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.sources_length,``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.payload_length] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.Domain, `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.Domain, `FormalProof4FHE.HasteBoots.NativeGoldPcsTranscriptExtension.Domain] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initial framing assumes an independent serialized-proof domain"
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.bits_length,``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.roots_length,``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.config_length,``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.key_length,``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.setup_length,``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.statement_length,``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.sources_length,``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.payload_length] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativePBS.evaluate, `FormalProof4FHE.HasteBoots.NativeKeySwitch.switch, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.of_bytes, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound] do
      unless counts.getD forbidden 0 = 0 do
        throwError "initial framing uses probability assumptions, independent proof domains or obsolete arithmetic"

noncomputable section
namespace SetupFrameSizeCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases (setup statement sources roots digest)
private def largest : NativeUsizeMessage.Usize := ⟨2^64-1,by decide⟩
private def bits : NativeGoldPbsDigits.Bits := ⟨2^32-1,by decide⟩
private def maximum : NativeGoldPbsSetupWire.Config := ⟨largest,largest,bits,bits,largest,largest⟩
example : (NativeGoldPbsSetupWire.configCodec.encode maximum).length = 46 := by decide +kernel
example : (NativeGoldPbsSetupWire.rootsCodec.encode (roots 2)).length = 129 ∧ (roots 2).val = [digest,digest] := by decide +kernel
private def rawStatement := {statement with leftB := ⟨NativeFields.goldilocksModulus,by decide⟩}
example : (NativeGoldPbsSetupWire.statementCodec.encode rawStatement).length = (NativeGoldPbsSetupWire.statementCodec.encode statement).length+8 := by decide +kernel
example : (NativeGoldPbsInnerBinding.payload (setup,roots 17,statement,sources)).length ≤ 43981 := by
  have size := NativeGoldSetupFrameSize.payload_length setup (roots 17) statement sources
  have counts : 389+64*(setup.br.roots.val.length+setup.ks.roots.val.length+(roots 17).val.length+sources.coefficients.val.length+
      sources.evaluations.val.length+sources.inputs.val.length+sources.accumulators.val.length)+
      9*(statement.leftA.val.length+statement.rightA.val.length+statement.outputA.val.length+sources.finalAccumulator.val.length) = 43981 := by
    decide +kernel
  omega
end SetupFrameSizeCases

end
