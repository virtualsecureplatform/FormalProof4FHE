module
import all FormalProof4FHE.HasteBoots.NativeScalarCheckedFrameBounds
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsScalarFinishAncestrySmoke

/-- info: 'FormalProof4FHE.HasteBoots.NativeScalarCheckedFrameBounds.Small' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeScalarCheckedFrameBounds.Small

/-- info: 'FormalProof4FHE.HasteBoots.NativeScalarCheckedFrameBounds.statement_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeScalarCheckedFrameBounds.statement_size

/-- info: 'FormalProof4FHE.HasteBoots.NativeScalarCheckedFrameBounds.packet_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeScalarCheckedFrameBounds.packet_size

/-- info: 'FormalProof4FHE.HasteBoots.NativeScalarCheckedFrameBounds.round_domain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeScalarCheckedFrameBounds.round_domain

/-- info: 'FormalProof4FHE.HasteBoots.NativeScalarCheckedFrameBounds.verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeScalarCheckedFrameBounds.verify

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
  requires ``FormalProof4FHE.HasteBoots.NativeScalarCheckedFrameBounds.Small
    [``FormalProof4FHE.HasteBoots.NativeScalarBatchWire.Statement.infos,
     ``FormalProof4FHE.HasteBoots.NativeScalarBatchWire.Info.maxMultiplicands,
     ``FormalProof4FHE.HasteBoots.NativeScalarBatchWire.Info.numVariables]
  requires ``FormalProof4FHE.HasteBoots.NativeScalarCheckedFrameBounds.statement_size
    [``FormalProof4FHE.HasteBoots.CheckedScalarStatementSize.info_length,
     ``FormalProof4FHE.HasteBoots.CheckedScalarStatementSize.gold_length,
     ``FormalProof4FHE.HasteBoots.NativeUsizeMessage.encode_length,
     ``FormalProof4FHE.HasteBoots.NativeScalarBatchWire.statement_encode]
  requires ``FormalProof4FHE.HasteBoots.NativeScalarCheckedFrameBounds.packet_size
    [``FormalProof4FHE.HasteBoots.NativeScalarBatchPreflight.proofShape_iff,
     ``FormalProof4FHE.HasteBoots.NativeScalarBatchRoundPacket.collect,
     ``FormalProof4FHE.HasteBoots.NativeScalarBatchWire.message_encode,
     ``FormalProof4FHE.HasteBoots.NativeScalarBatchWire.round_encode,
     ``FormalProof4FHE.HasteBoots.CheckedScalarStatementSize.gold_length]
  requires ``FormalProof4FHE.HasteBoots.NativeScalarCheckedFrameBounds.round_domain
    [``FormalProof4FHE.HasteBoots.NativeScalarCheckedFrameBounds.packet_size]
  requires ``FormalProof4FHE.HasteBoots.NativeScalarCheckedFrameBounds.verify
    [``FormalProof4FHE.HasteBoots.NativeScalarBatchPreflight.beginVerify_ok_iff,
     ``FormalProof4FHE.HasteBoots.NativeScalarBatchPreflight.dimensions_success,
     ``FormalProof4FHE.HasteBoots.NativeScalarBatchVerifier.initial_failure,
     ``FormalProof4FHE.HasteBoots.NativeScalarBatchVerifier.execute_terminal,
     ``FormalProof4FHE.HasteBoots.NativeScalarCheckedFrameBounds.statement_size,
     ``FormalProof4FHE.HasteBoots.NativeScalarCheckedFrameBounds.round_domain,
     ``FormalProof4FHE.HasteBoots.NativeScalarTranscriptExtension.verify]
  for name in [``FormalProof4FHE.HasteBoots.NativeScalarCheckedFrameBounds.Small,``FormalProof4FHE.HasteBoots.NativeScalarCheckedFrameBounds.statement_size,``FormalProof4FHE.HasteBoots.NativeScalarCheckedFrameBounds.packet_size,``FormalProof4FHE.HasteBoots.NativeScalarCheckedFrameBounds.round_domain,``FormalProof4FHE.HasteBoots.NativeScalarCheckedFrameBounds.verify] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.ScalarProofFraming.roundDomain_of_bytes, `FormalProof4FHE.HasteBoots.ScalarProofFraming.bounded_source_iff, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.of_bytes, `FormalProof4FHE.HasteBoots.NativePBS.evaluate, `FormalProof4FHE.HasteBoots.NativeKeySwitch.switch, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound] do
      unless counts.getD forbidden 0 = 0 do
        throwError "checked child framing uses an independent proof-byte source, probability claim or obsolete arithmetic"
  for name in [``FormalProof4FHE.HasteBoots.NativeScalarCheckedFrameBounds.Small,``FormalProof4FHE.HasteBoots.NativeScalarCheckedFrameBounds.statement_size,``FormalProof4FHE.HasteBoots.NativeScalarCheckedFrameBounds.packet_size,``FormalProof4FHE.HasteBoots.NativeScalarCheckedFrameBounds.round_domain,``FormalProof4FHE.HasteBoots.NativeScalarCheckedFrameBounds.verify] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.NativeScalarTranscriptExtension.RoundDomain, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.Domain, `FormalProof4FHE.HasteBoots.NativeLookupBodyFraming.Domain, `FormalProof4FHE.HasteBoots.NativeChildParentFraming.PacketDomain, `FormalProof4FHE.HasteBoots.NativeTranscriptFraming.Framed, `FormalProof4FHE.HasteBoots.NativeTranscriptExtension.Extends] do
            unless counts.getD forbidden 0 = 0 do
              throwError "checked child framing assumes an independent byte or framing certificate"

noncomputable section
namespace ScalarCheckedFrameCases
open FormalProof4FHE.HasteBoots
open HasteBootsScalarFinishAncestrySmoke
open HasteBootsSamplerAncestrySmoke (child worldZero header)
private theorem small : NativeScalarCheckedFrameBounds.Small statement := by
  refine ⟨by decide +kernel,?_⟩
  intro value member
  have same : value = info := List.mem_singleton.mp member
  rw [same]
  exact ⟨by decide +kernel,by decide +kernel⟩
example (world : InputIndexedOracle.World) (fuel : ℕ) : NativeTranscriptFraming.Framed (scalar world fuel).1.state.transcript := by
  obtain ⟨suffix,valid,bytes⟩ := header
  exact NativeTranscriptFraming.of_extension ⟨_,bytes,valid⟩
    (NativeScalarCheckedFrameBounds.verify child statement (singleProof message) fuel world small).1
example : NativeScalarTranscriptExtension.Preserves child
    (OracleProgram.run (NativeScalarBatchVerifier.verifyPrefix 30 child statement malformed) worldZero).run.1 :=
  NativeScalarCheckedFrameBounds.verify child statement malformed 30 worldZero small
private def four : NativeScalarBatchWire.Info := ⟨4,1⟩
private def fourStatement : NativeScalarBatchWire.Statement := ⟨⟨[four],by decide⟩,⟨[zero],by decide⟩⟩
private def fiveValues : NativeScalarBatchWire.Message := ⟨⟨List.replicate 5 zero,by decide⟩⟩
private def raw : NativeFieldWire.GoldExtension := fun _ => ⟨2^64-1,by decide⟩
private def fiveRaw : NativeScalarBatchWire.Message := ⟨⟨List.replicate 5 raw,by decide⟩⟩
private theorem fourSmall : NativeScalarCheckedFrameBounds.Small fourStatement := by
  refine ⟨by decide +kernel,?_⟩
  intro value member
  cases List.mem_singleton.mp member
  exact ⟨by decide +kernel,by decide +kernel⟩
example : NativeScalarBatchPreflight.proofShape fourStatement (singleProof fiveValues) = true := by decide +kernel
example : (NativeScalarBatchWire.roundCodec.encode (firstPacket fiveValues)).length = 23 := by decide +kernel
example : (NativeScalarBatchWire.roundCodec.encode (firstPacket fiveRaw)).length = 143 := by decide +kernel
example : NativeScalarTranscriptExtension.RoundDomain (singleProof fiveRaw) :=
  NativeScalarCheckedFrameBounds.round_domain fourStatement (singleProof fiveRaw) fourSmall (by decide +kernel)
private def fourValues : NativeScalarBatchWire.Message := ⟨⟨List.replicate 4 zero,by decide⟩⟩
example : (OracleProgram.run (NativeScalarBatchVerifier.verifyPrefix 30 child fourStatement (singleProof fourValues)) worldZero).run.2 = [] := by decide +kernel
example : NativeScalarTranscriptExtension.Preserves child
    (OracleProgram.run (NativeScalarBatchVerifier.verifyPrefix 30 child fourStatement (singleProof fourValues)) worldZero).run.1 :=
  NativeScalarCheckedFrameBounds.verify child fourStatement (singleProof fourValues) 30 worldZero fourSmall
end ScalarCheckedFrameCases

end
