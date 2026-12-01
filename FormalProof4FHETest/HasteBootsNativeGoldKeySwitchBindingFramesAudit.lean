module
import all FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBindingFrames
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldKeySwitchBindingAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBindingFrames.payload_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBindingFrames.payload_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBindingFrames.checked_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBindingFrames.checked_counts

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBindingFrames.binding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBindingFrames.binding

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBindingFrames.payload_length
    [``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.key_length,
     ``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.roots_length,
     ``FormalProof4FHE.HasteBoots.NativeUsizeMessage.encode_length,
     ``FormalProof4FHE.HasteBoots.CheckedPcsMetadataSize.row_length]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBindingFrames.checked_counts
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBinding.binding_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBinding.preflight_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.digits_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.count_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.collect_order,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.privateCounts_spec]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBindingFrames.binding
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBinding.binding_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBindingFrames.checked_counts,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBindingFrames.payload_length,
     ``FormalProof4FHE.HasteBoots.NativeTranscriptExtension.absorb]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBindingFrames.payload_length,``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBindingFrames.checked_counts,``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBindingFrames.binding] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.Domain, `FormalProof4FHE.HasteBoots.NativeLookupBodyFraming.Domain, `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.Domain, `FormalProof4FHE.HasteBoots.NativeGoldPcsTranscriptExtension.Domain, `FormalProof4FHE.HasteBoots.NativeGoldBatchTranscriptExtension.Domain] do
            unless counts.getD forbidden 0 = 0 do
              throwError "key-switch framing assumes an independent serialized-proof domain"
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBindingFrames.payload_length,``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBindingFrames.checked_counts,``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBindingFrames.binding] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativePBS.evaluate, `FormalProof4FHE.HasteBoots.NativeKeySwitch.switch, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.of_bytes, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound] do
      unless counts.getD forbidden 0 = 0 do
        throwError "key-switch framing uses probability assumptions, independent proof domains or obsolete arithmetic"

noncomputable section
namespace KeySwitchBindingFramesCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases (digest world roots)
open NativeGoldKeySwitchCases (input)
open NativeGoldKeySwitchBindingCases (lazyAccumulator)
private def parent := NativeTranscript.new (NativeTranscript.utf8 "key-switch framing audit") digest
private def bound := (OracleProgram.run (NativeGoldKeySwitchBinding.binding parent input) world).run.1.getD ⟨0,⟨[],by decide⟩,parent⟩
private theorem boundAt : (OracleProgram.run (NativeGoldKeySwitchBinding.binding parent input) world).run.1 = some bound := by
  have present : (OracleProgram.run (NativeGoldKeySwitchBinding.binding parent input) world).run.1.isSome = true := by decide +kernel
  cases found : (OracleProgram.run (NativeGoldKeySwitchBinding.binding parent input) world).run.1 with
  | none => rw [found] at present; contradiction
  | some value => simp only [bound,found,Option.getD_some]
example : NativeTranscriptFraming.Framed bound.parent :=
  NativeTranscriptFraming.of_extension (NativeTranscriptFraming.new _ digest (by decide +kernel))
    (NativeGoldKeySwitchBindingFrames.binding parent input world bound boundAt (by decide +kernel) (by decide +kernel))
example : ((TranscriptFrame.decodeAll bound.parent.input).getD []).length = 5 := by decide +kernel
example : bound.digits.val = 13 ∧ bound.contexts.val.length = 6 ∧
    bound.contexts.val.map List.ofFn = List.replicate 6 (List.replicate 64 0) := by decide +kernel
example : (NativeGoldKeySwitchBinding.payload input bound.contexts).length ≤ 38020 := by
  have size := NativeGoldKeySwitchBindingFrames.payload_length input bound.contexts
  have counts : 236+64*(input.key.roots.val.length+bound.contexts.val.length+input.proof.coefficients.val.length+input.proof.evaluations.val.length)+
      9*(input.accumulator.val.length+input.outputA.val.length) ≤ 38020 := by decide +kernel
  omega
example : (NativeGoldKeySwitchBinding.payload {input with accumulator := lazyAccumulator} bound.contexts).length =
    (NativeGoldKeySwitchBinding.payload input bound.contexts).length+8 := by decide +kernel
example : (OracleProgram.run (NativeGoldKeySwitchBinding.binding parent {input with proof := {input.proof with coefficients := roots 13}}) world).run.1.isNone = true ∧
    (OracleProgram.run (NativeGoldKeySwitchBinding.binding parent {input with proof := {input.proof with coefficients := roots 13}}) world).run.2.length = 7 := by decide +kernel
end KeySwitchBindingFramesCases

end
