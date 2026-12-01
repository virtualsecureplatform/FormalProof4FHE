module
import all FormalProof4FHE.HasteBoots.NativeGoldRadixChildFrames
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldRadixBindingAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixChildFrames.requests_repetitions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixChildFrames.requests_repetitions

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRadixChildFrames.completed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRadixChildFrames.completed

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixChildFrames.requests_repetitions
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.requests_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.count_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.request]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRadixChildFrames.completed
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.binding_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.geometry_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.count_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixConstruction.assemble_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixChildFrames.requests_repetitions,
     ``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.completion_spec,
     ``FormalProof4FHE.HasteBoots.NativeLookupChildCheckedFraming.completed]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldRadixChildFrames.requests_repetitions,``FormalProof4FHE.HasteBoots.NativeGoldRadixChildFrames.completed] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.ScalarProofFraming.roundDomain_of_bytes, `FormalProof4FHE.HasteBoots.ScalarProofFraming.bounded_source_iff, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.of_bytes, `FormalProof4FHE.HasteBoots.NativePBS.evaluate, `FormalProof4FHE.HasteBoots.NativeKeySwitch.switch, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound] do
      unless counts.getD forbidden 0 = 0 do
        throwError "checked child framing uses an independent proof-byte source, probability claim or obsolete arithmetic"
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldRadixChildFrames.requests_repetitions,``FormalProof4FHE.HasteBoots.NativeGoldRadixChildFrames.completed] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.NativeScalarTranscriptExtension.RoundDomain, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.Domain, `FormalProof4FHE.HasteBoots.NativeLookupBodyFraming.Domain, `FormalProof4FHE.HasteBoots.NativeChildParentFraming.PacketDomain, `FormalProof4FHE.HasteBoots.NativeTranscriptFraming.Framed, `FormalProof4FHE.HasteBoots.NativeTranscriptExtension.Extends] do
            unless counts.getD forbidden 0 = 0 do
              throwError "checked child framing assumes an independent byte or framing certificate"
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldRadixChildFrames.completed] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial, `MvPolynomial, `FormalProof4FHE.HasteBoots.LookupExecutionOrigin.Origin, `FormalProof4FHE.HasteBoots.NativeBrakedownParameters.Geometry, `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted, `FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.Facts, `FormalProof4FHE.HasteBoots.NativeGoldBatchSourceRisk.Framed, `FormalProof4FHE.HasteBoots.CacheBackedSingleOpening.Origin, `FormalProof4FHE.HasteBoots.SingleOpeningAvailability.Framed, `FormalProof4FHE.HasteBoots.NativeGoldBatchAnySourceRisk.Accepted, `FormalProof4FHE.HasteBoots.AcceptedBatchAdaptiveCoverage.Covered, `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized child framing assumes a polynomial, source, geometry, draw or security certificate"
          unless ← isProp (← argument.fvarId!.getDecl).type do
            for forbidden in [`FormalProof4FHE.HasteBoots.NativeTranscript.Observation, `FormalProof4FHE.HasteBoots.NativeRootFamilySourceSelection.Log, `MerkleTreeExtractor.QueryLog] do
              unless counts.getD forbidden 0 = 0 do
                throwError "initialized child framing assumes an independent source/history log"

noncomputable section
namespace RadixChildFrameCases
open FormalProof4FHE.HasteBoots
open NativeGoldRadixCases (cfg)
private def bitwise := {cfg with bits := 1, repetitions := 16384}
example : (NativeGoldPbsDigits.count bitwise.bits bitwise.logicalLength bitwise.repetitions).map Fin.val = some 64 := by decide +kernel
example : (NativeGoldRadixConstruction.request bitwise 64 63).map
    (fun request => (request.config.repetitions.val,request.sourceSlots.val.map Fin.val)) = some (16384,[63,127,128]) := by decide +kernel
example : ((NativeGoldRadixConstruction.request bitwise 64 0).bind (fun first =>
    (NativeGoldRadixConstruction.request bitwise 64 63).map (fun last =>
      NativeLookupScalarCheckedFrames.repetitions ⟨[first,last],by change 2 < 2^64; decide⟩))) = some 32768 := by decide +kernel
private def maximum := {bitwise with repetitions := ⟨2^64-1,by decide⟩}
example : (NativeGoldRadixConstruction.request maximum 64 63).map
    (fun request => request.config.repetitions.val) = some (2^64-1) := by decide +kernel
example (requests : NativePrefixCodec.Vector NativeLookupRequestWire.Request)
    (computed : NativeGoldRadixConstruction.requests bitwise = some requests) :
    NativeLookupScalarCheckedFrames.repetitions requests ≤ 2^20 := by
  have bound := NativeGoldRadixChildFrames.requests_repetitions bitwise requests computed
  exact bound.trans (by decide +kernel)
end RadixChildFrameCases

end
