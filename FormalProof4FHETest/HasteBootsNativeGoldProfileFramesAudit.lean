module
import all FormalProof4FHE.HasteBoots.NativeGoldProfileFrames
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldProfileConstructionAudit
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileFrames.wide_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileFrames.wide_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileFrames.description_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileFrames.description_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldProfileFrames.parent_framed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldProfileFrames.parent_framed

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldProfileFrames.wide_length
    [``FormalProof4FHE.HasteBoots.NativeUsizeMessage.encode_length]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldProfileFrames.description_length
    [``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.bits_length,
     ``FormalProof4FHE.HasteBoots.NativeGoldProfileFrames.wide_length,
     ``FormalProof4FHE.HasteBoots.CheckedPcsMetadataSize.flatMap_length_le,
     ``FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.basis_length]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldProfileFrames.parent_framed
    [``FormalProof4FHE.HasteBoots.NativeGoldProfileFrames.description_length,
     ``FormalProof4FHE.HasteBoots.NativeTranscriptFraming.new,
     ``FormalProof4FHE.HasteBoots.NativeTranscriptFraming.absorb]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldProfileFrames.wide_length,``FormalProof4FHE.HasteBoots.NativeGoldProfileFrames.description_length,``FormalProof4FHE.HasteBoots.NativeGoldProfileFrames.parent_framed] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.Domain, `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.Domain, `FormalProof4FHE.HasteBoots.NativeGoldPcsTranscriptExtension.Domain] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initial framing assumes an independent serialized-proof domain"
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldProfileFrames.wide_length,``FormalProof4FHE.HasteBoots.NativeGoldProfileFrames.description_length,``FormalProof4FHE.HasteBoots.NativeGoldProfileFrames.parent_framed] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativePBS.evaluate, `FormalProof4FHE.HasteBoots.NativeKeySwitch.switch, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.of_bytes, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound] do
      unless counts.getD forbidden 0 = 0 do
        throwError "initial framing uses probability assumptions, independent proof domains or obsolete arithmetic"

noncomputable section
namespace ProfileFramesCases
open FormalProof4FHE.HasteBoots
open NativeGoldProfileCases (specification)
open NativeGoldPbsEntryCases (digest)
private def wide : NativeGoldProfileWire.Wide := ⟨2^64,by decide⟩
private def narrow : NativeGoldProfileWire.Wide := ⟨2^64-1,by decide⟩
example : (NativeGoldProfileWire.wideCodec.encode wide).length = 17 ∧ (NativeGoldProfileWire.wideCodec.encode wide).head? = some 254 := by decide +kernel
example : (NativeGoldProfileWire.wideCodec.encode narrow).length = 9 := by decide +kernel
example : (NativeGoldProfileWire.profileCodec.encode (NativeGoldProfileConstruction.description specification)).length ≤ 2048 :=
  NativeGoldProfileFrames.description_length specification
example : NativeTranscriptFraming.Framed (NativeGoldProfileParent.parent (NativeGoldProfileConstruction.description specification) digest) :=
  NativeGoldProfileFrames.parent_framed specification digest
example : (TranscriptFrame.decodeAll (NativeGoldProfileParent.parent (NativeGoldProfileConstruction.description specification) digest).input).map List.length = some 9 := by decide +kernel
end ProfileFramesCases

end
