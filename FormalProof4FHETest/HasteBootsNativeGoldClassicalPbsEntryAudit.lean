module
import all FormalProof4FHE.HasteBoots.InputIndexedOracle
import all FormalProof4FHE.HasteBoots.NativeBrakedownContext
import all FormalProof4FHE.HasteBoots.NativeByteCodec
import all FormalProof4FHE.HasteBoots.NativeCanonicalLookupWire
import all FormalProof4FHE.HasteBoots.NativeExactCodec
import all FormalProof4FHE.HasteBoots.NativeFieldRepresentation
import all FormalProof4FHE.HasteBoots.NativeFields
import all FormalProof4FHE.HasteBoots.NativeGoldArithmetic
import all FormalProof4FHE.HasteBoots.NativeGoldBlockCode
import all FormalProof4FHE.HasteBoots.NativeGoldClassicalPbsEntry
import all FormalProof4FHE.HasteBoots.NativeGoldPackedChecks
import all FormalProof4FHE.HasteBoots.NativeGoldPackedShape
import all FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight
import all FormalProof4FHE.HasteBoots.NativeGoldPackedZeroVerifier
import all FormalProof4FHE.HasteBoots.NativeGoldPackedZeroWire
import all FormalProof4FHE.HasteBoots.NativeGoldPbsDigits
import all FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext
import all FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardEntry
import all FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardShape
import all FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardSources
import all FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding
import all FormalProof4FHE.HasteBoots.NativeGoldPbsParameters
import all FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs
import all FormalProof4FHE.HasteBoots.NativeGoldPbsSetupWire
import all FormalProof4FHE.HasteBoots.NativeGoldPbsValidation
import all FormalProof4FHE.HasteBoots.NativeGoldPcsProgram
import all FormalProof4FHE.HasteBoots.NativeGoldProfileBasis
import all FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction
import all FormalProof4FHE.HasteBoots.NativeGoldProfileParent
import all FormalProof4FHE.HasteBoots.NativeGoldProfileWire
import all FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings
import all FormalProof4FHE.HasteBoots.NativeGoldRelationPreflight
import all FormalProof4FHE.HasteBoots.NativeGoldRelationVerification
import all FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier
import all FormalProof4FHE.HasteBoots.NativeGoldSingleZeroWire
import all FormalProof4FHE.HasteBoots.NativePrefixCodec
import all FormalProof4FHE.HasteBoots.NativeRootMessage
import all FormalProof4FHE.HasteBoots.NativeSharedLookupParent
import all FormalProof4FHE.HasteBoots.NativeTranscript
import all FormalProof4FHE.HasteBoots.NativeUsizeMessage
import all FormalProof4FHE.HasteBoots.ObservationReplay
import all FormalProof4FHE.HasteBoots.OracleProgram
import all FormalProof4FHE.HasteBoots.TranscriptFrame
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldProfileConstructionAudit
import all FormalProof4FHETest.HasteBootsNativeGoldPbsHadamardEntryAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldClassicalPbsEntry.Expected' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldClassicalPbsEntry.Expected

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldClassicalPbsEntry.Proof' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldClassicalPbsEntry.Proof

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldClassicalPbsEntry.Runtime' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldClassicalPbsEntry.Runtime

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldClassicalPbsEntry.execution' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldClassicalPbsEntry.execution

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldClassicalPbsEntry.afterParent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldClassicalPbsEntry.afterParent

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldClassicalPbsEntry.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldClassicalPbsEntry.program

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldClassicalPbsEntry.after_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldClassicalPbsEntry.after_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldClassicalPbsEntry.program_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldClassicalPbsEntry.program_origin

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldClassicalPbsEntry.program
    [``FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction.fieldValid,
     ``FormalProof4FHE.HasteBoots.NativeGoldProfileParent.identifier,
     ``FormalProof4FHE.HasteBoots.NativeGoldProfileParent.start,
     ``FormalProof4FHE.HasteBoots.NativeGoldClassicalPbsEntry.afterParent]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldClassicalPbsEntry.afterParent
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.validate,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.decomposition,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.build,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardEntry.program]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldClassicalPbsEntry.program_origin
    [``FormalProof4FHE.HasteBoots.NativeGoldClassicalPbsEntry.after_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldProfileParent.identifier_exact]

namespace NativeGoldClassicalPbsEntryCases
open FormalProof4FHE.HasteBoots
open NativeGoldProfileCases
open NativeGoldPbsEntryCases
open NativeGoldClassicalPbsEntry
private def expected : Expected := ⟨digest,setup⟩
private def proof : Proof Nat Nat := ⟨digest,12,NativeGoldPbsEntryProgramCases.proof⟩
private def runtime : Runtime := ⟨NativeGoldPbsEntryProgramCases.execution.tables,0,0,0⟩
private def choose : NativeGoldPcsProgram.Scheduler Unit := fun _ _ memory => .pure (none,memory)
private def actual (statement : NativeGoldPbsSetupWire.Statement) (proof : Proof Nat Nat) :=
  (OracleProgram.run (program profile pp expected statement proof runtime choose ()) world).run
private def phase (result : Outcome Unit) : Nat := match result with
  | .fieldRejected => 0 | .profileRejected => 1 | .parentRejected => 2 | .versionRejected _ => 3
  | .parametersRejected _ => 4 | .configurationRejected _ => 5 | .publicRejected _ => 6 | .entered _ _ _ => 7
private def check (statement : NativeGoldPbsSetupWire.Statement) (proof : Proof Nat Nat)
    (expectedPhase expectedLength : Nat) : Bool :=
  let result := actual statement proof
  phase result.1 == expectedPhase && result.2.length == expectedLength

/-- info: true -/
#guard_msgs in
#eval check statement {proof with profileId := fun _ => 1} 1 1

/-- info: true -/
#guard_msgs in
#eval check statement {proof with protocolVersion := 11} 3 2

/-- info: true -/
#guard_msgs in
#eval check {statement with leftA := words 0} proof 6 24

/-- info: true -/
#guard_msgs in
#eval check statement proof 7 97
end NativeGoldClassicalPbsEntryCases
