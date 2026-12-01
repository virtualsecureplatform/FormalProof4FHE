module
import all FormalProof4FHE.HasteBoots.NativeGoldMonomialTranscriptExtension
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldMonomialPreparationAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialTranscriptExtension.plan_bytes_length' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialTranscriptExtension.plan_bytes_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialTranscriptExtension.binding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialTranscriptExtension.binding

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialTranscriptExtension.prepared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialTranscriptExtension.prepared

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialTranscriptExtension.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialTranscriptExtension.program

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldMonomialTranscriptExtension.plan_bytes_length
    [``FormalProof4FHE.HasteBoots.NativeUsizeMessage.encode_length,
     ``FormalProof4FHE.HasteBoots.CheckedPcsMetadataSize.row_length]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldMonomialTranscriptExtension.binding
    [``FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.binding_origin,
     ``FormalProof4FHE.HasteBoots.NativeSharedLookupParent.contexts_length,
     ``FormalProof4FHE.HasteBoots.NativeGoldLinearFrameSize.keys_length,
     ``FormalProof4FHE.HasteBoots.NativeGoldMonomialTranscriptExtension.plan_bytes_length,
     ``FormalProof4FHE.HasteBoots.NativeTranscriptExtension.absorb]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldMonomialTranscriptExtension.prepared
    [``FormalProof4FHE.HasteBoots.NativeGoldMonomialPreparation.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldMonomialTranscriptExtension.binding,
     ``FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.counts_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.roots_length,
     ``FormalProof4FHE.HasteBoots.NativeTranscriptExtension.absorb]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldMonomialTranscriptExtension.program
    [``FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldMonomialPreparation.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.binding_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.construct_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldMonomialTranscriptExtension.prepared,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttFullExtension.loop,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroTranscriptExtension.execute_extension,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.loop_trace,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension.openings_trace]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldMonomialTranscriptExtension.plan_bytes_length,``FormalProof4FHE.HasteBoots.NativeGoldMonomialTranscriptExtension.binding,``FormalProof4FHE.HasteBoots.NativeGoldMonomialTranscriptExtension.prepared,``FormalProof4FHE.HasteBoots.NativeGoldMonomialTranscriptExtension.program] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.Domain, `FormalProof4FHE.HasteBoots.NativeLookupBodyFraming.Domain, `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.Domain, `FormalProof4FHE.HasteBoots.NativeGoldPcsTranscriptExtension.Domain, `FormalProof4FHE.HasteBoots.NativeGoldBatchTranscriptExtension.Domain] do
            unless counts.getD forbidden 0 = 0 do
              throwError "accumulator/monomial framing assumes an independent serialized-proof domain"
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldMonomialTranscriptExtension.plan_bytes_length,``FormalProof4FHE.HasteBoots.NativeGoldMonomialTranscriptExtension.binding,``FormalProof4FHE.HasteBoots.NativeGoldMonomialTranscriptExtension.prepared,``FormalProof4FHE.HasteBoots.NativeGoldMonomialTranscriptExtension.program] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativePBS.evaluate, `FormalProof4FHE.HasteBoots.NativeKeySwitch.switch, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.of_bytes, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound] do
      unless counts.getD forbidden 0 = 0 do
        throwError "framing uses probability assumptions, independent proof domains or obsolete arithmetic"
  let counts := constants (← body ``FormalProof4FHE.HasteBoots.NativeGoldMonomialTranscriptExtension.program)
  for forbidden in [`FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension.terminal, `FormalProof4FHE.HasteBoots.NativeGoldRelationTerminal.terminal] do
    unless counts.getD forbidden 0 = 0 do
      throwError "native monomial path must not add a relation terminal frame"

noncomputable section
namespace MonomialTranscriptExtensionCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases (digest world pp roots)
open NativeGoldMonomialCases (tables plan coefficients proof)
private def parent := NativeTranscript.new (NativeTranscript.utf8 "monomial framing audit") digest
private def ctx : NativeGoldMonomialPreparation.Context := ⟨tables,parent,plan,pp 10,coefficients,proof,0,0,0⟩
private def result := (OracleProgram.run (NativeGoldMonomialPreparation.program ctx) world).run.1
private def fallback : NativeGoldMonomialPreparation.Start :=
  ⟨⟨0,[],1,digest,⟨[],by decide⟩,parent⟩,coefficients,⟨1024,4,2048⟩,parent⟩
private def start := match result with | .prepared start => start | _ => fallback
private theorem prepared : result = .prepared start := by
  have success : (match result with | .prepared _ => true | _ => false) = true := by decide +kernel
  cases found : result with
  | prepared actual => simp only [start,found]
  | bindingRejected => rw [found] at success; contradiction
  | countsRejected _ => rw [found] at success; contradiction
  | shapeUnavailable _ => rw [found] at success; contradiction
example : NativeTranscriptFraming.Framed start.parent :=
  NativeTranscriptFraming.of_extension (NativeTranscriptFraming.new _ digest (by decide +kernel))
    (NativeGoldMonomialTranscriptExtension.prepared ctx world start prepared (by decide +kernel))
example : ((TranscriptFrame.decodeAll start.parent.input).getD []).length = 5 := by decide +kernel
private def largest : NativeUsizeMessage.Usize := ⟨2^64-1,by decide⟩
private def maximum : NativeGoldPbsPublicInputs.Plan := ⟨largest,[largest,largest],largest⟩
example : (NativeGoldMonomialWire.planBytes maximum).map List.length = some 37 := by decide +kernel
private def bad := {ctx with proof := {proof with evaluations := roots 1}}
example : (match (OracleProgram.run (NativeGoldMonomialPreparation.program bad) world).run.1 with
    | .countsRejected bound => ((TranscriptFrame.decodeAll bound.parent.input).getD []).length
    | _ => 99) = 4 := by decide +kernel
example : start.evaluations.val.map (fun source => source.parameters.queries.val) = [554,554] := by decide +kernel
end MonomialTranscriptExtensionCases

end
