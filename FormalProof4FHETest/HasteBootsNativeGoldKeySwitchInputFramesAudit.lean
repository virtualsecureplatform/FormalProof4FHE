module
import all FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputFrames
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHE.HasteBoots.NativeTranscriptFraming
import all FormalProof4FHETest.HasteBootsNativeGoldKeySwitchInputAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputFrames.binding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputFrames.binding

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputFrames.compression_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputFrames.compression_trace

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputFrames.compression' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputFrames.compression

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputFrames.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputFrames.program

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputFrames.binding
    [``FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.vector_spec,
     ``FormalProof4FHE.HasteBoots.CheckedPcsMetadataSize.row_length,
     ``FormalProof4FHE.HasteBoots.NativeTranscriptExtension.absorb]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputFrames.compression_trace
    [``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.step_spec,
     ``FormalProof4FHE.HasteBoots.NativePrimeIndexExtension.prime_finished]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputFrames.compression
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchSampling.compress_trace,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputFrames.compression_trace]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputFrames.program
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputFrames.binding,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputFrames.compression,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.loop_trace,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension.openings_trace]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputFrames.binding,``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputFrames.compression_trace,``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputFrames.compression,``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputFrames.program] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.Domain, `FormalProof4FHE.HasteBoots.NativeLookupBodyFraming.Domain, `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.Domain, `FormalProof4FHE.HasteBoots.NativeGoldPcsTranscriptExtension.Domain, `FormalProof4FHE.HasteBoots.NativeGoldBatchTranscriptExtension.Domain] do
            unless counts.getD forbidden 0 = 0 do
              throwError "key-switch framing assumes an independent serialized-proof domain"
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputFrames.binding,``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputFrames.compression_trace,``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputFrames.compression,``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputFrames.program] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativePBS.evaluate, `FormalProof4FHE.HasteBoots.NativeKeySwitch.switch, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.of_bytes, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound] do
      unless counts.getD forbidden 0 = 0 do
        throwError "key-switch framing uses probability assumptions, independent proof domains or obsolete arithmetic"

noncomputable section
namespace KeySwitchInputFramesCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases (digest world)
open NativeGoldKeySwitchInputCases (table)
open NativeGoldKeySwitchCases (tables)
private def parent := NativeTranscript.new (NativeTranscript.utf8 "key-switch input framing audit") digest
private def ctx : NativeGoldKeySwitchInput.Context := ⟨NativeGoldKeySwitchTableCases.small,tables,parent,table,0,0⟩
private def bound := (OracleProgram.run (NativeGoldKeySwitchInput.binding ctx) world).run.1.getD ⟨digest,⟨[],by decide⟩,parent⟩
private theorem boundAt : (OracleProgram.run (NativeGoldKeySwitchInput.binding ctx) world).run.1 = some bound := by
  have present : (OracleProgram.run (NativeGoldKeySwitchInput.binding ctx) world).run.1.isSome = true := by decide +kernel
  cases found : (OracleProgram.run (NativeGoldKeySwitchInput.binding ctx) world).run.1 with
  | none => rw [found] at present; contradiction
  | some value => simp only [bound,found,Option.getD_some]
example : NativeTranscriptFraming.Framed bound.parent :=
  NativeTranscriptFraming.of_extension (NativeTranscriptFraming.new _ digest (by decide +kernel))
    (NativeGoldKeySwitchInputFrames.binding ctx world bound boundAt (by decide +kernel))
example : ((TranscriptFrame.decodeAll bound.parent.input).getD []).length = 4 := by decide +kernel
example : bound.words.val = List.replicate 32 (NativeGoldArithmetic.neg 7) := by decide +kernel
private def before : NativeGoldNttRelationSampling.Compression := ⟨parent,[]⟩
private def result := (OracleProgram.run (NativeGoldKeySwitchSampling.compress 4 4 2 before) world).run.1
private def after : NativeGoldNttRelationSampling.Compression := match result with | .done after => after | _ => before
private theorem completed : result = .done after := by
  have success : (match result with | .done _ => true | _ => false) = true := by decide +kernel
  cases found : result with
  | done progress => simp only [after,found]
  | suspended _ _ _ _ => rw [found] at success; contradiction
  | invalid _ _ => rw [found] at success; contradiction
example : after.entries.length = 2 ∧ after.entries.map (fun entry => entry.1.request.label) =
    List.replicate 2 (NativeTranscript.utf8 "canonical key-switch public input challenges") := by decide +kernel
example : NativeTranscriptFraming.Framed after.parent :=
  NativeTranscriptFraming.of_extension (NativeTranscriptFraming.new _ digest (by decide +kernel))
    (NativeGoldKeySwitchInputFrames.compression 4 4 2 before world after completed)
private def summary : NativeGoldNttRelationSampling.Result → Nat × Nat × Nat
  | .suspended progress request _ remaining => (progress.entries.length,request.count.val,remaining)
  | _ => (99,99,99)
example : summary (OracleProgram.run (NativeGoldKeySwitchSampling.compress 4 0 2 before) world).run.1 = (0,4,1) := by decide +kernel
end KeySwitchInputFramesCases

end
