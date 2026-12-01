module
import all FormalProof4FHE.HasteBoots.NativeGoldLinearTranscriptExtension
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHE.HasteBoots.NativeTranscriptFraming
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearTranscriptExtension.binding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearTranscriptExtension.binding

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearTranscriptExtension.compression_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearTranscriptExtension.compression_trace

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearTranscriptExtension.compression' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearTranscriptExtension.compression

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearTranscriptExtension.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearTranscriptExtension.program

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearTranscriptExtension.binding
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearWire.binding_origin,
     ``FormalProof4FHE.HasteBoots.NativeSharedLookupParent.contexts_length,
     ``FormalProof4FHE.HasteBoots.NativeGoldLinearFrameSize.payload_length,
     ``FormalProof4FHE.HasteBoots.NativeTranscriptExtension.absorb]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearTranscriptExtension.compression_trace
    [``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.step_spec,
     ``FormalProof4FHE.HasteBoots.NativePrimeIndexExtension.prime_finished]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearTranscriptExtension.compression
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearSampling.compress_trace,
     ``FormalProof4FHE.HasteBoots.NativeGoldLinearTranscriptExtension.compression_trace]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearTranscriptExtension.program
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldLinearTranscriptExtension.binding,
     ``FormalProof4FHE.HasteBoots.NativeGoldLinearTranscriptExtension.compression,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.loop_trace,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension.openings_trace]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldLinearTranscriptExtension.binding,``FormalProof4FHE.HasteBoots.NativeGoldLinearTranscriptExtension.compression_trace,``FormalProof4FHE.HasteBoots.NativeGoldLinearTranscriptExtension.compression,``FormalProof4FHE.HasteBoots.NativeGoldLinearTranscriptExtension.program] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.Domain, `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.Domain, `FormalProof4FHE.HasteBoots.NativeGoldPcsTranscriptExtension.Domain] do
            unless counts.getD forbidden 0 = 0 do
              throwError "linear framing assumes an independent serialized-proof domain"
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldLinearTranscriptExtension.binding,``FormalProof4FHE.HasteBoots.NativeGoldLinearTranscriptExtension.compression_trace,``FormalProof4FHE.HasteBoots.NativeGoldLinearTranscriptExtension.compression,``FormalProof4FHE.HasteBoots.NativeGoldLinearTranscriptExtension.program] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativePBS.evaluate, `FormalProof4FHE.HasteBoots.NativeKeySwitch.switch, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.of_bytes, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound] do
      unless counts.getD forbidden 0 = 0 do
        throwError "linear framing uses probability assumptions, independent proof domains or obsolete arithmetic"

noncomputable section
namespace LinearTranscriptExtensionCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases (digest world)
private def parent := NativeTranscript.new (NativeTranscript.utf8 "radix framing audit") digest
private def before : NativeGoldNttRelationSampling.Compression := ⟨parent,[]⟩
private def result := (OracleProgram.run (NativeGoldLinearSampling.compress 4 4 2 before) world).run.1
private def after : NativeGoldNttRelationSampling.Compression := match result with
  | .done after => after
  | _ => before
private theorem completed : result = .done after := by
  have success : (match result with | .done _ => true | _ => false) = true := by decide +kernel
  cases found : result with
  | done progress => simp only [after,found]
  | suspended _ _ _ _ => rw [found] at success; contradiction
  | invalid _ _ => rw [found] at success; contradiction
example : after.entries.length = 2 := by decide +kernel
example : NativeTranscriptFraming.Framed after.parent := by
  have framed := NativeTranscriptFraming.new (NativeTranscript.utf8 "radix framing audit") digest (by decide +kernel)
  exact NativeTranscriptFraming.of_extension framed
    (NativeGoldLinearTranscriptExtension.compression 4 4 2 before world after completed)
example : after.entries.map (fun entry => entry.1.request.label) =
    List.replicate 2 (NativeTranscript.utf8 "packed linear independent challenges") := by decide +kernel
private def summary : NativeGoldNttRelationSampling.Result → Nat × Nat × Nat
  | .suspended progress request _ remaining => (progress.entries.length,request.count.val,remaining)
  | _ => (99,99,99)
example : summary (OracleProgram.run (NativeGoldLinearSampling.compress 4 0 2 before) world).run.1 = (0,4,1) := by decide +kernel
end LinearTranscriptExtensionCases

end
