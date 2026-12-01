module
import all FormalProof4FHE.HasteBoots.NativeGoldNttFullExtension
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsBatchPcsSmoke

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttFullExtension.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttFullExtension.program

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttFullExtension.trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttFullExtension.trace

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttFullExtension.loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttFullExtension.loop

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldNttFullExtension.program
    [``FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.prepared,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttCheckedFrames.program_extension]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldNttFullExtension.trace
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsNttLoop.advance_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttFullExtension.program]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldNttFullExtension.loop
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsNttLoop.loop_trace,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttFullExtension.trace]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldNttFullExtension.program,``FormalProof4FHE.HasteBoots.NativeGoldNttFullExtension.trace,``FormalProof4FHE.HasteBoots.NativeGoldNttFullExtension.loop] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.NativeGoldBatchTranscriptExtension.Domain, `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.Domain, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.Domain] do
            unless counts.getD forbidden 0 = 0 do
              throwError "full NTT framing assumes an independent serialized-proof domain"
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldNttFullExtension.program,``FormalProof4FHE.HasteBoots.NativeGoldNttFullExtension.trace,``FormalProof4FHE.HasteBoots.NativeGoldNttFullExtension.loop] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativePBS.evaluate, `FormalProof4FHE.HasteBoots.NativeKeySwitch.switch, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.of_bytes, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound] do
      unless counts.getD forbidden 0 = 0 do
        throwError "full NTT framing uses obsolete arithmetic, serialized-proof domains or probability assumptions"

noncomputable section
namespace NttFullExtensionCases
open FormalProof4FHE.HasteBoots
open OracleProgram (run)
private def parameters := {HasteBootsSourceGroupsSmoke.batchParameters with numVariables := 4,leftVariables := 3}
private def shape : NativeGoldNttRelationWire.Shape := ⟨16,1,1⟩
private def world : InputIndexedOracle.World := fun _ => 0
private def parent := NativePcsClaimSmoke.parent
private def tables : NativeGoldBlockCode.Tables :=
  ⟨fun _ => true,fun _ => true,fun log => if log = 4 then some 1 else NativePcsClaimSmoke.blockTables.load log⟩
private def source : NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored := ⟨parameters,fun _ => 0⟩
private def geometry := (NativeBrakedownParameters.build NativeGoldBlockCode.description parameters).get (by decide +kernel)
private def zeroRow (n : ℕ) (fits : n < 2^64) : NativeLookupRequestWire.Row := ⟨List.replicate n 0,by simpa using fits⟩
private def opening : NativeGoldBatchOpening.Opening :=
  ⟨zeroRow geometry.responseWords (by decide +kernel),
   ⟨[zeroRow geometry.responseWords (by decide +kernel)],by decide⟩,
   ⟨[⟨zeroRow geometry.columnWords (by decide +kernel),⟨List.replicate (geometry.height+1) (fun _ => 0),by decide +kernel⟩⟩],by decide⟩⟩
private def proof : NativeGoldNttRelationWire.Proof :=
  ⟨⟨[zeroRow 16 (by decide)],by decide⟩,⟨[zeroRow 16 (by decide)],by decide⟩,opening,opening⟩
private def ctx : NativeGoldNttRelationProgram.Context := ⟨tables,parent,shape,source,source,proof,8,8⟩
private def result := (run (NativeGoldNttRelationProgram.program ctx (HasteBootsBatchPcsSmoke.choose false) ()) world).run.1
private def selected : NativeGoldNttRelationProgram.Outcome Unit →
    Option (NativeGoldNttRelationSampling.Prepared × NativeGoldNttRelationOpenings.Progress Unit)
  | .verification work (.done progress) => some (work,progress)
  | _ => none
private theorem present : (selected result).isSome = true := by decide +kernel
private def completed := (selected result).get present
private theorem selected_spec (outcome : NativeGoldNttRelationProgram.Outcome Unit)
    (pair : NativeGoldNttRelationSampling.Prepared × NativeGoldNttRelationOpenings.Progress Unit)
    (computed : selected outcome = some pair) : outcome = .verification pair.1 (.done pair.2) := by
  cases outcome with
  | sampling _ => cases computed
  | verification work state =>
    cases state with
    | stopped _ _ _ => cases computed
    | done original => cases Option.some.inj computed; rfl
private theorem computed : (run (NativeGoldNttRelationProgram.program ctx (HasteBootsBatchPcsSmoke.choose false) ()) world).run.1 =
    .verification completed.1 (.done completed.2) := selected_spec result completed (Option.some_get present).symm
private theorem extended : NativeTranscriptExtension.Extends parent completed.2.parent :=
  NativeGoldNttFullExtension.program ctx (HasteBootsBatchPcsSmoke.choose false) () world completed.1 completed.2 computed
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
example : completed.1.compression.entries.length = 4 ∧ completed.2.receipts.length = 2 := by decide +kernel
example : NativeTranscriptExtension.Extends parent completed.1.compression.parent := by
  have original := NativeGoldNttRelationProgram.program_origin ctx (HasteBootsBatchPcsSmoke.choose false) () world completed.1 (.done completed.2) computed
  exact NativeGoldNttTranscriptExtension.prepared tables parent shape source source proof 8 world completed.1 original.sampled
    (by decide +kernel) (by decide +kernel)
example : NativeTranscriptExtension.Extends parent completed.2.parent := extended
example : NativeTranscriptFraming.Framed completed.2.parent := by
  have original : NativeTranscriptFraming.Framed parent := by
    rw [NativeTranscriptFraming.framed_iff_decode]
    decide +kernel
  exact NativeTranscriptFraming.of_extension original extended
private def items : List NativeGoldPbsNttLoop.Item := [((source,source),proof),((source,source),proof)]
private def before : NativeGoldPbsNttLoop.Progress Unit := ⟨parent,(),[]⟩
private def loopResult := (run (NativeGoldPbsNttLoop.loop tables shape 8 (HasteBootsBatchPcsSmoke.choose false) 8 0 items before) world).run.1
private def selectLoop : NativeGoldPbsNttLoop.Result Unit → Option (NativeGoldPbsNttLoop.Progress Unit)
  | .done progress => some progress
  | _ => none
private theorem loopPresent : (selectLoop loopResult).isSome = true := by decide +kernel
private def progress := (selectLoop loopResult).get loopPresent
private theorem selectLoop_spec (outcome : NativeGoldPbsNttLoop.Result Unit) (progress : NativeGoldPbsNttLoop.Progress Unit)
    (computed : selectLoop outcome = some progress) : outcome = .done progress := by
  cases outcome with
  | stopped _ _ _ => cases computed
  | done original => cases Option.some.inj computed; rfl
private theorem loopComputed : loopResult = .done progress := selectLoop_spec loopResult progress (Option.some_get loopPresent).symm
example : progress.receipts.map (fun receipt => receipt.call.index) = [0,1] ∧
    progress.receipts.map (fun receipt => receipt.completion.receipts.length) = [2,2] := by decide +kernel
example : NativeTranscriptExtension.Extends before.parent progress.parent := by
  apply NativeGoldNttFullExtension.loop tables shape 8 (HasteBootsBatchPcsSmoke.choose false) 8 0 items before world progress loopComputed
    (by decide +kernel) (by decide +kernel)
  intro item member
  simp only [items,List.mem_cons,List.not_mem_nil,or_false,or_self] at member
  rw [member]
  decide +kernel
end NttFullExtensionCases

end
