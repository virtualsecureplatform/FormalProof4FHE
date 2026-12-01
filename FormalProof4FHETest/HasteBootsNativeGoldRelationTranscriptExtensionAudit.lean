module
import all FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldNttFullExtensionAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension.values_fit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension.values_fit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension.preflight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension.preflight

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension.terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension.terminal

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension.openings_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension.openings_trace

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension.program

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension.values_fit
    [``FormalProof4FHE.HasteBoots.CheckedPcsMetadataSize.flatMap_length_le,
     ``FormalProof4FHE.HasteBoots.CheckedPcsMetadataSize.row_length]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension.preflight
    [``FormalProof4FHE.HasteBoots.NativeGoldRelationPreflight.begin_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationPreflight.initialCheck_iff,
     ``FormalProof4FHE.HasteBoots.NativeSharedLookupParent.contexts_length,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.shape_size,
     ``FormalProof4FHE.HasteBoots.NativeTranscriptExtension.absorb]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension.terminal
    [``FormalProof4FHE.HasteBoots.NativeGoldRelationTerminal.terminal_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedTerminal.accepted,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension.values_fit]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension.openings_trace
    [``FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.advance_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPcsCheckedFrames.accepted_extension]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension.program
    [``FormalProof4FHE.HasteBoots.NativeGoldRelationVerification.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension.preflight,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroTranscriptExtension.execute_extension,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension.terminal,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.loop_trace,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension.openings_trace]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension.values_fit,``FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension.preflight,``FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension.terminal,``FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension.openings_trace,``FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension.program] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.Domain, `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.Domain, `FormalProof4FHE.HasteBoots.NativeGoldPcsTranscriptExtension.Domain] do
            unless counts.getD forbidden 0 = 0 do
              throwError "single ZeroCheck/relation framing assumes independent serialized-proof domains"
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension.values_fit,``FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension.preflight,``FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension.terminal,``FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension.openings_trace,``FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension.program] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativePBS.evaluate, `FormalProof4FHE.HasteBoots.NativeKeySwitch.switch, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.of_bytes, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound, `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroVerifier.execute, `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.beginVerify] do
      unless counts.getD forbidden 0 = 0 do
        throwError "single framing uses probability assumptions, batch execution, independent proof domains or obsolete arithmetic"

noncomputable section
namespace RelationTranscriptExtensionCases
open FormalProof4FHE.HasteBoots
open NttFullExtensionCases (parameters tables parent world source opening zeroRow)
open OracleProgram (run)
private def shape : NativeGoldPackedShape.Shape := ⟨4,1,1,⟨[(1,⟨[0],by decide⟩)],by decide⟩⟩
private def proof : NativeGoldPackedZeroWire.Instance :=
  ⟨⟨[zeroRow 2 (by decide)],by decide⟩,⟨List.replicate 3 (zeroRow 3 (by decide)),by decide⟩⟩
private def singleOpening : NativeGoldPcsOpening.Opening :=
  ⟨opening.test,opening.evaluations.val.get ⟨0,by decide +kernel⟩,opening.columns⟩
private def ctx : NativeGoldRelationVerification.Context :=
  ⟨tables,parent,shape,⟨[source],by decide⟩,
    ⟨proof,⟨[zeroRow 1 (by decide)],by decide⟩,⟨[singleOpening],by decide⟩⟩,40,8,8⟩
private def choose : NativeGoldPcsProgram.Scheduler Unit := fun work _ _ =>
  .pure (if positive : 0 < work.jobs.length then some ⟨0,positive⟩ else none,())
private def result := (run (NativeGoldRelationVerification.program ctx choose ()) world).run.1
private def tag : NativeGoldRelationVerification.Outcome Unit → ℕ
  | .verification _ _ _ _ _ (.done _) => 1
  | _ => 0
example : tag result = 1 := by decide +kernel
private structure View where
  prepared : NativeGoldRelationPreflight.Prepared
  machine : NativeGoldSingleZeroVerifier.Machine
  claim : NativeGoldPackedZeroVerifier.Subclaim
  query : NativeGoldPcsWire.Query
  bound : NativeTranscript.Transcript
  progress : NativeGoldRelationOpenings.Progress Unit
private def selected : NativeGoldRelationVerification.Outcome Unit → Option View
  | .verification prepared machine claim query bound (.done progress) => some ⟨prepared,machine,claim,query,bound,progress⟩
  | _ => none
private theorem present : (selected result).isSome = true := by decide +kernel
private def view := (selected result).get present
private theorem selected_spec (outcome : NativeGoldRelationVerification.Outcome Unit) (view : View)
    (computed : selected outcome = some view) : outcome = .verification view.prepared view.machine view.claim view.query view.bound (.done view.progress) := by
  cases outcome with
  | preflight _ => cases computed
  | algebraSuspended _ _ => cases computed
  | algebraRejected _ _ => cases computed
  | terminalRejected _ _ => cases computed
  | queryUnavailable _ _ => cases computed
  | verification prepared machine claim query bound status =>
    cases status with
    | stopped _ _ _ => cases computed
    | done progress => cases Option.some.inj computed; rfl
private theorem computed : (run (NativeGoldRelationVerification.program ctx choose ()) world).run.1 =
    .verification view.prepared view.machine view.claim view.query view.bound (.done view.progress) :=
  selected_spec result view (Option.some_get present).symm
private theorem extension : NativeTranscriptExtension.Extends parent view.progress.parent := by
  apply NativeGoldRelationTranscriptExtension.program ctx choose () world view.prepared view.machine view.claim view.query view.bound view.progress computed
    (by unfold NativeGoldSingleZeroFrameBounds.Small; decide +kernel) (by decide +kernel)
  intro value member
  simp only [ctx,List.mem_singleton] at member
  rw [member]
  decide +kernel
example : NativeTranscriptExtension.Extends parent view.progress.parent := extension
example : NativeTranscriptFraming.Framed view.progress.parent := by
  have framed : NativeTranscriptFraming.Framed parent := by
    rw [NativeTranscriptFraming.framed_iff_decode]
    decide +kernel
  exact NativeTranscriptFraming.of_extension framed extension
example : view.machine.inner.rounds.map (fun entry => entry.packet.round.val) = [0,1,2] ∧ view.progress.receipts.length = 1 := by decide +kernel
end RelationTranscriptExtensionCases

end
