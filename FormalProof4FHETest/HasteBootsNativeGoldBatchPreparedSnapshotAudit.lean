module
import all FormalProof4FHE.HasteBoots.NativeGoldBatchPreparedSnapshot
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsRecoveredChallengeSmoke
import all FormalProof4FHETest.HasteBootsBatchMeaningSmoke

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldBatchPreparedSnapshot.framed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldBatchPreparedSnapshot.framed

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldBatchPreparedSnapshot.framed
    [``FormalProof4FHE.HasteBoots.NativeGoldBatchReadExposure.prepared_exposure,
     ``FormalProof4FHE.HasteBoots.NativeGoldBatchFamilyExposure.history_snapshot,
     ``FormalProof4FHE.HasteBoots.NativeGoldBatchPcsProgram.prepared_binding,
     ``FormalProof4FHE.HasteBoots.SourceHistoryOwnerLog.of_snapshot,
     ``FormalProof4FHE.HasteBoots.InputIndexedOracle.bytes_length]

namespace NativeGoldBatchPreparedSnapshotCases
open FormalProof4FHE.HasteBoots
open HasteBootsBatchOrderedSmoke (ctx world work prepared)
open HasteBootsBatchMeaningSmoke (root)
open HasteBootsRecoveredChallengeSmoke (parent parentValid batchFits)
open HasteBootsFieldInputSmoke (parentFrames)
-- Actual native preparation records the same log at both extreme supported heights.
example : ∃ (context : NativeRootMessage.Digest) (sourceLog : NativeRootFamilySourceSelection.Log),
    (∀ height : NativeMerkleShapeFamily.Height,
      ⟨(context,height),⟨ctx.root,sourceLog⟩⟩ ∈
        (NativeGoldBatchFamilyAvailability.reconstructed root (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.2).checkpoints.checkpoints) ∧
    SourceHistoryOwnerLog.selected (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.2 context ctx.root = sourceLog := by
  obtain ⟨context,sourceLog,_,snapshots,selected⟩ := NativeGoldBatchPreparedSnapshot.framed root ctx world work prepared
    ⟨parentFrames,parent,parentValid,batchFits⟩ _ (List.Sublist.refl _)
  exact ⟨context,sourceLog,snapshots,selected⟩
-- Insufficient actual random-test fuel supplies no Prepared snapshot witness.
example : (HasteBootsBatchMeaningSmoke.prepared?
    (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram {HasteBootsBatchMeaningSmoke.ctx with fieldFuel := 17})
      HasteBootsBatchMeaningSmoke.world).run.1).isNone = true := by decide +kernel
end NativeGoldBatchPreparedSnapshotCases
