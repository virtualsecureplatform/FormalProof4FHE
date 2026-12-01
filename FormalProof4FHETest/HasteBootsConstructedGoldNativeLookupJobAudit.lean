module
import all FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupJob
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupJob.helpers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupJob.helpers

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupJob.data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupJob.data

open Lean Elab Command Meta

private partial def constantCounts (expression : Expr) (counts : Std.HashMap Name Nat := {}) : Std.HashMap Name Nat :=
  match expression with
  | .const name _ => counts.insert name (counts.getD name 0 + 1)
  | .app fn arg => constantCounts arg (constantCounts fn counts)
  | .lam _ type body _ | .forallE _ type body _ => constantCounts body (constantCounts type counts)
  | .letE _ type value body _ => constantCounts body (constantCounts value (constantCounts type counts))
  | .mdata _ body | .proj _ _ body => constantCounts body counts
  | _ => counts

/-- Include Lean's generated proof fields when inspecting the public constructor. -/
private def proofFieldCounts (scope : Name) (expression : Expr) : CommandElabM (Std.HashMap Name Nat) := do
  let mut counts := constantCounts expression
  let mut pending := counts.toList.map Prod.fst
  let mut visited : List Name := []
  while !pending.isEmpty do
    let some name := pending.head? | break
    pending := pending.tail!
    if scope.isPrefixOf name && name.toString.contains "._proof_" && !visited.contains name then
      visited := name :: visited
      let declaration ← getConstInfo name
      let value ← match declaration with
        | .thmInfo info => pure info.value
        | .defnInfo info => pure info.value
        | _ => throwError "generated proof field has no inspectable body"
      let added := constantCounts value
      for (dependency, count) in added.toList do
        counts := counts.insert dependency (counts.getD dependency 0 + count)
        pending := dependency :: pending
  return counts

run_cmd do
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupJob.data
  liftTermElabM do
    forallTelescope declaration.type fun arguments conclusion => do
      let mut names : List Name := []
      for argument in arguments do
        let localDeclaration ← argument.fvarId!.getDecl
        names := localDeclaration.userName :: names
        let counts := constantCounts localDeclaration.type
        for forbidden in [``FormalProof4FHE.HasteBoots.CanonicalAllocatedJob.Job,
            ``FormalProof4FHE.HasteBoots.AllocatedFamilyFunctions.Allocation,
            ``FormalProof4FHE.HasteBoots.AllocatedLookupTables.Geometry,
            ``FormalProof4FHE.HasteBoots.NativeGoldBatchSourceRisk.Framed,
            ``FormalProof4FHE.HasteBoots.SingleOpeningAvailability.Framed,
            ``FormalProof4FHE.HasteBoots.SingleOpeningCalibration.Matches,
            ``FormalProof4FHE.HasteBoots.NativeGoldBatchCalibration.Matches] do
          unless counts.getD forbidden 0 = 0 do
            throwError "constructed native job assumes a geometry, calibration or future receipt certificate"
      for required in [`bundle, `stage, `roots, `template, `executed, `program, `observed, `index, `job] do
        unless names.contains required do
          throwError "constructed native job lost {required}"
      let counts := constantCounts conclusion
      unless counts.getD ``FormalProof4FHE.HasteBoots.CanonicalAllocatedJob.Job 0 = 1 do
        throwError "constructed native data must supply the real complete canonical job"
  let some value := declaration.value? | throwError "constructed native job has no body"
  let counts ← proofFieldCounts `FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupJob value
  for required in [``FormalProof4FHE.HasteBoots.CollectedBatchFramingRecovery.receipts_framed,
      ``FormalProof4FHE.HasteBoots.HelperReceiptFramingRecovery.receipts_framed,
      ``FormalProof4FHE.HasteBoots.OpeningReceiptProofSource.source_response_fits,
      ``FormalProof4FHE.HasteBoots.OpeningReceiptProofSource.helper_response_fits,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation.geometry,
      ``FormalProof4FHE.HasteBoots.CanonicalAllocatedJob.Job.mk] do
    unless counts.getD required 0 = 1 do
      throwError "constructed native job must derive and retain {required}; got {counts.getD required 0}"
