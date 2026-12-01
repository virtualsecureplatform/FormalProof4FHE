module
import all FormalProof4FHE.HasteBoots.IndexedHelperLookupLedger
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.IndexedHelperLookupLedger.Opening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.IndexedHelperLookupLedger.Opening

/-- info: 'FormalProof4FHE.HasteBoots.IndexedHelperLookupLedger.Pcs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.IndexedHelperLookupLedger.Pcs

/-- info: 'FormalProof4FHE.HasteBoots.IndexedHelperLookupLedger.outside_hash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.IndexedHelperLookupLedger.outside_hash

/-- info: 'FormalProof4FHE.HasteBoots.IndexedHelperLookupLedger.include_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.IndexedHelperLookupLedger.include_family

/-- info: 'FormalProof4FHE.HasteBoots.IndexedHelperLookupLedger.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.IndexedHelperLookupLedger.bound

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
  let ledger ← getConstInfo ``FormalProof4FHE.HasteBoots.IndexedHelperLookupLedger.bound
  liftTermElabM do
    forallTelescope ledger.type fun arguments conclusion => do
      for argument in arguments do
        let declaration ← argument.fvarId!.getDecl
        let counts := constantCounts declaration.type
        for forbidden in [``FormalProof4FHE.HasteBoots.PrivateCoinByteWork.expectedWork,
            ``FormalProof4FHE.HasteBoots.SingleOpeningCalibration.Matches,
            ``FormalProof4FHE.HasteBoots.NativeGoldBatchCalibration.Matches] do
          unless counts.getD forbidden 0 = 0 do
            throwError "shared helper ledger must separate event accounting from work/calibration admissions"
      let counts := constantCounts conclusion
      unless counts.getD ``FormalProof4FHE.HasteBoots.PrivateCoinSharedHash.Other 0 = 2 do
        throwError "shared reference event must occur once as a charge and once excluded from residuals"
      unless counts.getD ``FormalProof4FHE.HasteBoots.PrivateCoinSharedHash.Root 0 = 1 do
        throwError "shared root event must be excluded from residuals"
  for (name, required) in
      [(``FormalProof4FHE.HasteBoots.IndexedHelperLookupLedger.outside_hash,
        [``FormalProof4FHE.HasteBoots.PrivateCoinSharedHash.source_bad_iff]),
       (``FormalProof4FHE.HasteBoots.IndexedHelperLookupLedger.bound,
        [``FormalProof4FHE.HasteBoots.IndexedHelperLookupLedger.outside_hash,
         ``FormalProof4FHE.HasteBoots.PrivateCoinSharedHash.lifetime_bound,
         ``FormalProof4FHE.HasteBoots.PrivateCoinAllLookupChallengeProbability.safe_bound])] do
    let .thmInfo info ← getConstInfo name | throwError "shared helper ledger must be a theorem"
    let counts ← proofFieldCounts `FormalProof4FHE.HasteBoots.IndexedHelperLookupLedger info.value
    for dependency in required do
      unless counts.getD dependency 0 = 1 do
        throwError "shared helper ledger must use {dependency} exactly once, found {counts.getD dependency 0}"
  let .defnInfo opening ← getConstInfo ``FormalProof4FHE.HasteBoots.IndexedHelperLookupLedger.Opening
    | throwError "original indexed opening event must be defined"
  let counts := constantCounts opening.value
  for required in [``FormalProof4FHE.HasteBoots.SingleOpeningLifetimeSoundness.Failure,
      ``FormalProof4FHE.HasteBoots.CacheBackedBatchLifetimeSoundness.Failure] do
    unless counts.getD required 0 = 1 do
      throwError "indexed helper ledger must keep actual single and indexed batch lifetime witnesses"
