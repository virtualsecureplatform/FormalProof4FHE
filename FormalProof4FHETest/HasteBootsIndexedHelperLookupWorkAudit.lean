module
import all FormalProof4FHE.HasteBoots.IndexedHelperLookupWork
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.IndexedHelperLookupWork.rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.IndexedHelperLookupWork.rate

/-- info: 'FormalProof4FHE.HasteBoots.IndexedHelperLookupWork.finiteRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.IndexedHelperLookupWork.finiteRate

/-- info: 'FormalProof4FHE.HasteBoots.IndexedHelperLookupWork.finite_rate_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.IndexedHelperLookupWork.finite_rate_coe

/-- info: 'FormalProof4FHE.HasteBoots.IndexedHelperLookupWork.rate_le_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.IndexedHelperLookupWork.rate_le_128

/-- info: 'FormalProof4FHE.HasteBoots.IndexedHelperLookupWork.helper_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.IndexedHelperLookupWork.helper_bound

/-- info: 'FormalProof4FHE.HasteBoots.IndexedHelperLookupWork.residual_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.IndexedHelperLookupWork.residual_bound

/-- info: 'FormalProof4FHE.HasteBoots.IndexedHelperLookupWork.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.IndexedHelperLookupWork.bound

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
  let .defnInfo rate ← getConstInfo ``FormalProof4FHE.HasteBoots.IndexedHelperLookupWork.rate
    | throwError "joint helper work rate must be explicit"
  let counts := constantCounts rate.value
  for required in [``FormalProof4FHE.HasteBoots.PrivateCoinSharedHash.rate,
      ``FormalProof4FHE.HasteBoots.PrivateCoinAllLookupChallengeProbability.rate,
      ``FormalProof4FHE.HasteBoots.OriginalHelperJointProbability.rate,
      ``FormalProof4FHE.HasteBoots.IndexedSourceJointProbability.rate] do
    unless counts.getD required 0 = 1 do
      throwError "the joint rate must retain each shared charge exactly once"
  for (name, required) in
      [(``FormalProof4FHE.HasteBoots.IndexedHelperLookupWork.helper_bound,
        [``MeasureTheory.measure_iUnion_fintype_le,
         ``FormalProof4FHE.HasteBoots.OriginalHelperJointProbability.original_bound]),
       (``FormalProof4FHE.HasteBoots.IndexedHelperLookupWork.residual_bound,
        [``FormalProof4FHE.HasteBoots.IndexedHelperLookupWork.helper_bound,
         ``FormalProof4FHE.HasteBoots.IndexedSourceJointProbability.safe_bound]),
       (``FormalProof4FHE.HasteBoots.IndexedHelperLookupWork.bound,
        [``FormalProof4FHE.HasteBoots.IndexedHelperLookupLedger.bound,
         ``FormalProof4FHE.HasteBoots.PrivateCoinReferenceProbability.lifetime_le_159,
         ``FormalProof4FHE.HasteBoots.IndexedHelperLookupWork.residual_bound,
         ``FormalProof4FHE.HasteBoots.PrivateCoinSeedOrderProbability.lifetime_le_159])] do
    let .thmInfo info ← getConstInfo name | throwError "indexed helper work must be a theorem"
    let counts ← proofFieldCounts `FormalProof4FHE.HasteBoots.IndexedHelperLookupWork info.value
    for dependency in required do
      unless counts.getD dependency 0 = 1 do
        throwError "indexed helper work must use {dependency} exactly once, found {counts.getD dependency 0}"
    for forbidden in [``FormalProof4FHE.HasteBoots.IndexedSourceJointProbability.root_safe_bound,
        ``FormalProof4FHE.HasteBoots.CanonicalAllLookupJointWorkBound.bound] do
      unless counts.getD forbidden 0 = 0 do
        throwError "helper role composition must not recharge common source/reference/hash terms"
