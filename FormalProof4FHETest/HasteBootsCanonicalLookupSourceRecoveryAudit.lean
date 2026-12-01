module
import all FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.observed

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.native

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.producer_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.producer_trace

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.endpoints

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.receipts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.receipts

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.Recovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.Recovery

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.candidate

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.recover

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.recover_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.recover_first

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.grouped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.grouped

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.multiplicityCandidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.multiplicityCandidate

/-- info: 'FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.offsetCandidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.offsetCandidate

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
  for name in [``FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.recover,
      ``FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.recover_first] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        let mut names : List Name := []
        for argument in arguments do
          let declaration ← argument.fvarId!.getDecl
          names := declaration.userName :: names
          let counts := constantCounts declaration.type
          for forbidden in [`FormalProof4FHE.HasteBoots.CallerFramedAllocatedJob.Job,
              `FormalProof4FHE.HasteBoots.SequencedCallerInputs.Inputs,
              `FormalProof4FHE.HasteBoots.HeapReadExecution.Execution,
              `FormalProof4FHE.HasteBoots.ResidentMessageBounds.Buffer] do
            unless counts.getD forbidden 0 = 0 do
              throwError "canonical lookup recovery requires an independent heap/proof realization"
        for required in [`data, `draw, `member, `framing, `parentDomain, `before, `bytes, `valid, `safe] do
          unless names.contains required do
            throwError "canonical lookup recovery lost original provenance {required}"
  let recovered ← getConstInfo ``FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.recover_first
  liftTermElabM do
    forallTelescope recovered.type fun arguments conclusion => do
      for argument in arguments do
        let counts := constantCounts (← argument.fvarId!.getDecl).type
        unless counts.getD ``FormalProof4FHE.HasteBoots.ProgramFirstStreamRead.First 0 = 0 do
          throwError "earliest positive read must be recovered from actual observations"
      let counts := constantCounts conclusion
      for required in [``FormalProof4FHE.HasteBoots.ProgramFirstStreamRead.First,
          ``FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.Recovery] do
        unless counts.getD required 0 > 0 do
          throwError "canonical lookup recovery lost its actual first read or complete source provenance"
  for (name, required) in
      [(``FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.observed,
        [(``FormalProof4FHE.HasteBoots.CanonicalNativeHealingCoverage.allocated_packet,1)]),
       (``FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.native,
        [(``FormalProof4FHE.HasteBoots.AllocatedRegistrySeed.native_execution,1),
         (``FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.observed,1)]),
       (``FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.producer_trace,
        [(``FormalProof4FHE.HasteBoots.LookupBatchCollectorTrace.initialized,1),
         (``FormalProof4FHE.HasteBoots.LookupCollectorTrace.traced_mono,1)]),
       (``FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.endpoints,
        [(``FormalProof4FHE.HasteBoots.LookupProducedEndpoints.draws,1),
         (``FormalProof4FHE.HasteBoots.LookupScalarKernel.source_word,2),
         (``FormalProof4FHE.HasteBoots.LookupCollectorTrace.source_first,2)]),
       (``FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.receipts,
        [(``FormalProof4FHE.HasteBoots.LookupBatchReceiptLogs.initialized,1),
         (``FormalProof4FHE.HasteBoots.LookupReceiptLogs.mono,1)]),
       (``FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.recover,
        [(``FormalProof4FHE.HasteBoots.AllocatedLookupReadStability.allocated_ancestry,1),
         (``FormalProof4FHE.HasteBoots.NativeSeedAncestry.Realized.before_quote,1),
         (``FormalProof4FHE.HasteBoots.AllocatedParentFamily.recover,1)]),
       (``FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.recover_first,
        [(``FormalProof4FHE.HasteBoots.LookupCollectorTrace.source_first,1),
         (``FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.recover,1)]),
       (``FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.grouped,
        [(``FormalProof4FHE.HasteBoots.AllocatedParentData.recover,1)]),
       (``FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.multiplicityCandidate,
        [(``FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.candidate,1),
         (``FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.grouped,1)]),
       (``FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.offsetCandidate,
        [(``FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.multiplicityCandidate,1),
         (``FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery.receipts,1)])] do
    let declaration ← getConstInfo name
    let value ← match declaration with
      | .thmInfo info => pure info.value
      | .defnInfo info => pure info.value
      | _ => throwError "canonical lookup recovery declaration has no inspectable body"
    let counts ← proofFieldCounts `FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery value
    for (dependency, expected) in required do
      unless counts.getD dependency 0 = expected do
        throwError "canonical lookup recovery must use {dependency} {expected} time(s), found {counts.getD dependency 0}"
