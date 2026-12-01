module
import all FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.phase

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.phase_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.phase_eq

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.values_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.values_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.geometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.geometry

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.complete

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.collector' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.collector

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.first

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.first_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.first_fresh

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.sources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.sources

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.AtFirst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.AtFirst

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.at_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.at_first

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.phase
    [``FormalProof4FHE.HasteBoots.NativePrimeRequest.phase, ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaders.Reader.entry]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.phase_eq
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearReaders.Reader.requested]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.values_length
    [``FormalProof4FHE.HasteBoots.NativePrimeRequest.finished_gold_exact]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.geometry
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedChallengePair.challengePair, ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.values_length]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.complete
    [``FormalProof4FHE.HasteBoots.NativeFieldVector.request_status, ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaders.Reader.checked]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.collector
    [``FormalProof4FHE.HasteBoots.NativeFieldReceipt.finished_origin, ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaders.Reader.observed]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.first
    [``FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs.first, ``FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs.mono, ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.collector, ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.complete, ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.geometry]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.first_fresh
    [``FormalProof4FHE.HasteBoots.CausalStreamExposure.firstRead_fresh, ``FormalProof4FHE.HasteBoots.ProgramFirstStreamRead.First.selected]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.sources
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearSourceReadCut.prime_pending, ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.phase_eq, ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaders.Reader.parent]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.AtFirst
    [``FormalProof4FHE.HasteBoots.ProgramFirstStreamRead.First, ``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.entries, ``FormalProof4FHE.HasteBoots.SourceHistoryOwnerLog.selected, ``FormalProof4FHE.HasteBoots.FreshShakeTail.Fresh]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.at_first
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.first, ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.first_fresh, ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.sources, ``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.resolved, ``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.sourceKeys_eq_native]
