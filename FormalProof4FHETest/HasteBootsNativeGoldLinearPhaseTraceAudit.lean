module
import all FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseTrace
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseTrace.Located' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseTrace.Located

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseTrace.pending' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseTrace.pending

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseTrace.fromInput' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseTrace.fromInput

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseTrace.bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseTrace.bound

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseTrace.located_pending' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseTrace.located_pending

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseTrace.finished' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseTrace.finished

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseTrace.completed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseTrace.completed

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseTrace.phases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseTrace.phases

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseTrace.reader' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseTrace.reader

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseTrace.Located
    [``FormalProof4FHE.HasteBoots.TranscriptFrame.Valid, ``FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.scan]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseTrace.pending
    [``FormalProof4FHE.HasteBoots.NativePrimeRequest.phase]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseTrace.fromInput
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.from_encoded]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseTrace.bound
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearSourceReadCut.frames, ``FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.scan_binding]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseTrace.located_pending
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseFrames.pending_input]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseTrace.finished
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseFrames.finished, ``FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.completed_scan]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseTrace.completed
    [``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.step_spec, ``FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseTrace.finished]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseTrace.phases
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseTrace.finished, ``FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseTrace.located_pending]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseTrace.reader
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseTrace.phases]
