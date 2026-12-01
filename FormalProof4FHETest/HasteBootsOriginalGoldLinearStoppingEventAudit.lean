module
import all FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingEvent
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingEvent.completedPrefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingEvent.completedPrefix

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingEvent.Witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingEvent.Witness

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingEvent.Witness.mk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingEvent.Witness.mk

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingEvent.Hazard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingEvent.Hazard

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingEvent.input_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingEvent.input_eq

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingEvent.fixed_event' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingEvent.fixed_event

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingEvent.conditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingEvent.conditional

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingEvent.covers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingEvent.covers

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
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingEvent.completedPrefix
    [``FormalProof4FHE.HasteBoots.ReceiptCandidateCompletion.extend]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingEvent.Hazard
    [``FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingEvent.Witness, ``FormalProof4FHE.HasteBoots.ProgramReceiptCoverage.Bad, ``FormalProof4FHE.HasteBoots.ProgramReceiptCollision.Bad]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingEvent.input_eq
    [``FormalProof4FHE.HasteBoots.ReceiptCandidateCompletion.old_packet, ``FormalProof4FHE.HasteBoots.ProgramFirstStreamRead.First.selected]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingEvent.fixed_event
    [``FormalProof4FHE.HasteBoots.OriginalGoldLinearResidualFiber.table_heq, ``FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingEvent.input_eq, ``FormalProof4FHE.HasteBoots.NativeGoldLinearMatchedSlots.binding, ``FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLaw.input_congr, ``FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLaw.actual]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingEvent.conditional
    [``FormalProof4FHE.HasteBoots.NativeShakeProjection.conditional_event_congr, ``FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingEvent.fixed_event, ``FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLaw.conditional]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingEvent.covers
    [``FormalProof4FHE.HasteBoots.OriginalGoldLinearFirstZero.stopped, ``FormalProof4FHE.HasteBoots.OriginalGoldLinearFirstZero.reader]
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingEvent.Witness.mk
  let counts := constants declaration.type
  for dependency in [``FormalProof4FHE.HasteBoots.NativeGoldRadixLayout.Spec,
      ``FormalProof4FHE.HasteBoots.OriginalGoldLinearValues.Common, ``FormalProof4FHE.HasteBoots.NativeGoldLinearPairFiber.Ready,
      ``FormalProof4FHE.HasteBoots.OriginalGoldLinearFirstZero.Stop, ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaders.Reader,
      ``FormalProof4FHE.HasteBoots.ProgramFirstStreamRead.First, ``FormalProof4FHE.HasteBoots.NativeGoldRadixBinding.Config.bits] do
    unless counts.getD dependency 0 > 0 do
      throwError "stopping witness must retain actual original sources, native reader, first position and configured bits"
  liftTermElabM do
    forallTelescope declaration.type fun arguments _ => do
      unless arguments.size == 22 do
        throwError "stopping witness must retain its ten parameters and twelve original fields"
