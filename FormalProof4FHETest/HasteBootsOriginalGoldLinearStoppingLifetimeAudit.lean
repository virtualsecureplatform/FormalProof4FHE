module
import all FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLifetime
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLifetime.risk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLifetime.risk

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLifetime.totalCharge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLifetime.totalCharge

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLifetime.conditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLifetime.conditional

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLifetime.averaged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLifetime.averaged

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLifetime.lifetime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLifetime.lifetime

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
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLifetime.risk
    [``FormalProof4FHE.HasteBoots.CausalStreamExposure.firstRead, ``FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLaw.rate]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLifetime.totalCharge
    [``FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLifetime.risk, ``FormalProof4FHE.HasteBoots.OracleProgram.runPrefix]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLifetime.conditional
    [``FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingEvent.conditional, ``FormalProof4FHE.HasteBoots.NativeShakeProjection.conditional_event_congr, ``FormalProof4FHE.HasteBoots.ReceiptCandidateCompletion.old_packet, ``FormalProof4FHE.HasteBoots.ProgramFirstStreamRead.First.selected]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLifetime.averaged
    [``FormalProof4FHE.HasteBoots.OracleHistoryOuterBound.average, ``FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLifetime.conditional]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLifetime.lifetime
    [``FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLifetime.averaged, ``FormalProof4FHE.HasteBoots.OracleExecutionLaw.score_measurable]

namespace StoppingLedgerCases
open FormalProof4FHE.HasteBoots
private def input : InputIndexedOracle.Input := [41]
private def left : NativeTranscript.FieldPhase := ⟨⟨input,fun _ => 0⟩,[1],[]⟩
private def right : NativeTranscript.FieldPhase := ⟨⟨input,fun _ => 255⟩,[2],[]⟩
private def cursor : NativeTranscript.FieldPhase := {left with consumed := [0]}
private def cursorAlias : NativeTranscript.FieldPhase := {right with consumed := [255]}
private def world : InputIndexedOracle.World := fun coordinate =>
  if coordinate = .inl (input,0) then 3 else if coordinate = .inl (input,1) then 2 else 0
private def values (field : NativeTranscript.FieldPhase) :=
  (NativeFieldVectorLaw.values NativeFields.goldilocksModulus 2 2 field world).map (fun vector => ((vector 0).val,(vector 1).val))
example : values left = some (515,0) := by decide +kernel
-- Profile and label changes preserve values; equality of whole phases is not assumed.
example : values right = some (515,0) ∧ left.label ≠ right.label ∧ left.pending.profile 0 ≠ right.pending.profile 0 := by decide +kernel
-- Raw consumed aliases of equal length agree; a changed cursor changes the draw.
example : (values left,values cursor,values cursorAlias) = (some (515,0),some (2,0),some (2,0)) := by decide +kernel
example : (NativeFieldVectorLaw.values NativeFields.goldilocksModulus 0 1 left world).isSome = false ∧
    (NativeFieldVectorLaw.values NativeFields.goldilocksModulus 0 0 left world).isSome = true := by decide +kernel
example : (NativeFieldVectorLaw.values NativeFields.goldilocksModulus 2 1 left (fun _ => 255)).isSome = false := by decide +kernel
private def program : OracleProgram.Program Unit := .start input (.read input 99 0 (fun _ => .read input 99 1 (fun _ => .read input 0 1 (fun _ => .pure ()))))
private theorem selected (position : ℕ) :
    CausalStreamExposure.firstRead OracleProgramMachine.step (OracleProgram.runPrefix position program world).run =
      if position = 2 then some input else none := by
  cases position with
  | zero => rfl
  | succ position =>
    cases position with
    | zero => rfl
    | succ position =>
      cases position with
      | zero => decide +kernel
      | succ position =>
        cases position with
        | zero => decide +kernel
        | succ position =>
          rw [ite_eq_right (by omega : position+1+1+1+1 ≠ 2)]
          cases position <;> rfl
example (bundle : ClassicalGoldRoleBundle.Bundle) :
    OriginalGoldLinearStoppingLifetime.risk bundle .coefficients (OracleProgram.runPrefix 0 program world).run = 0 := by
  rw [OriginalGoldLinearStoppingLifetime.risk,selected]
  rfl
example (bundle : ClassicalGoldRoleBundle.Bundle) :
    OriginalGoldLinearStoppingLifetime.risk bundle .coefficients (OracleProgram.runPrefix 1 program world).run = 0 := by
  rw [OriginalGoldLinearStoppingLifetime.risk,selected]
  rfl
-- The first positive far-offset read receives the rate once.
example (bundle : ClassicalGoldRoleBundle.Bundle) :
    OriginalGoldLinearStoppingLifetime.risk bundle .coefficients (OracleProgram.runPrefix 2 program world).run =
      OriginalGoldLinearStoppingLaw.rate bundle .coefficients := by
  rw [OriginalGoldLinearStoppingLifetime.risk,selected]
  rfl
-- A later read of the same input, even at offset zero, is ineligible.
example (bundle : ClassicalGoldRoleBundle.Bundle) :
    OriginalGoldLinearStoppingLifetime.risk bundle .coefficients (OracleProgram.runPrefix 3 program world).run = 0 := by
  rw [OriginalGoldLinearStoppingLifetime.risk,selected]
  rfl
example (bundle : ClassicalGoldRoleBundle.Bundle) :
    OriginalGoldLinearStoppingLifetime.risk bundle .coefficients (OracleProgram.runPrefix 4 program world).run = 0 := by
  rw [OriginalGoldLinearStoppingLifetime.risk,selected]
  rfl
end StoppingLedgerCases
