module
import all FormalProof4FHE.HasteBoots.ProgramFirstReadFiber
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ProgramFirstReadFiber.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ProgramFirstReadFiber.transport

/-- info: 'FormalProof4FHE.HasteBoots.ProgramFirstReadFiber.position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ProgramFirstReadFiber.position

/-- info: 'FormalProof4FHE.HasteBoots.ProgramFirstReadFiber.entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ProgramFirstReadFiber.entries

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
  requires ``FormalProof4FHE.HasteBoots.ProgramFirstReadFiber.transport
    [``FormalProof4FHE.HasteBoots.NativeProgramPrefix.take_resume, ``FormalProof4FHE.HasteBoots.NativeProgramPrefix.take_run, ``FormalProof4FHE.HasteBoots.OracleProgram.run_bind, ``FormalProof4FHE.HasteBoots.ReceiptProgramObservation.history, ``FormalProof4FHE.HasteBoots.ProgramFirstStreamRead.First.outputAt, ``FormalProof4FHE.HasteBoots.ProgramFirstStreamRead.First.fresh]
  requires ``FormalProof4FHE.HasteBoots.ProgramFirstReadFiber.entries
    [``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.view]

namespace FirstReadFiberCases
open FormalProof4FHE.HasteBoots
private def world : InputIndexedOracle.World := fun _ => 0
private def input : InputIndexedOracle.Input := [3,4]
private def program : OracleProgram.Program Unit :=
  .hash [7] (fun _ => .read input 99 1 (fun _ => .read input 0 1 (fun _ => .pure ())))
private def first : ProgramFirstStreamRead.First program world input :=
  ⟨1,99,1,(fun _ => .read input 0 1 (fun _ => .pure ())),rfl,rfl,rfl,by decide,rfl⟩
private def other := Function.update world (.inl (input,99)) 1
private theorem same : (OracleProgram.runPrefix first.position program other).run =
    (OracleProgram.runPrefix first.position program world).run :=
  OracleProgram.prefix_update_unobserved first.position program world (.inl (input,99)) 1 (by decide +kernel)
example : (ProgramFirstReadFiber.transport first other same).position = 1 ∧
    (ProgramFirstReadFiber.transport first other same).offset = 99 ∧
    (ProgramFirstReadFiber.transport first other same).count = 1 := ⟨rfl,rfl,rfl⟩
-- The transported cut's output uses the other world's actual newly read byte.
example : (OracleProgram.run program world).run.2[1]? = some (.output input 99 [0]) ∧
    (OracleProgram.run program other).run.2[1]? = some (.output input 99 [1]) := by decide +kernel
example : ProgramSourceReadCut.entries program (ProgramFirstReadFiber.transport first other same).position other =
    ProgramSourceReadCut.entries program first.position world := ProgramFirstReadFiber.entries first other same
end FirstReadFiberCases
