module
import all FormalProof4FHE.HasteBoots.NativeGoldLinearProgramLineage
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearProgramLineage.Facts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearProgramLineage.Facts

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearProgramLineage.within' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearProgramLineage.within

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearProgramLineage.radix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearProgramLineage.radix

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearProgramLineage.Unnamed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearProgramLineage.Unnamed

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearProgramLineage.covers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearProgramLineage.covers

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearProgramLineage.Facts
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearReaders.Reader, ``FormalProof4FHE.HasteBoots.FieldConsumedReplay.Traced, ``FormalProof4FHE.HasteBoots.ProgramReceiptCoverage.Bad, ``FormalProof4FHE.HasteBoots.ReceiptPayloadView.payloads]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearProgramLineage.within
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.program_origin, ``FormalProof4FHE.HasteBoots.NativeGoldLinearSampling.compress_trace, ``FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseLineage.quoted, ``FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseLineage.traced, ``FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseLineage.receipt_output, ``FormalProof4FHE.HasteBoots.QuotedReceiptFirstRead.named]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearProgramLineage.radix
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.program_origin, ``FormalProof4FHE.HasteBoots.NativeGoldLinearProgramLineage.within]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearProgramLineage.Unnamed
    [``FormalProof4FHE.HasteBoots.ProgramFirstStreamRead.First, ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaders.Reader, ``FormalProof4FHE.HasteBoots.ReceiptPayloadView.payloads]
