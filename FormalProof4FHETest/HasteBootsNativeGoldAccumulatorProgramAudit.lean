module
import all FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit
import all FormalProof4FHETest.HasteBootsNativeGoldAccumulatorWireAudit
import all FormalProof4FHETest.HasteBootsNativeGoldAccumulatorChecksAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.Context' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.Context

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.Queries' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.Queries

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.Prepared' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.Prepared

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.queryProgram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.queryProgram

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.proofCounts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.proofCounts

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.calls' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.calls

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.openings' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.openings

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.afterBase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.afterBase

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.program

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.after_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.after_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.Origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.Origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.program_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.program_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.packed_counts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.packed_counts

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.proofCounts_widths' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.proofCounts_widths

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.Facts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.Facts

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.initialized

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.initialized_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.initialized_count

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.program_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.program_log

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.initialized_observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.initialized_observed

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.program
    [``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorWire.binding,
     ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.queryProgram,
     ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.afterBase]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.afterBase
    [``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.families,
     ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorQueries.packed,
     ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.proofCounts,
     ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorChecks.prepare,
     ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorChecks.check,
     ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.openings]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.openings
    [``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorOpenings.loop,
     ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.calls]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorSampling.compress_trace,
     ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorChecks.check_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorChecks.prepare_width,
     ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorOpenings.loop_trace]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.initialized_observed
    [``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.program_log,
     ``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorOpenings.loop_trace]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.initialized,``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.initialized_count,``FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.initialized_observed] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial, `MvPolynomial, `IsPrimitiveRoot,
              `FormalProof4FHE.HasteBoots.NativeGoldAccumulatorProgram.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldAccumulatorChecks.LaneFacts,
              `FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.Contract,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized accumulator endpoint assumes an independent polynomial, geometry, draw, authentication or security certificate"

namespace NativeGoldAccumulatorProgramCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases
open NativeGoldAccumulatorCases
open NativeGoldAccumulatorProgram
private def choose : NativeGoldBatchPcsProgram.Scheduler Unit := fun _ _ memory => .pure (none,memory)
private def ctx : NativeGoldAccumulatorProgram.Context :=
  ⟨⟨fun _ => false,fun _ => false,fun _ => none⟩,parent,tiny,initial,initial,sources,proof,0,0⟩
private def phase : Outcome Unit → Nat
  | .sampling _ _ => 1
  | .countsRejected _ => 2
  | .verification _ _ => 3
  | _ => 0
example : phase (OracleProgram.run (program ctx choose ()) world).run.1 = 1 := by decide +kernel
example : (OracleProgram.run (program ctx choose ()) world).run.2.length = 8 := by decide +kernel
example : phase (OracleProgram.run (program {ctx with fieldFuel := 2} choose ()) world).run.1 = 2 := by decide +kernel
private def callSummary : Option (List (Nat × Nat × Nat)) :=
  (NativeGoldAccumulatorQueries.families tiny 2 base).bind (fun raw =>
    (NativeGoldAccumulatorQueries.packed raw).bind (fun packed =>
      NativeGoldAccumulatorCheckCases.values.map (fun values =>
        let proof : NativeGoldAccumulatorWire.Proof := ⟨values,⟨List.replicate 7 ⟨⟨[],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩⟩,by change 7 < 2^64; decide⟩⟩
        let queries : Queries := ⟨⟨first,⟨[],by decide⟩,parent⟩,⟨parent,[]⟩,raw,packed⟩
        (calls {ctx with proof := proof} queries).map (fun call => (call.index,call.query.val.length,call.value.val.length)))))
example : callSummary = some [(0,5,5),(1,1,1),(2,3,3),(3,2,2),(4,1,1),(5,1,1),(6,1,1)] := by decide +kernel
end NativeGoldAccumulatorProgramCases
