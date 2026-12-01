module
import all FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit
import all FormalProof4FHETest.HasteBootsNativeGoldMonomialPreparationAudit
import all FormalProof4FHETest.HasteBootsNativeGoldMonomialTerminalAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.Work' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.Work

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.items' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.items

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.openings' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.openings

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.afterZero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.afterZero

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.afterNTT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.afterNTT

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.afterPreparation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.afterPreparation

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.program

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.afterZero_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.afterZero_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.afterNTT_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.afterNTT_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.Origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.Origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.afterPreparation_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.afterPreparation_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.program_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.program_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.afterZero_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.afterZero_run

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.program_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.program_observations

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.initialized_ordered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.initialized_ordered

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.initialized

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.initialized_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.initialized_zero

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.initialized_ntt_openings' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.initialized_ntt_openings

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.initialized_equalities' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.initialized_equalities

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.program
    [``FormalProof4FHE.HasteBoots.NativeGoldMonomialPreparation.program,
     ``FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.afterPreparation]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.afterPreparation
    [``FormalProof4FHE.HasteBoots.NativeGoldMonomialPreparation.nttProgram,
     ``FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.afterNTT]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.afterNTT
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.steps,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.initial,
     ``FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.afterZero]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.afterZero
    [``FormalProof4FHE.HasteBoots.NativeGoldMonomialTerminal.prepare,
     ``FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.openings]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.openings
    [``FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.loop,
     ``FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.items]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldMonomialPreparation.initialized,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.loop_trace,
     ``FormalProof4FHE.HasteBoots.NativeGoldMonomialTerminal.prepare_spec]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.initialized_zero
    [``FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroReturned.returned]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.initialized_equalities
    [``FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.initialized]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.initialized_ntt_openings
    [``FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.initialized,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.initialized_two]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.program_observations
    [``FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.afterZero_run]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.initialized_ordered,``FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.initialized,``FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.initialized_zero,``FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.initialized_ntt_openings,``FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.initialized_equalities] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial, `MvPolynomial, `IsPrimitiveRoot,
              `FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldPbsNttLoop.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.Contract,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized monomial endpoint assumes an independent polynomial, geometry, draw, authentication or security certificate"

namespace NativeGoldMonomialProgramCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases
open NativeGoldMonomialPreparationCases
open NativeGoldMonomialProgram
example (batch : NativeGoldBatchPcsProgram.Scheduler Unit) (single : NativeGoldPcsProgram.Scheduler Unit) :
    (match (OracleProgram.run (program ctx batch single ()) world).run.1 with | .nttStopped _ _ => true | _ => false) = true := by rfl
example (batch : NativeGoldBatchPcsProgram.Scheduler Unit) (single : NativeGoldPcsProgram.Scheduler Unit) :
    (OracleProgram.run (program {ctx with coefficients := ⟨[],by decide⟩} batch single ()) world).run.2 = [] := rfl
end NativeGoldMonomialProgramCases

namespace NativeGoldMonomialParentCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases
open NativeGoldMonomialTerminalCases
open NativeGoldMonomialEvaluationCases
open NativeGoldMonomialProgram
private def before : NativeGoldMonomialPreparation.Start :=
  ⟨⟨6,[],root,digest,⟨[],by decide⟩,parent⟩,NativeGoldPbsParameters.publicSources ppTiny liveProof.evaluations,⟨16,2,8⟩,parent⟩
private def context : NativeGoldMonomialPreparation.Context :=
  {NativeGoldMonomialPreparationCases.ctx with tables := rootTables,plan := tinyPlan,evaluations := ppTiny,proof := liveProof}
private def initial := NativeGoldSingleZeroVerifier.initial parent (NativeGoldMonomialWire.productShape ppTiny) liveProof.product
private def machine := {initial with inner := {initial.inner with control := .finished [claim]}}
private def choose : NativeGoldPcsProgram.Scheduler Unit := fun _ _ memory => .pure (none,memory)
example : (match (OracleProgram.run (afterZero context before ⟨parent,(),[]⟩ machine choose) world).run.1 with
    | .verification _ (.stopped progress _ _) => progress.parent.input
    | _ => []) = machine.inner.state.transcript.input := by decide +kernel
end NativeGoldMonomialParentCases
