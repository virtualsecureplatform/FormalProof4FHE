module
import all FormalProof4FHE.HasteBoots.NativeGoldMonomialTerminal
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit
import all FormalProof4FHETest.HasteBootsNativeGoldMonomialWireAudit
import all FormalProof4FHETest.HasteBootsNativeGoldAccumulatorWireAudit
import all FormalProof4FHETest.HasteBootsNativeGoldMonomialEvaluationAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialTerminal.Prepared' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialTerminal.Prepared

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialTerminal.factors' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialTerminal.factors

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialTerminal.prepare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialTerminal.prepare

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialTerminal.prepare_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialTerminal.prepare_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldMonomialTerminal.lane_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldMonomialTerminal.lane_checked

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldMonomialTerminal.prepare
    [``FormalProof4FHE.HasteBoots.NativeGoldMonomialEvaluation.evaluate,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedTerminal.check,
     ``FormalProof4FHE.HasteBoots.NativeGoldPcsWire.fromPairs]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldMonomialTerminal.lane_checked
    [``FormalProof4FHE.HasteBoots.NativeGoldMonomialTerminal.prepare_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedTerminal.lane_checked]

namespace NativeGoldMonomialTerminalCases
open FormalProof4FHE.HasteBoots
open NativeGoldMonomialCases
open NativeGoldAccumulatorCases
open NativeGoldMonomialEvaluationCases
open NativeGoldMonomialTerminal
private def ppTiny := {NativeGoldPbsEntryCases.pp 10 with numVariables := 6,width := 2}
private def proofTiny := {NativeGoldMonomialCases.proof with values := ⟨[⟨[0,0],by decide⟩,⟨[0,0],by decide⟩],by decide⟩}
private def claim : NativeGoldPackedZeroVerifier.Subclaim := ⟨query,[0,0],[1,1]⟩
example : (prepare rootTables tinyPlan ppTiny proofTiny claim).isSome = true := by decide +kernel
example : (prepare rootTables tinyPlan ppTiny proofTiny {claim with expected := [1,0]}).isNone = true := by decide +kernel
example : (prepare rootTables tinyPlan ppTiny {proofTiny with values := ⟨[⟨[0,0],by decide⟩,⟨[1,0],by decide⟩],by decide⟩} claim).isNone = true := by decide +kernel
example : (prepare rootTables tinyPlan ppTiny proofTiny claim).map (fun work => work.query.models) = some query := by decide +kernel
private def referenceValue : NativeLookupRequestWire.Row :=
  ⟨(NativeGoldPackedFold.evaluate reference query).getD [],by decide +kernel⟩
private def liveProof := {proofTiny with values := ⟨[⟨[1,1],by decide⟩,referenceValue],by decide⟩}
example : (prepare rootTables tinyPlan ppTiny liveProof claim).isSome = true := by decide +kernel
example : (prepare rootTables {tinyPlan with rotations := [0,0,0]} ppTiny liveProof claim).isNone = true := by decide +kernel
end NativeGoldMonomialTerminalCases
