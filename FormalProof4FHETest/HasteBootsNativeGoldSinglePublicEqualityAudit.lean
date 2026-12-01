module
import all FormalProof4FHE.HasteBoots.NativeGoldSinglePublicEquality
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSinglePublicEquality.contract_factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSinglePublicEquality.contract_factor

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSinglePublicEquality.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSinglePublicEquality.initialized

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSinglePublicEquality.contract_factor
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning.native_fold_value,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor.pointWords_rebuild,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor.mixingWords_rebuild]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSinglePublicEquality.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroReturned.query_valid,
     ``FormalProof4FHE.HasteBoots.NativeGoldSinglePublicEquality.contract_factor]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldSinglePublicEquality.initialized] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedExpressionMeaning.expression,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroProgress.Valid,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.Contract,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.AllDraws,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.Valid,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Trace,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized endpoint assumes an independent metadata, expression, polynomial, progress, tail-guard, authentication or security certificate"

run_cmd do
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldSinglePublicEquality.contract_factor,
      ``FormalProof4FHE.HasteBoots.NativeGoldSinglePublicEquality.initialized] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor.public_factors,
        `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroVerifier.execute] do
      unless counts.getD forbidden 0 = 0 do
        throwError "single public EQ endpoint uses a batch execution endpoint"

namespace NativeGoldSinglePublicEqualityCases
open FormalProof4FHE.HasteBoots
open NativeGoldSingleZeroVerifier
private def shape : NativeGoldPackedShape.Shape := ⟨2,1,1,⟨[(1,⟨[0],by decide⟩)],by decide⟩⟩
private def proof : NativeGoldPackedZeroWire.Instance :=
  ⟨⟨[⟨[0,0],by decide⟩],by decide⟩,⟨[⟨[0,0,0],by decide⟩],by decide⟩⟩
private def parent : NativeTranscript.Transcript := ⟨[],fun _ => 0⟩
private def world : InputIndexedOracle.World
  | .inl (_,offset) => if offset%8 = 0 then 1 else 0
  | .inr _ => 0
private def pair : NativeGoldCoefficientsQuery.Pair := ⟨⟨1,[0]⟩,⟨1,[1]⟩⟩
private def claim : NativeGoldPackedZeroVerifier.Subclaim := ⟨[pair,pair],[0],[1]⟩
private def machine := (execute shape proof 10 (initial parent shape proof) world).1
private theorem finished : machine.inner.control = .finished [claim] := by rfl
example : machine.inner.state.equalities = [[[1]]] := by decide +kernel
example : machine.inner.state.mixing = [1] := by decide +kernel
example : machine.inner.state.tail = [pair] := by decide +kernel
example : machine.inner.state.tail.length+1 = claim.query.length := by decide +kernel
example : ∃ points, machine.inner.state.equalities = [points] ∧ points.length = 1 ∧
    (∀ point ∈ points, point.length = machine.inner.state.tail.length) ∧ machine.inner.state.mixing.length = 1 := by
  obtain ⟨points,pointsAt,count,widths,mixing,_⟩ := NativeGoldSinglePublicEquality.initialized parent shape proof 10 world claim finished
  exact ⟨points,pointsAt,count,widths,mixing⟩
end NativeGoldSinglePublicEqualityCases
