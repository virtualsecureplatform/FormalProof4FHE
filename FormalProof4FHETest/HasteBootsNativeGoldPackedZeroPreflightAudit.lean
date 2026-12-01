module
import all FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.reductionFits' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.reductionFits

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.reducedShape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.reducedShape

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.reduced_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.reduced_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.metadata' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.metadata

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.metadata_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.metadata_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.collect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.collect

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.collect_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.collect_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.instanceCheck' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.instanceCheck

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.checkInstances' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.checkInstances

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.checkInstances_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.checkInstances_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.beginVerify' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.beginVerify

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.beginVerify_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.beginVerify_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.initialized_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.initialized_at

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
  | _ => throwError "packed native declaration has no inspectable body"

private def requires (name : Name) (dependencies : List Name) : CommandElabM Unit := do
  let mut counts := constants (← body name)
  let mut pending := counts.toList.map Prod.fst
  let mut visited : List Name := []
  while !pending.isEmpty do
    let some helper := pending.head? | break
    pending := pending.tail!
    if name.isPrefixOf helper && helper != name && !visited.contains helper then
      visited := helper :: visited
      let added := constants (← body helper)
      for (dependency, count) in added.toList do
        counts := counts.insert dependency (counts.getD dependency 0 + count)
        pending := dependency :: pending
  for dependency in dependencies do
    unless counts.getD dependency 0 > 0 do
      throwError "{name} must derive its result through {dependency}"

run_cmd do
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.reducedShape
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Shape.numFactors,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Shape.terms,
     ``List.attach,
     ``List.map,
     ``HAppend.hAppend]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.metadata
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedShape.validate,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.reducedShape]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.collect
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.metadata,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Shape.numVariables,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Shape.width]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.instanceCheck
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedChecks.checkFirst,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroWire.Instance.rest,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.Info.tailDegree]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.beginVerify
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.collect,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.checkInstances,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroWire.bindStatement]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.initialized_at
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.beginVerify_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.collect_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.checkInstances_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.metadata_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.reduced_spec]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.beginVerify, ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.initialized_at] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial,`FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target,
              `FormalProof4FHE.HasteBoots.NativeGoldBatchCalibration.Matches] do
            unless counts.getD forbidden 0 = 0 do
              throwError "packed native boundary assumes an independent polynomial or security certificate"

namespace NativeGoldPackedZeroPreflightCases
open FormalProof4FHE.HasteBoots
open NativeGoldPackedZeroPreflight
open NativeGoldPackedZeroWire (Row Instance Statement Proof)
private def original : NativeGoldPackedShape.Shape := ⟨2,4,2,⟨[(1,⟨[0,1],by decide⟩)],by decide⟩⟩
private def firstRow : Row := ⟨List.replicate 15 0,by decide⟩
private def tailRow : Row := ⟨List.replicate 22 0,by decide⟩
private def certificate : Instance := ⟨⟨List.replicate 4 firstRow,by decide⟩,⟨[tailRow],by decide⟩⟩
private def statement : Statement := ⟨[original],by decide⟩
private def proof : Proof := ⟨[certificate],by decide⟩
private def transcript : NativeTranscript.Transcript := ⟨[],fun _ => 0⟩
private def accepted (statement : Statement) (proof : Proof) : Bool :=
  match beginVerify transcript statement proof with
  | .ok _ => true
  | .error _ => false
example : (metadata original).map Info.degree = some 14 := by decide +kernel
example : (metadata original).map Info.tailDegree = some 21 := by decide +kernel
example : (metadata original).map (fun info => info.reduced.numFactors.val) = some 3 := by decide +kernel
example : accepted statement proof = true := by decide +kernel
example : accepted statement ⟨[],by decide⟩ = false := by decide +kernel
example : accepted statement ⟨[certificate,certificate],by decide⟩ = false := by decide +kernel
example : accepted ⟨[],by decide⟩ ⟨[],by decide⟩ = false := by decide +kernel
example : accepted ⟨[original,{original with width := 2}],by decide⟩ ⟨[certificate,certificate],by decide⟩ = false := by decide +kernel
example : accepted statement ⟨[{certificate with rest := ⟨[],by decide⟩}],by decide⟩ = false := by decide +kernel
example : accepted statement ⟨[{certificate with rest := ⟨[firstRow],by decide⟩}],by decide⟩ = false := by decide +kernel
end NativeGoldPackedZeroPreflightCases
