module
import all FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProductFrames
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldKeySwitchWireAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProductFrames.shape_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProductFrames.shape_small

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProductFrames.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProductFrames.program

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProductFrames.shape_small
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire.productShape_count,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.mapM_related,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.of_bounds]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProductFrames.program
    [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBindingFrames.checked_counts,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBindingFrames.binding,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchTables.input_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputFrames.program,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.links_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.construct_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttFullExtension.trace_parents,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchPrefix.productContext_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProductFrames.shape_small,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsParameters.public_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.vector_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension.program]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProductFrames.shape_small,``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProductFrames.program] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.Domain, `FormalProof4FHE.HasteBoots.NativeLookupBodyFraming.Domain, `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.Domain, `FormalProof4FHE.HasteBoots.NativeGoldPcsTranscriptExtension.Domain, `FormalProof4FHE.HasteBoots.NativeGoldBatchTranscriptExtension.Domain] do
            unless counts.getD forbidden 0 = 0 do
              throwError "key-switch framing assumes an independent serialized-proof domain"
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProductFrames.shape_small,``FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProductFrames.program] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativePBS.evaluate, `FormalProof4FHE.HasteBoots.NativeKeySwitch.switch, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.of_bytes, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound] do
      unless counts.getD forbidden 0 = 0 do
        throwError "key-switch framing uses probability assumptions, independent proof domains or obsolete arithmetic"

noncomputable section
namespace KeySwitchProductFramesCases
open FormalProof4FHE.HasteBoots
open NativeGoldKeySwitchCases (input parameters)
private theorem some_getD {A : Type} (value : Option A) (fallback : A) (present : value.isSome = true) :
    value = some (value.getD fallback) := by
  cases value with
  | none => contradiction
  | some item => rfl
private def fallback : NativeGoldPackedShape.Shape := ⟨0,0,0,⟨[],by decide⟩⟩
private def shape := (NativeGoldKeySwitchWire.productShape input 13).getD fallback
private theorem shapeAt : NativeGoldKeySwitchWire.productShape input 13 = some shape :=
  some_getD (NativeGoldKeySwitchWire.productShape input 13) fallback (by decide +kernel)
example : NativeGoldSingleZeroFrameBounds.Small shape ∧ shape.numFactors.val ≤ 129 :=
  NativeGoldKeySwitchProductFrames.shape_small input 13 shape shapeAt (by decide +kernel) (by decide +kernel)
example : shape.numFactors.val = 27 ∧ shape.terms.val.map (fun term => term.2.val.length) = List.replicate 13 2++[1] := by decide +kernel
private def maximum := (NativeGoldKeySwitchWire.productShape input 64).getD fallback
example : NativeGoldSingleZeroFrameBounds.Small maximum ∧ maximum.numFactors.val ≤ 129 :=
  NativeGoldKeySwitchProductFrames.shape_small input 64 maximum
    (some_getD (NativeGoldKeySwitchWire.productShape input 64) fallback (by decide +kernel)) (by decide +kernel) (by decide +kernel)
example : maximum.numFactors.val = 129 ∧ maximum.terms.val.length = 65 := by decide +kernel
example : (NativeGoldKeySwitchWire.productSources input 13 (NativeGoldPbsParameters.publicSources (parameters 2) input.key.roots)).map
    (fun sources => sources.val.map (fun source => source.parameters.queries.val)) =
      some (((List.replicate 13 [556,557]).flatten)++[556]) := by decide +kernel
end KeySwitchProductFramesCases

end
