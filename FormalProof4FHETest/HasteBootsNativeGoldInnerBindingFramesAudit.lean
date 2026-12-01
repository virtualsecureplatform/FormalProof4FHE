module
import all FormalProof4FHE.HasteBoots.NativeGoldInnerBindingFrames
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHE.HasteBoots.NativeGoldProfileFrames
import all FormalProof4FHETest.HasteBootsNativeGoldPbsInnerBindingAudit
import all FormalProof4FHETest.HasteBootsNativeGoldProfileConstructionAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldInnerBindingFrames.binding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldInnerBindingFrames.binding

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldInnerBindingFrames.binding
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.start_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsValidation.decomposition_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.count_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding.initialized,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.build_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize.payload_length,
     ``FormalProof4FHE.HasteBoots.NativeTranscriptExtension.absorb]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldInnerBindingFrames.binding] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.Domain, `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.Domain, `FormalProof4FHE.HasteBoots.NativeGoldPcsTranscriptExtension.Domain] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initial framing assumes an independent serialized-proof domain"
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldInnerBindingFrames.binding] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativePBS.evaluate, `FormalProof4FHE.HasteBoots.NativeKeySwitch.switch, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.of_bytes, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound] do
      unless counts.getD forbidden 0 = 0 do
        throwError "initial framing uses probability assumptions, independent proof domains or obsolete arithmetic"

noncomputable section
namespace InnerBindingFramesCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases (pp setup statement sources world digest)
open NativeGoldProfileCases (specification)
open OracleProgram (run)
private def parent := NativeGoldProfileParent.parent (NativeGoldProfileConstruction.description specification) digest
private def bound := (run (NativeGoldPbsInnerBinding.start pp setup statement sources parent) world).run.1.get (by decide +kernel)
private theorem computed : (run (NativeGoldPbsInnerBinding.start pp setup statement sources parent) world).run.1 = some bound :=
  (Option.some_get (by decide +kernel)).symm
example : (NativeGoldPbsInnerBinding.payload (setup,bound.contexts,statement,sources)).length ≤ 68749 := by
  have size := NativeGoldSetupFrameSize.payload_length setup bound.contexts statement sources
  have contexts := (NativeGoldPbsInnerBinding.initialized pp setup statement sources parent world bound computed).1
  have br : setup.br.roots.val.length = 16 := by decide +kernel
  have ks : setup.ks.roots.val.length = 13 := by decide +kernel
  have co : sources.coefficients.val.length = 17 := by decide +kernel
  have ev : sources.evaluations.val.length = 17 := by decide +kernel
  have ins : sources.inputs.val.length = 2 := by decide +kernel
  have ac : sources.accumulators.val.length = 4 := by decide +kernel
  have final : sources.finalAccumulator.val.length = 2048 := by decide +kernel
  have left : statement.leftA.val.length = 728 := by decide +kernel
  have right : statement.rightA.val.length = 728 := by decide +kernel
  have out : statement.outputA.val.length = 728 := by decide +kernel
  omega
example : NativeTranscriptFraming.Framed bound.parent := by
  rw [NativeTranscriptFraming.framed_iff_decode]
  decide +kernel
example : bound.contexts.val.length = 17 ∧ statement.leftA.val.length = 728 ∧ sources.finalAccumulator.val.length = 2048 := by decide +kernel
end InnerBindingFramesCases

end
