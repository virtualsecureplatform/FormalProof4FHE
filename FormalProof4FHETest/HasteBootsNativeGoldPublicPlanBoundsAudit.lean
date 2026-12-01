module
import all FormalProof4FHE.HasteBoots.NativeGoldPublicPlanBounds
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHE.HasteBoots.NativeGoldProfileFrames

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPublicPlanBounds.plan' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPublicPlanBounds.plan

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPublicPlanBounds.build' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPublicPlanBounds.build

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPublicPlanBounds.plan
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.switches_length]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPublicPlanBounds.build
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs.build_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPublicPlanBounds.plan]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldPublicPlanBounds.plan,``FormalProof4FHE.HasteBoots.NativeGoldPublicPlanBounds.build] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.Domain, `FormalProof4FHE.HasteBoots.NativeLookupBodyFraming.Domain, `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.Domain, `FormalProof4FHE.HasteBoots.NativeGoldPcsTranscriptExtension.Domain, `FormalProof4FHE.HasteBoots.NativeGoldBatchTranscriptExtension.Domain] do
            unless counts.getD forbidden 0 = 0 do
              throwError "accumulator/monomial framing assumes an independent serialized-proof domain"
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldPublicPlanBounds.plan,``FormalProof4FHE.HasteBoots.NativeGoldPublicPlanBounds.build] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativePBS.evaluate, `FormalProof4FHE.HasteBoots.NativeKeySwitch.switch, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.of_bytes, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound] do
      unless counts.getD forbidden 0 = 0 do
        throwError "framing uses probability assumptions, independent proof domains or obsolete arithmetic"

noncomputable section
namespace PublicPlanBoundsCases
open FormalProof4FHE.HasteBoots
private theorem some_getD {A : Type} (value : Option A) (fallback : A) (present : value.isSome = true) :
    value = some (value.getD fallback) := by
  cases value with
  | none => contradiction
  | some item => rfl
private def raw : NativeFieldRepresentation.GoldWord := ⟨NativeFields.goldilocksModulus,by decide⟩
private def mask := List.replicate 728 raw
private def planned := (NativeGoldPbsPublicInputs.plan 1024 mask).getD ⟨0,[],0⟩
private theorem plannedAt : NativeGoldPbsPublicInputs.plan 1024 mask = some planned :=
  some_getD (NativeGoldPbsPublicInputs.plan 1024 mask) (⟨0,[],0⟩) (by decide +kernel)
example : planned.n = 1024 ∧ planned.rotations.length = 728 := by
  have actual := NativeGoldPublicPlanBounds.plan 1024 mask planned plannedAt
  have length : mask.length = 728 := by decide +kernel
  exact ⟨actual.1,actual.2.trans length⟩
example : planned.rotations.map Fin.val = List.replicate 728 0 := by decide +kernel
example : (NativeGoldPbsPublicInputs.plan 3 [0]).isNone = true := by decide +kernel
example : (NativeGoldPbsPublicInputs.plan 1024 []).isNone = true := by decide +kernel
private def config : NativeGoldPbsSetupWire.Config := ⟨4,3,8,5,1,1⟩
private def words : NativeLookupRequestWire.Row := ⟨[0,0,0],by decide⟩
private def statement : NativeGoldPbsSetupWire.Statement := ⟨words,0,words,0,words,0⟩
private def built := (NativeGoldPbsPublicInputs.build config statement).getD ⟨[],⟨0,[],0⟩,[],[]⟩
private theorem builtAt : NativeGoldPbsPublicInputs.build config statement = some built :=
  some_getD (NativeGoldPbsPublicInputs.build config statement) (⟨[],⟨0,[],0⟩,[],[]⟩) (by decide +kernel)
example : built.plan.n = 4 ∧ built.plan.rotations.length = 3 := NativeGoldPublicPlanBounds.build config statement built builtAt
end PublicPlanBoundsCases

end
