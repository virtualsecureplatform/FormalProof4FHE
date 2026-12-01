module
import all FormalProof4FHE.HasteBoots.NativeGoldHelperCheckedExtension
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsCausalPcsSmoke

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldHelperCheckedExtension.trace_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldHelperCheckedExtension.trace_extension

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldHelperCheckedExtension.loop_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldHelperCheckedExtension.loop_extension

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldHelperCheckedExtension.program_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldHelperCheckedExtension.program_extension

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldHelperCheckedExtension.prepared_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldHelperCheckedExtension.prepared_extension

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldHelperCheckedExtension.prepared_resolves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldHelperCheckedExtension.prepared_resolves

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldHelperCheckedExtension.trace_extension
    [``FormalProof4FHE.HasteBoots.NativeGoldHelperVerification.advance_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPcsCheckedFrames.accepted_extension]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldHelperCheckedExtension.loop_extension
    [``FormalProof4FHE.HasteBoots.NativeGoldHelperVerification.loop_trace,
     ``FormalProof4FHE.HasteBoots.NativeGoldHelperCheckedExtension.trace_extension]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldHelperCheckedExtension.program_extension
    [``FormalProof4FHE.HasteBoots.NativeGoldHelperVerification.helpers_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldHelperCheckedExtension.loop_extension]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldHelperCheckedExtension.prepared_extension
    [``FormalProof4FHE.HasteBoots.NativeGoldLookupVerification.prepare_spec,
     ``FormalProof4FHE.HasteBoots.NativeRegisteredLookup.helpers_erasure,
     ``FormalProof4FHE.HasteBoots.NativeGoldHelperCheckedExtension.program_extension]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldHelperCheckedExtension.prepared_resolves
    [``FormalProof4FHE.HasteBoots.NativeParentResolutionExtension.resolved,
     ``FormalProof4FHE.HasteBoots.NativeGoldHelperCheckedExtension.prepared_extension]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldHelperCheckedExtension.trace_extension,``FormalProof4FHE.HasteBoots.NativeGoldHelperCheckedExtension.loop_extension,``FormalProof4FHE.HasteBoots.NativeGoldHelperCheckedExtension.program_extension,``FormalProof4FHE.HasteBoots.NativeGoldHelperCheckedExtension.prepared_extension,``FormalProof4FHE.HasteBoots.NativeGoldHelperCheckedExtension.prepared_resolves] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.NativeGoldPcsTranscriptExtension.Domain, `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.Domain,
              `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.CallFits, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.Domain] do
            unless counts.getD forbidden 0 = 0 do
              throwError "checked helper framing assumes a serialized-proof domain"
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldHelperCheckedExtension.trace_extension,``FormalProof4FHE.HasteBoots.NativeGoldHelperCheckedExtension.loop_extension,``FormalProof4FHE.HasteBoots.NativeGoldHelperCheckedExtension.program_extension,``FormalProof4FHE.HasteBoots.NativeGoldHelperCheckedExtension.prepared_extension,``FormalProof4FHE.HasteBoots.NativeGoldHelperCheckedExtension.prepared_resolves] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound,
        `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.trace_extension, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.of_bytes,
        `FormalProof4FHE.HasteBoots.NativePBS.evaluate, `FormalProof4FHE.HasteBoots.NativeKeySwitch.switch] do
      unless counts.getD forbidden 0 = 0 do
        throwError "checked native framing uses an independent proof-size domain, probability theorem or obsolete arithmetic"

noncomputable section
namespace NativeGoldHelperCheckedExtensionCases
open FormalProof4FHE.HasteBoots
open NativePcsClaimSmoke (blockTables retainedParameters parent)
open HasteBootsCausalPcsSmoke (helpers calls select repeated repeatedCancelled rejectedHelpers badCalls)
-- Accepted, suspended and cancelled native loops need no proof-size certificate.
example : NativeTranscriptExtension.Extends parent (helpers 6 false).1.progress.lastAccepted :=
  NativeGoldHelperCheckedExtension.loop_extension blockTables retainedParameters 18 (select false) 6 calls ⟨parent,(),[]⟩
    NativePcsClaimSmoke.Canonical.world (by decide +kernel) (by decide +kernel)
example : NativeTranscriptExtension.Extends parent (helpers 5 false).1.progress.lastAccepted :=
  NativeGoldHelperCheckedExtension.loop_extension blockTables retainedParameters 18 (select false) 5 calls ⟨parent,(),[]⟩
    NativePcsClaimSmoke.Canonical.world (by decide +kernel) (by decide +kernel)
example : NativeTranscriptExtension.Extends parent repeatedCancelled.1.progress.lastAccepted :=
  NativeGoldHelperCheckedExtension.loop_extension blockTables retainedParameters 18 (select true) 6 (calls++calls) ⟨parent,(),[]⟩
    NativePcsClaimSmoke.Canonical.world (by decide +kernel) (by decide +kernel)
-- A stopped second call retains the actual first accepted parent and receipt.
example : NativeTranscriptExtension.Extends parent repeated.1.progress.lastAccepted :=
  NativeGoldHelperCheckedExtension.loop_extension blockTables retainedParameters 18 (select false) 6 (calls++calls) ⟨parent,(),[]⟩
    NativePcsClaimSmoke.Canonical.world (by decide +kernel) (by decide +kernel)
example : repeated.1.progress.receipts.length = 1 := by decide +kernel
example : NativeTranscriptExtension.Extends parent rejectedHelpers.1.progress.lastAccepted :=
  NativeGoldHelperCheckedExtension.loop_extension blockTables retainedParameters 18 (select false) 6 (badCalls++calls) ⟨parent,(),[]⟩
    NativePcsClaimSmoke.ZeroBad.world (by decide +kernel) (by decide +kernel)
end NativeGoldHelperCheckedExtensionCases
end
