module
import all FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration
import all FormalProof4FHETest.HasteBootsNativeLookupCheckedSeedAncestryAudit
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.Declared' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.Declared

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.extend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.extend

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.frame

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.step

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.preflight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.preflight

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.prepared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.prepared

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.protocol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.protocol

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.decoded_helper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.decoded_helper

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.realized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.realized

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.realized_in' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.realized_in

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
  requires ``FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.Declared
    [``FormalProof4FHE.HasteBoots.NativeBrakedownContext.context, ``FormalProof4FHE.HasteBoots.NativeCanonicalLookupWire.payload]
  requires ``FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.extend
    [``FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.Declared, ``FormalProof4FHE.HasteBoots.NativeTranscriptExtension.Extends]
  requires ``FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.frame
    [``FormalProof4FHE.HasteBoots.NativeSharedLookupParent.frame, ``FormalProof4FHE.HasteBoots.NativeCanonicalMessageBounds.payload_length, ``FormalProof4FHE.HasteBoots.NativeSharedLookupParent.contexts_length, ``FormalProof4FHE.HasteBoots.NativeCanonicalLookupWire.bind_input]
  requires ``FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.step
    [``FormalProof4FHE.HasteBoots.NativeSharedLookupParent.step, ``FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.frame]
  requires ``FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.preflight
    [``FormalProof4FHE.HasteBoots.NativeSharedLookupParent.preflight, ``FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.step, ``FormalProof4FHE.HasteBoots.NativeLookupParentFraming.loop]
  requires ``FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.prepared
    [``FormalProof4FHE.HasteBoots.NativeSharedLookupParent.prepare, ``FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.preflight, ``FormalProof4FHE.HasteBoots.NativeLookupParentFraming.register]
  requires ``FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.protocol
    [``FormalProof4FHE.HasteBoots.NativeSharedLookupExecution.bound_origin, ``FormalProof4FHE.HasteBoots.NativeSharedLookupParent.begin_spec, ``FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.prepared, ``FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds.domain]
  requires ``FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.decoded_helper
    [``FormalProof4FHE.HasteBoots.TranscriptFrame.decodeAll_encodeMany, ``FormalProof4FHE.HasteBoots.NativeParentLedger.helpers_frame, ``FormalProof4FHE.HasteBoots.NativeParentInputView.frameHelper_complete]
  requires ``FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.realized
    [``FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.protocol, ``FormalProof4FHE.HasteBoots.NativeSharedLookupExecution.bound_origin, ``FormalProof4FHE.HasteBoots.NativeSharedLookupChild.launch_spec, ``FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds.packet_domain, ``FormalProof4FHE.HasteBoots.NativeForkAncestry.start_helper, ``FormalProof4FHE.HasteBoots.NativeRegistryAncestry.bound_start]
  requires ``FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.realized_in
    [``FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.realized, ``FormalProof4FHE.HasteBoots.SeedAncestryEmbedding.realized_sublist]
  for name in [``FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.protocol,
      ``FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.realized,
      ``FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.realized_in] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.Declared,
              `FormalProof4FHE.HasteBoots.NativeSeedAncestry.Realized,
              `FormalProof4FHE.HasteBoots.NativeCanonicalLookupWire.Binding,
              `FormalProof4FHE.HasteBoots.NativeParentLedger.helpers,
              `FormalProof4FHE.HasteBoots.NativeRootFamilyLifetime.Bad,
              `FormalProof4FHE.HasteBoots.SeedQuoteOrder.Bad,
              `FormalProof4FHE.HasteBoots.ProgramContextTarget.Bad, `Polynomial, `MvPolynomial] do
            unless counts.getD forbidden 0 = 0 do
              throwError "helper declaration must recover its original context, native binding and ancestry"

noncomputable section
namespace HelperDeclarationCases
open FormalProof4FHE.HasteBoots
open HasteBootsSmoke.SharedBodyExecutionSmoke (description registry helper parent requests proof world accepted_bound)
open CheckedSeedAncestryCases (native framed small outer observed)
private theorem declared : NativeLookupHelperDeclaration.Declared description helper world
    (OracleProgram.run native world).run.2 (OracleProgram.run (NativeSharedLookupParent.prepare description registry helper parent requests) world).run.1.1 := by
  obtain ⟨result,success⟩ := accepted_bound
  exact NativeLookupHelperDeclaration.protocol description registry helper parent requests proof 30 30 30 world result success framed small
    (by change 1 ≤ 2^21; decide +kernel)
example : NativeLookupHelperDeclaration.Declared description helper world
    (OracleProgram.run native world).run.2 (OracleProgram.run (NativeSharedLookupParent.prepare description registry helper parent requests) world).run.1.1 := declared
example : ∃ digest, (OracleProgram.run (NativeBrakedownContext.context description helper) world).run.1 = some digest ∧
    digest ∈ NativeParentLedger.helpers (OracleProgram.run (NativeSharedLookupParent.prepare description registry helper parent requests) world).run.1.1.input := by
  obtain ⟨digest,computed,_,member⟩ := NativeLookupHelperDeclaration.decoded_helper declared
  exact ⟨digest,computed,member⟩
example : ∃ digest, (OracleProgram.run (NativeBrakedownContext.context description helper) world).run.1 = some digest ∧
    (OracleProgram.run (NativeBrakedownContext.context description helper) world).run.2.Sublist (OracleProgram.run outer world).run.2 ∧
    ∃ index, NativeSeedAncestry.Realized world (OracleProgram.run outer world).run.2
      (NativeLookupCheckedSeedAncestry.seedInput description registry helper parent requests proof world) index (.helper digest) := by
  obtain ⟨result,success⟩ := accepted_bound
  exact NativeLookupHelperDeclaration.realized_in outer description registry helper parent requests proof 30 30 30 world result success observed framed small
    (by change 1 ≤ 2^21; decide +kernel)
private def failing : NativeBrakedownContext.RowDescription (Fin 3) :=
  {HasteBootsSmoke.ParentFramingSmoke.description with serialize := fun _ => none}
/-- A matching-looking frame cannot bypass failure to serialize the original helper. -/
example (history : List NativeTranscript.Observation) (state : NativeTranscript.Transcript) :
    ¬NativeLookupHelperDeclaration.Declared failing HasteBootsSmoke.ParentFramingSmoke.helper HasteBootsSmoke.ParentFramingSmoke.world history state := by
  rintro ⟨digest,computed,_⟩
  have failed : (OracleProgram.run (NativeBrakedownContext.context failing HasteBootsSmoke.ParentFramingSmoke.helper)
      HasteBootsSmoke.ParentFramingSmoke.world).run.1 = none := by decide +kernel
  rw [failed] at computed
  cases computed
end HelperDeclarationCases

end
