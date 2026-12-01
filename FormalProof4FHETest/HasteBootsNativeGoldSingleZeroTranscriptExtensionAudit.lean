module
import all FormalProof4FHE.HasteBoots.NativeGoldSingleZeroTranscriptExtension
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldSingleZeroVerifierAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleZeroTranscriptExtension.execute_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleZeroTranscriptExtension.execute_extension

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroTranscriptExtension.execute_extension
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroWire.begin_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroVerifier.execute_terminal,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.bind_shape,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.bind_first,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.begin_tail,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.single_packet_member,
     ``FormalProof4FHE.HasteBoots.NativePrimeIndexExtension.prime_prepare,
     ``FormalProof4FHE.HasteBoots.NativeTranscriptExtension.beginField,
     ``FormalProof4FHE.HasteBoots.NativeTranscriptExtension.drive_status]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroTranscriptExtension.execute_extension] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.Domain, `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.Domain, `FormalProof4FHE.HasteBoots.NativeGoldPcsTranscriptExtension.Domain] do
            unless counts.getD forbidden 0 = 0 do
              throwError "single ZeroCheck/relation framing assumes independent serialized-proof domains"
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroTranscriptExtension.execute_extension] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativePBS.evaluate, `FormalProof4FHE.HasteBoots.NativeKeySwitch.switch, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.of_bytes, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound, `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroVerifier.execute, `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.beginVerify] do
      unless counts.getD forbidden 0 = 0 do
        throwError "single framing uses probability assumptions, batch execution, independent proof domains or obsolete arithmetic"

noncomputable section
namespace SingleZeroTranscriptExtensionCases
open FormalProof4FHE.HasteBoots
open NativeGoldSingleCases (shape proof parent world rejected machine tailShape tailProof badShapeProof badRoundProof tailMachine)
private theorem small : NativeGoldSingleZeroFrameBounds.Small shape := by unfold NativeGoldSingleZeroFrameBounds.Small; decide +kernel
private theorem tailSmall : NativeGoldSingleZeroFrameBounds.Small tailShape := by unfold NativeGoldSingleZeroFrameBounds.Small; decide +kernel
private theorem parentFramed : NativeTranscriptFraming.Framed parent := by
  rw [NativeTranscriptFraming.framed_iff_decode]
  decide +kernel
example : NativeTranscriptExtension.Extends parent (machine 8 world).inner.state.transcript :=
  NativeGoldSingleZeroTranscriptExtension.execute_extension parent shape proof 8 world small
example : NativeTranscriptFraming.Framed (machine 9 rejected).inner.state.transcript :=
  NativeTranscriptFraming.of_extension parentFramed
    (NativeGoldSingleZeroTranscriptExtension.execute_extension parent shape proof 9 rejected small)
example : ((machine 9 rejected).inner.draws[1]?).map (fun draw => draw.coefficients.phase.consumed.length) = some 24 := by decide +kernel
private def pendingFramed (machine : NativeGoldSingleZeroVerifier.Machine) : Bool := match machine.inner.control with
  | .sampling _ field => (TranscriptFrame.decodeAll field.phase.pending.input).isSome
  | _ => false
example : pendingFramed (machine 5 world) = true := by decide +kernel
example : NativeTranscriptExtension.Extends parent (tailMachine 10 tailProof).inner.state.transcript :=
  NativeGoldSingleZeroTranscriptExtension.execute_extension parent tailShape tailProof 10 world tailSmall
example : NativeTranscriptFraming.Framed (tailMachine 7 badShapeProof).inner.state.transcript :=
  NativeTranscriptFraming.of_extension parentFramed
    (NativeGoldSingleZeroTranscriptExtension.execute_extension parent tailShape badShapeProof 7 world tailSmall)
example : NativeTranscriptFraming.Framed (tailMachine 8 badRoundProof).inner.state.transcript :=
  NativeTranscriptFraming.of_extension parentFramed
    (NativeGoldSingleZeroTranscriptExtension.execute_extension parent tailShape badRoundProof 8 world tailSmall)
example : NativeTranscriptExtension.Extends parent
    (NativeGoldSingleZeroVerifier.execute shape {proof with first := ⟨[],by decide⟩} 1000
      (NativeGoldSingleZeroVerifier.initial parent shape {proof with first := ⟨[],by decide⟩}) world).1.inner.state.transcript :=
  NativeGoldSingleZeroTranscriptExtension.execute_extension parent shape _ 1000 world small
end SingleZeroTranscriptExtensionCases

end
