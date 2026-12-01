module
import all FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldSingleZeroVerifierAudit
import all FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContract

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.Small' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.Small

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.of_bounds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.of_bounds

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.shape_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.shape_fits

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.shape_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.shape_size

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.reduced_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.reduced_bounds

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.row_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.row_fits

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.first_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.first_fits

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.bind_shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.bind_shape

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.bind_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.bind_first

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.begin_tail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.begin_tail

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.single_packet_member' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.single_packet_member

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.Small
    []
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.of_bounds
    []
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.shape_fits
    [``FormalProof4FHE.HasteBoots.CheckedPcsMetadataSize.flatMap_length_le,
     ``FormalProof4FHE.HasteBoots.CheckedPcsMetadataSize.row_length,
     ``FormalProof4FHE.HasteBoots.NativeUsizeMessage.encode_length]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.shape_size
    [``FormalProof4FHE.HasteBoots.CheckedPcsMetadataSize.flatMap_length_le,
     ``FormalProof4FHE.HasteBoots.NativeUsizeMessage.encode_length]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.reduced_bounds
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.reduced_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedShape.arity_le]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.row_fits
    [``FormalProof4FHE.HasteBoots.CheckedPcsMetadataSize.row_length]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.first_fits
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedChecks.first_checked,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedShape.validate_iff,
     ``FormalProof4FHE.HasteBoots.CheckedPcsMetadataSize.row_length]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.bind_shape
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.shape_fits,
     ``FormalProof4FHE.HasteBoots.NativeTranscriptExtension.absorb]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.bind_first
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.first_fits,
     ``FormalProof4FHE.HasteBoots.NativeTranscriptExtension.absorb]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.begin_tail
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroWire.beginTail_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.reduced_bounds,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.shape_fits,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.row_fits]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.single_packet_member
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedBatchRoundPacket.collect_related]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.Small,``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.of_bounds,``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.shape_fits,``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.shape_size,``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.reduced_bounds,``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.row_fits,``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.first_fits,``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.bind_shape,``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.bind_first,``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.begin_tail,``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.single_packet_member] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.Domain, `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.Domain, `FormalProof4FHE.HasteBoots.NativeGoldPcsTranscriptExtension.Domain] do
            unless counts.getD forbidden 0 = 0 do
              throwError "single ZeroCheck/relation framing assumes independent serialized-proof domains"
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.Small,``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.of_bounds,``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.shape_fits,``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.shape_size,``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.reduced_bounds,``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.row_fits,``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.first_fits,``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.bind_shape,``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.bind_first,``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.begin_tail,``FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds.single_packet_member] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativePBS.evaluate, `FormalProof4FHE.HasteBoots.NativeKeySwitch.switch, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.of_bytes, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound, `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroVerifier.execute, `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.beginVerify] do
      unless counts.getD forbidden 0 = 0 do
        throwError "single framing uses probability assumptions, batch execution, independent proof domains or obsolete arithmetic"

noncomputable section
namespace SingleZeroFrameBoundsCases
open FormalProof4FHE.HasteBoots
open NativeGoldSingleCases (shape first proof parent tailShape tailProof)
example : NativeGoldSingleZeroFrameBounds.Small ConstructedGoldPbsHadamardContract.goldShape := by
  unfold NativeGoldSingleZeroFrameBounds.Small
  decide +kernel
example : (NativeGoldPackedZeroWire.firstCodec.encode first).length < TranscriptFrame.lengthLimit :=
  NativeGoldSingleZeroFrameBounds.first_fits shape first (by unfold NativeGoldSingleZeroFrameBounds.Small; decide +kernel) (by decide +kernel)
private def bound := (NativeGoldSingleZeroWire.beginTail parent tailShape tailProof [0]).get (by decide +kernel)
private theorem computed : NativeGoldSingleZeroWire.beginTail parent tailShape tailProof [0] = some bound :=
  (Option.some_get (by decide +kernel)).symm
example : NativeTranscriptExtension.Extends parent bound ∧
    ∀ row ∈ tailProof.rest.val, (NativeLookupRequestWire.rowCodec.encode row).length < TranscriptFrame.lengthLimit :=
  NativeGoldSingleZeroFrameBounds.begin_tail parent tailShape tailProof [0] bound
    (by unfold NativeGoldSingleZeroFrameBounds.Small; decide +kernel) computed
private def rawFirst : NativeGoldPackedZeroWire.First := ⟨[⟨[⟨NativeFields.goldilocksModulus,by decide⟩,0],by decide⟩],by decide⟩
example : NativeGoldPackedChecks.checkFirst shape rawFirst = true ∧
    NativeGoldPackedZeroWire.firstCodec.encode rawFirst ≠ NativeGoldPackedZeroWire.firstCodec.encode first := by decide +kernel
example : (NativeGoldPackedZeroWire.firstCodec.encode rawFirst).length < TranscriptFrame.lengthLimit :=
  NativeGoldSingleZeroFrameBounds.first_fits shape rawFirst (by unfold NativeGoldSingleZeroFrameBounds.Small; decide +kernel) (by decide +kernel)
end SingleZeroFrameBoundsCases

end
