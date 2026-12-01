module
import all FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldNttRelationWireAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.payload_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.payload_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.binding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.binding

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.table_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.table_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.folded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.folded

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.compression_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.compression_trace

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.compression' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.compression

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.prepared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.prepared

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.payload_length
    [``FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.shape_encode,
     ``FormalProof4FHE.HasteBoots.NativeUsizeMessage.encode_length]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.binding
    [``FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.binding_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.payload_length,
     ``FormalProof4FHE.HasteBoots.NativeTranscriptExtension.absorb]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.table_length
    [``FormalProof4FHE.HasteBoots.CheckedPcsMetadataSize.flatMap_length_le,
     ``FormalProof4FHE.HasteBoots.CheckedPcsMetadataSize.row_length,
     ``FormalProof4FHE.HasteBoots.NativeUsizeMessage.encode_length]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.folded
    [``FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.table_length,
     ``FormalProof4FHE.HasteBoots.NativeTranscriptExtension.absorb]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.compression_trace
    [``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.step_spec,
     ``FormalProof4FHE.HasteBoots.NativePrimeIndexExtension.prime_finished]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.compression
    [``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.compress_trace,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.compression_trace]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.prepared
    [``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.binding,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.rowRequest_spec,
     ``FormalProof4FHE.HasteBoots.NativePrimeIndexExtension.prime_finished,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.check_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.folded,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.compression]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.payload_length,``FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.binding,``FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.table_length,``FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.folded,``FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.compression_trace,``FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.compression,``FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.prepared] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.NativeGoldBatchTranscriptExtension.Domain, `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.Domain, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.Domain] do
            unless counts.getD forbidden 0 = 0 do
              throwError "full NTT framing assumes an independent serialized-proof domain"
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.payload_length,``FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.binding,``FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.table_length,``FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.folded,``FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.compression_trace,``FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.compression,``FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension.prepared] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativePBS.evaluate, `FormalProof4FHE.HasteBoots.NativeKeySwitch.switch, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.of_bytes, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound] do
      unless counts.getD forbidden 0 = 0 do
        throwError "full NTT framing uses obsolete arithmetic, serialized-proof domains or probability assumptions"

noncomputable section
namespace NttTranscriptExtensionCases
open FormalProof4FHE.HasteBoots
open NativeGoldNttCases (shape tiny tables co ev proof rows zeros rawZeros)
open NativeGoldPbsEntryCases (parent world)
open OracleProgram (run)
private def original := (run (NativeGoldNttRelationWire.binding tables parent shape co ev) world).run.1
private theorem present : original.isSome = true := by decide +kernel
private def bound := original.get present
private theorem computed : (run (NativeGoldNttRelationWire.binding tables parent shape co ev) world).run.1 = some bound :=
  (Option.some_get present).symm
example : NativeTranscriptExtension.Extends parent bound.parent :=
  NativeGoldNttTranscriptExtension.binding tables parent shape co ev world bound computed
example : (co.parameters.queries.val,ev.parameters.queries.val) = (544,545) ∧ co.root = ev.root := by decide +kernel
example : NativeTranscriptExtension.Extends parent (NativeGoldNttRelationWire.folded parent proof) :=
  NativeGoldNttTranscriptExtension.folded parent tiny proof (by decide +kernel) (by decide +kernel) (by decide +kernel)
example : (NativeGoldNttRelationWire.folded parent proof).input ≠
    (NativeGoldNttRelationWire.folded parent {proof with evaluations := rows zeros}).input := by decide +kernel
example : (NativeLookupRequestWire.tableCodec.encode (rows rawZeros)).length ≤ 36909 := by
  apply NativeGoldNttTranscriptExtension.table_length (rows rawZeros) (by decide +kernel)
  intro row member
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false,or_self] at member
  rw [member]
  decide +kernel
private def largest : NativeUsizeMessage.Usize := ⟨2^64-1,by decide⟩
private def maximumShape : NativeGoldNttRelationWire.Shape := ⟨largest,largest,largest⟩
example : (NativeGoldNttRelationWire.payload maximumShape ⟨NativeFields.goldilocksModulus-1,by decide⟩
    bound.contexts co ev).length ≤ 330 :=
  NativeGoldNttTranscriptExtension.payload_length _ _ _ _ _
end NttTranscriptExtensionCases

end
