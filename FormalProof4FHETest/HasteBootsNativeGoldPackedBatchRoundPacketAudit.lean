module
import all FormalProof4FHE.HasteBoots.NativeGoldPackedBatchRoundPacket
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedBatchRoundPacket.collect' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedBatchRoundPacket.collect

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedBatchRoundPacket.packet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedBatchRoundPacket.packet

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedBatchRoundPacket.collect_related' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedBatchRoundPacket.collect_related

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedBatchRoundPacket.collect_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedBatchRoundPacket.collect_complete

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedBatchRoundPacket.uniform_rounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedBatchRoundPacket.uniform_rounds

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPackedBatchRoundPacket.packet_success' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPackedBatchRoundPacket.packet_success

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedBatchRoundPacket.collect
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroWire.Instance.rest]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedBatchRoundPacket.packet
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedBatchRoundPacket.collect]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedBatchRoundPacket.uniform_rounds
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.beginVerify_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.initialized_at,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPreflight.collect_spec]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPackedBatchRoundPacket.packet_success
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedBatchRoundPacket.uniform_rounds,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedBatchRoundPacket.collect_complete,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedBatchRoundPacket.collect_related]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldPackedBatchRoundPacket.uniform_rounds, ``FormalProof4FHE.HasteBoots.NativeGoldPackedBatchRoundPacket.packet_success] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial,`FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.FieldValid,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.Valid,
              `FormalProof4FHE.HasteBoots.PackedPublicEquality.evaluatePublic,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "native initialized endpoint assumes an independent polynomial, field-history or security certificate"

namespace NativeGoldPackedBatchRoundPacketCases
open FormalProof4FHE.HasteBoots
open NativeGoldPackedZeroWire (Proof Instance First Row)
open NativeGoldPackedBatchRoundPacket

private def first : First := ⟨[⟨[0,0],by decide⟩],by decide⟩
private def rowA : Row := ⟨[1,2,3],by decide⟩
private def rowB : Row := ⟨[4,5,6],by decide⟩
private def instanceA : Instance := ⟨first,⟨[rowA],by decide⟩⟩
private def instanceB : Instance := ⟨first,⟨[rowB],by decide⟩⟩
private def proof : Proof := ⟨[instanceA,instanceB],by decide⟩

example : collect 0 proof.val = some [rowA,rowB] := by decide +kernel
example : collect 1 proof.val = none := by decide +kernel
example : (packet 0 proof).map (fun result => result.messages.val) = some [rowA,rowB] := by decide +kernel
example : (packet 0 proof).map (fun result => result.round.val) = some 0 := by decide +kernel

end NativeGoldPackedBatchRoundPacketCases
