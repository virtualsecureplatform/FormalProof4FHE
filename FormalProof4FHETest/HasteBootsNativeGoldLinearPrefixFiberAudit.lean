module
import all FormalProof4FHE.HasteBoots.NativeGoldLinearPrefixFiber
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearPrefixFiber.coefficients' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearPrefixFiber.coefficients

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearPrefixFiber.fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearPrefixFiber.fresh

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearPrefixFiber.conditional_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearPrefixFiber.conditional_uniform

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearPrefixFiber.eventual_le_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearPrefixFiber.eventual_le_uniform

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearPrefixFiber.coefficients
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearMatchedSlots.binding, ``FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptMatching.suffix, ``FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptSequence.frame_eq, ``FormalProof4FHE.HasteBoots.ReceiptCandidateCompletion.old_packet, ``FormalProof4FHE.HasteBoots.ProgramFirstReadFiber.transport, ``FormalProof4FHE.HasteBoots.ReceiptDigestFixation.coefficients_on_fiber, ``FormalProof4FHE.HasteBoots.ProgramReceiptCollision.prefix_covers]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearPrefixFiber.fresh
    [``FormalProof4FHE.HasteBoots.ReceiptCandidateCompletion.framed_unseen_extended, ``FormalProof4FHE.HasteBoots.TranscriptFrame.decodeAll_sound, ``FormalProof4FHE.HasteBoots.FreshShakeTail.observed_fresh, ``FormalProof4FHE.HasteBoots.CausalStreamExposure.unseen_coordinates]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearPrefixFiber.conditional_uniform
    [``FormalProof4FHE.HasteBoots.ReceiptCandidateCompletion.replay, ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaderLaw.samplerState, ``FormalProof4FHE.HasteBoots.NativeGoldLinearPrefixFiber.fresh, ``FormalProof4FHE.HasteBoots.NativeFieldVectorLaw.conditional_uniform]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearPrefixFiber.eventual_le_uniform
    [``FormalProof4FHE.HasteBoots.ReceiptCandidateCompletion.replay, ``FormalProof4FHE.HasteBoots.NativeGoldLinearPrefixFiber.fresh, ``FormalProof4FHE.HasteBoots.NativeFieldVectorLaw.eventual_le_uniform]
