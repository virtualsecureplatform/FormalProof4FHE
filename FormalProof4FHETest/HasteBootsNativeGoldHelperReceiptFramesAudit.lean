module
import all FormalProof4FHE.HasteBoots.NativeGoldHelperReceiptFrames
import all FormalProof4FHETest.HasteBootsHelperReceiptFramingSmoke
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldHelperReceiptFrames.Valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldHelperReceiptFrames.Valid

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldHelperReceiptFrames.trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldHelperReceiptFrames.trace

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldHelperReceiptFrames.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldHelperReceiptFrames.program

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldHelperReceiptFrames.completed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldHelperReceiptFrames.completed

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldHelperReceiptFrames.Valid
    [``FormalProof4FHE.HasteBoots.NativeTranscriptFraming.Framed, ``FormalProof4FHE.HasteBoots.SingleOpeningAvailability.Framed, ``FormalProof4FHE.HasteBoots.SingleOpeningColumnLaw.payload]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldHelperReceiptFrames.trace
    [``FormalProof4FHE.HasteBoots.NativeGoldHelperVerification.advance_spec, ``FormalProof4FHE.HasteBoots.NativeGoldPcsProgram.completed_origin, ``FormalProof4FHE.HasteBoots.NativeGoldPcsCheckedFrames.prepared_domain, ``FormalProof4FHE.HasteBoots.NativeGoldPcsTranscriptExtension.accepted, ``FormalProof4FHE.HasteBoots.NativeTranscriptFraming.of_extension]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldHelperReceiptFrames.program
    [``FormalProof4FHE.HasteBoots.NativeGoldHelperVerification.helpers_origin, ``FormalProof4FHE.HasteBoots.NativeGoldHelperVerification.loop_trace, ``FormalProof4FHE.HasteBoots.NativeGoldHelperReceiptFrames.trace]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldHelperReceiptFrames.completed
    [``FormalProof4FHE.HasteBoots.NativeGoldLookupVerification.program_batches_origin, ``FormalProof4FHE.HasteBoots.NativeGoldLookupParentExtension.prepared_body, ``FormalProof4FHE.HasteBoots.OpeningReceiptProofSource.helper_execution, ``FormalProof4FHE.HasteBoots.NativeGoldHelperReceiptFrames.program]

noncomputable section
namespace HelperReceiptFramesCases
open FormalProof4FHE.HasteBoots
open HasteBootsCausalPcsSmoke
open HasteBootsHelperFramingSmoke (parent_framed)
open NativePcsClaimSmoke (parent blockTables retainedParameters)
private theorem completed : NativeGoldHelperReceiptFrames.Valid blockTables retainedParameters 18 (helpers 6 false).1.progress :=
  NativeGoldHelperReceiptFrames.trace
    (NativeGoldHelperVerification.loop_trace blockTables retainedParameters 18 (select false) 6 calls ⟨parent,(),[]⟩ NativePcsClaimSmoke.Canonical.world)
    (by decide +kernel) (by decide +kernel) ⟨parent_framed,by simp⟩
example : NativeGoldHelperReceiptFrames.Valid blockTables retainedParameters 18 (helpers 6 false).1.progress := completed
example : (SingleOpeningColumnLaw.payload HasteBootsHelperReceiptFramingSmoke.receipt.call.opening).length < TranscriptFrame.lengthLimit :=
  (completed.2 _ (List.getElem_mem (by decide +kernel))).2
/-- A later stopped packet preserves the original accepted receipt and its bounds. -/
example : NativeGoldHelperReceiptFrames.Valid blockTables retainedParameters 18 repeated.1.progress ∧ repeated.1.progress.receipts.length = 1 := by
  constructor
  · exact NativeGoldHelperReceiptFrames.trace
      (NativeGoldHelperVerification.loop_trace blockTables retainedParameters 18 (select false) 6 (calls++calls) ⟨parent,(),[]⟩ NativePcsClaimSmoke.Canonical.world)
      (by decide +kernel) (by decide +kernel) ⟨parent_framed,by simp⟩
  · decide +kernel
/-- Cancellation adds no accepted receipt and still retains the original framed parent. -/
example : NativeGoldHelperReceiptFrames.Valid blockTables retainedParameters 18 (helpers 6 true).1.progress ∧ (helpers 6 true).1.progress.receipts = [] := by
  constructor
  · exact NativeGoldHelperReceiptFrames.trace
      (NativeGoldHelperVerification.loop_trace blockTables retainedParameters 18 (select true) 6 calls ⟨parent,(),[]⟩ NativePcsClaimSmoke.Canonical.world)
      (by decide +kernel) (by decide +kernel) ⟨parent_framed,by simp⟩
  · decide +kernel
end HelperReceiptFramesCases
end
