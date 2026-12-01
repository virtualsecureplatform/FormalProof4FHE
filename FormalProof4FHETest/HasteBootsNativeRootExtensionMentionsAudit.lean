module
import all FormalProof4FHE.HasteBoots.NativeRootExtensionMentions
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsSourceHistoryReadCutAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeRootExtensionMentions.prefix_mentions' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeRootExtensionMentions.prefix_mentions

/-- info: 'FormalProof4FHE.HasteBoots.NativeRootExtensionMentions.direct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeRootExtensionMentions.direct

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
  requires ``FormalProof4FHE.HasteBoots.NativeRootExtensionMentions.prefix_mentions
    [``FormalProof4FHE.HasteBoots.NativeRootInputView.mentions,
     ``FormalProof4FHE.HasteBoots.NativeRootInputView.single]
  requires ``FormalProof4FHE.HasteBoots.NativeRootExtensionMentions.direct
    [``FormalProof4FHE.HasteBoots.NativeTranscriptExtension.Extends.frames,
     ``FormalProof4FHE.HasteBoots.NativeRootExtensionMentions.prefix_mentions,
     ``FormalProof4FHE.HasteBoots.NativeRootInputView.raw]
  for name in [``FormalProof4FHE.HasteBoots.NativeRootExtensionMentions.prefix_mentions,``FormalProof4FHE.HasteBoots.NativeRootExtensionMentions.direct] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound,
        `FormalProof4FHE.HasteBoots.PackedSumcheckProbability.all_agree_bound, `FormalProof4FHE.HasteBoots.GoldEqualityPointLaw.assemble] do
      unless counts.getD forbidden 0 = 0 do
        throwError "pre-read source association must not assume adaptive uniformity or extension-field sampling"

namespace NativeRootExtensionMentionsCases
open FormalProof4FHE.HasteBoots
open SourceHistoryReadCutCases
private def query : NativeGoldPcsWire.Query := ⟨[],by decide⟩
private def values : NativeLookupRequestWire.Row := ⟨[],by decide⟩
private def contextFrame : TranscriptFrame.Frame := ⟨1,NativeTranscript.utf8 "mw brakedown row-code v2",List.ofFn context⟩
private def openingFrame : TranscriptFrame.Frame := ⟨1,NativeTranscript.utf8 "mw commitment and query",NativeGoldPcsWire.opening root query values⟩
private def extra : TranscriptFrame.Frame := ⟨1,[],[]⟩
example : (NativeRootInputView.mentions [contextFrame]).length = 0 := by decide +kernel
-- Appending the opening creates a new adjacent pair at the boundary.
example : (NativeRootInputView.mentions [contextFrame,openingFrame]).length = 1 := by decide +kernel
example : ((NativeRootInputView.mentions [contextFrame,openingFrame,extra]).map (fun key => key.2 0)) = [2] := by decide +kernel
example : ((NativeRootInputView.mentions [frame,extra]).map (fun key => key.2 0)) = [2,2] := by decide +kernel
example : (NativeRootInputView.mentions [contextFrame,openingFrame]).Sublist
    (NativeRootInputView.mentions [contextFrame,openingFrame,extra]) :=
  NativeRootExtensionMentions.prefix_mentions [contextFrame,openingFrame] [extra]
end NativeRootExtensionMentionsCases
