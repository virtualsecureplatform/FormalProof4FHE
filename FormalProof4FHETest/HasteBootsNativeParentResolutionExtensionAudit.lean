module
import all FormalProof4FHE.HasteBoots.NativeParentResolutionExtension
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsProgramSourceReadCutAudit
import FormalProof4FHE.HasteBoots.NativePrimeIndexExtension

/-- info: 'FormalProof4FHE.HasteBoots.NativeParentResolutionExtension.quote' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeParentResolutionExtension.quote

/-- info: 'FormalProof4FHE.HasteBoots.NativeParentResolutionExtension.active' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeParentResolutionExtension.active

/-- info: 'FormalProof4FHE.HasteBoots.NativeParentResolutionExtension.roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeParentResolutionExtension.roots

/-- info: 'FormalProof4FHE.HasteBoots.NativeParentResolutionExtension.resolved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeParentResolutionExtension.resolved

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
  requires ``FormalProof4FHE.HasteBoots.NativeParentResolutionExtension.quote
    [``FormalProof4FHE.HasteBoots.NativeChildSeedView.quote_sound,
     ``FormalProof4FHE.HasteBoots.NativeTranscriptExtension.Extends.frames]
  requires ``FormalProof4FHE.HasteBoots.NativeParentResolutionExtension.active
    [``FormalProof4FHE.HasteBoots.NativeParentResolutionExtension.quote,
     ``FormalProof4FHE.HasteBoots.NativeParentLedger.active]
  requires ``FormalProof4FHE.HasteBoots.NativeParentResolutionExtension.roots
    [``FormalProof4FHE.HasteBoots.NativeTranscriptExtension.Extends.roots]
  requires ``FormalProof4FHE.HasteBoots.NativeParentResolutionExtension.resolved
    [``FormalProof4FHE.HasteBoots.NativeRootExtensionMentions.direct,
     ``FormalProof4FHE.HasteBoots.NativeParentResolutionExtension.active,
     ``FormalProof4FHE.HasteBoots.NativeParentResolutionExtension.roots,
     ``FormalProof4FHE.HasteBoots.NativeParentLedger.resolve_source,
     ``FormalProof4FHE.HasteBoots.NativeParentLedger.resolve_helper]
  for name in [``FormalProof4FHE.HasteBoots.NativeParentResolutionExtension.quote,``FormalProof4FHE.HasteBoots.NativeParentResolutionExtension.active,``FormalProof4FHE.HasteBoots.NativeParentResolutionExtension.roots,``FormalProof4FHE.HasteBoots.NativeParentResolutionExtension.resolved] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound,
        `FormalProof4FHE.HasteBoots.NativeGoldHelperFraming.trace_extension, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.of_bytes,
        `FormalProof4FHE.HasteBoots.NativePBS.evaluate, `FormalProof4FHE.HasteBoots.NativeKeySwitch.switch] do
      unless counts.getD forbidden 0 = 0 do
        throwError "checked native framing uses an independent proof-size domain, probability theorem or obsolete arithmetic"

noncomputable section
namespace NativeParentResolutionExtensionCases
open FormalProof4FHE.HasteBoots
open InheritedProgramSourceCases (childInput childFrames childValid program world resolved parentInput quote)
open SourceHistoryReadCutCases (context root)
private def before : NativeTranscript.Transcript := ⟨childInput,fun _ => 0⟩
private def after := (NativePrimeRequest.phase NativeFields.goldilocksModulus before .vector [9] 1).pending
private theorem framed : NativeTranscriptFraming.Framed before := ⟨childFrames,rfl,childValid⟩
private theorem extension : NativeTranscriptExtension.Extends before after :=
  (NativePrimeIndexExtension.prime_prepare before .vector).trans
    (NativeTranscriptExtension.beginField _ [9] NativeFields.goldilocksModulus 1 (by decide +kernel))
private def state := ((OracleProgram.runPrefix 2 program world).run.2).foldl NativeParentHistory.record
  (NativeParentLedger.empty,NativeShakeCache.empty)
-- The quote stays in its original header slot through the real typed headers.
example : NativeChildSeedView.quote after.input = some (InputIndexedOracle.block world parentInput 0 64) :=
  NativeParentResolutionExtension.quote extension _ quote
example : (NativeParentLedger.active state.1 state.2 before.input).Sublist
    (NativeParentLedger.active state.1 state.2 after.input) :=
  NativeParentResolutionExtension.active state.1 state.2 extension
-- A source inherited using the actual partial old cache remains resolved.
example : (context,root) ∈ NativeParentLedger.resolve state.1 state.2 after.input :=
  NativeParentResolutionExtension.resolved state.1 state.2 framed extension (context,root) resolved
example : (NativeParentLedger.roots before.input).Sublist (NativeParentLedger.roots after.input) :=
  NativeParentResolutionExtension.roots framed extension
end NativeParentResolutionExtensionCases
end
