module
import all FormalProof4FHE.HasteBoots.NativeGoldSingleEqualitySources
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsSourceHistoryReadCutAudit
import all FormalProof4FHETest.HasteBootsNativeGoldSingleEqualityHistoryAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleEqualitySources.usize_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleEqualitySources.usize_length

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleEqualitySources.product_shape_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleEqualitySources.product_shape_fits

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleEqualitySources.request_extends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleEqualitySources.request_extends

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleEqualitySources.parent_sources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleEqualitySources.parent_sources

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualitySources.usize_length
    [``FormalProof4FHE.HasteBoots.NativeUsizeMessage.encode,
     ``FormalProof4FHE.HasteBoots.TranscriptFrame.littleEndian_length]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualitySources.product_shape_fits
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedShape.shape_encode,
     ``FormalProof4FHE.HasteBoots.NativeGoldMonomialWire.productShape,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualitySources.usize_length]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualitySources.request_extends
    [``FormalProof4FHE.HasteBoots.NativeTranscriptExtension.absorb,
     ``FormalProof4FHE.HasteBoots.NativePrimeIndexExtension.prime_prepare,
     ``FormalProof4FHE.HasteBoots.NativeTranscriptExtension.beginField]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualitySources.parent_sources
    [``FormalProof4FHE.HasteBoots.NativeRootExtensionMentions.direct,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualitySources.request_extends]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualitySources.usize_length,``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualitySources.product_shape_fits,``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualitySources.request_extends,``FormalProof4FHE.HasteBoots.NativeGoldSingleEqualitySources.parent_sources] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound,
        `FormalProof4FHE.HasteBoots.PackedSumcheckProbability.all_agree_bound, `FormalProof4FHE.HasteBoots.GoldEqualityPointLaw.assemble] do
      unless counts.getD forbidden 0 = 0 do
        throwError "pre-read source association must not assume adaptive uniformity or extension-field sampling"

namespace NativeGoldSingleEqualitySourcesCases
open FormalProof4FHE.HasteBoots
open NativeGoldEqualityCases (shape proof world claimsOf finished_of_flag)
open SourceHistoryReadCutCases (parent parent_framed)
private def machine := (NativeGoldSingleZeroVerifier.execute shape proof 21
  (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1
private def output := claimsOf machine.inner.control
private theorem finished : machine.inner.control = .finished output :=
  finished_of_flag machine.inner.control (by decide +kernel)
private theorem raw_from_machine (parent : NativeTranscript.Transcript) (shape : NativeGoldPackedShape.Shape)
    (proof : NativeGoldPackedZeroWire.Instance) (fuel : ℕ) (world : InputIndexedOracle.World)
    (machine : NativeGoldSingleZeroVerifier.Machine)
    (machineAt : machine = (NativeGoldSingleZeroVerifier.execute shape proof fuel (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1)
    (output : List NativeGoldPackedZeroVerifier.Subclaim) (finished : machine.inner.control = .finished output) :
    ∃ draw points, NativeGoldSingleEqualityData.Facts world parent shape machine.inner draw points := by
  subst machine
  exact NativeGoldSingleEqualityData.initialized parent shape proof fuel world output finished
-- Source ancestry is derived from this actual completed single execution.
example : ∃ draw points, NativeGoldSingleEqualityData.Facts world parent shape machine.inner draw points ∧
    (NativeParentLedger.direct parent.input).Sublist
      (NativeParentLedger.direct (NativeGoldPackedZeroFieldInvariant.fieldPhase draw.request).pending.input) := by
  obtain ⟨draw,points,facts⟩ := raw_from_machine parent shape proof 21 world machine rfl output finished
  exact ⟨draw,points,facts,NativeGoldSingleEqualitySources.parent_sources parent shape draw.request facts.header (by decide +kernel) parent_framed⟩
example : (NativeUsizeMessage.encode (⟨2^64-1,by omega⟩ : NativeUsizeMessage.Usize)).length = 9 := by decide +kernel
example : (NativeUsizeMessage.encode (251 : NativeUsizeMessage.Usize)).length = 3 := by decide +kernel
end NativeGoldSingleEqualitySourcesCases
