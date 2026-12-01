module
import all FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView
import Lean

import all FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseTrace
import all Init.Data.String.Defs

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.State' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.State

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.binding' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.binding

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.update' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.update

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.scan' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.scan

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.fromInput' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.fromInput

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.scan_binding' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.scan_binding

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.request_from' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.request_from

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.receipt_from' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.receipt_from

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.completed_from' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.completed_from

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.request_scan' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.request_scan

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.completed_scan' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.completed_scan

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.from_encoded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.from_encoded

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.unique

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.binding
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearWire.payload]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.update
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearMessage.label]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.scan
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.update]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.fromInput
    [``FormalProof4FHE.HasteBoots.TranscriptFrame.decodeAll]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.request_from
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseFrames.requestFrames]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.receipt_from
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseFrames.receiptFrame]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.completed_from
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.request_from, ``FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.receipt_from]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.from_encoded
    [``FormalProof4FHE.HasteBoots.TranscriptFrame.decodeAll_encodeMany]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView.unique
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearRootView.payload, ``FormalProof4FHE.HasteBoots.NativeExactCodec.read_encode]

namespace NativeLinearViewCases
open FormalProof4FHE.HasteBoots
open NativeGoldLinearFrameView
private def digest : NativeRootMessage.Digest := fun _ => 0
private def keys : NativePrefixCodec.Vector NativeCanonicalLookupWire.Source :=
  ⟨[(digest,digest),(digest,digest)],by decide⟩
private def relations : NativeGoldLinearWire.Relations := ⟨[⟨[(0,0),(1,1),(0,0)],by decide⟩],by decide⟩
private def otherRelations : NativeGoldLinearWire.Relations := ⟨[],by decide⟩
private def current := binding keys relations
private def old := binding keys otherRelations
private def requests := NativeGoldLinearPhaseFrames.requestFrames 1
-- A later actual binding resets the phase ordinal and replaces the relation vector.
example : scan ([old]++requests++[current]++requests) = some (current,1) := by decide +kernel
-- Frame-looking bytes inside a receipt payload are opaque, even with a binding label.
private def embedded : TranscriptFrame.Frame := ⟨5,NativeGoldLinearMessage.label,TranscriptFrame.encode old⟩
example : scan ([current]++requests++[embedded]) = some (current,1) := by decide +kernel
-- The same label at kind 4 advances the ordinal instead of selecting a new binding.
example : update (some (current,7)) ⟨4,NativeGoldLinearMessage.label,[]⟩ = some (current,8) := by decide +kernel
-- Ordered duplicate sources, zero coefficients and repeated term indices survive the wire codec.
example : (NativeExactCodec.read NativeGoldLinearMessage.codec current.message).map
    (fun data => (data.1.val.map (fun key => (key.1 0,key.2 0)),
      data.2.val.map (fun relation => relation.val.map (fun term => (term.1.val,term.2.val))))) =
    some ([(0,0),(0,0)],[[(0,0),(1,1),(0,0)]]) := by decide +kernel
private def world : InputIndexedOracle.World := fun _ => 0
private def parent : NativeTranscript.Transcript := ⟨TranscriptFrame.encodeMany [current],digest⟩
private def start : NativeGoldNttRelationSampling.Compression := ⟨parent,[]⟩
private def result := (OracleProgram.run (NativeGoldLinearSampling.compress 1 1 2 start) world).run.1
private def after : NativeGoldNttRelationSampling.Compression :=
  match result with | .done progress => progress | _ => start
private def views := after.entries.map (fun entry => fromInput (NativeGoldLinearPhaseTrace.pending entry).input)
-- Equal coefficient bytes in successive actual draws do not collapse their phase inputs.
example : views = [some (current,1),some (current,2)] := by decide +kernel
example : (after.entries.map (fun entry => entry.1.values)) = [[0],[0]] := by decide +kernel
example : (after.entries.map (fun entry => (NativeGoldLinearPhaseTrace.pending entry).input)).Nodup := by decide +kernel
-- A prefilled earlier entry is not counted as a new phase after the current binding.
private def prefilled : NativeGoldNttRelationSampling.Compression := ⟨parent,after.entries.take 1⟩
private def withOld : NativeGoldNttRelationSampling.Compression :=
  match (OracleProgram.run (NativeGoldLinearSampling.compress 1 1 2 prefilled) world).run.1 with
  | .done progress => progress | _ => prefilled
example : (withOld.entries.drop 1).map (fun entry => fromInput (NativeGoldLinearPhaseTrace.pending entry).input) =
    [some (current,1),some (current,2)] := by decide +kernel
end NativeLinearViewCases
