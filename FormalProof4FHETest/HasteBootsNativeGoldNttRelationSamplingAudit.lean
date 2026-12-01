module
import all FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit
import all FormalProof4FHETest.HasteBootsNativeGoldNttRelationWireAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.Request' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.Request

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.sample' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.sample

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.sample_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.sample_add

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.Draw' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.Draw

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.Draw.values' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.Draw.values

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.Compression' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.Compression

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.Compression.pairs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.Compression.pairs

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.compressionRequest' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.compressionRequest

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.step

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.compress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.compress

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.resumeCompression' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.resumeCompression

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.Checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.Checked

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.step_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.step_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.compress_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.compress_trace

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.Trace.completed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.Trace.completed

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.Trace.requests' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.Trace.requests

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.Prepared' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.Prepared

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.afterCompression' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.afterCompression

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.afterRows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.afterRows

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.resumeRows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.resumeRows

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.rowRequest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.rowRequest

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.rowRequest_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.rowRequest_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.program

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.afterCompression_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.afterCompression_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.afterRows_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.afterRows_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.program_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.program_origin

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.initialized

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.initialized_requests' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.initialized_requests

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.sample
    [``FormalProof4FHE.HasteBoots.NativePrimeRequest.request]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.sample_add
    [``FormalProof4FHE.HasteBoots.NativePrimeRequest.request_add]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.compress
    [``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.sample,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.step]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.step
    [``FormalProof4FHE.HasteBoots.NativeGoldPackedChallengePair.challengePair]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.resumeCompression
    [``FormalProof4FHE.HasteBoots.NativeFieldVector.drive,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.step,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.compress]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.afterRows
    [``FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.folded,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationData.check,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.compress]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.program
    [``FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire.binding,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.rowRequest,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.sample,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.afterRows]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.program_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.compress_trace,
     ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.Trace.completed]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.initialized,``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.initialized_requests] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial, `MvPolynomial, `IsPrimitiveRoot,
              `FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldPbsNttLoop.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.Contract,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized NTT endpoint assumes an independent transform, geometry, draw, authentication or security certificate"

namespace NativeGoldNttSamplingCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsEntryCases
open NativeGoldNttCases
open NativeGoldNttRelationSampling
private def bound : NativeGoldNttRelationWire.Bound := ⟨1,(digest,digest),parent⟩
example : (rowRequest shape bound).map (fun r => r.count.val) = some 44 := by decide +kernel
private def initial : Compression := ⟨parent,[]⟩
private def stopped : Result := (OracleProgram.run (compress shape 0 8 initial) world).run.1
private def summary (result : Result) : Nat × Nat × Nat := match result with
  | .suspended before request _ remaining => (before.entries.length,request.count.val,remaining)
  | _ => (99,99,99)
example : summary stopped = (0,4,7) := by decide +kernel
example : (OracleProgram.run (compress shape 0 8 initial) world).run.2.length = 1 := by decide +kernel
example : (compressionRequest shape parent).label = NativeTranscript.utf8 "packed NTT coefficient compression" := rfl
example : (OracleProgram.run (compress shape 0 0 initial) world).run.2 = [] := rfl
example : (OracleProgram.run (compress shape 0 0 initial) world).run.1 = .done initial := rfl
private def request : Request := ⟨parent,[6],4⟩
example : (OracleProgram.run (sample (0+1) request) world).run =
    let earlier := (OracleProgram.run (sample 0 request) world).run
    let later := (OracleProgram.run (NativeFieldVector.resume NativeFields.goldilocksModulus 1 earlier.1) world).run
    (later.1,earlier.2++later.2) := sample_add _ _ _ _
end NativeGoldNttSamplingCases
