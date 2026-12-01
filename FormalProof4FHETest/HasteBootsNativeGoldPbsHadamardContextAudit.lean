module
import all FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext.Input' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext.Input

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext.Runtime' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext.Runtime

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext.Built' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext.Built

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext.double' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext.double

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext.double_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext.double_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext.construct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext.construct

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext.construct_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext.construct_spec

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext.counts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext.counts

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext.original_evaluation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext.original_evaluation

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext.original_key' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext.original_key

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext.initialized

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext.construct
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.count,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext.double,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardShape.build,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardSources.build]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext.counts
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext.construct_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsDigits.count_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardShape.build_spec,
     ``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardSources.source_count]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext.counts,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted.opening_count,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted.source_origin,
     ``FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted.algebra_contract]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext.initialized] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial, `MvPolynomial,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroProgress.Valid,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.Contract,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Trace,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized PBS gate assumes an independent schema, geometry, draw, authentication or security certificate"
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativeGoldPackedZeroVerifier.execute,
        `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.returned] do
      unless counts.getD forbidden 0 = 0 do
        throwError "single PBS gate uses an initialized batch execution endpoint"

namespace NativeGoldPbsHadamardContextCases
open FormalProof4FHE.HasteBoots
open NativeGoldPbsHadamardContext
private def code : NativeGoldBlockCode.Stored := ⟨2,1,2,32,NativeBrakedownContext.modulus,1⟩
private def params : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored := ⟨19,4,9,544,code⟩
private def evaluationRoots : NativePrefixCodec.Vector NativeRootMessage.Digest :=
  ⟨List.replicate 17 (fun _ => 7),by change 17 < 2^64; decide⟩
private def keyRoots : NativePrefixCodec.Vector NativeRootMessage.Digest :=
  ⟨List.replicate 16 (fun _ => 9),by change 16 < 2^64; decide⟩
private def input : Input := ⟨8,2097152,1,params,params,params,evaluationRoots,keyRoots⟩
private def row : NativeGoldPackedZeroWire.Row := ⟨[0,0,0,0],by decide⟩
private def opening : NativeGoldPcsOpening.Opening := ⟨⟨[],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩⟩
private def runtime : Runtime :=
  ⟨⟨fun _ => false,fun _ => false,fun _ => none⟩,⟨[42],fun _ => 0⟩,
    ⟨⟨⟨[],by decide⟩,⟨[],by decide⟩⟩,⟨List.replicate 33 row,by change 33 < 2^64; decide⟩,
      ⟨List.replicate 33 opening,by change 33 < 2^64; decide⟩⟩,0,0,0⟩
private def built : Built := (construct input runtime).get (by decide +kernel)
example : (built.digits.val,built.pairs.val,built.context.shape.numFactors.val,built.context.sources.val.length) =
    (8,16,33,33) := by decide +kernel
example : built.context.sources.val.map (fun source => source.root 0) =
    (List.replicate 16 [7,9]).flatten ++ [7] := by decide +kernel
example : NativeGoldRelationPreflight.initialCheck built.context.shape built.context.sources
    built.context.proof.values built.context.proof.openings.val.length = true := by decide +kernel
example : (construct {input with bits := 0} runtime).isNone = true := by decide +kernel
example : (construct {input with evaluationRoots := keyRoots} runtime).isNone = true := by decide +kernel
example : (construct {input with keyRoots := evaluationRoots} runtime).isNone = true := by decide +kernel
private def world : InputIndexedOracle.World := fun _ => 0
private def choose : NativeGoldPcsProgram.Scheduler Unit := fun _ _ memory => .pure (none,memory)
private def badRuntime : Runtime := {runtime with proof.openings := ⟨[],by decide⟩}
private def badBuilt : Built := (construct input badRuntime).get (by decide +kernel)
private def earlyRejected : Bool := match
    (OracleProgram.run (NativeGoldRelationVerification.program badBuilt.context choose ()) world).run.1 with
  | .preflight _ => true
  | _ => false
example : earlyRejected = true := by decide +kernel
example : (OracleProgram.run (NativeGoldRelationVerification.program badBuilt.context choose ()) world).run.2 = [] := by decide +kernel
end NativeGoldPbsHadamardContextCases
