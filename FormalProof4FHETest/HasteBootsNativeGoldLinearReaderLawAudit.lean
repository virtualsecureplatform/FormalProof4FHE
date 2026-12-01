module
import all FormalProof4FHE.HasteBoots.NativeGoldLinearReaderLaw
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearReaderLaw.samplerState' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearReaderLaw.samplerState

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearReaderLaw.values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearReaderLaw.values

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearReaderLaw.conditional_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearReaderLaw.conditional_uniform

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearReaderLaw.eventual_le_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearReaderLaw.eventual_le_uniform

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaderLaw.samplerState
    [``FormalProof4FHE.HasteBoots.CheckpointExecution.empty, ``FormalProof4FHE.HasteBoots.JointHashCache.project]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaderLaw.values
    [``FormalProof4FHE.HasteBoots.NativeFieldVectorLaw.finished_values, ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaders.Reader.checked, ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaders.Reader.requested]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaderLaw.conditional_uniform
    [``FormalProof4FHE.HasteBoots.NativeFieldVectorLaw.conditional_uniform, ``FormalProof4FHE.HasteBoots.OracleProgram.prefix_replay, ``FormalProof4FHE.HasteBoots.CausalStreamExposure.firstRead_fresh, ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaderLaw.samplerState]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaderLaw.eventual_le_uniform
    [``FormalProof4FHE.HasteBoots.NativeFieldVectorLaw.eventual_le_uniform, ``FormalProof4FHE.HasteBoots.OracleProgram.prefix_replay, ``FormalProof4FHE.HasteBoots.CausalStreamExposure.firstRead_fresh, ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaderLaw.samplerState]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldLinearReaderLaw.conditional_uniform,
      ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaderLaw.eventual_le_uniform] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.FreshShakeTail.Fresh,
              `FormalProof4FHE.HasteBoots.ObservationReplay.Replayable, `CheckpointExecution.State] do
            unless counts.getD forbidden 0 == 0 do
              throwError "native reader law must derive actual cache freshness, replay and hash monitor"

namespace LinearReaderFirstLawCases
open FormalProof4FHE.HasteBoots
open NativeGoldLinearReaders (Reader)
open InputIndexedOracle (World Input)
open OracleProgram (Program run runPrefix)
private def program (input : Input) : Program Unit :=
  .hash [7] (fun _ => .read input 99 1 (fun _ => .hash [8] (fun _ => .read input 0 8 (fun _ => .pure ()))))
private def first (world : World) (input : Input) : ProgramFirstStreamRead.First (program input) world input :=
  ⟨1,99,1,(fun _ => .hash [8] (fun _ => .read input 0 8 (fun _ => .pure ()))),rfl,rfl,rfl,by decide,rfl⟩
-- An offset-99 first read leaves every byte fresh in the preceding cache,
-- including offset zero used by the actual canonical coefficient collector.
example {width : NativeUsizeMessage.Usize} {fuel : Nat} {world : World} {base : NativeTranscript.Transcript}
    {after : NativeGoldNttRelationSampling.Compression} {log : List NativeTranscript.Observation} {ordinal : Nat}
    (reader : Reader width fuel world base after log ordinal) :
    FreshShakeTail.Fresh (NativeShakeKernel.observed
      (runPrefix 1 (program (NativeGoldLinearReaderCuts.phase reader).pending.input) world).run.2 world)
      (NativeGoldLinearReaderCuts.phase reader).pending.input 0 :=
  NativeGoldLinearReaderCuts.first_fresh _ reader (first world _)
-- The pre-read monitor still retains the earlier hash query; freshness
-- of this SHAKE input does not reset the rest of the mixed-oracle cache.
example {width : NativeUsizeMessage.Usize} {fuel : Nat} {world : World} {base : NativeTranscript.Transcript}
    {after : NativeGoldNttRelationSampling.Compression} {log : List NativeTranscript.Observation} {ordinal : Nat}
    (reader : Reader width fuel world base after log ordinal) :
    [7] ∈ (NativeGoldLinearReaderLaw.samplerState
      (runPrefix 1 (program (NativeGoldLinearReaderCuts.phase reader).pending.input) world).run.2).hash.keys := by
  change [7] ∈ (JointHashCache.project [.hash [7] (List.ofFn (InputIndexedOracle.sha512 world [7]))]).keys
  rw [JointHashCache.project_keys]
  simp [JointHashCache.hashInputs]
end LinearReaderFirstLawCases
