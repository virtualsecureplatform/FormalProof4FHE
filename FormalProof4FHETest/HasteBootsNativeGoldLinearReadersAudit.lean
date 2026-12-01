module
import all FormalProof4FHE.HasteBoots.NativeGoldLinearReaders
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearReaders.Reader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearReaders.Reader

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearReaders.Reader.mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearReaders.Reader.mono

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearReaders.entries_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearReaders.entries_prefix

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearReaders.readers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearReaders.readers

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearReaders.compress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearReaders.compress

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearReaders.Reader.mk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearReaders.Reader.mk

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaders.Reader.mono
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearReaders.Reader.observed, ``List.Sublist.trans]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaders.entries_prefix
    [``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.step_spec]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaders.readers
    [``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.step_spec, ``FormalProof4FHE.HasteBoots.NativePrimeIndexExtension.prime_finished, ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaders.entries_prefix]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaders.compress
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearSampling.compress_trace, ``FormalProof4FHE.HasteBoots.NativeGoldLinearSampling.Trace.completed, ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaders.readers]
  let declaration ← getConstInfo ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaders.Reader.mk
  let counts := constants declaration.type
  for dependency in [``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.Compression.entries,
      ``List.take, ``FormalProof4FHE.HasteBoots.NativeTranscriptExtension.Extends,
      ``FormalProof4FHE.HasteBoots.NativeGoldLinearSampling.request,
      ``FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling.Checked, ``FormalProof4FHE.HasteBoots.OracleProgram.run] do
    unless counts.getD dependency 0 > 0 do
      throwError "ordered reader constructor lost its exact ordinal, prior state, request or actual log"
  liftTermElabM do
    forallTelescope declaration.type fun arguments _ => do
      unless arguments.size == 16 do
        throwError "ordered reader constructor must retain its seven indices and nine original fields"

namespace LinearReaderOrdinalCases
open FormalProof4FHE.HasteBoots
private def world : InputIndexedOracle.World := fun _ => 0
private def parent : NativeTranscript.Transcript := ⟨[],fun _ => 0⟩
private def start : NativeGoldNttRelationSampling.Compression := ⟨parent,[]⟩
private def seed : NativeGoldNttRelationSampling.Compression :=
  match (OracleProgram.run (NativeGoldLinearSampling.compress 1 1 1 start) world).run.1 with
  | .done after => after
  | _ => start
-- Keep an old entry identical to the next produced entry, at a different
-- ordinal. The sampler request depends on parent, not the prefilled list.
private def before : NativeGoldNttRelationSampling.Compression := ⟨parent,seed.entries⟩
private def result := (OracleProgram.run (NativeGoldLinearSampling.compress 1 1 2 before) world).run.1
private def after : NativeGoldNttRelationSampling.Compression :=
  match result with | .done after => after | _ => before
private theorem completed : result = .done after := by
  have success : (match result with | .done _ => true | _ => false) = true := by decide +kernel
  cases found : result with
  | done progress => simp only [after,found]
  | suspended => simp only [found] at success; contradiction
  | invalid => simp only [found] at success; contradiction
example : before.entries.length = 1 ∧ after.entries.length = 3 := by decide +kernel
example : after.entries[0]? = after.entries[1]? := by rfl
example : Nonempty (NativeGoldLinearReaders.Reader 1 1 world before.parent after
    (OracleProgram.run (NativeGoldLinearSampling.compress 1 1 2 before) world).run.2 1) := by
  simpa only [show before.entries.length = 1 by decide +kernel,Nat.add_zero] using
    NativeGoldLinearReaders.compress 1 1 2 before world after completed ⟨0,by decide⟩
example : Nonempty (NativeGoldLinearReaders.Reader 1 1 world before.parent after
    (OracleProgram.run (NativeGoldLinearSampling.compress 1 1 2 before) world).run.2 2) := by
  simpa only [show before.entries.length = 1 by decide +kernel] using
    NativeGoldLinearReaders.compress 1 1 2 before world after completed ⟨1,by decide⟩
-- A zero candidate prefix and an all-rejected prefix do not invent a draw.
private def status (result : NativeGoldNttRelationSampling.Result) : Nat × Nat × Nat :=
  match result with
  | .done after => (1,after.entries.length,0)
  | .suspended before _ state _ => (0,before.entries.length,state.phase.consumed.length)
  | .invalid _ _ => (2,0,0)
example : status (OracleProgram.run (NativeGoldLinearSampling.compress 1 0 1 start) world).run.1 = (0,0,0) := by decide +kernel
example : status (OracleProgram.run (NativeGoldLinearSampling.compress 1 2 1 start) (fun _ => 255)).run.1 = (0,0,16) := by decide +kernel
end LinearReaderOrdinalCases
