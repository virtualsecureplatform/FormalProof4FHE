module
import all FormalProof4FHE.HasteBoots.ProgramSeedSourceReadCut
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsProgramSourceReadCutAudit
import all FormalProof4FHE.HasteBoots.NativeLookupScalarFirstRead

/-- info: 'FormalProof4FHE.HasteBoots.ProgramSeedSourceReadCut.resolved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ProgramSeedSourceReadCut.resolved

/-- info: 'FormalProof4FHE.HasteBoots.ProgramSeedSourceReadCut.entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ProgramSeedSourceReadCut.entries

/-- info: 'FormalProof4FHE.HasteBoots.ProgramSeedSourceReadCut.owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ProgramSeedSourceReadCut.owner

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
  requires ``FormalProof4FHE.HasteBoots.ProgramSeedSourceReadCut.resolved
    [``FormalProof4FHE.HasteBoots.NativeForkAncestry.program_before_quote,
     ``FormalProof4FHE.HasteBoots.NativeSeedAncestry.known_resolves,
     ``FormalProof4FHE.HasteBoots.OracleProgram.prefix_replay]
  requires ``FormalProof4FHE.HasteBoots.ProgramSeedSourceReadCut.entries
    [``FormalProof4FHE.HasteBoots.ProgramSeedSourceReadCut.resolved,
     ``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.first_entries]
  requires ``FormalProof4FHE.HasteBoots.ProgramSeedSourceReadCut.owner
    [``FormalProof4FHE.HasteBoots.ProgramSeedSourceReadCut.entries,
     ``FormalProof4FHE.HasteBoots.ProgramSourceReadCut.first_logs]
  for name in [``FormalProof4FHE.HasteBoots.ProgramSeedSourceReadCut.resolved,``FormalProof4FHE.HasteBoots.ProgramSeedSourceReadCut.entries,``FormalProof4FHE.HasteBoots.ProgramSeedSourceReadCut.owner] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.ScalarProofFraming.roundDomain_of_bytes, `FormalProof4FHE.HasteBoots.SharedProofSerializationDomain.of_bytes, `FormalProof4FHE.HasteBoots.NativePBS.evaluate, `FormalProof4FHE.HasteBoots.NativeKeySwitch.switch, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound] do
      unless counts.getD forbidden 0 = 0 do
        throwError "first-read source selection uses independent proof bytes, probability claims or obsolete arithmetic"

noncomputable section
namespace SeedSourceReadCutCases
open FormalProof4FHE.HasteBoots
open InputIndexedOracle (Input World)
open OracleProgram (Program run runPrefix)
open InheritedProgramSourceCases (world parentInput childInput parentFrames parsed mentioned quote program first)
open SourceHistoryReadCutCases (context root)
private theorem realized : ∃ index, NativeSeedAncestry.Realized world (run program world).run.2 parentInput index (.source (context,root)) :=
  NativeSeedAncestry.direct_of_read world (run program world).run.2 parentInput parentFrames parsed (.source (context,root)) mentioned
    0 [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
example : (first.position,first.offset,first.count) = (2,99,1) := rfl
example : ((context,root),SourceHistoryOwnerLog.selected (runPrefix first.position program world).run.2 context root) ∈
    ProgramSourceReadCut.entries program first.position world ∨ SeedQuoteOrder.Bad OracleProgramMachine.step program world := by
  obtain ⟨index,ancestry⟩ := realized
  exact ProgramSeedSourceReadCut.entries program world childInput first ancestry quote (context,root) (List.mem_singleton_self _)
example : NativeLookupScalarFirstRead.AtFirst program world childInput (context,root) ∨ SeedQuoteOrder.Bad OracleProgramMachine.step program world := by
  obtain ⟨index,ancestry⟩ := realized
  rcases ProgramSeedSourceReadCut.owner (fun _ => 0) program world childInput first ancestry quote (context,root) (List.mem_singleton_self _) with selected | bad
  · exact Or.inl ⟨first,selected⟩
  · exact Or.inr bad
private def early : Program Unit := .read childInput 1000000 1 (fun _ =>
  .start parentInput (.read parentInput 0 1 (fun _ => .read childInput 99 1 (fun _ => .pure ()))))
private def earlyFirst : ProgramFirstStreamRead.First early world childInput :=
  ⟨0,1000000,1,_,rfl,rfl,by decide +kernel,by decide +kernel,rfl⟩
private theorem earlyRealized : ∃ index, NativeSeedAncestry.Realized world (run early world).run.2 parentInput index (.source (context,root)) :=
  NativeSeedAncestry.direct_of_read world (run early world).run.2 parentInput parentFrames parsed (.source (context,root)) mentioned
    0 [0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
example : (earlyFirst.position,earlyFirst.offset) = (0,1000000) := rfl
example : ProgramSourceReadCut.entries early earlyFirst.position world = [] := by decide +kernel
example : SeedQuoteOrder.Bad OracleProgramMachine.step early world := by
  obtain ⟨index,ancestry⟩ := earlyRealized
  rcases ProgramSeedSourceReadCut.resolved early world childInput earlyFirst ancestry quote (context,root) (List.mem_singleton_self _) with impossible | bad
  · have empty : ProgramSourceReadCut.sourceKeys [] childInput = [] := by decide +kernel
    change (context,root) ∈ ProgramSourceReadCut.sourceKeys [] childInput at impossible
    rw [empty] at impossible
    cases impossible
  · exact bad
private def zeroEarly : Program Unit := .read childInput 777 0 (fun _ => program)
private def afterZero : ProgramFirstStreamRead.First zeroEarly world childInput :=
  ⟨3,99,1,(fun _ => .pure ()),rfl,rfl,by decide +kernel,by decide +kernel,rfl⟩
example : (afterZero.position,afterZero.offset,afterZero.count) = (3,99,1) := rfl
example : ProgramSourceReadCut.entries zeroEarly 0 world = [] := rfl
end SeedSourceReadCutCases

end
