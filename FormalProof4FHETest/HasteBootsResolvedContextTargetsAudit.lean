module
import all FormalProof4FHE.HasteBoots.ResolvedContextTargets
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsProgramSourceReadCutAudit

/-- info: 'FormalProof4FHE.HasteBoots.ResolvedContextTargets.Named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ResolvedContextTargets.Named

/-- info: 'FormalProof4FHE.HasteBoots.ResolvedContextTargets.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ResolvedContextTargets.mono

/-- info: 'FormalProof4FHE.HasteBoots.ResolvedContextTargets.resolved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ResolvedContextTargets.resolved

/-- info: 'FormalProof4FHE.HasteBoots.ResolvedContextTargets.contexts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ResolvedContextTargets.contexts

/-- info: 'FormalProof4FHE.HasteBoots.ResolvedContextTargets.discover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ResolvedContextTargets.discover

/-- info: 'FormalProof4FHE.HasteBoots.ResolvedContextTargets.record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ResolvedContextTargets.record

/-- info: 'FormalProof4FHE.HasteBoots.ResolvedContextTargets.fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ResolvedContextTargets.fold

/-- info: 'FormalProof4FHE.HasteBoots.ResolvedContextTargets.history_named' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ResolvedContextTargets.history_named

/-- info: 'FormalProof4FHE.HasteBoots.ResolvedContextTargets.sourceKeys_named' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ResolvedContextTargets.sourceKeys_named

/-- info: 'FormalProof4FHE.HasteBoots.ResolvedContextTargets.named_after_read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ResolvedContextTargets.named_after_read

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
  requires ``FormalProof4FHE.HasteBoots.ResolvedContextTargets.resolved
    [``FormalProof4FHE.HasteBoots.NativeParentLedger.resolve,
     ``FormalProof4FHE.HasteBoots.NativeParentLedger.active,
     ``FormalProof4FHE.HasteBoots.ResolvedContextTargets.Named.sources,
     ``FormalProof4FHE.HasteBoots.ResolvedContextTargets.Named.helpers]
  requires ``FormalProof4FHE.HasteBoots.ResolvedContextTargets.contexts
    [``FormalProof4FHE.HasteBoots.NativeParentLedger.contexts,
     ``FormalProof4FHE.HasteBoots.ResolvedContextTargets.Named.helpers]
  requires ``FormalProof4FHE.HasteBoots.ResolvedContextTargets.discover
    [``FormalProof4FHE.HasteBoots.NativeParentLedger.discover,
     ``FormalProof4FHE.HasteBoots.ResolvedContextTargets.resolved,
     ``FormalProof4FHE.HasteBoots.ResolvedContextTargets.contexts,
     ``FormalProof4FHE.HasteBoots.ContextDigestTargets.named]
  requires ``FormalProof4FHE.HasteBoots.ResolvedContextTargets.record
    [``FormalProof4FHE.HasteBoots.NativeParentCoverage.record_parents,
     ``FormalProof4FHE.HasteBoots.ResolvedContextTargets.discover]
  requires ``FormalProof4FHE.HasteBoots.ResolvedContextTargets.fold
    [``FormalProof4FHE.HasteBoots.ResolvedContextTargets.record]
  requires ``FormalProof4FHE.HasteBoots.ResolvedContextTargets.history_named
    [``FormalProof4FHE.HasteBoots.ResolvedContextTargets.fold,
     ``FormalProof4FHE.HasteBoots.NativeParentLedger.empty]
  requires ``FormalProof4FHE.HasteBoots.ResolvedContextTargets.sourceKeys_named
    [``FormalProof4FHE.HasteBoots.ResolvedContextTargets.history_named,
     ``FormalProof4FHE.HasteBoots.ResolvedContextTargets.resolved]
  requires ``FormalProof4FHE.HasteBoots.ResolvedContextTargets.named_after_read
    [``FormalProof4FHE.HasteBoots.ResolvedContextTargets.sourceKeys_named,
     ``FormalProof4FHE.HasteBoots.ContextDigestTargets.named]
  for name in [``FormalProof4FHE.HasteBoots.ResolvedContextTargets.resolved,``FormalProof4FHE.HasteBoots.ResolvedContextTargets.contexts,``FormalProof4FHE.HasteBoots.ResolvedContextTargets.discover,``FormalProof4FHE.HasteBoots.ResolvedContextTargets.record,``FormalProof4FHE.HasteBoots.ResolvedContextTargets.fold,``FormalProof4FHE.HasteBoots.ResolvedContextTargets.history_named,``FormalProof4FHE.HasteBoots.ResolvedContextTargets.sourceKeys_named,``FormalProof4FHE.HasteBoots.ResolvedContextTargets.named_after_read] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound,
        `FormalProof4FHE.HasteBoots.PackedSumcheckProbability.all_agree_bound, `FormalProof4FHE.HasteBoots.GoldEqualityPointLaw.assemble] do
      unless counts.getD forbidden 0 = 0 do
        throwError "context association must not assume adaptive uniformity or extension-field sampling"



namespace ResolvedContextTargetsCases
open FormalProof4FHE.HasteBoots
open InheritedProgramSourceCases
open SourceHistoryReadCutCases (context root)
-- The context was named in the actual earlier parent request, not the child.
example : context ∈ ContextDigestTargets.targets (OracleProgram.runPrefix 2 program world).run.2 ∨
    context ∈ ContextDigestTargets.fromInput childInput :=
  ResolvedContextTargets.sourceKeys_named _ childInput (context,root) resolved
example : context ∈ ContextDigestTargets.targets
    ((OracleProgram.runPrefix 2 program world).run.2 ++ [.output childInput 99 [0]]) :=
  ResolvedContextTargets.named_after_read _ childInput 99 [0] (context,root) resolved
-- No source or helper metadata is assumed of this reconstructed history.
example : ResolvedContextTargets.Named (OracleProgram.runPrefix 2 program world).run.2
    (((OracleProgram.runPrefix 2 program world).run.2).foldl NativeParentHistory.record (NativeParentLedger.empty,NativeShakeCache.empty)).1 :=
  ResolvedContextTargets.history_named _
end ResolvedContextTargetsCases
