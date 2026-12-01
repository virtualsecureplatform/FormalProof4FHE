module
import all FormalProof4FHE.HasteBoots.ContextAtResolvedRead
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit

/-- info: 'FormalProof4FHE.HasteBoots.ContextAtResolvedRead.observed_or_bad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ContextAtResolvedRead.observed_or_bad

/-- info: 'FormalProof4FHE.HasteBoots.ContextAtResolvedRead.cached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ContextAtResolvedRead.cached

/-- info: 'FormalProof4FHE.HasteBoots.ContextAtResolvedRead.cached_or_bad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ContextAtResolvedRead.cached_or_bad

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
  requires ``FormalProof4FHE.HasteBoots.ContextAtResolvedRead.observed_or_bad
    [``FormalProof4FHE.HasteBoots.ResolvedContextTargets.named_after_read,
     ``FormalProof4FHE.HasteBoots.ProgramContextTarget.context_observed_or_bad,
     ``FormalProof4FHE.HasteBoots.ContextAtFirstRead.next_log]
  requires ``FormalProof4FHE.HasteBoots.ContextAtResolvedRead.cached
    [``FormalProof4FHE.HasteBoots.NativeBrakedownContext.context_success,
     ``FormalProof4FHE.HasteBoots.JointHashCache.project_valid,
     ``FormalProof4FHE.HasteBoots.JointHashCache.mem_hashInputs,
     ``FormalProof4FHE.HasteBoots.GoldContextInput.input_eq]
  requires ``FormalProof4FHE.HasteBoots.ContextAtResolvedRead.cached_or_bad
    [``FormalProof4FHE.HasteBoots.ContextAtResolvedRead.observed_or_bad,
     ``FormalProof4FHE.HasteBoots.ContextAtResolvedRead.cached,
     ``FormalProof4FHE.HasteBoots.OracleProgram.prefix_replay]
  for name in [``FormalProof4FHE.HasteBoots.ContextAtResolvedRead.observed_or_bad,``FormalProof4FHE.HasteBoots.ContextAtResolvedRead.cached,``FormalProof4FHE.HasteBoots.ContextAtResolvedRead.cached_or_bad] do
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativeGoldEqualityVectorLaw.eventual_miss_bound, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound,
        `FormalProof4FHE.HasteBoots.PackedSumcheckProbability.all_agree_bound, `FormalProof4FHE.HasteBoots.GoldEqualityPointLaw.assemble] do
      unless counts.getD forbidden 0 = 0 do
        throwError "context association must not assume adaptive uniformity or extension-field sampling"



namespace ContextAtResolvedReadCases
open FormalProof4FHE.HasteBoots
private def pp := NativeGoldPbsEntryCases.pp 11
private def world : InputIndexedOracle.World := fun _ => 0
private def digest : NativeRootMessage.Digest := fun _ => 0
private def root : NativeRootMessage.Digest := fun _ => 2
private def keys : NativePrefixCodec.Vector NativeCanonicalLookupWire.Source := ⟨[(digest,root)],by decide⟩
private def frame : TranscriptFrame.Frame := ⟨1,NativeCanonicalLookupWire.registryLabel,NativeCanonicalLookupWire.sourcesCodec.encode keys⟩
private def input := TranscriptFrame.encodeMany [frame]
private theorem valid : ∀ candidate ∈ [frame], TranscriptFrame.Valid candidate := by
  intro candidate member
  obtain rfl := List.mem_singleton.mp member
  unfold TranscriptFrame.Valid
  decide +kernel
private theorem member : (digest,root) ∈ NativeParentLedger.direct input := by
  change (digest,root) ∈ (NativeRootInputView.raw (TranscriptFrame.encodeMany [frame])).getD []
  rw [NativeRootInputView.raw_complete [frame] valid]
  exact (NativeRootInputView.head_sources frame [] keys.val (NativeRootInputView.registry_complete keys)).subset List.mem_cons_self
private def late : OracleProgram.Program Unit :=
  .read input 99 1 (fun _ => .hash (GoldContextInput.bytes pp) (fun _ => .pure ()))
private def first : ProgramFirstStreamRead.First late world input :=
  ⟨0,99,1,(fun _ => .hash (GoldContextInput.bytes pp) (fun _ => .pure ())),rfl,rfl,rfl,by decide,rfl⟩
private theorem hashed : (OracleProgram.run (NativeBrakedownContext.context NativeGoldBlockCode.description.row pp) world).run.1 = some digest :=
  congrArg Prod.fst (NativeBrakedownContext.context_success NativeGoldBlockCode.description.row pp
    (GoldContextInput.bytes pp) (GoldContextInput.input_eq pp) world)
private theorem full : (OracleProgram.run (NativeBrakedownContext.context NativeGoldBlockCode.description.row pp) world).run.2.Sublist
    (OracleProgram.run late world).run.2 := by
  rw [GoldContextCollision.context_run]
  exact List.Sublist.cons _ (List.Sublist.refl _)
-- A prequery naming a context before its hash is retained as an explicit bad event.
example : ProgramContextTarget.Bad late world := by
  have resolved := (ProgramSourceReadCut.direct_sourceKeys [] input).subset member
  rcases ContextAtResolvedRead.cached_or_bad late world input first pp (digest,root) hashed full resolved with impossible | bad
  · cases impossible
  · exact bad
private def early : OracleProgram.Program Unit :=
  .hash (GoldContextInput.bytes pp) (fun _ => .read input 99 1 (fun _ => .pure ()))
example : ((JointHashCache.project (OracleProgram.runPrefix 1 early world).run.2).cache
    (GoldContextInput.bytes pp)).map (fun answer => answer 0) = some 0 := by decide +kernel
example : ((JointHashCache.project (OracleProgram.runPrefix 0 late world).run.2).cache
    (GoldContextInput.bytes pp)).isSome = false := rfl
end ContextAtResolvedReadCases
