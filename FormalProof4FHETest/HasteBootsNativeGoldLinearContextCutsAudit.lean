module
import all FormalProof4FHE.HasteBoots.NativeGoldLinearContextCuts
import Lean

import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit
import all Init.Data.String.Defs

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearContextCuts.contexts_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearContextCuts.contexts_log

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearContextCuts.binding_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearContextCuts.binding_log

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearContextCuts.AtFirst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearContextCuts.AtFirst

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearContextCuts.upgrade' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearContextCuts.upgrade

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldLinearContextCuts.radix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldLinearContextCuts.radix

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearContextCuts.contexts_log
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearWire.binding_origin]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearContextCuts.binding_log
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.program, ``FormalProof4FHE.HasteBoots.OracleProgram.run_bind]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearContextCuts.AtFirst
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearReaders.Reader, ``FormalProof4FHE.HasteBoots.NativeGoldLinearReaderCuts.AtFirst, ``FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.AtCut, ``FormalProof4FHE.HasteBoots.NativeSharedLookupParent.contexts, ``FormalProof4FHE.HasteBoots.NativeBrakedownContext.context]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearContextCuts.upgrade
    [``FormalProof4FHE.HasteBoots.NativeGoldLinearProgram.program_origin, ``FormalProof4FHE.HasteBoots.NativeGoldLinearWire.binding_origin, ``FormalProof4FHE.HasteBoots.NativeGoldLinearContextCuts.contexts_log, ``FormalProof4FHE.HasteBoots.NativeGoldLinearContextCuts.binding_log, ``FormalProof4FHE.HasteBoots.NativeRegistryAncestry.contexts_slot, ``FormalProof4FHE.HasteBoots.SelectedSourceContext.contexts_log, ``FormalProof4FHE.HasteBoots.SelectedSourceContext.cached, ``FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.at_cut]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldLinearContextCuts.radix
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.program_origin, ``FormalProof4FHE.HasteBoots.NativeGoldLinearReceipts.radix_log, ``FormalProof4FHE.HasteBoots.NativeGoldLinearContextCuts.upgrade]

namespace LinearContextCutCases
open FormalProof4FHE.HasteBoots
private def pp := {NativeGoldPbsEntryCases.pp 0 with queries := 128}
private def lazyPP := {pp with code := {pp.code with domainRoot := ⟨NativeFields.goldilocksModulus+1,by decide⟩}}
private def world : InputIndexedOracle.World := fun _ => 0
private def digest : NativeRootMessage.Digest := fun _ => 0
private def root : NativeRootMessage.Digest := fun _ => 2
private def keys : NativePrefixCodec.Vector NativeCanonicalLookupWire.Source :=
  ⟨[(digest,root),(digest,root)],by decide⟩
private def relations : NativeGoldLinearWire.Relations := ⟨[⟨[(1,0),(0,1)],by decide⟩],by decide⟩
private def frame : TranscriptFrame.Frame := ⟨1,NativeGoldLinearMessage.label,NativeGoldLinearWire.payload keys relations⟩
private def input := TranscriptFrame.encodeMany [frame]
private def sources : NativePrefixCodec.Vector (NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored) :=
  ⟨[⟨pp,root⟩,⟨lazyPP,root⟩],by decide⟩
private def ctx : NativeGoldLinearProgram.Context :=
  ⟨⟨fun _ => false,fun _ => false,fun _ => none⟩,⟨[],digest⟩,sources,relations,
    ⟨⟨[],by decide⟩,⟨[],by decide⟩⟩,1,0⟩
-- Compatible dimensions and equal field roots do not identify raw parameter
-- objects or their context preimages.
example : pp.width = lazyPP.width ∧ pp.numVariables = lazyPP.numVariables ∧
    NativeFieldRepresentation.goldValue pp.code.domainRoot = NativeFieldRepresentation.goldValue lazyPP.code.domainRoot ∧
    GoldContextInput.bytes pp ≠ GoldContextInput.bytes lazyPP := by decide +kernel
-- The original binding hashes both complete objects in source-slot order,
-- although this oracle world returns the same context digest and root aliases.
example : ((OracleProgram.run (NativeGoldLinearWire.binding ctx.parent ctx.sources ctx.relations) world).run.2.map
    (fun observation => match observation with | .hash input _ => input | _ => [])) =
      [GoldContextInput.bytes pp,GoldContextInput.bytes lazyPP] := by decide +kernel
example : ((OracleProgram.run (NativeGoldLinearWire.binding ctx.parent ctx.sources ctx.relations) world).run.1.map
    (fun bound => bound.keys.val.map (fun key => (key.1 0,key.2 0)))) = some [(0,2),(0,2)] := by decide +kernel
private theorem valid : ∀ candidate ∈ [frame], TranscriptFrame.Valid candidate := by
  intro candidate member
  obtain rfl := List.mem_singleton.mp member
  unfold TranscriptFrame.Valid
  decide +kernel
private theorem member : (digest,root) ∈ NativeParentLedger.direct input := by
  change (digest,root) ∈ (NativeRootInputView.raw (TranscriptFrame.encodeMany [frame])).getD []
  rw [NativeRootInputView.raw_complete [frame] valid]
  exact (NativeRootInputView.head_sources frame [] keys.val (NativeGoldLinearRootView.complete keys relations)).subset List.mem_cons_self
private def late : OracleProgram.Program Unit :=
  .read input 99 1 (fun _ => .hash (GoldContextInput.bytes pp) (fun _ => .pure ()))
private def first : ProgramFirstStreamRead.First late world input :=
  ⟨0,99,1,(fun _ => .hash (GoldContextInput.bytes pp) (fun _ => .pure ())),rfl,rfl,rfl,by decide,rfl⟩
private theorem computed : (OracleProgram.run (NativeBrakedownContext.context NativeGoldBlockCode.description.row pp) world).run.1 = some digest :=
  congrArg Prod.fst (GoldContextCollision.context_run pp world)
private theorem observed : (OracleProgram.run (NativeBrakedownContext.context NativeGoldBlockCode.description.row pp) world).run.2.Sublist
    (OracleProgram.run late world).run.2 := by
  rw [GoldContextCollision.context_run]
  exact List.Sublist.cons _ (List.Sublist.refl _)
-- A linear-frame prequery before its actual context hash is not silently
-- promoted to a pre-read parameter certificate.
example : ProgramContextTarget.Bad late world := by
  have resolved := (ProgramSourceReadCut.direct_sourceKeys [] input).subset member
  rcases ContextAtResolvedRead.cached_or_bad late world input first pp (digest,root) computed observed resolved with impossible | bad
  · cases impossible
  · exact bad
private def early : OracleProgram.Program Unit :=
  .hash (GoldContextInput.bytes pp) (fun _ => .read input 99 1 (fun _ => .pure ()))
example : ((JointHashCache.project (OracleProgram.runPrefix 1 early world).run.2).cache
    (GoldContextInput.bytes pp)).map (fun answer => answer 0) = some 0 := by decide +kernel
example : ((JointHashCache.project (OracleProgram.runPrefix 0 late world).run.2).cache
    (GoldContextInput.bytes pp)).isSome = false := rfl
end LinearContextCutCases
