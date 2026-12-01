module
import all FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst
import all FormalProof4FHETest.HasteBootsNativeLookupCommonFirstCutAudit
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst.Cached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst.Cached

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst.Cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst.Cuts

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst.cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst.cuts

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst.protocol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst.protocol

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst.completed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst.completed

/-- info: 'FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst.radix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst.radix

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
  requires ``FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst.Cached
    [``FormalProof4FHE.HasteBoots.NativeBrakedownContext.context, ``FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.CachedAtFirst]
  requires ``FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst.Cuts
    [``FormalProof4FHE.HasteBoots.NativeBrakedownContext.context, ``FormalProof4FHE.HasteBoots.ProgramFirstStreamRead.First, ``FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.AtCut]
  requires ``FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst.cuts
    [``FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.at_cut]
  requires ``FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst.protocol
    [``FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.realized_in, ``FormalProof4FHE.HasteBoots.LookupExecutionOrigin.recover, ``FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.scalar_headers, ``FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames.domains, ``FormalProof4FHE.HasteBoots.LookupScalarTrace.completed_in, ``FormalProof4FHE.HasteBoots.ProgramFirstStreamRead.of_output, ``FormalProof4FHE.HasteBoots.LookupScalarSeedQuote.completed_root, ``FormalProof4FHE.HasteBoots.ProgramSeedSourceReadCut.owner, ``FormalProof4FHE.HasteBoots.SelectedSourceContext.cached, ``FormalProof4FHE.HasteBoots.LookupScalarTrace.origin_unique, ``FormalProof4FHE.HasteBoots.NativeSharedLookupBody.body_bound]
  requires ``FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst.completed
    [``FormalProof4FHE.HasteBoots.NativeGoldLookupVerification.program_batches_origin, ``FormalProof4FHE.HasteBoots.NativeRegisteredLookup.helpers_erasure, ``FormalProof4FHE.HasteBoots.NativeGoldHelperVerification.helpers_origin, ``FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst.protocol, ``FormalProof4FHE.HasteBoots.NativeGoldLookupVerification.program_helpers]
  requires ``FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst.radix
    [``FormalProof4FHE.HasteBoots.NativeGoldRadixProgram.program_origin, ``FormalProof4FHE.HasteBoots.NativeGoldRadixFullExtension.requests_small_bounded, ``FormalProof4FHE.HasteBoots.NativeGoldRadixChildFrames.requests_repetitions, ``FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension.linear, ``FormalProof4FHE.HasteBoots.NativeGoldRadixFirstRead.lookup_log, ``FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst.completed, ``FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst.cuts]

  for name in [``FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst.protocol,
      ``FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst.completed,
      ``FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst.radix] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst.Cached,
              `FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst.Cuts,
              `FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration.Declared,
              `FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.Bad,
              `FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst.CachedAtFirst,
              `FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.AtCut,
              `FormalProof4FHE.HasteBoots.NativeLookupScalarFirstRead.AtFirst,
              `FormalProof4FHE.HasteBoots.LookupExecutionOrigin.Origin,
              `FormalProof4FHE.HasteBoots.NativeSeedAncestry.Realized,
              `FormalProof4FHE.HasteBoots.NativeChildSeedView.HasHeader,
              `FormalProof4FHE.HasteBoots.SeedQuoteOrder.Bad,
              `FormalProof4FHE.HasteBoots.ProgramContextTarget.Bad, `Polynomial, `MvPolynomial] do
            unless counts.getD forbidden 0 = 0 do
              throwError "helper cuts must derive ancestry, scalar headers and original cache entries from execution"

noncomputable section
namespace HelperAtFirstCases
open FormalProof4FHE.HasteBoots
open ContextAtResolvedReadCases (pp world digest root)
private def roots : NativePrefixCodec.Vector NativeRootMessage.Digest := ⟨[root,root,digest],by decide +kernel⟩
private def frame : TranscriptFrame.Frame := ⟨1,NativeLookupEquality.rootsLabel,NativeRootMessage.encode roots.val roots.property⟩
private def input := TranscriptFrame.encodeMany [frame]
private theorem valid : ∀ entry ∈ [frame], TranscriptFrame.Valid entry := by
  intro entry member
  obtain rfl := List.mem_singleton.mp member
  unfold TranscriptFrame.Valid
  decide +kernel
private theorem recovered : NativeParentLedger.roots input = [root,root,digest] := by
  unfold input NativeParentLedger.roots NativeParentLedger.frames
  rw [TranscriptFrame.decodeAll_encodeMany [frame] valid]
  simp only [Option.getD_some,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact congrArg (fun value : Option (List NativeRootMessage.Digest) => value.getD [])
    (NativeParentInputView.helperRoots_complete roots.val roots.property)
/-- Repeated helper roots retain their original occurrences and order. -/
example : NativeSeedAncestry.Keys input (.helper digest) = [(digest,root),(digest,root),(digest,digest)] := by
  simp only [NativeSeedAncestry.Keys,recovered,List.map_cons,List.map_nil]
/-- Helper context observation remains required even with no roots or readers. -/
example (result : NativeSharedLookupBody.Bound) :
    ¬NativeLookupHelperAtFirst.Cached (OracleProgram.Program.pure ()) world pp [] result := by
  rintro ⟨_,_,observed,_⟩
  rw [GoldContextCollision.context_run] at observed
  change [_].Sublist [] at observed
  cases observed
/-- The stronger cut endpoint retains that same nonvacuous observation. -/
example (result : NativeSharedLookupBody.Bound) :
    ¬NativeLookupHelperAtFirst.Cuts (OracleProgram.Program.pure ()) world pp [] result := by
  rintro ⟨_,_,observed,_⟩
  rw [GoldContextCollision.context_run] at observed
  change [_].Sublist [] at observed
  cases observed
/-- A different cached quota cannot replace the original parameters at a cut. -/
example : NativeRootFamilyLifetime.Bad digest (OracleProgram.run CommonFirstCutCases.collided world).run.2 := by
  rcases NativeLookupCommonFirstCut.parameters_unique CommonFirstCutCases.collisionFirst (digest,root) pp
      CommonFirstCutCases.candidate CommonFirstCutCases.selected (by decide +kernel) digest with same | bad
  · have impossible := congrArg (fun p : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored => p.queries.val) same
    change 555 = 0 at impossible
    cases impossible
  · exact bad
end HelperAtFirstCases
end
