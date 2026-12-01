module
import all FormalProof4FHE.HasteBoots.ConstructedGoldNativeRowOpening
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldPbsParametersAudit

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeRowOpening.claimed_width' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeRowOpening.claimed_width

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeRowOpening.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeRowOpening.query

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeRowOpening.source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeRowOpening.source

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeRowOpening.expected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeRowOpening.expected

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeRowOpening.Correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeRowOpening.Correct

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeRowOpening.query_read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeRowOpening.query_read

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeRowOpening.wrong_falseClaim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeRowOpening.wrong_falseClaim

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeRowOpening.truth_or_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeRowOpening.truth_or_covered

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
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeRowOpening.claimed_width
    [``FormalProof4FHE.HasteBoots.NativeGoldPcsWorkers.prepared_origin, ``FormalProof4FHE.HasteBoots.NativeGoldPcsBinding.bound_check, ``FormalProof4FHE.HasteBoots.NativeGoldPcsBinding.check_iff]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeRowOpening.query
    [``FormalProof4FHE.HasteBoots.RegistryPublicSourceObligation.query, ``FormalProof4FHE.HasteBoots.SingleOpeningNativeObligation.query]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeRowOpening.source
    [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.logical, ``FormalProof4FHE.HasteBoots.GoldContextInput.bytes, ``FormalProof4FHE.HasteBoots.NativeGoldPcsExecution.Context.root]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeRowOpening.expected
    [``FormalProof4FHE.HasteBoots.RegistryPublicSourceObligation.rowValue, ``FormalProof4FHE.HasteBoots.NativeGoldPcsExecution.Context.claimed]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeRowOpening.Correct
    [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeRowOpening.query, ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeRowOpening.source, ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeRowOpening.expected]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeRowOpening.query_read
    [``FormalProof4FHE.HasteBoots.RegistryPublicSourceObligation.read_transport, ``FormalProof4FHE.HasteBoots.SingleOpeningNativeObligation.query_read]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeRowOpening.wrong_falseClaim
    [``FormalProof4FHE.HasteBoots.HelperPublicSource.compatible, ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.publicCube_eq_logical, ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeRowOpening.claimed_width, ``FormalProof4FHE.HasteBoots.BatchClaimShape.row_encoding, ``FormalProof4FHE.HasteBoots.SingleOpeningNativeObligation.false_claim_iff, ``FormalProof4FHE.HasteBoots.RegistryPublicSourceObligation.fold_mismatch]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeRowOpening.truth_or_covered
    [``FormalProof4FHE.HasteBoots.AcceptedSingleProgramCoverage.accepted_coverage, ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeRowOpening.wrong_falseClaim, ``FormalProof4FHE.HasteBoots.ConstructedGoldRoleSourceDescriptors.source_width]

namespace OriginalLinearRowCases
open FormalProof4FHE.HasteBoots
private def pp := { NativeGoldPbsEntryCases.pp 0 with width := 4,numVariables := 0 }
private def lazyRow : NativeLookupRequestWire.Row := ⟨[⟨18446744069414584322,by decide⟩,2,3,17],by decide⟩
private def canonicalRow : NativeLookupRequestWire.Row := ⟨[1,2,3,17],by decide⟩
private def emptyQuery : NativeGoldPcsWire.Query := ⟨[],by decide⟩

-- A lazy representative is retained as bytes, while a missing fourth lane
-- is rejected rather than silently filled by the semantic getter.
example : NativeGoldPcsBinding.check pp emptyQuery lazyRow = true ∧
    NativeGoldPcsBinding.check pp emptyQuery ⟨lazyRow.val.take 3,by decide⟩ = false := by decide +kernel
example : List.ofFn (fun lane : Fin 4 => (RegistryPublicSourceObligation.rowValue pp lazyRow lane).val) = [1,2,3,17] ∧
    NativeLookupRequestWire.rowCodec.encode lazyRow ≠ NativeLookupRequestWire.rowCodec.encode canonicalRow := by decide +kernel

-- Linear rows retain the fourth lane through the actual no-post-map query.
example : (NativeGoldCoefficientsQuery.interpret 4 0 ⟨[],none⟩).map (fun query =>
    List.ofFn (fun lane => (query.query.fold (fun _ : MatrixFold.Cube 0 => RegistryPublicSourceObligation.rowValue pp lazyRow) lane).val)) =
    some [1,2,3,17] := by decide +kernel
end OriginalLinearRowCases
