module
import all FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening
import all FormalProof4FHETest.HasteBootsLookupHelperClaimSmoke
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.actualOrigin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.actualOrigin

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.actualOrigin_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.actualOrigin_data

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.packed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.packed

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.scalar

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.scalar_at_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.scalar_at_cut

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.Terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.Terminal

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.Terminal.pointValue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.Terminal.pointValue

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.terminal_wrong_implies_falseClaim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.terminal_wrong_implies_falseClaim

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.terminal_truth_or_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.terminal_truth_or_covered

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
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.actualOrigin
    [``FormalProof4FHE.HasteBoots.AllocatedSingleOpeningOrigin.ofEntry, ``FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle.entry_good]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.actualOrigin_data
    [``FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle.entry]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.packed
    [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.logical, ``FormalProof4FHE.HasteBoots.ConstructedGoldRoleSourceDescriptors.helper_widths]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.scalar
    [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.packed, ``FormalProof4FHE.HasteBoots.PaddedExtension.decode]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.scalar_at_cut
    [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.scalar, ``FormalProof4FHE.HasteBoots.SourceHistoryOwnerLog.selected]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.Terminal.pointValue
    [``FormalProof4FHE.HasteBoots.NativeFieldWire.goldExtensionValue]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.terminal_wrong_implies_falseClaim
    [``FormalProof4FHE.HasteBoots.HelperPublicSource.compatible, ``FormalProof4FHE.HasteBoots.HelperPublicSourceObligation.false_claim, ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.publicCube_eq_logical, ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening.radius_small, ``FormalProof4FHE.HasteBoots.NativeGoldCoefficientsQuery.readPairs_built, ``FormalProof4FHE.HasteBoots.NativeGoldPcsWire.fromPairs_spec, ``FormalProof4FHE.HasteBoots.SingleOpeningNativeObligation.query_read, ``FormalProof4FHE.HasteBoots.ExtensionQuery.coefficients_false_claim, ``FormalProof4FHE.HasteBoots.ConstructedGoldRoleSourceDescriptors.helper_widths]
  requires ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.terminal_truth_or_covered
    [``FormalProof4FHE.HasteBoots.AcceptedSingleProgramCoverage.accepted_coverage, ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.terminal_wrong_implies_falseClaim]
  let constructor ← getConstInfo ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.Terminal.mk
  let fields := constants constructor.type
  for required in [``FormalProof4FHE.HasteBoots.NativeGoldPcsWire.fromPairs,
      ``FormalProof4FHE.HasteBoots.NativeGoldCoefficientsQuery.built,
      ``FormalProof4FHE.HasteBoots.NativeSharedLookupHelpers.vector] do
    unless fields.getD required 0 > 0 do
      throwError "helper terminal must retain native construction and raw claim getters"
  for forbidden in [`Polynomial, `MvPolynomial, `FormalProof4FHE.HasteBoots.ExtensionQuery.Broadcast,
      `FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut.AtCut,
      `FormalProof4FHE.HasteBoots.SingleOpeningCausalCoverage.FalseClaim,
      `FormalProof4FHE.HasteBoots.AcceptedSingleProgramCoverage.Covered,
      `FormalProof4FHE.HasteBoots.GoldHistoryPublicExtraction.cube,
      `FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.scalar] do
    unless fields.getD forbidden 0 = 0 do
      throwError "helper terminal fields must be literal native constructor/getter evidence"
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.terminal_wrong_implies_falseClaim,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeHelperOpening.terminal_truth_or_covered] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let fields := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial, `MvPolynomial, `FormalProof4FHE.HasteBoots.GoldCommonSourceTable.Primitive,
              `FormalProof4FHE.HasteBoots.GoldCommonSourceTable.Capacity,
              `FormalProof4FHE.HasteBoots.GoldHistorySourceTable.Geometry,
              `FormalProof4FHE.HasteBoots.CacheBackedSingleOpening.Origin,
              `FormalProof4FHE.HasteBoots.HelperPublicSource.Compatible] do
            unless fields.getD forbidden 0 = 0 do
              throwError "native helper semantics must derive original constructor and decoder facts"

noncomputable section
namespace NativeHelperOpeningCases
open FormalProof4FHE.HasteBoots
open ClassicalGoldRoleBundle (Bundle parameters)
private theorem query_count (bundle : Bundle) (stage : ClassicalGoldRoleBundle.Stage) (runtime : NativeGoldPcsExecution.Context)
    (terminal : ConstructedGoldNativeHelperOpening.Terminal bundle stage runtime) :
    runtime.query.models.length = (parameters bundle stage).numVariables.val := by
  rw [NativeGoldPcsWire.fromPairs_spec _ _ terminal.converted,NativeGoldCoefficientsQuery.built_length,List.length_ofFn]
/-- Main helpers cannot use a twenty-coordinate wire query. -/
example (bundle : Bundle) (runtime : NativeGoldPcsExecution.Context) (short : runtime.query.models.length = 20) :
    ¬Nonempty (ConstructedGoldNativeHelperOpening.Terminal bundle .helper runtime) := by
  rintro ⟨terminal⟩
  have count := query_count bundle .helper runtime terminal
  have arityBound := (ClassicalGoldRoleBundle.stage_geometry bundle .helper).1
  change (parameters bundle .helper).numVariables.val = 21 at arityBound
  omega
/-- Final helpers retain eleven coordinates rather than ten. -/
example (bundle : Bundle) (runtime : NativeGoldPcsExecution.Context) (short : runtime.query.models.length = 10) :
    ¬Nonempty (ConstructedGoldNativeHelperOpening.Terminal bundle .finalHelper runtime) := by
  rintro ⟨terminal⟩
  have count := query_count bundle .finalHelper runtime terminal
  have arityBound := (ClassicalGoldRoleBundle.stage_geometry bundle .finalHelper).1
  change (parameters bundle .finalHelper).numVariables.val = 11 at arityBound
  omega
/-- The actual accepted guard alias keeps its raw spelling at helper width three. -/
example : NativeGoldHelper.vector 3 LookupHelperClaimSmoke.first.sumClaim.expected ≠ NativeGoldHelper.vector 3 LookupHelperClaimSmoke.first.helper ∧
    (NativeGoldHelper.vector 3 LookupHelperClaimSmoke.first.sumClaim.expected).map NativeFieldRepresentation.goldValue =
      (NativeGoldHelper.vector 3 LookupHelperClaimSmoke.first.helper).map NativeFieldRepresentation.goldValue := by
  constructor
  · decide +kernel
  · have checked := (NativeSharedLookupGuard.guard_spec HasteBootsSmoke.SharedLookupGuardSmoke.data HasteBootsSmoke.SharedLookupGuardSmoke.aliasClaims 1 4
        LookupHelperClaimSmoke.guarded LookupHelperClaimSmoke.guarded_spec).checked LookupHelperClaimSmoke.first (List.getElem_mem (by decide +kernel))
    exact SingleHelperNativeValue.matched_vector 3 _ _ checked.matched
end NativeHelperOpeningCases
end
