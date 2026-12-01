module
import all FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.sources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.sources

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.sources_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.sources_eq

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.tuples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.tuples

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.tuples_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.tuples_eq

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.word

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.tuple_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.tuple_component

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.word_at_arity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.word_at_arity

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.root_alias' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.root_alias

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.tuples_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.tuples_word

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.Nonmember' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.Nonmember

/-- info: 'FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.nonmember_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.nonmember_iff

open Lean Elab Command Meta

private partial def constantCounts (expression : Expr) (counts : Std.HashMap Name Nat := {}) : Std.HashMap Name Nat :=
  match expression with
  | .const name _ => counts.insert name (counts.getD name 0 + 1)
  | .app fn arg => constantCounts arg (constantCounts fn counts)
  | .lam _ type body _ | .forallE _ type body _ => constantCounts body (constantCounts type counts)
  | .letE _ type value body _ => constantCounts body (constantCounts value (constantCounts type counts))
  | .mdata _ body | .proj _ _ body => constantCounts body counts
  | _ => counts

/-- Include Lean's generated proof fields when inspecting the public constructor. -/
private def proofFieldCounts (scope : Name) (expression : Expr) : CommandElabM (Std.HashMap Name Nat) := do
  let mut counts := constantCounts expression
  let mut pending := counts.toList.map Prod.fst
  let mut visited : List Name := []
  while !pending.isEmpty do
    let some name := pending.head? | break
    pending := pending.tail!
    if scope.isPrefixOf name && name.toString.contains "._proof_" && !visited.contains name then
      visited := name :: visited
      let declaration ← getConstInfo name
      let value ← match declaration with
        | .thmInfo info => pure info.value
        | .defnInfo info => pure info.value
        | _ => throwError "generated proof field has no inspectable body"
      let added := constantCounts value
      for (dependency, count) in added.toList do
        counts := counts.insert dependency (counts.getD dependency 0 + count)
        pending := dependency :: pending
  return counts

run_cmd do
  for name in [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.sources_eq,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.tuple_component,
      ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.nonmember_iff] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        let mut names : List Name := []
        for argument in arguments do
          let localDeclaration ← argument.fvarId!.getDecl
          names := localDeclaration.userName :: names
          let counts := constantCounts localDeclaration.type
          for forbidden in [``FormalProof4FHE.HasteBoots.CanonicalAllocatedJob.Job,
              ``FormalProof4FHE.HasteBoots.AllocatedLookupTables.Geometry,
              ``FormalProof4FHE.HasteBoots.GoldCommonSourceTable.Capacity,
              ``FormalProof4FHE.HasteBoots.NativeGoldBatchCalibration.Matches,
              ``FormalProof4FHE.HasteBoots.NativeRootFamilyLifetime.Bad,
              `FormalProof4FHE.HasteBoots.SequencedCallerInputs.Inputs] do
            unless counts.getD forbidden 0 = 0 do
              throwError "descriptor semantics assumes an independent job, geometry, calibration, safety or heap certificate"
        for required in [`caller, `index, `dummy] do
          unless names.contains required do
            throwError "descriptor semantics lost original caller provenance {required}"
        for forbidden in [`parameters, `same, `geometry, `capacity, `radius, `width, `padding, `sourceEq] do
          if names.contains forbidden then
            throwError "descriptor semantics must derive {forbidden} from the actual constructed caller"
  for (name, required) in
      [(``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.sources_eq,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSources.sources_eq_logical]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.tuples_eq,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.sources_eq]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.word,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource.decoded,
         ``FormalProof4FHE.HasteBoots.SourceHistoryOwnerLog.selected,
         ``FormalProof4FHE.HasteBoots.SubclaimSourceLayout.lookup]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.tuple_component,
        [``FormalProof4FHE.HasteBoots.LookupReciprocalEnforcement.cells_address,
         ``FormalProof4FHE.HasteBoots.LookupSourceFlattening.flatten_address]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.tuples_word,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.tuple_component]),
       (``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.nonmember_iff,
        [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.tuples_eq,
         ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.tuples_word])] do
    let declaration ← getConstInfo name
    let value ← match declaration with
      | .thmInfo info => pure info.value
      | .defnInfo info => pure info.value
      | _ => throwError "native descriptor semantics must be inspectable"
    let counts ← proofFieldCounts `FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics value
    for dependency in required do
      unless counts.getD dependency 0 = 1 do
        throwError "native descriptor semantics must derive and use {dependency} exactly once, found {counts.getD dependency 0}"
  let .defnInfo nonmember ← getConstInfo ``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.Nonmember
    | throwError "physical descriptor nonmembership must be defined"
  let counts := constantCounts nonmember.value
  for required in [``FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics.word,
      ``FormalProof4FHE.HasteBoots.LookupTupleTest.publicRows] do
    unless counts.getD required 0 = 1 do
      throwError "descriptor nonmembership must compare physical words with original public request rows"
