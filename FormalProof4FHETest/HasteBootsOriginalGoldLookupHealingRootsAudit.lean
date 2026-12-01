module
import all FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots
import all FormalProof4FHETest.HasteBootsScalarSourceSmoke
import all Init.Data.String.Defs
import Lean

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.sumHealing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.sumHealing

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.partialHealing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.partialHealing

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.fullHealing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.fullHealing

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.sum_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.sum_root

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.partial_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.partial_root

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.full_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.full_root

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.sum_false_to_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.sum_false_to_true

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.partial_false_to_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.partial_false_to_true

/-- info: 'FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.full_false_to_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.full_false_to_true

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
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.sumHealing
    [``FormalProof4FHE.HasteBoots.ScalarChainHealing.Healing, ``FormalProof4FHE.HasteBoots.ScalarNativeSourceHealing.truth, ``FormalProof4FHE.HasteBoots.NativeSharedLookupBody.Bound.machine]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.sum_root
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.protocol, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.round_count, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.grammar, ``FormalProof4FHE.HasteBoots.ScalarNativeSourceHealing.healing_root]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.sum_false_to_true
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.chain, ``FormalProof4FHE.HasteBoots.ScalarChainHealing.false_or_healing, ``FormalProof4FHE.HasteBoots.ScalarCompletedPrefix.ordinal, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.sum_root]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.partialHealing
    [``FormalProof4FHE.HasteBoots.ScalarChainHealing.Healing, ``FormalProof4FHE.HasteBoots.ScalarNativeSourceHealing.truth, ``FormalProof4FHE.HasteBoots.NativeSharedLookupBody.Bound.machine]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.partial_root
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.protocol, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.round_count, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.grammar, ``FormalProof4FHE.HasteBoots.ScalarNativeSourceHealing.healing_root]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.partial_false_to_true
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.chain, ``FormalProof4FHE.HasteBoots.ScalarChainHealing.false_or_healing, ``FormalProof4FHE.HasteBoots.ScalarCompletedPrefix.ordinal, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.partial_root]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.fullHealing
    [``FormalProof4FHE.HasteBoots.ScalarChainHealing.Healing, ``FormalProof4FHE.HasteBoots.ScalarNativeSourceHealing.truth, ``FormalProof4FHE.HasteBoots.NativeSharedLookupBody.Bound.machine]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.full_root
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.protocol, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.round_count, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupFactors.grammar, ``FormalProof4FHE.HasteBoots.ScalarNativeSourceHealing.healing_root]
  requires ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.full_false_to_true
    [``FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.chain, ``FormalProof4FHE.HasteBoots.ScalarChainHealing.false_or_healing, ``FormalProof4FHE.HasteBoots.ScalarCompletedPrefix.ordinal, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.full_root]
  for name in [``FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.sum_root, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.partial_root, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.full_root, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.sum_false_to_true, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.partial_false_to_true, ``FormalProof4FHE.HasteBoots.OriginalGoldLookupHealingRoots.full_false_to_true] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let localDeclaration ← argument.fvarId!.getDecl
          let counts := constants localDeclaration.type
          for forbidden in [`Polynomial, `MvPolynomial,
              `FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.Rounds,
              `FormalProof4FHE.HasteBoots.OriginalGoldLookupRoundPrefix.Reader,
              `FormalProof4FHE.HasteBoots.NativeScalarBatchRoundMeaning.RoundMeaning,
              `FormalProof4FHE.HasteBoots.NativeScalarBatchHistory.Chain,
              `FormalProof4FHE.HasteBoots.ScalarCompletedOrigin.Produced] do
            unless counts.getD forbidden 0 = 0 do
              throwError "lookup healing must recover native polynomial and round evidence"
          for forbidden in [`point, `polynomial, `tables, `info, `message, `width, `count] do
            if localDeclaration.userName == forbidden then
              throwError "lookup healing must recover {forbidden}"

namespace FormalProof4FHE.HasteBoots.OriginalLookupHealingCases
open ScalarCompletedSmoke (execution firstEntry secondEntry)
open HasteBootsSamplerAncestrySmoke (worldZero)
open ScalarSourceSmoke (sourceTruth first_heals)
noncomputable section

-- The healing prefix is computed at the literal native ordinal.
example : ScalarChainHealing.Healing sourceTruth 0
    ((execution 9 worldZero).1.completed.take firstEntry.packet.round.val) firstEntry := by
  have priorEntries : (execution 9 worldZero).1.completed.take firstEntry.packet.round.val = [] := by decide +kernel
  rw [priorEntries]
  exact first_heals

-- The next equal-valued challenge does not heal: its prior is already truthful.
example : ¬ ScalarChainHealing.Healing sourceTruth 0
    ((execution 9 worldZero).1.completed.take secondEntry.packet.round.val) secondEntry := by
  intro healing
  have priorEntries : ((execution 9 worldZero).1.completed.take secondEntry.packet.round.val).map
      (fun entry => entry.challenge) = [NativeGoldLookup.zero] := by decide +kernel
  have prior : secondEntry.priorExpected[0]? = some NativeGoldLookup.zero := by decide +kernel
  have falsePrior := healing.1
  rw [priorEntries,ScalarSourceSmoke.zero_prefix_truth] at falsePrior
  apply falsePrior
  simp only [ScalarChainHealing.value,prior,Option.map_some,NativeGoldLookup.zero_value]

end
end FormalProof4FHE.HasteBoots.OriginalLookupHealingCases
