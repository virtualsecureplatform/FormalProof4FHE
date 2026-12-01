module
import all FormalProof4FHE.HasteBoots.NativeGoldSingleRoundHealing
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldSingleRoundDataAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleRoundHealing.Recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleRoundHealing.Recovery

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleRoundHealing.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleRoundHealing.initialized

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleRoundHealing.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleRoundMeaning.initialized,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedPolynomialSchema.tail_degree,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedPolynomialSchema.metadata_schema,
     ``FormalProof4FHE.HasteBoots.PackedSumcheckProbability.checked_distinct,
     ``FormalProof4FHE.HasteBoots.PackedSumcheckProbability.agreement_card,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleRoundMeaning.fieldVector_rebuild,
     ``Polynomial.natDegree_sub_le]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldSingleRoundHealing.initialized] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroProgress.Valid,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.Contract,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.AllDraws,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleTailGuards.Valid,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleRoundData.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleRoundMeaning.Contract,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleRoundHealing.Recovery,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized round endpoint assumes independent polynomial, metadata, draw, raw-round, healing or authentication certificates"
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.NativeGoldPackedZeroVerifier.execute,
        `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.returned,
        `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.completed_round,
        `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.individual_rounds] do
      unless counts.getD forbidden 0 = 0 do
        throwError "single round endpoint uses an initialized batch execution endpoint"

namespace NativeGoldRoundHealingCases
open FormalProof4FHE.HasteBoots
open NativeGoldRoundCases
open NativeGoldSingleZeroVerifier
open NativeFields (Goldilocks)
private theorem healing_from_machine (parent : NativeTranscript.Transcript) (shape : NativeGoldPackedShape.Shape)
    (proof : NativeGoldPackedZeroWire.Instance) (fuel : ℕ) (world : InputIndexedOracle.World) (machine : Machine)
    (machineAt : machine = (execute shape proof fuel (initial parent shape proof) world).1)
    (output : List NativeGoldPackedZeroVerifier.Subclaim) (finished : machine.inner.control = .finished output)
    (position : ℕ) (entry : NativeGoldPackedZeroVerifier.CompletedRound) (found : machine.inner.rounds[position]? = some entry) :
    ∃ info, NativeGoldPackedZeroPreflight.metadata shape = some info ∧
      ∃ admitted : NativeGoldPackedShape.Admitted shape,
        NativeGoldSingleRoundMeaning.Contract world shape proof position entry info admitted ∧
        ∃ message prior next, ∃ facts : NativeGoldSingleRoundData.Facts shape proof position entry message prior next,
          ∃ messageSize : message.val.length = info.tailDegree+1,
            NativeGoldSingleRoundHealing.Recovery (Suffix := Unit) shape proof position entry info admitted message prior next facts messageSize := by
  subst machine
  exact NativeGoldSingleRoundHealing.initialized parent shape proof fuel world output finished position entry found
private noncomputable def sent : Polynomial Goldilocks := NativeGoldBaseInterpolation.polynomial 2 [2,0,0] (by decide)
private theorem atZero : sent.eval 0 = 2 :=
  NativeGoldBaseInterpolation.polynomial_node 2 [2,0,0] (by decide) (by decide) ⟨0,by decide⟩
example : sent.eval 1 = 0 :=
  NativeGoldBaseInterpolation.polynomial_node 2 [2,0,0] (by decide) (by decide) ⟨1,by decide⟩
example : sent.eval 2 = 0 :=
  NativeGoldBaseInterpolation.polynomial_node 2 [2,0,0] (by decide) (by decide) ⟨2,by decide⟩
example : sent ≠ 0 := by
  intro zero
  have evaluated := atZero
  rw [zero,Polynomial.eval_zero] at evaluated
  exact (by decide : (0 : Goldilocks) ≠ 2) evaluated
example : sent.natDegree ≤ 2 :=
  NativeGoldBaseInterpolation.polynomial_degree 2 [2,0,0] (by decide) (by decide)
example : ∃ info, NativeGoldPackedZeroPreflight.metadata shape = some info ∧
    ∃ admitted : NativeGoldPackedShape.Admitted shape,
      NativeGoldSingleRoundMeaning.Contract world shape proof 1 second info admitted ∧
      ∃ message prior next, ∃ facts : NativeGoldSingleRoundData.Facts shape proof 1 second message prior next,
        ∃ messageSize : message.val.length = info.tailDegree+1,
          NativeGoldSingleRoundHealing.Recovery (Suffix := Unit) shape proof 1 second info admitted message prior next facts messageSize :=
  healing_from_machine parent shape proof 13 world machine rfl output finished 1 second secondAt
end NativeGoldRoundHealingCases
