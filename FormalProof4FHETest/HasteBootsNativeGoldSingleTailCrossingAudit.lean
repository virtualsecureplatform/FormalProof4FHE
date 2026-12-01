module
import all FormalProof4FHE.HasteBoots.NativeGoldSingleTailCrossing
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldSingleRoundDataAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleTailCrossing.Crossing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleTailCrossing.Crossing

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleTailCrossing.chain_crossing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleTailCrossing.chain_crossing

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleTailCrossing.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleTailCrossing.initialized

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleTailCrossing.Crossing
    [``FormalProof4FHE.HasteBoots.NativeGoldTailSource.Truth,
     ``FormalProof4FHE.HasteBoots.NativeGoldTailSource.tables,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroVerifier.CompletedRound.priorExpected,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroVerifier.CompletedRound.expected]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleTailCrossing.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleFirstMeaning.initialized,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleTailCrossing.chain_crossing]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldSingleTailCrossing.initialized] do
    let declaration ← getConstInfo name
    liftTermElabM do
      forallTelescope declaration.type fun arguments _ => do
        for argument in arguments do
          let counts := constants (← argument.fvarId!.getDecl).type
          for forbidden in [`Polynomial, `MvPolynomial, `IsPrimitiveRoot,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchLayout.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProgram.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction.Origin,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Checked,
              `FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings.Trace,
              `FormalProof4FHE.HasteBoots.NativeGoldMatrixWeights.QueryValid,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleFirstData.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleRoundData.Facts,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleFirstHealing.SourceIdentity,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleFirstHealing.Recovery,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleFirstTailSource.Terminal,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleTailCrossing.Crossing,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleTailRecovery.RootEvent,
              `FormalProof4FHE.HasteBoots.NativeGoldSingleRoundMeaning.Contract,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedShape.Admitted,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions.Geometry,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned.Contract,
              `FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid,
              `FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations.TerminalEquation,
              `FormalProof4FHE.HasteBoots.PrivateCoinExecutableSoundness.Target] do
            unless counts.getD forbidden 0 = 0 do
              throwError "initialized algebraic recovery assumes an independent source, polynomial, geometry, draw, chain, terminal, authentication or security certificate"
    let counts := constants (← body name)
    for forbidden in [`FormalProof4FHE.HasteBoots.PackedSumcheckExecution.soundness_bound, `FormalProof4FHE.HasteBoots.PackedSumcheckExecution.native_soundness_bound,
        `FormalProof4FHE.HasteBoots.PackedSumcheckProbability.all_agree_bound] do
      unless counts.getD forbidden 0 = 0 do
        throwError "deterministic recovery must not assume independent uniform adaptive transcript coins"

namespace NativeGoldTailCrossingCases
open FormalProof4FHE.HasteBoots
open NativeGoldRoundCases
open NativeGoldSingleTailCrossing
open NativeGoldTailSource
private def arity (_ : Unit) : ℕ := 1
private def coefficient (_ : Unit) : NativeFields.Goldilocks := 1
private def indices (_ : Unit) (_ : Fin 1) : Unit := ()
private def source (_ : Unit) (position : ℕ) (_ : Fin 1) : NativeFields.Goldilocks :=
  if position = 0 then 2 else if position = 1 then 1 else 0
private theorem round_from_machine (parent : NativeTranscript.Transcript) (shape : NativeGoldPackedShape.Shape)
    (proof : NativeGoldPackedZeroWire.Instance) (fuel : ℕ) (world : InputIndexedOracle.World) (machine : NativeGoldSingleZeroVerifier.Machine)
    (machineAt : machine = (NativeGoldSingleZeroVerifier.execute shape proof fuel (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1)
    (output : List NativeGoldPackedZeroVerifier.Subclaim) (finished : machine.inner.control = .finished output)
    (position : ℕ) (entry : NativeGoldPackedZeroVerifier.CompletedRound) (found : machine.inner.rounds[position]? = some entry) :
    NativeGoldPackedZeroProgress.RoundValid (NativeGoldSingleZeroVerifier.certificate proof) shape.width.val position entry := by
  subst machine
  exact (NativeGoldSingleZeroReturned.completed_round parent shape proof fuel world output finished position entry found).1
private theorem firstValid : NativeGoldPackedZeroProgress.RoundValid (NativeGoldSingleZeroVerifier.certificate proof) 1 0 first :=
  round_from_machine parent shape proof 13 world machine rfl output finished 0 first firstAt
private theorem secondValid : NativeGoldPackedZeroProgress.RoundValid (NativeGoldSingleZeroVerifier.certificate proof) 1 1 second :=
  round_from_machine parent shape proof 13 world machine rfl output finished 1 second secondAt
private theorem chain : NativeGoldPackedZeroProgress.Chain (NativeGoldSingleZeroVerifier.certificate proof) 1 0 [[0]] [first,second] [[0]] :=
  ⟨by decide +kernel,firstValid,by decide +kernel,secondValid,by change [[0]] = second.expected; decide +kernel⟩
example : ¬Truth arity coefficient indices 1 2 source [[0]] := by unfold Truth; decide +kernel
example : ¬Truth arity coefficient indices 1 1 (tables 1 [first.pair] source) first.expected := by unfold Truth; decide +kernel
example : Crossing arity coefficient indices 1 [first,second] source :=
  chain_crossing arity coefficient indices _ 1 0 [[0]] [[0]] [first,second] chain source
    (by unfold Truth; decide +kernel) (by unfold Truth; decide +kernel)
example : ¬Crossing arity coefficient indices 1 [] source := by
  rintro ⟨front,entry,back,impossible,_⟩
  have sizes := congrArg List.length impossible
  simp only [List.length_nil,List.length_append,List.length_cons] at sizes
  omega
end NativeGoldTailCrossingCases
