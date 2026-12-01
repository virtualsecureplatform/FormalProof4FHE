module
import all FormalProof4FHE.HasteBoots.NativeGoldSingleTailRecovery
import all Init.Data.String.Defs
import Lean
import all FormalProof4FHETest.HasteBootsNativeGoldSingleTailCrossingAudit
import all FormalProof4FHETest.HasteBootsNativeGoldSingleRoundMeaningAudit

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleTailRecovery.RootEvent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleTailRecovery.RootEvent

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleTailRecovery.recover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleTailRecovery.recover

/-- info: 'FormalProof4FHE.HasteBoots.NativeGoldSingleTailRecovery.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms FormalProof4FHE.HasteBoots.NativeGoldSingleTailRecovery.initialized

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
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleTailRecovery.RootEvent
    [``FormalProof4FHE.HasteBoots.NativeGoldTailSource.roundTables,
     ``FormalProof4FHE.HasteBoots.NativeGoldTailSource.tables,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleRoundData.Facts,
     ``FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant.DrawValid]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleTailRecovery.recover
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleRoundHealing.initialized,
     ``FormalProof4FHE.HasteBoots.NativeGoldTailSource.sum_succ,
     ``FormalProof4FHE.HasteBoots.NativeGoldTailSource.sum_step,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleRoundMeaning.fieldVector_rebuild]
  requires ``FormalProof4FHE.HasteBoots.NativeGoldSingleTailRecovery.initialized
    [``FormalProof4FHE.HasteBoots.NativeGoldSingleTailCrossing.initialized,
     ``FormalProof4FHE.HasteBoots.NativeGoldSingleTailRecovery.recover]
  for name in [``FormalProof4FHE.HasteBoots.NativeGoldSingleTailRecovery.initialized] do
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

namespace NativeGoldTailRecoveryCases
open FormalProof4FHE.HasteBoots
open NativeGoldRoundCases
open NativeFields (Goldilocks)
private def source : (Fin shape.numFactors.val ⊕ Unit) → ℕ → Fin shape.width.val → Goldilocks :=
  fun _ _ _ => 0
private theorem step_zero (width : ℕ) (pair : NativeGoldCoefficientsQuery.Pair) :
    NativeGoldTailSource.step width pair (fun _ => 0) = fun _ => 0 := by
  funext position
  simp only [NativeGoldTailSource.step,Matrix.mulVec_zero,add_zero]
private theorem fold_zero (width : ℕ) (pairs : List NativeGoldCoefficientsQuery.Pair) :
    NativeGoldTailSource.fold width pairs (fun _ => 0) = fun _ => 0 := by
  induction pairs with
  | nil => rfl
  | cons pair rest ih => rw [NativeGoldTailSource.fold,step_zero,ih]
private theorem zero_sum (admitted : NativeGoldPackedShape.Admitted shape) (dimension : ℕ) :
    NativeGoldTailSource.sum (fun term => NativeGoldPackedExpressionMeaning.arity shape term+1)
      (NativeGoldPackedExpressionMeaning.coefficient shape)
      (PackedZeroFirst.reducedIndices (NativeGoldPackedExpressionMeaning.arity shape) (NativeGoldPackedExpressionMeaning.factorIndex shape admitted))
      shape.width.val dimension source = 0 := by
  funext lane
  unfold NativeGoldTailSource.sum PackedSumcheckExecution.sum PackedSumcheckRound.expression
  apply Finset.sum_eq_zero
  intro cell _
  apply Finset.sum_eq_zero
  intro term _
  change _ * (∏ _ : Fin (NativeGoldPackedExpressionMeaning.arity shape term+1), (0 : Goldilocks)) = 0
  rw [Fin.prod_univ_succ]
  simp only [zero_mul,mul_zero]
private theorem two_entries {A : Type} (entries : List A) (first second : A)
    (count : entries.length = 2) (atZero : entries[0]? = some first) (atOne : entries[1]? = some second) :
    entries = [first,second] := by
  apply List.ext_getElem?
  intro index
  cases index with
  | zero => exact atZero
  | succ index =>
      cases index with
      | zero => exact atOne
      | succ index =>
          change entries[index+2]? = none
          exact List.getElem?_eq_none (by omega)
private theorem roundsAt : machine.inner.rounds = [first,second] :=
  two_entries machine.inner.rounds first second (by decide +kernel) firstAt secondAt
private theorem recover_from_machine (parent : NativeTranscript.Transcript) (shape : NativeGoldPackedShape.Shape)
    (proof : NativeGoldPackedZeroWire.Instance) (fuel : ℕ) (world : InputIndexedOracle.World) (machine : NativeGoldSingleZeroVerifier.Machine)
    (machineAt : machine = (NativeGoldSingleZeroVerifier.execute shape proof fuel (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1)
    (output : List NativeGoldPackedZeroVerifier.Subclaim) (finished : machine.inner.control = .finished output)
    (info : NativeGoldPackedZeroPreflight.Info) (metadata : NativeGoldPackedZeroPreflight.metadata shape = some info)
    (admitted : NativeGoldPackedShape.Admitted shape)
    (source : (Fin shape.numFactors.val ⊕ Unit) → ℕ → Fin shape.width.val → Goldilocks)
    (crossing : NativeGoldSingleTailCrossing.Crossing (fun term => NativeGoldPackedExpressionMeaning.arity shape term+1)
      (NativeGoldPackedExpressionMeaning.coefficient shape)
      (PackedZeroFirst.reducedIndices (NativeGoldPackedExpressionMeaning.arity shape) (NativeGoldPackedExpressionMeaning.factorIndex shape admitted))
      shape.width.val machine.inner.rounds source) :
    NativeGoldSingleTailRecovery.RootEvent world shape proof machine.inner info admitted source := by
  subst machine
  exact NativeGoldSingleTailRecovery.recover parent shape proof fuel world output finished info metadata admitted source crossing
example : ∃ info, NativeGoldPackedZeroPreflight.metadata shape = some info ∧ ∃ admitted : NativeGoldPackedShape.Admitted shape,
    NativeGoldSingleTailRecovery.RootEvent world shape proof machine.inner info admitted source := by
  obtain ⟨info,metadata,admitted,_⟩ := NativeGoldRoundMeaningCases.meaning_from_machine parent shape proof 13 world machine rfl output finished 1 second secondAt
  have crossing : NativeGoldSingleTailCrossing.Crossing (fun term => NativeGoldPackedExpressionMeaning.arity shape term+1)
      (NativeGoldPackedExpressionMeaning.coefficient shape)
      (PackedZeroFirst.reducedIndices (NativeGoldPackedExpressionMeaning.arity shape) (NativeGoldPackedExpressionMeaning.factorIndex shape admitted))
      shape.width.val machine.inner.rounds source := by
    have prefixZero : NativeGoldTailSource.tables shape.width.val [first.pair] source = source := by
      funext factor
      exact fold_zero shape.width.val [first.pair]
    have nextZero : (fun factor => NativeGoldTailSource.step shape.width.val second.pair (source factor)) = source := by
      funext factor
      exact step_zero shape.width.val second.pair
    refine ⟨[first],second,[],roundsAt,?_,?_⟩
    · change ¬NativeGoldTailSource.Truth _ _ _ shape.width.val 1 (NativeGoldTailSource.tables shape.width.val [first.pair] source) second.priorExpected
      rw [prefixZero]
      unfold NativeGoldTailSource.Truth
      rw [zero_sum admitted 1]
      change second.priorExpected.map (List.map NativeFieldRepresentation.goldValue) ≠ [[0]]
      decide +kernel
    · change NativeGoldTailSource.Truth _ _ _ shape.width.val 0
        (fun factor => NativeGoldTailSource.step shape.width.val second.pair (NativeGoldTailSource.tables shape.width.val [first.pair] source factor)) second.expected
      rw [prefixZero,nextZero]
      unfold NativeGoldTailSource.Truth
      rw [zero_sum admitted 0]
      change second.expected.map (List.map NativeFieldRepresentation.goldValue) = [[0]]
      decide +kernel
  exact ⟨info,metadata,admitted,recover_from_machine parent shape proof 13 world machine rfl output finished info metadata admitted source crossing⟩
private noncomputable def sent := NativeGoldBaseInterpolation.polynomial 2 [2,0,0] (by decide)
example : sent.eval 0 = (2 : Goldilocks) :=
  NativeGoldBaseInterpolation.polynomial_node 2 [2,0,0] (by decide) (by decide) ⟨0,by decide⟩
example : sent.eval 2 = (0 : Goldilocks) :=
  NativeGoldBaseInterpolation.polynomial_node 2 [2,0,0] (by decide) (by decide) ⟨2,by decide⟩
end NativeGoldTailRecoveryCases
