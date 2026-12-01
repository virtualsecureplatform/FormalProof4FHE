module
public import FormalProof4FHE.HasteBoots.NativeGoldExtractionObligations
public import FormalProof4FHE.HasteBoots.NativeGoldSingleZeroRecovery
public import FormalProof4FHE.HasteBoots.NativeGoldSingleTerminalTruth
@[expose] public section

/-! Accepted extraction on a nonzero candidate relation forces an explicit
native algebraic event or a wrong original PCS value. The public factors and
EQ are computed by the actual verifier. No terminal-truth certificate is an
initialized input, and the same candidate is used through every fold. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldExtractionRecovery
open NativeGoldKeySwitchExtraction (Context Work shape factors)
open NativeGoldPackedShape (Admitted)
open NativeGoldPackedZeroVerifier (Draw)
open NativeGoldPackedExpressionMeaning (arity coefficient factorIndex)
open NativeGoldPackedFirstReduction (polynomials)
open NativeFieldRepresentation (GoldWord goldValue)
open NativeFields (Goldilocks)
open NativeGoldExtractionObligations (Nonvanishing WrongValue)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)
open OracleProgram (run)
open scoped BigOperators
noncomputable section

def original (ctx : Context) (work : Work)
    (candidate : MatrixFold.Cube work.claim.query.length → Fin (ctx.input.parameters 0).width.val → Goldilocks) :
    Fin (shape ctx).numFactors.val → ℕ → Fin (shape ctx).width.val → Goldilocks :=
  fun factor => if factor.val = 0 then NativeGoldTailSource.extend _ work.claim.query.length candidate
    else if factor.val = 1 then NativeGoldPackedMeaning.value ⟨work.claim.query.length,(ctx.input.parameters 0).width.val,work.tables.1.values⟩
    else NativeGoldPackedMeaning.value ⟨work.claim.query.length,(ctx.input.parameters 0).width.val,work.tables.2.values⟩

theorem expression (ctx : Context) (admitted : Admitted (shape ctx)) (values : Fin (shape ctx).numFactors.val → Goldilocks) :
    PackedSumcheckRound.expression (arity (shape ctx)) (coefficient (shape ctx)) (factorIndex (shape ctx) admitted) values =
      values ⟨0,by change 0 < 3; decide⟩ * values ⟨1,by change 1 < 3; decide⟩ - values ⟨2,by change 2 < 3; decide⟩ := by
  let term : Fin 2 → Goldilocks := fun index => coefficient (shape ctx) index *
    ∏ position : Fin (arity (shape ctx) index), values (factorIndex (shape ctx) admitted index position)
  change (∑ index : Fin 2,term index) = _
  refine (Fin.sum_univ_two term).trans ?_
  change (1 : Goldilocks) * (∏ position : Fin 2, values (factorIndex (shape ctx) admitted ⟨0,by change 0 < 2; decide⟩ position)) +
    goldValue (NativeGoldArithmetic.neg 1) * (∏ position : Fin 1, values (factorIndex (shape ctx) admitted ⟨1,by change 1 < 2; decide⟩ position)) = _
  rw [Fin.prod_univ_two,Fin.prod_univ_one,NativeGoldArithmetic.neg_value]
  change (1 : Goldilocks) * (values ⟨0,by change 0 < 3; decide⟩ * values ⟨1,by change 1 < 3; decide⟩) +
    (-1 : Goldilocks) * values ⟨2,by change 2 < 3; decide⟩ = _
  ring

theorem false_relation (ctx : Context) (work : Work) (admitted : Admitted (shape ctx))
    (length : work.claim.query.length = (shape ctx).numVariables.val-1+1)
    (candidate : MatrixFold.Cube work.claim.query.length → Fin (ctx.input.parameters 0).width.val → Goldilocks)
    (nonzero : Nonvanishing ctx work candidate) :
    ¬PackedZeroFirst.Vanishes (arity (shape ctx)) (coefficient (shape ctx)) (factorIndex (shape ctx) admitted)
      (NativeGoldTailSource.roundTables (shape ctx).width.val ((shape ctx).numVariables.val-1) (original ctx work candidate)) := by
  obtain ⟨cell,lane,wrong⟩ := nonzero
  let position : Fin (2^((shape ctx).numVariables.val-1+1)) :=
    ⟨(FlatMatrixFold.index work.claim.query.length cell).val,by rw [←length]; exact (FlatMatrixFold.index work.claim.query.length cell).isLt⟩
  let split := (FlatMatrixFold.index ((shape ctx).numVariables.val-1+1)).symm position
  have address : 2*(FlatMatrixFold.index ((shape ctx).numVariables.val-1) split.2).val+(if split.1 then 1 else 0) =
      (FlatMatrixFold.index work.claim.query.length cell).val := by
    have same := congrArg Fin.val ((FlatMatrixFold.index ((shape ctx).numVariables.val-1+1)).apply_symm_apply position)
    change (FlatMatrixFold.index ((shape ctx).numVariables.val-1+1) (split.1,split.2)).val = _ at same
    rw [FlatMatrixFold.index_succ_val] at same
    exact same
  intro vanishes
  have checked := vanishes split.1 split.2 lane
  rw [expression] at checked
  change NativeGoldTailSource.extend _ work.claim.query.length candidate
      (2*(FlatMatrixFold.index ((shape ctx).numVariables.val-1) split.2).val+(if split.1 then 1 else 0)) lane *
    NativeGoldPackedMeaning.value ⟨work.claim.query.length,(ctx.input.parameters 0).width.val,work.tables.1.values⟩
      (2*(FlatMatrixFold.index ((shape ctx).numVariables.val-1) split.2).val+(if split.1 then 1 else 0)) lane -
    NativeGoldPackedMeaning.value ⟨work.claim.query.length,(ctx.input.parameters 0).width.val,work.tables.2.values⟩
      (2*(FlatMatrixFold.index ((shape ctx).numVariables.val-1) split.2).val+(if split.1 then 1 else 0)) lane = 0 at checked
  rw [address,NativeGoldTailSource.extend_index] at checked
  exact wrong checked

theorem matching {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (NativeGoldKeySwitchExtraction.program ctx single memory) world).run.1 = .verification work (.done progress))
    (candidate : MatrixFold.Cube work.claim.query.length → Fin (ctx.input.parameters 0).width.val → Goldilocks)
    (received : ¬WrongValue ctx work candidate) :
    (factors ctx work.terminal).map (fun row => row.val.map goldValue) =
      List.ofFn (fun factor => List.ofFn (NativeGoldTailSource.fold (shape ctx).width.val work.claim.query (original ctx work candidate factor) 0)) := by
  have publicValues := NativeGoldExtractionObligations.public_values ctx single memory world work progress computed
  change ¬ctx.input.proof.extraction.value.val.map goldValue ≠ _ at received
  have privateValue := Classical.not_not.mp received
  have mask := publicValues.1.trans (congrArg List.ofFn (NativeGoldTailSource.query_fold _ _ _))
  have target := publicValues.2.trans (congrArg List.ofFn (NativeGoldTailSource.query_fold _ _ _))
  change [ctx.input.proof.extraction.value.val.map goldValue,work.terminal.mask.val.map goldValue,work.terminal.target.val.map goldValue] =
    [List.ofFn (NativeGoldTailSource.fold _ work.claim.query (NativeGoldTailSource.extend _ _ candidate) 0),
     List.ofFn (NativeGoldTailSource.fold _ work.claim.query (NativeGoldPackedMeaning.value ⟨work.claim.query.length,_,work.tables.1.values⟩) 0),
     List.ofFn (NativeGoldTailSource.fold _ work.claim.query (NativeGoldPackedMeaning.value ⟨work.claim.query.length,_,work.tables.2.values⟩) 0)]
  rw [NativeGoldTailSource.query_extend,privateValue,mask,target]
  rfl

def Algebraic (ctx : Context) (world : World) (work : Work) (info : NativeGoldPackedZeroPreflight.Info) (admitted : Admitted (shape ctx))
    (draw : Draw) (first : NativeGoldCoefficientsQuery.Pair) (claim : List GoldWord) (points : List (List GoldWord))
    (facts : NativeGoldSingleFirstData.Facts world (shape ctx) ctx.input.proof.extraction.zero work.machine.inner draw first claim points)
    (count : ctx.input.proof.extraction.zero.first.val.length = (shape ctx).width.val)
    (widths : ∀ message ∈ ctx.input.proof.extraction.zero.first.val, message.val.length = info.degree+1)
    (candidate : MatrixFold.Cube work.claim.query.length → Fin (ctx.input.parameters 0).width.val → Goldilocks) : Prop :=
  NativeGoldSingleZeroRecovery.EqualityMiss (shape ctx) admitted points facts.equalityCount facts.equalityWidths (original ctx work candidate) ∨
    NativeGoldSingleZeroRecovery.FirstHiding world (shape ctx) ctx.input.proof.extraction.zero work.machine.inner info admitted
      draw first claim points facts count widths (original ctx work candidate) ∨
    NativeGoldSingleTailRecovery.RootEvent world (shape ctx) ctx.input.proof.extraction.zero work.machine.inner info admitted
      (NativeGoldSingleFirstTailSource.reduced world (shape ctx) ctx.input.proof.extraction.zero work.machine.inner
        draw first claim points facts (original ctx work candidate))

theorem algebraic_transport (ctx : Context) (world : World) (work : Work) (machine : NativeGoldPackedZeroVerifier.Machine)
    (same : work.machine.inner = machine) (info : NativeGoldPackedZeroPreflight.Info) (admitted : Admitted (shape ctx))
    (draw : Draw) (first : NativeGoldCoefficientsQuery.Pair) (claim : List GoldWord) (points : List (List GoldWord))
    (here : NativeGoldSingleFirstData.Facts world (shape ctx) ctx.input.proof.extraction.zero work.machine.inner draw first claim points)
    (there : NativeGoldSingleFirstData.Facts world (shape ctx) ctx.input.proof.extraction.zero machine draw first claim points)
    (count : ctx.input.proof.extraction.zero.first.val.length = (shape ctx).width.val)
    (widths : ∀ message ∈ ctx.input.proof.extraction.zero.first.val, message.val.length = info.degree+1)
    (candidate : MatrixFold.Cube work.claim.query.length → Fin (ctx.input.parameters 0).width.val → Goldilocks)
    (event : NativeGoldSingleZeroRecovery.EqualityMiss (shape ctx) admitted points there.equalityCount there.equalityWidths (original ctx work candidate) ∨
      NativeGoldSingleZeroRecovery.FirstHiding world (shape ctx) ctx.input.proof.extraction.zero machine info admitted
        draw first claim points there count widths (original ctx work candidate) ∨
      NativeGoldSingleTailRecovery.RootEvent world (shape ctx) ctx.input.proof.extraction.zero machine info admitted
        (NativeGoldSingleFirstTailSource.reduced world (shape ctx) ctx.input.proof.extraction.zero machine
          draw first claim points there (original ctx work candidate))) :
    Algebraic ctx world work info admitted draw first claim points here count widths candidate := by
  subst machine
  exact event

theorem initialized {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (NativeGoldKeySwitchExtraction.program ctx single memory) world).run.1 = .verification work (.done progress)) :
    ∃ info, NativeGoldPackedZeroPreflight.metadata (shape ctx) = some info ∧ ∃ admitted : Admitted (shape ctx),
      ∃ draw first claim points,
        ∃ facts : NativeGoldSingleFirstData.Facts world (shape ctx) ctx.input.proof.extraction.zero work.machine.inner draw first claim points,
          ∃ equalityDraw, NativeGoldSingleEqualityData.Facts world ctx.parent (shape ctx) work.machine.inner equalityDraw points ∧
          ∃ (count : ctx.input.proof.extraction.zero.first.val.length = (shape ctx).width.val)
            (widths : ∀ message ∈ ctx.input.proof.extraction.zero.first.val, message.val.length = info.degree+1),
            ∀ candidate, Nonvanishing ctx work candidate →
              Algebraic ctx world work info admitted draw first claim points facts count widths candidate ∨ WrongValue ctx work candidate := by
  classical
  have origin := NativeGoldKeySwitchExtraction.program_origin ctx single memory world work (.done progress) computed
  have finished : (NativeGoldSingleZeroVerifier.execute (shape ctx) ctx.input.proof.extraction.zero ctx.zeroFuel
      (NativeGoldSingleZeroVerifier.initial ctx.parent (shape ctx) ctx.input.proof.extraction.zero) world).1.inner.control = .finished [work.claim] := by
    rw [←origin.machine]
    exact origin.finished
  obtain ⟨info,metadata,admitted,draw,first,claim,points,facts,equalityDraw,equalityFacts,count,widths,recovery⟩ :=
    NativeGoldSingleZeroRecovery.initialized ctx.parent (shape ctx) ctx.input.proof.extraction.zero ctx.zeroFuel world [work.claim] finished
  have factsAt : NativeGoldSingleFirstData.Facts world (shape ctx) ctx.input.proof.extraction.zero work.machine.inner draw first claim points := by
    rw [origin.machine]
    exact facts
  have equalityAt : NativeGoldSingleEqualityData.Facts world ctx.parent (shape ctx) work.machine.inner equalityDraw points := by
    rw [origin.machine]
    exact equalityFacts
  refine ⟨info,metadata,admitted,draw,first,claim,points,factsAt,equalityDraw,equalityAt,count,widths,?_⟩
  intro candidate nonzero
  by_cases wrong : WrongValue ctx work candidate
  · exact Or.inr wrong
  · left
    have values := matching ctx single memory world work progress computed candidate wrong
    have checked := (NativeGoldKeySwitchExtraction.prepare_spec _ _ _ _ origin.terminal).2.2.1
    have terminal := NativeGoldSingleTerminalTruth.terminal ctx.parent (shape ctx) ctx.input.proof.extraction.zero ctx.zeroFuel world work.claim
      finished draw first claim points facts admitted (factors ctx work.terminal) checked (original ctx work candidate) values
    have query := (NativeGoldSingleTerminalTruth.returned ctx.parent (shape ctx) ctx.input.proof.extraction.zero ctx.zeroFuel world work.claim
      finished draw first claim points facts).1
    have length : work.claim.query.length = (shape ctx).numVariables.val-1+1 := by rw [query,List.length_cons,facts.tailSize]
    have event := recovery (original ctx work candidate) (false_relation ctx work admitted length candidate nonzero) terminal
    exact algebraic_transport ctx world work _ (congrArg (fun machine : NativeGoldSingleZeroVerifier.Machine => machine.inner) origin.machine)
      info admitted draw first claim points factsAt facts count widths candidate event

/-- An extraction error with all witnesses taken from the original ZeroCheck. -/
def AlgebraicEvent (ctx : Context) (world : World) (work : Work)
    (candidate : MatrixFold.Cube work.claim.query.length →
      Fin (ctx.input.parameters 0).width.val → Goldilocks) : Prop :=
  ∃ info, NativeGoldPackedZeroPreflight.metadata (shape ctx) = some info ∧
    ∃ (admitted : Admitted (shape ctx)), ∃ draw first claim points,
      ∃ (facts : NativeGoldSingleFirstData.Facts world (shape ctx) ctx.input.proof.extraction.zero work.machine.inner draw first claim points)
      (equalityDraw : Draw),
      NativeGoldSingleEqualityData.Facts world ctx.parent (shape ctx) work.machine.inner equalityDraw points ∧
      ∃ (count : ctx.input.proof.extraction.zero.first.val.length = (shape ctx).width.val)
        (widths : ∀ message ∈ ctx.input.proof.extraction.zero.first.val, message.val.length = info.degree + 1),
        Algebraic ctx world work info admitted draw first claim points facts count widths candidate

theorem algebraic_of_matched {Memory : Type} (ctx : Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (work : Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (NativeGoldKeySwitchExtraction.program ctx single memory) world).run.1 =
      .verification work (.done progress))
    (candidate : MatrixFold.Cube work.claim.query.length → Fin (ctx.input.parameters 0).width.val → Goldilocks)
    (nonzero : Nonvanishing ctx work candidate) (matched : ¬ WrongValue ctx work candidate) :
    AlgebraicEvent ctx world work candidate := by
  obtain ⟨info, metadata, admitted, draw, first, claim, points, facts, equalityDraw, equalityFacts, count, widths, reduce⟩ :=
    initialized ctx single memory world work progress computed
  exact ⟨info, metadata, admitted, draw, first, claim, points, facts, equalityDraw, equalityFacts, count, widths,
    (reduce candidate nonzero).resolve_right matched⟩

end
end FormalProof4FHE.HasteBoots.NativeGoldExtractionRecovery
