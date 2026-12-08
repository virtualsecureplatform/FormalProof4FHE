module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindNttRows
@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeGoldBlindNttMiss
open NativeGoldNttRelationProgram (Context Facts)
open NativeGoldNttRelationWire (log rowVariables)
open NativeGoldNttLinkEvents (transform sourceRows RowMiss LinkCompressionMiss points)
open NativeGoldNttRelationOpenings (Receipt Call)
open ConstructedGoldPbsBlindSplit (table contextDigest)
open NativeFieldRepresentation (goldValue)
open OracleProgram (run)
noncomputable section

/-- Failure of either authenticated batch at this NTT link in the main
coefficient parameter object. -/
def OpeningError {M : Type} (ctx : Context) (progress : NativeGoldNttRelationOpenings.Progress M)
    (bundle : ClassicalGoldRoleBundle.Bundle) (dummy : NativeRootMessage.Digest)
    (world : InputIndexedOracle.World) (history : List NativeTranscript.Observation) :=
  ∃ r ∈ progress.receipts,
    let runtime := r.call.context ctx.tables ctx.fieldFuel r.before
    ∃ prep, ConstructedGoldNativeOpening.PublicWrong bundle .coefficients runtime dummy world r.work prep history

theorem link_cases {M : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler M)
    (memory : M) (world : InputIndexedOracle.World) (work : NativeGoldNttRelationSampling.Prepared)
    (progress : NativeGoldNttRelationOpenings.Progress M) (facts : Facts ctx choose memory world work progress)
    (bundle : ClassicalGoldRoleBundle.Bundle) (dummy : NativeRootMessage.Digest) (history : List NativeTranscript.Observation)
    (width : ctx.shape.width.val = 4)
    (coRole : ctx.coefficients.parameters = ClassicalGoldRoleBundle.parameters bundle .coefficients)
    (evRole : ctx.evaluations.parameters = ClassicalGoldRoleBundle.parameters bundle .coefficients)
    (primitive : IsPrimitiveRoot (NativeGoldSolinas.value work.bound.root) (2^(log ctx.shape.polynomialSize.val+1))) :
    let L := log ctx.shape.polynomialSize.val
    let rv := rowVariables ctx.shape
    let co := table bundle dummy history (contextDigest bundle world,ctx.coefficients.root) ctx.shape.width.val
    let ev := table bundle dummy history (contextDigest bundle world,ctx.evaluations.root) ctx.shape.width.val
    let psi := NativeGoldSolinas.value work.bound.root
    let samples := points ctx.shape.width.val rv work.rows.values
    ¬NTTRowCheck.Relation (transform L psi) (sourceRows L rv co) (sourceRows L rv ev) →
    OpeningError ctx progress bundle dummy world history ∨
      LinkCompressionMiss L rv work.compression.pairs co ev samples
        (ctx.proof.coefficients.val.map (fun row => row.val)) (ctx.proof.evaluations.val.map (fun row => row.val)) ∨
      RowMiss L rv psi co ev samples := by
  classical
  intro L rv co ev psi samples wrong
  by_cases bad : OpeningError ctx progress bundle dummy world history
  · exact Or.inl bad
  right
  let coeff : Call := ⟨0,ctx.coefficients,work.obligations.queries,work.obligations.coefficients,ctx.proof.coefficientOpening⟩
  let evaluation : Call := ⟨1,ctx.evaluations,work.obligations.queries,work.obligations.evaluations,ctx.proof.evaluationOpening⟩
  have calls : progress.receipts.map Receipt.call = [coeff,evaluation] := facts.calls
  have claims (call : Call) (member : call ∈ [coeff,evaluation])
      (role : call.source.parameters = ClassicalGoldRoleBundle.parameters bundle .coefficients)
      (j : ℕ) (q : NativeGoldPcsWire.Query) (v : NativeLookupRequestWire.Row)
      (atQ : call.query.val[j]? = some q) (atV : call.value.val[j]? = some v)
      (size : v.val.length = ctx.shape.width.val) :
      v.val.map goldValue = List.ofFn (NativeGoldTailSource.fold ctx.shape.width.val q.models
        (table bundle dummy history (contextDigest bundle world,call.source.root) ctx.shape.width.val) 0) := by
    rw [←calls] at member
    obtain ⟨r,belongs,rfl⟩ := List.mem_map.mp member
    let runtime := r.call.context ctx.tables ctx.fieldFuel r.before
    have checked := (facts.receipts r belongs).1
    have prep := (NativeGoldBatchPcsProgram.completed_origin runtime choose ctx.workerFuel r.memory world r.work r.completion checked).prepared
    have same : ConstructedGoldNativeOpening.context bundle .coefficients runtime = runtime := by
      change {runtime with parameters := _} = runtime
      have samePP : runtime.parameters = ClassicalGoldRoleBundle.parameters bundle .coefficients := role
      rw [←samePP]
    rw [←same] at prep
    rw [width] at size ⊢
    exact NativeGoldAccumulatorArithmeticMiss.main_claim bundle runtime dummy world r.work history prep
      (fun failure => bad ⟨r,belongs,prep,failure⟩) q v atQ atV size
  have bound := NativeGoldNttRelationWire.binding_origin _ _ _ _ _ world work.bound facts.binding
  have prepared := NativeGoldNttRelationData.prepare_spec _ _ _ _ _ facts.obligations
  apply Or.imp_right (fun pass => ⟨wrong,pass⟩)
  apply NativeGoldNttLinkMeaning.link_cases ctx choose memory world work progress facts work.bound.root bound.2.2.1 primitive
  · intro j q v atQ atV
    obtain ⟨_,_,compressed⟩ := ConstructedGoldPbsNttSplit.forall₂_right prepared.2.1 j v atV
    exact claims coeff (by simp) coRole j q v atQ atV (ConstructedGoldPbsNttSplit.compressed_length _ _ _ _ compressed)
  · intro j q v atQ atV
    obtain ⟨_,_,compressed⟩ := ConstructedGoldPbsNttSplit.forall₂_right prepared.2.2 j v atV
    exact claims evaluation (by simp) evRole j q v atQ atV (ConstructedGoldPbsNttSplit.compressed_length _ _ _ _ compressed)

/-- The digit and external-result transform failures on a standard PBS run
are witnessed by an opening error, a polynomial compression miss, or an
eleven-variable row miss on the corresponding real receipt. -/
theorem standard_cases {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (memory : M) (world : InputIndexedOracle.World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (reached : NativeGoldKeySwitchProgram.Reached M) (work : NativeGoldKeySwitchExtraction.Work)
    (progress : NativeGoldRelationOpenings.Progress M)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress))))
    (dummy : NativeRootMessage.Digest) (history : List NativeTranscript.Observation)
    (primitive : IsPrimitiveRoot (ConstructedGoldPbsIncrementSplit.nttRoot ctx.runtime.tables) (2^(10+1))) :
    let psi := ConstructedGoldPbsIncrementSplit.nttRoot ctx.runtime.tables
    let s := ConstructedGoldPbsBlindSplit.tables dummy world history ctx
    ConstructedGoldPbsBlindSplit.WrongDigitTransform psi s ∨ ConstructedGoldPbsBlindSplit.WrongResultTransform psi s →
    ∃ receipt ∈ prior.prior.ntt.receipts,
      let native := receipt.call.context ctx.runtime.tables prior.prior.shape ctx.runtime.fieldFuel ctx.runtime.workerFuel receipt.before
      let co := table ctx.bundle dummy history (contextDigest ctx.bundle world,receipt.call.coefficients.root) 4
      let ev := table ctx.bundle dummy history (contextDigest ctx.bundle world,receipt.call.evaluations.root) 4
      let samples := points 4 11 receipt.work.rows.values
      OpeningError native receipt.completion ctx.bundle dummy world history ∨
        LinkCompressionMiss 10 11 receipt.work.compression.pairs co ev samples
          (receipt.call.proof.coefficients.val.map (fun r => r.val)) (receipt.call.proof.evaluations.val.map (fun r => r.val)) ∨
        RowMiss 10 11 psi co ev samples := by
  intro psi s wrong
  obtain ⟨r,member,n,width,rv,coRole,evRole,facts,unrelated⟩ := ConstructedGoldPbsBlindNttRows.digit_result
    ctx memory world prior reached work progress computed dummy history psi wrong
  let native := r.call.context ctx.runtime.tables prior.prior.shape ctx.runtime.fieldFuel ctx.runtime.workerFuel r.before
  have L : log native.shape.polynomialSize.val = 10 := by
    change log prior.prior.shape.polynomialSize.val = 10
    rw [n]; decide
  have bound := NativeGoldNttRelationWire.binding_origin _ _ _ _ _ world r.work.bound facts.binding
  have loaded : ctx.runtime.tables.load (log native.shape.polynomialSize.val) = some r.work.bound.root := bound.2.2.1
  rw [L] at loaded
  have root : psi = NativeGoldSolinas.value r.work.bound.root := by
    unfold psi ConstructedGoldPbsIncrementSplit.nttRoot
    rw [loaded]; rfl
  have prim : IsPrimitiveRoot (NativeGoldSolinas.value r.work.bound.root) (2^(log native.shape.polynomialSize.val+1)) := by
    rw [L,←root]; exact primitive
  have choice := link_cases native ctx.batch r.memory world r.work r.completion facts ctx.bundle dummy history width coRole evRole prim
  have width' : native.shape.width.val = 4 := width
  have rv' : rowVariables native.shape = 11 := rv
  dsimp only at choice
  rw [L,rv',width',←root] at choice
  exact ⟨r,member,choice unrelated⟩

open NativeFields (goldilocksModulus)
open MeasureTheory
open InputIndexedOracle (law)
open InterpreterScalarLifetime (privateProgram)

/-- Goldilocks rate for a bad row relation passing at four eleven-coordinate points. -/
theorem row_rate : NativeGoldNttRowKernel.rate 11 4 ≤ 1/(2 : ENNReal)^242 := by
  have finite : ((11 : NNReal)/(goldilocksModulus : ℕ))^4 ≤ 1/(2 : NNReal)^242 := by
    rw [←NNReal.coe_le_coe]
    norm_num [NativeFields.goldilocksModulus]
  have modulus : (goldilocksModulus : NNReal) ≠ 0 := by
    norm_num [NativeFields.goldilocksModulus]
  have power : (2 : NNReal)^242 ≠ 0 := pow_ne_zero _ (by norm_num)
  unfold NativeGoldNttRowKernel.rate
  simpa only [ENNReal.coe_pow,ENNReal.coe_div modulus,ENNReal.coe_div power,
    ENNReal.coe_ofNat,ENNReal.coe_natCast,ENNReal.coe_one,Nat.cast_ofNat] using (ENNReal.coe_le_coe.mpr finite)

theorem row_lifetime (read : NativeGoldNttRowKernel.Reader) (coins : Measure PrivateCoinReplay.Tape)
    (code : List PrivateCoinByteMachine.Instruction) (publicData : InputIndexedOracle.Input)
    (privateData : ClosedByteMachine.Tape → InputIndexedOracle.Input) (dummy : NativeRootMessage.Digest) :
    (coins.prod law) {execution | ∃ fuel, FirstReadVectorKernel.Event (NativeGoldNttRowKernel.family read 10 11 4)
      (privateProgram code publicData execution.1 privateData fuel) execution.2} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData*(1/(2 : ENNReal)^242) :=
  (NativeGoldNttRowKernel.lifetime_bound read 10 11 4 coins code publicData privateData dummy).trans
    (mul_le_mul_of_nonneg_left row_rate (by positivity))

end
end FormalProof4FHE.HasteBoots.NativeGoldBlindNttMiss
