module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsCyclicWork
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindNttRows
open ConstructedGoldPbsBlindSplit
open NativeFields (Goldilocks)
open NativeGoldNttLinkEvents (sourceRows transform)
open NativeGoldAccumulatorArithmeticMiss (Flat)
open OracleProgram (run)
noncomputable section

/-- Packing a ciphertext half and a padded row consumes all eleven NTT row coordinates. -/
theorem wrong_row (psi : Goldilocks) (co ev : Flat) (round : Fin 728) (half : Bool)
    (wrong : poly ev round.val half ≠ BlindRotationNTT.transform 10 psi (poly co round.val half)) :
    ¬NTTRowCheck.Relation (transform 10 psi) (sourceRows 10 11 co) (sourceRows 10 11 ev) := by
  let j : Fin (2^11) := ⟨round.val+2^10*(if half then 1 else 0),
    by have h := round.isLt; cases half <;> simp <;> omega⟩
  intro relation
  have eq := relation ((FlatMatrixFold.index 11).symm j)
  simp only [sourceRows,Equiv.apply_symm_apply] at eq
  exact wrong eq.symm

theorem receipt_at {R M : Type} (ctx : ConstructedGoldClassicalNttEntry.Context R M) (memory : M)
    (world : InputIndexedOracle.World) (prior : ConstructedGoldClassicalNttEntry.Prefix M)
    (shape : NativeGoldNttRelationWire.Shape) (progress : NativeGoldPbsNttLoop.Progress M)
    (done : (run (ConstructedGoldClassicalNttEntry.program ctx memory) world).run.1 =
      .verification prior shape (.done progress)) (j : Fin 17) (dummy : NativeRootMessage.Digest) :
    ∃ receipt ∈ progress.receipts, receipt.call.index = j.val ∧
      receipt.call.coefficients.root = ctx.proof.payload.sources.coefficients.val.getD j.val dummy ∧
      receipt.call.evaluations.root = ctx.proof.payload.sources.evaluations.val.getD j.val dummy ∧
      receipt.call.coefficients.parameters = ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients ∧
      receipt.call.evaluations.parameters = ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients ∧
      NativeGoldNttRelationProgram.Facts (receipt.call.context ctx.runtime.tables shape ctx.runtime.fieldFuel
        ctx.runtime.workerFuel receipt.before) ctx.batch receipt.memory world receipt.work receipt.completion := by
  have facts := ConstructedGoldClassicalNttEntry.initialized ctx memory world prior shape progress done
  have inRange : j.val < progress.receipts.length := by rw [facts.1]; exact j.isLt
  have pos := congrArg (fun xs : List NativeGoldPbsNttLoop.Call => xs[j.val]?) facts.2.1
  have sz := congrArg List.length facts.2.1
  simp only [List.length_map,List.length_zipIdx] at sz
  have inside : j.val < (ConstructedGoldClassicalNttEntry.items ctx).length := by omega
  have zipAt := List.getElem?_eq_getElem (l := (ConstructedGoldClassicalNttEntry.items ctx).zipIdx 0)
    (i := j.val) (by simpa using inside)
  simp only [List.getElem?_map,List.getElem?_eq_getElem inRange,zipAt,Option.map_some] at pos
  have same := Option.some.inj pos
  simp only [List.getElem_zipIdx,ConstructedGoldClassicalNttEntry.items,List.getElem_zip,
    NativeGoldPbsParameters.publicSources,List.getElem_map,Nat.zero_add] at same
  refine ⟨progress.receipts[j.val],List.getElem_mem inRange,congrArg NativeGoldPbsNttLoop.Call.index same,?_,?_,by rw [same]; rfl,by rw [same]; rfl,
    facts.2.2.1 _ (List.getElem_mem inRange)⟩
  · rw [same,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by
      have h := inside
      simp only [ConstructedGoldClassicalNttEntry.items,List.length_zip,NativeGoldPbsParameters.publicSources,
        List.length_map,lt_min_iff] at h
      exact h.1.1)]
    rfl
  · rw [same,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by
      have h := inside
      simp only [ConstructedGoldClassicalNttEntry.items,List.length_zip,NativeGoldPbsParameters.publicSources,
        List.length_map,lt_min_iff] at h
      exact h.1.2)]
    rfl

/-- A wrong digit or result transform identifies a checked NTT receipt
whose two committed tables disagree on the eleven-variable row cube. -/
theorem digit_result {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (memory : M) (world : InputIndexedOracle.World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (reached : NativeGoldKeySwitchProgram.Reached M) (work : NativeGoldKeySwitchExtraction.Work)
    (progress : NativeGoldRelationOpenings.Progress M)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress))))
    (dummy : NativeRootMessage.Digest) (history : List NativeTranscript.Observation) (psi : Goldilocks)
    (wrong : WrongDigitTransform psi (tables dummy world history ctx) ∨ WrongResultTransform psi (tables dummy world history ctx)) :
    ∃ receipt ∈ prior.prior.ntt.receipts,
      prior.prior.shape.polynomialSize.val = 1024 ∧ prior.prior.shape.width.val = 4 ∧
      NativeGoldNttRelationWire.rowVariables prior.prior.shape = 11 ∧
      receipt.call.coefficients.parameters = ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients ∧
      receipt.call.evaluations.parameters = ClassicalGoldRoleBundle.parameters ctx.bundle .coefficients ∧
      NativeGoldNttRelationProgram.Facts (receipt.call.context ctx.runtime.tables prior.prior.shape ctx.runtime.fieldFuel
        ctx.runtime.workerFuel receipt.before) ctx.batch receipt.memory world receipt.work receipt.completion ∧
      ¬NTTRowCheck.Relation (transform 10 psi)
        (sourceRows 10 11 (table ctx.bundle dummy history (contextDigest ctx.bundle world,receipt.call.coefficients.root) 4))
        (sourceRows 10 11 (table ctx.bundle dummy history (contextDigest ctx.bundle world,receipt.call.evaluations.root) 4)) := by
  let original := ConstructedGoldClassicalStandardEntry.original ctx
  let first := original.monomial.accumulator.radix.ntt
  have actual := ConstructedGoldClassicalKeySwitchEntry.program_origin original memory world prior _ computed
  have mono := ConstructedGoldClassicalMonomialEntry.program_origin original.monomial memory world prior.prior prior.context _ actual.1
  have acc := ConstructedGoldClassicalAccumulatorEntry.program_origin original.monomial.accumulator memory world _ _ _ _ _ _ mono.1
  have radix := ConstructedGoldClassicalRadixEntry.program_origin original.monomial.accumulator.radix memory world _ _ _ _ acc.1
  have failed : ∃ (j : Fin 17) (row : Fin 728) (half : Bool),
      poly (rootTable ctx.bundle dummy world history ctx.proof.payload.sources.evaluations.val j.val) row.val half ≠
        BlindRotationNTT.transform 10 psi (poly (rootTable ctx.bundle dummy world history ctx.proof.payload.sources.coefficients.val j.val) row.val half) := by
    rcases wrong with ⟨row,side,level,half,h⟩ | ⟨row,half,h⟩
    · have small := level.isLt
      exact ⟨⟨slot side level,by cases side <;> simp [slot] <;> omega⟩,row,half,h⟩
    · exact ⟨16,row,half,h⟩
  obtain ⟨j,row,half,h⟩ := failed
  obtain ⟨receipt,member,_,co,ev,coRole,evRole,checked⟩ := receipt_at first memory world _ _ _ radix.1 j dummy
  have dims := ConstructedGoldClassicalNttEntry.initialized_shape first memory world _ _ _ radix.1
  refine ⟨receipt,member,dims.1,dims.2.1,dims.2.2.2.1,coRole,evRole,checked,?_⟩
  rw [co,ev]
  exact wrong_row _ _ _ row half h

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindNttRows
