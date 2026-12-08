module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindRadixSplit
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindRadixRoots
open OracleProgram (run)
open NativeRootMessage (Digest)
noncomputable section

def roots {M : Type} (r : NativeGoldPbsRadixLoop.Receipt M) : List Digest :=
  r.reached.assembly.linear.val.map (·.root)

theorem layout {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (memory : M) (world : InputIndexedOracle.World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (reached : NativeGoldKeySwitchProgram.Reached M) (result : NativeGoldKeySwitchExtraction.Outcome M)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 = .verification prior (.verification reached result))
    (r : NativeGoldPbsRadixLoop.Receipt M) (mem : r ∈ prior.prior.radix.receipts) :
    let digits := (ctx.proof.payload.sources.coefficients.val.drop (r.call.half*8)).take 8
    ctx.proof.payload.sources.inputs.val[r.call.half]? = some r.call.input.source.root ∧
    r.call.input.config.bits = 8 ∧ r.call.input.config.logicalLength.val = 2^21 ∧
    r.reached.bound.geometry.digits.val = 8 ∧ digits.length = 8 ∧ r.call.proof.borrowRoots.val.length = 9 ∧
    r.reached.assembly.registry.val.map (·.root) = digits ++ r.call.proof.borrowRoots.val ∧
    roots r = r.call.input.source.root :: (digits ++ r.call.proof.borrowRoots.val) := by
  intro digits
  let orig := ConstructedGoldClassicalStandardEntry.original ctx
  have key := ConstructedGoldClassicalKeySwitchEntry.program_origin orig memory world prior _ computed
  have mono := ConstructedGoldClassicalMonomialEntry.program_origin orig.monomial memory world prior.prior prior.context _ key.1
  have acc := ConstructedGoldClassicalAccumulatorEntry.program_origin orig.monomial.accumulator memory world prior.prior.prior
    prior.prior.shape prior.prior.ntt prior.prior.radix prior.prior.built _ mono.1
  have ready := ConstructedGoldClassicalRadixEntry.initialized orig.monomial.accumulator.radix memory world prior.prior.prior
    prior.prior.shape prior.prior.ntt prior.prior.radix acc.1
  let radix := orig.monomial.accumulator.radix
  let input := ConstructedGoldClassicalRadixEntry.loopInput radix
  let c := r.call.context input.runtime r.before
  have checked := ready.2.2.2.2 r mem
  have native := NativeGoldRadixProgram.initialized c ctx.single ctx.batch r.memory world r.reached r.lookup checked.2.1
  have execution := NativeGoldRadixProgram.program_origin c ctx.single ctx.batch r.memory world r.reached r.lookup checked.2.1
  have assembled := NativeGoldRadixConstruction.assemble_spec c.input r.reached.bound c.proof.borrowRoots r.reached.assembly execution.2.1
  have geometry := NativeGoldRadixBinding.geometry_spec c.input r.reached.bound.geometry native.1
  have linear := ConstructedGoldClassicalRadixEntry.initialized_linear radix memory world prior.prior.prior
    prior.prior.shape prior.prior.ntt prior.prior.radix acc.1 r mem
  have count : r.reached.bound.geometry.digits.val = 8 := by have := native.2.2.2.2.2; have := linear.1; omega
  have pars := ConstructedGoldClassicalRadixEntry.initialized_sources radix memory world prior.prior.prior
    prior.prior.shape prior.prior.ntt prior.prior.radix acc.1 r mem
  obtain ⟨_,length,limbs,root,proof,objects,decomposition,_,_,_,call⟩ := NativeGoldPbsRadixLoop.prepare_spec input _ _ checked.1
  have lengthAt := (NativeGoldPbsValidation.decomposition_spec _ _ _ decomposition).1
  have bits : r.call.input.config.bits = 8 := by rw [call]; rfl
  have full : r.call.input.config.logicalLength.val = 2^21 := by
    rw [call]
    exact lengthAt.trans (by change 1024 * NativeGoldPbsValidation.padded 728 * 2 = 2^21; decide +kernel)
  have selected : r.call.input.digits.val.map (·.root) = digits := by
    rw [pars.2.2.2.2,List.map_take,List.map_drop]
    simp only [NativeGoldPbsParameters.publicSources,List.map_map,Function.comp_def]
    change (((ctx.proof.payload.sources.coefficients.val.map id).drop _).take 8) = _
    rw [List.map_id]
  have borrowed : r.reached.assembly.borrows.val.map (·.root) = r.call.proof.borrowRoots.val := by
    rw [native.2.1]
    simp [NativeGoldPbsParameters.publicSources,List.map_map,Function.comp_def,c,NativeGoldPbsRadixLoop.Call.context]
  refine ⟨pars.2.2.2.1,bits,full,count,?_,assembled.1.trans (by rw [count]),?_,?_⟩
  · rw [←selected,List.length_map]
    exact geometry.2.1.trans count
  · rw [native.2.2.2.1,List.map_append]
    exact congrArg₂ List.append selected borrowed
  · unfold roots
    rw [native.2.2.1,List.map_cons,List.map_append]
    exact congrArg (List.cons r.call.input.source.root) (congrArg₂ List.append selected borrowed)

def word {M : Type} (bundle : ClassicalGoldRoleBundle.Bundle) (dummy : Digest) (world : InputIndexedOracle.World)
    (history : List NativeTranscript.Observation) (r : NativeGoldPbsRadixLoop.Receipt M) :=
  ConstructedGoldPbsBlindSplit.rootTable bundle dummy world history (roots r)

set_option maxHeartbeats 1000000 in
theorem native_failure {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M)
    (memory : M) (world : InputIndexedOracle.World) (prior : ConstructedGoldClassicalKeySwitchEntry.Prefix M)
    (reached : NativeGoldKeySwitchProgram.Reached M) (result : NativeGoldKeySwitchExtraction.Outcome M)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 = .verification prior (.verification reached result))
    (dummy : Digest) (history : List NativeTranscript.Observation)
    (wrong : ConstructedGoldPbsBlindSplit.WrongCoefficientDigits (ConstructedGoldPbsBlindSplit.tables dummy world history ctx)) :
    ∃ r ∈ prior.prior.radix.receipts, ∃ position < r.call.input.config.logicalLength.val,
      let read := word ctx.bundle dummy world history r
      (¬ConstructedGoldPbsBlindRadixSplit.Reconstructed (read 0) (fun i => read (1+i.val)) (fun i => read (9+i.val)) position) ∨
        ∃ i, ¬ConstructedGoldPbsBlindRadixSplit.Member (fun j => read (1+j.val)) (fun j => read (9+j.val)) i position := by
  obtain ⟨half,r,mem,tag,_,pos,inside,failed⟩ := ConstructedGoldPbsBlindRadixSplit.accepted_split
    ctx memory world prior reached result computed dummy history wrong
  obtain ⟨input,_,full,_,length,_,_,ordered⟩ := layout ctx memory world prior reached result computed r mem
  let read := word ctx.bundle dummy world history r
  let source := ConstructedGoldPbsBlindSplit.tables dummy world history ctx
  have first : read 0 = source.radix half := by
    change ConstructedGoldPbsBlindSplit.rootTable ctx.bundle dummy world history (roots r) 0 = ConstructedGoldPbsBlindSplit.rootTable ctx.bundle dummy world history ctx.proof.payload.sources.inputs.val (if half then 1 else 0)
    unfold ConstructedGoldPbsBlindSplit.rootTable
    rw [ordered,←tag,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,input]
    rfl
  have digits (i : Fin 8) : read (1+i.val) = source.digit half i := by
    change ConstructedGoldPbsBlindSplit.rootTable ctx.bundle dummy world history (roots r) (1+i.val) = ConstructedGoldPbsBlindSplit.rootTable ctx.bundle dummy world history ctx.proof.payload.sources.coefficients.val (ConstructedGoldPbsBlindSplit.slot half i)
    unfold ConstructedGoldPbsBlindSplit.rootTable
    rw [ordered,Nat.add_comm 1,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_cons_succ,
      List.getElem?_append_left (length.symm ▸ i.isLt),List.getElem?_take_of_lt i.isLt,List.getElem?_drop,tag]
    cases half <;> rfl
  have borrows (i : Fin 9) : read (9+i.val) = ConstructedGoldPbsBlindSplit.rootTable ctx.bundle dummy world history r.call.proof.borrowRoots.val i.val := by
    unfold read word ConstructedGoldPbsBlindSplit.rootTable
    rw [ordered,show 9+i.val = (8+i.val)+1 by omega,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
      List.getElem?_cons_succ,List.getElem?_append_right (by rw [length]; omega),length,Nat.add_sub_cancel_left]
  refine ⟨r,mem,pos,full.symm ▸ inside,?_⟩
  change (¬ConstructedGoldPbsBlindRadixSplit.Reconstructed (read 0) (fun i => read (1+i.val)) (fun i => read (9+i.val)) pos) ∨
    ∃ i, ¬ConstructedGoldPbsBlindRadixSplit.Member (fun j => read (1+j.val)) (fun j => read (9+j.val)) i pos
  simp only [first,digits,borrows]
  exact failed

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindRadixRoots
