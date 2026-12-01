module
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchNttHistory
public import FormalProof4FHE.HasteBoots.NativeGoldNttCoefficientReceipt
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionSource
@[expose] public section

/-! The actual final-coefficient batch receipt occurs in the complete PBS
history before extraction starts. The cut includes the complete preceding
monomial, key-switch prefix and radix executions in the same oracle world.
No earlier-history, source, framing or authentication certificate is an input. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionEarlyHistory
open ConstructedGoldClassicalKeySwitchEntry (Context Prefix program nativeContext)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeTranscript (Observation)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

def before {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) : List Observation :=
  (run (ConstructedGoldClassicalMonomialEntry.program ctx.monomial memory) world).run.2 ++
    ((run (NativeGoldKeySwitchPrefix.program (nativeContext ctx prior).front ctx.monomial.accumulator.radix.ntt.single
      ctx.monomial.accumulator.radix.ntt.batch prior.progress.memory) world).run.2 ++
    (run (NativeGoldRadixProgram.program reached.context ctx.monomial.accumulator.radix.ntt.single
      ctx.monomial.accumulator.radix.ntt.batch reached.product.progress.memory) world).run.2)

theorem initialized_cut {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    (run (program ctx memory) world).run.2 = before ctx memory world prior reached ++
      (run (NativeGoldKeySwitchExtraction.program (NativeGoldKeySwitchProgram.extractionContext (nativeContext ctx prior) reached)
        ctx.monomial.accumulator.radix.ntt.single reached.completed.batches.memory) world).run.2 := by
  have origin := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have observed := NativeGoldKeySwitchProgram.program_observations (nativeContext ctx prior) ctx.monomial.accumulator.radix.ntt.single
    ctx.monomial.accumulator.radix.ntt.batch prior.progress.memory world reached _ origin.2
  simp only [program,OracleProgram.run_bind,ObservationReplay.run_bind,origin.1,ConstructedGoldClassicalKeySwitchEntry.Prefix.outcome,
    ConstructedGoldClassicalKeySwitchEntry.afterMonomial,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
  rw [observed]
  simp only [before,List.append_assoc]

theorem initialized {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    ∃ child : NativeGoldPbsNttLoop.Receipt Memory, child ∈ reached.product.ntt.receipts ∧
      child.call.index = reached.product.front.bound.digits.val ∧
      ctx.proof.ntt.val[reached.product.front.bound.digits.val]? = some child.call.proof ∧
      ∃ receipt : NativeGoldNttRelationOpenings.Receipt Memory, receipt ∈ child.completion.receipts ∧ receipt.call.index = 0 ∧
        receipt.call.source = child.call.coefficients ∧
        receipt.call.source.parameters = (nativeContext ctx prior).front.input.parameters 0 ∧
        receipt.call.source.root = work.terminal.source.root ∧
        receipt.call.query = child.work.obligations.queries ∧ receipt.call.value = child.work.obligations.coefficients ∧
        receipt.call.opening = child.call.proof.coefficientOpening ∧
        NativeGoldNttRelationOpenings.Checked (nativeContext ctx prior).front.tables (nativeContext ctx prior).front.fieldFuel
          ctx.monomial.accumulator.radix.ntt.batch (nativeContext ctx prior).front.workerFuel world receipt ∧
        (run (NativeGoldBatchPcsProgram.program
          (receipt.call.context (nativeContext ctx prior).front.tables (nativeContext ctx prior).front.fieldFuel receipt.before)
          ctx.monomial.accumulator.radix.ntt.batch (nativeContext ctx prior).front.workerFuel receipt.memory) world).run.2.Sublist
            (before ctx memory world prior reached) := by
  have outer := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext ctx prior) ctx.monomial.accumulator.radix.ntt.single
    ctx.monomial.accumulator.radix.ntt.batch prior.progress.memory world reached _ outer.2
  obtain ⟨child,childMember,childIndex,parameters,_,root,_,proof,checked,observed⟩ :=
    NativeGoldKeySwitchNttHistory.initialized (nativeContext ctx prior).front ctx.monomial.accumulator.radix.ntt.single
      ctx.monomial.accumulator.radix.ntt.batch prior.progress.memory world reached.product.front reached.product.ntt
      reached.product.context _ native.front
  obtain ⟨receipt,member,index,source,query,values,opening,accepted,receiptObserved⟩ := NativeGoldNttCoefficientReceipt.initialized
    (child.call.context (nativeContext ctx prior).front.tables reached.product.front.shape (nativeContext ctx prior).front.fieldFuel
      (nativeContext ctx prior).front.workerFuel child.before) ctx.monomial.accumulator.radix.ntt.batch child.memory world child.work child.completion checked
  have finalRoot : (nativeContext ctx prior).front.input.proof.coefficients.val[reached.product.front.bound.digits.val]? =
      some work.terminal.source.root := ConstructedGoldClassicalExtractionSource.initialized_root ctx memory world prior reached work progress computed
  have sameRoot := Option.some.inj (root.symm.trans finalRoot)
  have frontObserved := NativeGoldKeySwitchNttHistory.ntt_observed (nativeContext ctx prior).front ctx.monomial.accumulator.radix.ntt.single
    ctx.monomial.accumulator.radix.ntt.batch prior.progress.memory world reached.product.front reached.product.ntt
    reached.product.context _ native.front
  have inFront := (receiptObserved.trans observed).trans frontObserved
  have inBefore : (run (NativeGoldKeySwitchPrefix.program (nativeContext ctx prior).front ctx.monomial.accumulator.radix.ntt.single
      ctx.monomial.accumulator.radix.ntt.batch prior.progress.memory) world).run.2.Sublist (before ctx memory world prior reached) :=
    (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  refine ⟨child,childMember,childIndex,proof,receipt,member,index,source,?_,?_,query,values,opening,accepted,inFront.trans inBefore⟩
  · rw [source]
    exact parameters
  · rw [source]
    exact sameRoot

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalExtractionEarlyHistory
