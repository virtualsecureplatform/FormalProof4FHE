module
public import FormalProof4FHE.HasteBoots.NativeGoldLinearReceipts
public import FormalProof4FHE.HasteBoots.NativeGoldRadixPrefixExtension
import all Init.Data.String.Defs
@[expose] public section

/-! Actual accepted linear openings derive their framing and response bounds
from the original parent and checked dimensions. All receipt parents and
scheduler memories remain those of the sequential native execution. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptFrames
open NativeGoldRelationOpenings (Trace Item Call Progress Result)
open NativeGoldBlockCode (Tables)
open NativeTranscriptFraming (Framed)
open NativeTranscript (utf8)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

def Valid {Memory : Type} (tables : Tables) (fieldFuel : ℕ) (progress : Progress Memory) : Prop :=
  Framed progress.parent ∧ ∀ receipt ∈ progress.receipts,
    SingleOpeningAvailability.Framed (receipt.call.context tables fieldFuel receipt.before) ∧
    (SingleOpeningColumnLaw.payload receipt.call.opening).length < TranscriptFrame.lengthLimit

theorem trace {Memory : Type} {tables : Tables} {query : NativeGoldPcsWire.Query} {fieldFuel : ℕ}
    {choose : NativeGoldPcsProgram.Scheduler Memory} {workerFuel : ℕ} {world : World}
    {index : ℕ} {items : List Item} {before : Progress Memory} {result : Result Memory} {log : List NativeTranscript.Observation}
    (executed : Trace tables query fieldFuel choose workerFuel world index items before result log)
    (small : ∀ item ∈ items, item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21)
    (valid : Valid tables fieldFuel before) :
    ∀ after, result = .done after → Valid tables fieldFuel after := by
  revert small valid
  induction executed with
  | done index before => intro small valid after same; cases same; exact valid
  | stopped => intro small valid after impossible; cases impossible
  | passed index item rest before after outcome log result later executed advanced tail ih =>
    intro small valid final done
    obtain ⟨work,completion,next,sameOutcome,accepted,sameAfter⟩ := NativeGoldRelationOpenings.advance_spec before _ outcome after advanced
    have completed := (congrArg Prod.fst executed).trans sameOutcome
    have prepared := (NativeGoldPcsProgram.completed_origin _ choose workerFuel before.memory world work completion completed).prepared
    have bounds := small item List.mem_cons_self
    have domain := NativeGoldPcsCheckedFrames.prepared_domain _ world work prepared bounds.1 bounds.2
    have extension := NativeGoldPcsTranscriptExtension.accepted _ choose workerFuel before.memory world work completion completed next accepted domain
    apply ih (fun value member => small value (List.mem_cons_of_mem item member)) ?_ final done
    rw [sameAfter]
    constructor
    · exact NativeTranscriptFraming.of_extension valid.1 extension
    · intro receipt member
      rcases List.mem_append.mp member with old | added
      · exact valid.2 receipt old
      · obtain rfl := List.mem_singleton.mp added
        obtain ⟨frames,bytes,framed⟩ := valid.1
        exact ⟨⟨frames,bytes,framed,domain.1⟩,domain.2⟩

/-- Each newly accepted call extends the original opening-loop parent. -/
theorem trace_lineage {Memory : Type} {tables : Tables} {query : NativeGoldPcsWire.Query} {fieldFuel : ℕ}
    {choose : NativeGoldPcsProgram.Scheduler Memory} {workerFuel : ℕ} {world : World}
    {index : ℕ} {items : List Item} {before : Progress Memory} {result : Result Memory} {log : List NativeTranscript.Observation}
    (executed : Trace tables query fieldFuel choose workerFuel world index items before result log)
    (small : ∀ item ∈ items, item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21) :
    ∀ after, result = .done after → ∀ receipt ∈ after.receipts, receipt ∈ before.receipts ∨
      NativeTranscriptExtension.Extends before.parent receipt.before := by
  revert small
  induction executed with
  | done index before => intro _ after same receipt member; cases same; exact Or.inl member
  | stopped => intro _ after impossible; cases impossible
  | passed index item rest before after outcome log result later executed advanced tail ih =>
    intro small final done receipt member
    obtain ⟨work, completion, next, sameOutcome, accepted, sameAfter⟩ :=
      NativeGoldRelationOpenings.advance_spec before _ outcome after advanced
    rcases ih (fun value member => small value (List.mem_cons_of_mem item member)) final done receipt member with retained | added
    · rw [sameAfter] at retained
      rcases List.mem_append.mp retained with old | newest
      · exact Or.inl old
      · obtain rfl := List.mem_singleton.mp newest
        exact Or.inr (NativeTranscriptExtension.Extends.refl _)
    · have completed := (congrArg Prod.fst executed).trans sameOutcome
      have bounds := small item List.mem_cons_self
      have extended := NativeGoldPcsCheckedFrames.accepted_extension _ choose workerFuel before.memory world work completion
        completed next accepted bounds.1 bounds.2
      have nextParent : NativeTranscriptExtension.Extends before.parent after.parent := by
        rw [sameAfter]
        exact extended
      exact Or.inr (nextParent.trans added)

theorem program_lineage {Memory : Type} (ctx : NativeGoldLinearProgram.Context) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (work : NativeGoldLinearProgram.Prepared) (progress : Progress Memory)
    (computed : (run (NativeGoldLinearProgram.program ctx choose memory) world).run.1 = .verification work (.done progress))
    (framed : Framed ctx.parent) (sourceCount : ctx.sources.val.length ≤ 2^21) (relationCount : ctx.relations.val.length ≤ 2^21)
    (terms : ∀ relation ∈ ctx.relations.val, relation.val.length ≤ 1024)
    (sources : ∀ source ∈ ctx.sources.val, source.parameters.width.val ≤ 4 ∧ source.parameters.numVariables.val ≤ 21) :
    Valid ctx.tables ctx.fieldFuel progress ∧
      ∀ receipt ∈ progress.receipts, NativeTranscriptExtension.Extends ctx.parent receipt.before := by
  have original := NativeGoldLinearProgram.program_origin ctx choose memory world work (.done progress) computed
  have bound := NativeGoldLinearTranscriptExtension.binding ctx world work.bound original.1 sourceCount relationCount terms
  have sampled := NativeGoldLinearTranscriptExtension.compression work.bound.first.parameters.width ctx.fieldFuel work.bound.first.parameters.numVariables.val
    ⟨work.bound.parent,[]⟩ world work.compression original.2.1
  have opened := NativeGoldRelationOpenings.loop_trace ctx.tables work.query ctx.fieldFuel choose ctx.workerFuel 0
    (NativeGoldLinearProgram.items ctx) ⟨work.compression.parent,memory,[]⟩ world
  have calls : ∀ item ∈ NativeGoldLinearProgram.items ctx,
      item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21 := by
    intro item member
    exact sources item.1.1 (List.of_mem_zip (List.of_mem_zip member).1).1
  have before := bound.trans sampled
  refine ⟨trace opened calls ⟨NativeTranscriptFraming.of_extension framed before, by simp⟩ progress original.2.2.2.2.2, ?_⟩
  intro receipt member
  exact before.trans ((trace_lineage opened calls progress original.2.2.2.2.2 receipt member).resolve_left List.not_mem_nil)

theorem program {Memory : Type} (ctx : NativeGoldLinearProgram.Context) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (work : NativeGoldLinearProgram.Prepared) (progress : Progress Memory)
    (computed : (run (NativeGoldLinearProgram.program ctx choose memory) world).run.1 = .verification work (.done progress))
    (framed : Framed ctx.parent) (sourceCount : ctx.sources.val.length ≤ 2^21) (relationCount : ctx.relations.val.length ≤ 2^21)
    (terms : ∀ relation ∈ ctx.relations.val, relation.val.length ≤ 1024)
    (sources : ∀ source ∈ ctx.sources.val, source.parameters.width.val ≤ 4 ∧ source.parameters.numVariables.val ≤ 21) :
    Valid ctx.tables ctx.fieldFuel progress :=
  (program_lineage ctx choose memory world work progress computed framed sourceCount relationCount terms sources).1

theorem radix_lineage {Memory : Type} (ctx : NativeGoldRadixProgram.Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (reached : NativeGoldRadixProgram.Reached Memory) (result : NativeGoldLookupVerification.Outcome Memory)
    (executed : (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.1 = .lookup reached result)
    (framed : Framed ctx.parent)
    (source : ctx.input.source.parameters.width.val ≤ 4 ∧ ctx.input.source.parameters.numVariables.val ≤ 21) :
    Valid ctx.runtime.tables ctx.runtime.fieldFuel reached.linear ∧
      ∀ receipt ∈ reached.linear.receipts, NativeTranscriptExtension.Extends ctx.parent receipt.before := by
  have original := NativeGoldRadixProgram.program_origin ctx single batch memory world reached result executed
  have bound := NativeGoldRadixBinding.binding_origin ctx.parent ctx.input world reached.bound original.1
  have geometry := NativeGoldRadixBinding.geometry_spec ctx.input reached.bound.geometry bound.1
  have digits := (NativeGoldPbsDigits.count_spec _ _ _ _ geometry.1).choose_spec.2.2
  have assembled := NativeGoldRadixConstruction.assemble_spec ctx.input reached.bound ctx.proof.borrowRoots reached.assembly original.2.1
  have relations := NativeGoldRadixPrefixExtension.relations_size ctx.input.config reached.relations original.2.2.1
  have first := NativeGoldRadixPrefixExtension.binding ctx.parent ctx.input world reached.bound original.1
  have roots := NativeGoldSetupFrameSize.roots_length ctx.proof.borrowRoots
  have borrowCount : ctx.proof.borrowRoots.val.length ≤ 65 := by omega
  have borrow : NativeTranscriptExtension.Extends reached.bound.parent reached.assembly.parent := by
    rw [assembled.2.2.2.2]
    apply NativeTranscriptExtension.absorb _ 1 (utf8 "packed canonical decomposition borrow roots") _
    constructor
    · change (utf8 "packed canonical decomposition borrow roots").length < TranscriptFrame.lengthLimit
      decide +kernel
    · exact lt_of_le_of_lt (show (NativeGoldPbsSetupWire.rootsCodec.encode ctx.proof.borrowRoots).length ≤ 4169 by omega)
        (by decide +kernel : 4169 < TranscriptFrame.lengthLimit)
  have sourceCount : reached.assembly.linear.val.length ≤ 130 := by
    rw [assembled.2.2.1,List.length_cons,List.length_append,geometry.2.1,assembled.2.1]
    simp only [NativeGoldPbsParameters.publicSources,List.length_map]
    omega
  have sources : ∀ value ∈ reached.assembly.linear.val,
      value.parameters.width.val ≤ 4 ∧ value.parameters.numVariables.val ≤ 21 := by
    intro value member
    rw [assembled.2.2.1] at member
    rcases List.mem_cons.mp member with same | member
    · subst value; exact source
    · rcases List.mem_append.mp member with digit | borrow
      · have same := geometry.2.2.2.2.2 value digit
        rw [same.1,same.2]
        exact source
      · rw [assembled.2.1] at borrow
        obtain ⟨root,_,same⟩ := List.mem_map.mp borrow
        cases same
        change ctx.input.borrow.width.val ≤ 4 ∧ ctx.input.borrow.numVariables.val ≤ 21
        rw [geometry.2.2.2.1,geometry.2.2.2.2.1]
        exact source
  have checked := program_lineage (NativeGoldRadixProgram.linearContext ctx reached.assembly reached.relations)
    single memory world reached.linearWork reached.linear original.2.2.2.1
    (NativeTranscriptFraming.of_extension framed (first.trans borrow))
    (sourceCount.trans (by decide +kernel)) (by change reached.relations.val.length ≤ 2^21; omega)
    (fun relation member => (relations.2 relation member).trans (by decide +kernel)) sources
  exact ⟨checked.1, fun receipt member => (first.trans borrow).trans (checked.2 receipt member)⟩


theorem radix {Memory : Type} (ctx : NativeGoldRadixProgram.Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (reached : NativeGoldRadixProgram.Reached Memory) (result : NativeGoldLookupVerification.Outcome Memory)
    (executed : (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.1 = .lookup reached result)
    (framed : Framed ctx.parent)
    (source : ctx.input.source.parameters.width.val ≤ 4 ∧ ctx.input.source.parameters.numVariables.val ≤ 21) :
    Valid ctx.runtime.tables ctx.runtime.fieldFuel reached.linear :=
  (radix_lineage ctx single batch memory world reached result executed framed source).1

end
end FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptFrames
