module
public import FormalProof4FHE.HasteBoots.NativeGoldRadixProgram
@[expose] public section

/-! The native two-half shared decomposition loop. Each call derives its
configuration immediately before execution and uses the original input root,
coefficient slice, borrow parameters and helper parameters. A successor runs
only after the actual shared lookup's final source batches complete. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop
open NativeGoldRadixProgram (Proof Runtime Reached Completed)
open NativeGoldPbsParameters (Roles)
open NativeGoldPbsSetupWire (Setup Sources)
open NativePrefixCodec (Vector)
open NativeTranscript (Transcript Observation)
open InputIndexedOracle (World)
open OracleProgram (Program bind run)
noncomputable section

structure Input where
  parameters : Roles
  setup : Setup
  sources : Sources
  proofs : Vector Proof
  runtime : Runtime
structure Call where
  half : ℕ
  input : NativeGoldRadixBinding.Input
  proof : Proof
def Call.context (call : Call) (runtime : Runtime) (parent : Transcript) : NativeGoldRadixProgram.Context :=
  ⟨call.input,parent,call.proof,runtime⟩
def prepare (input : Input) (half : ℕ) : Option Call :=
  (NativeGoldPbsValidation.decomposition input.setup.config).bind (fun (length,digits) =>
    (input.sources.inputs.val[half]?).bind (fun root => (input.proofs.val[half]?).bind (fun proof =>
      let coefficients := NativeGoldPbsParameters.publicSources (input.parameters 0) input.sources.coefficients
      if (half+1)*digits.val ≤ coefficients.val.length then
        (NativeGoldNttRelationData.vector ((coefficients.val.drop (half*digits.val)).take digits.val)).map (fun sources =>
          ⟨half,⟨⟨input.setup.config.brBits,length,input.setup.config.repetitions⟩,
            ⟨input.parameters 3,root⟩,input.parameters 4,input.parameters 5,sources⟩,proof⟩)
      else none)))
structure Receipt (Memory : Type) where
  call : Call
  before : Transcript
  memory : Memory
  reached : Reached Memory
  lookup : NativeGoldLookupVerification.Outcome Memory
  completed : Completed Memory
structure Progress (Memory : Type) where
  parent : Transcript
  memory : Memory
  receipts : List (Receipt Memory)
inductive Result (Memory : Type) where
  | done (progress : Progress Memory)
  | unavailable (progress : Progress Memory) (half : ℕ)
  | stopped (progress : Progress Memory) (call : Call) (outcome : NativeGoldRadixProgram.Outcome Memory)
def advance {Memory : Type} (before : Progress Memory) (call : Call) : NativeGoldRadixProgram.Outcome Memory → Option (Progress Memory)
  | .lookup reached lookup => (NativeGoldRadixProgram.completion lookup).map (fun completed =>
      ⟨completed.batches.parent,completed.batches.memory,before.receipts++[⟨call,before.parent,before.memory,reached,lookup,completed⟩]⟩)
  | _ => none
def loop {Memory : Type} (input : Input) (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory) :
    ℕ → ℕ → Progress Memory → Program (Result Memory)
  | _,0,before => .pure (.done before)
  | half,count+1,before => match prepare input half with
      | none => .pure (.unavailable before half)
      | some call => bind (NativeGoldRadixProgram.program (call.context input.runtime before.parent) single batch before.memory)
          (fun outcome => match advance before call outcome with
            | none => .pure (.stopped before call outcome)
            | some after => loop input single batch (half+1) count after)
def Checked {Memory : Type} (input : Input) (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (world : World) (receipt : Receipt Memory) : Prop :=
  prepare input receipt.call.half = some receipt.call ∧
    (run (NativeGoldRadixProgram.program (receipt.call.context input.runtime receipt.before) single batch receipt.memory) world).run.1 =
      .lookup receipt.reached receipt.lookup ∧ NativeGoldRadixProgram.completion receipt.lookup = some receipt.completed

theorem advance_spec {Memory : Type} (before : Progress Memory) (call : Call) (outcome : NativeGoldRadixProgram.Outcome Memory)
    (after : Progress Memory) (computed : advance before call outcome = some after) :
    ∃ reached lookup completed, outcome = .lookup reached lookup ∧ NativeGoldRadixProgram.completion lookup = some completed ∧
      after = ⟨completed.batches.parent,completed.batches.memory,before.receipts++[⟨call,before.parent,before.memory,reached,lookup,completed⟩]⟩ := by
  cases outcome <;> try contradiction
  rename_i reached lookup
  obtain ⟨completed,completedAt,same⟩ := Option.map_eq_some_iff.mp computed
  exact ⟨reached,lookup,completed,rfl,completedAt,same.symm⟩

inductive Trace {Memory : Type} (input : Input) (single : NativeGoldPcsProgram.Scheduler Memory)
    (batch : NativeGoldBatchPcsProgram.Scheduler Memory) (world : World) : ℕ → ℕ → Progress Memory → Result Memory → List Observation → Prop
  | done (half : ℕ) (before : Progress Memory) : Trace input single batch world half 0 before (.done before) []
  | unavailable (half count : ℕ) (before : Progress Memory) (failed : prepare input half = none) :
      Trace input single batch world half (count+1) before (.unavailable before half) []
  | stopped (half count : ℕ) (before : Progress Memory) (call : Call) (outcome : NativeGoldRadixProgram.Outcome Memory) (log : List Observation)
      (prepared : prepare input half = some call)
      (executed : (run (NativeGoldRadixProgram.program (call.context input.runtime before.parent) single batch before.memory) world).run = (outcome,log))
      (failed : advance before call outcome = none) : Trace input single batch world half (count+1) before (.stopped before call outcome) log
  | passed (half count : ℕ) (before after : Progress Memory) (call : Call) (outcome : NativeGoldRadixProgram.Outcome Memory)
      (log later : List Observation) (result : Result Memory) (prepared : prepare input half = some call)
      (executed : (run (NativeGoldRadixProgram.program (call.context input.runtime before.parent) single batch before.memory) world).run = (outcome,log))
      (advanced : advance before call outcome = some after)
      (tail : Trace input single batch world (half+1) count after result later) : Trace input single batch world half (count+1) before result (log++later)

theorem loop_trace {Memory : Type} (input : Input) (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (half count : ℕ) (before : Progress Memory) (world : World) :
    Trace input single batch world half count before (run (loop input single batch half count before) world).run.1
      (run (loop input single batch half count before) world).run.2 := by
  induction count generalizing half before with
  | zero => exact .done half before
  | succ count ih =>
      cases prepared : prepare input half with
      | none => simpa only [loop,prepared,run,CanonicalTranscriptSampler.run_pure] using Trace.unavailable half count before prepared
      | some call =>
          let current := (run (NativeGoldRadixProgram.program (call.context input.runtime before.parent) single batch before.memory) world).run
          have currentAt : (run (NativeGoldRadixProgram.program (call.context input.runtime before.parent) single batch before.memory) world).run = (current.1,current.2) := rfl
          cases advanced : advance before call current.1 with
          | none =>
              simpa only [loop,prepared,current,OracleProgram.run_bind,ObservationReplay.run_bind,advanced,run,CanonicalTranscriptSampler.run_pure,List.append_nil] using
                Trace.stopped half count before call current.1 current.2 prepared currentAt advanced
          | some after =>
              simpa only [loop,prepared,current,OracleProgram.run_bind,ObservationReplay.run_bind,advanced,run,CanonicalTranscriptSampler.run_pure] using
                Trace.passed half count before after call current.1 current.2 _ _ prepared currentAt advanced (ih (half+1) after)

theorem prepare_spec (input : Input) (half : ℕ) (call : Call) (computed : prepare input half = some call) :
    call.half = half ∧ ∃ length digits root proof sources,
      NativeGoldPbsValidation.decomposition input.setup.config = some (length,digits) ∧
      input.sources.inputs.val[half]? = some root ∧ input.proofs.val[half]? = some proof ∧
      sources.val = (((NativeGoldPbsParameters.publicSources (input.parameters 0) input.sources.coefficients).val.drop (half*digits.val)).take digits.val) ∧
      call = ⟨half,⟨⟨input.setup.config.brBits,length,input.setup.config.repetitions⟩,
        ⟨input.parameters 3,root⟩,input.parameters 4,input.parameters 5,sources⟩,proof⟩ := by
  obtain ⟨pair,decomposed,rest⟩ := Option.bind_eq_some_iff.mp computed
  rcases pair with ⟨length,digits⟩
  obtain ⟨root,rootAt,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨proof,proofAt,rest⟩ := Option.bind_eq_some_iff.mp rest
  dsimp only at rest
  split at rest
  · obtain ⟨sources,sourcesAt,same⟩ := Option.map_eq_some_iff.mp rest
    cases same
    exact ⟨rfl,length,digits,root,proof,sources,decomposed,rootAt,proofAt,NativeGoldNttRelationData.vector_spec _ _ sourcesAt,rfl⟩
  · cases rest

theorem Trace.receipts {Memory : Type} {input : Input} {single : NativeGoldPcsProgram.Scheduler Memory} {batch : NativeGoldBatchPcsProgram.Scheduler Memory}
    {world : World} {half count : ℕ} {before : Progress Memory} {result : Result Memory} {log : List Observation}
    (trace : Trace input single batch world half count before result log) :
    ∀ after, result = .done after → after.receipts.length = before.receipts.length+count ∧
      ∀ receipt ∈ after.receipts, receipt ∈ before.receipts ∨ Checked input single batch world receipt ∧
        (run (NativeGoldRadixProgram.program (receipt.call.context input.runtime receipt.before) single batch receipt.memory) world).run.2.Sublist log := by
  induction trace with
  | done half before => intro after same; cases same; exact ⟨by omega,fun _ member => Or.inl member⟩
  | unavailable => intro after impossible; cases impossible
  | stopped => intro after impossible; cases impossible
  | passed half count before next call outcome observed result later prepared executed advanced tail ih =>
      intro after done
      obtain ⟨length,members⟩ := ih after done
      obtain ⟨reached,lookup,completed,outcomeAt,completedAt,nextAt⟩ := advance_spec before call outcome next advanced
      refine ⟨?_,?_⟩
      · rw [nextAt,List.length_append,List.length_singleton] at length
        omega
      · intro receipt member
        rcases members receipt member with old | checked
        · rw [nextAt] at old
          rcases List.mem_append.mp old with old | added
          · exact Or.inl old
          · cases List.mem_singleton.mp added
            have halfAt := (prepare_spec input half call prepared).1
            exact Or.inr ⟨⟨by simpa only [halfAt] using prepared,(congrArg Prod.fst executed).trans outcomeAt,completedAt⟩,
              by rw [congrArg Prod.snd executed]; exact List.sublist_append_left _ _⟩
        · exact Or.inr ⟨checked.1,checked.2.trans (List.sublist_append_right _ _)⟩

theorem Trace.indices {Memory : Type} {input : Input} {single : NativeGoldPcsProgram.Scheduler Memory} {batch : NativeGoldBatchPcsProgram.Scheduler Memory}
    {world : World} {half count : ℕ} {before : Progress Memory} {result : Result Memory} {log : List Observation}
    (trace : Trace input single batch world half count before result log) :
    ∀ after, result = .done after → after.receipts.map (fun receipt => receipt.call.half) =
      before.receipts.map (fun receipt => receipt.call.half) ++ List.range' half count := by
  induction trace with
  | done half before => intro after same; cases same; simp
  | unavailable => intro after impossible; cases impossible
  | stopped => intro after impossible; cases impossible
  | passed half count before next call outcome observed result later prepared executed advanced tail ih =>
      intro after done
      have ordered := ih after done
      obtain ⟨_,_,_,_,_,nextAt⟩ := advance_spec before call outcome next advanced
      have halfAt := (prepare_spec input half call prepared).1
      rw [ordered,nextAt]
      simp only [List.map_append,List.map_cons,List.map_nil,List.range'_succ,List.append_assoc,List.singleton_append,halfAt]

end
end FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop
