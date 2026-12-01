module
public import FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram
@[expose] public section

/-! Sequential canonical PBS NTT children, retaining every original source
slot. A child starts only after the preceding child's two batch verifications
finish, using its returned transcript and attacker memory in the same world. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPbsNttLoop
open NativeGoldNttRelationWire (Shape Proof)
open NativeGoldBlockCode (Stored Tables)
open NativeSharedLookupParent (Oracle)
open NativeTranscript (Transcript Observation)
open InputIndexedOracle (World)
open OracleProgram (Program bind run)
noncomputable section

abbrev Item := (Oracle Stored × Oracle Stored) × Proof
structure Call where
  index : ℕ
  coefficients : Oracle Stored
  evaluations : Oracle Stored
  proof : Proof
def Call.context (call : Call) (tables : Tables) (shape : Shape) (fieldFuel workerFuel : ℕ) (parent : Transcript) :
    NativeGoldNttRelationProgram.Context :=
  ⟨tables,parent,shape,call.coefficients,call.evaluations,call.proof,fieldFuel,workerFuel⟩
structure Receipt (Memory : Type) where
  call : Call
  before : Transcript
  memory : Memory
  work : NativeGoldNttRelationSampling.Prepared
  completion : NativeGoldNttRelationOpenings.Progress Memory
structure Progress (Memory : Type) where
  parent : Transcript
  memory : Memory
  receipts : List (Receipt Memory)
inductive Result (Memory : Type) where
  | done (progress : Progress Memory)
  | stopped (progress : Progress Memory) (call : Call) (outcome : NativeGoldNttRelationProgram.Outcome Memory)
def advance {Memory : Type} (before : Progress Memory) (call : Call) : NativeGoldNttRelationProgram.Outcome Memory → Option (Progress Memory)
  | .verification work (.done completion) => some ⟨completion.parent,completion.memory,before.receipts++[⟨call,before.parent,before.memory,work,completion⟩]⟩
  | _ => none
def loop {Memory : Type} (tables : Tables) (shape : Shape) (fieldFuel : ℕ) (choose : NativeGoldBatchPcsProgram.Scheduler Memory)
    (workerFuel : ℕ) : ℕ → List Item → Progress Memory → Program (Result Memory)
  | _,[],before => .pure (.done before)
  | index,item::rest,before =>
      let call : Call := ⟨index,item.1.1,item.1.2,item.2⟩
      bind (NativeGoldNttRelationProgram.program (call.context tables shape fieldFuel workerFuel before.parent) choose before.memory)
        (fun outcome => match advance before call outcome with
          | none => .pure (.stopped before call outcome)
          | some after => loop tables shape fieldFuel choose workerFuel (index+1) rest after)
def Checked {Memory : Type} (tables : Tables) (shape : Shape) (fieldFuel : ℕ) (choose : NativeGoldBatchPcsProgram.Scheduler Memory)
    (workerFuel : ℕ) (world : World) (receipt : Receipt Memory) : Prop :=
  (run (NativeGoldNttRelationProgram.program (receipt.call.context tables shape fieldFuel workerFuel receipt.before) choose receipt.memory) world).run.1 =
    .verification receipt.work (.done receipt.completion)

theorem advance_spec {Memory : Type} (before : Progress Memory) (call : Call) (outcome : NativeGoldNttRelationProgram.Outcome Memory)
    (after : Progress Memory) (advanced : advance before call outcome = some after) :
    ∃ work completion, outcome = .verification work (.done completion) ∧
      after = ⟨completion.parent,completion.memory,before.receipts++[⟨call,before.parent,before.memory,work,completion⟩]⟩ := by
  cases outcome with
  | sampling _ => cases advanced
  | verification work result =>
      cases result with
      | stopped _ _ _ => cases advanced
      | done completion => exact ⟨work,completion,rfl,(Option.some.inj advanced).symm⟩

inductive Trace {Memory : Type} (tables : Tables) (shape : Shape) (fieldFuel : ℕ)
    (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (workerFuel : ℕ) (world : World) :
    ℕ → List Item → Progress Memory → Result Memory → List Observation → Prop
  | done (index : ℕ) (before : Progress Memory) : Trace tables shape fieldFuel choose workerFuel world index [] before (.done before) []
  | stopped (index : ℕ) (item : Item) (rest : List Item) (before : Progress Memory) (outcome : NativeGoldNttRelationProgram.Outcome Memory)
      (log : List Observation)
      (executed : (run (NativeGoldNttRelationProgram.program ((⟨index,item.1.1,item.1.2,item.2⟩ : Call).context tables shape fieldFuel workerFuel before.parent)
        choose before.memory) world).run = (outcome,log))
      (failed : advance before ⟨index,item.1.1,item.1.2,item.2⟩ outcome = none) :
      Trace tables shape fieldFuel choose workerFuel world index (item::rest) before (.stopped before ⟨index,item.1.1,item.1.2,item.2⟩ outcome) log
  | passed (index : ℕ) (item : Item) (rest : List Item) (before after : Progress Memory) (outcome : NativeGoldNttRelationProgram.Outcome Memory)
      (log : List Observation) (result : Result Memory) (later : List Observation)
      (executed : (run (NativeGoldNttRelationProgram.program ((⟨index,item.1.1,item.1.2,item.2⟩ : Call).context tables shape fieldFuel workerFuel before.parent)
        choose before.memory) world).run = (outcome,log))
      (advanced : advance before ⟨index,item.1.1,item.1.2,item.2⟩ outcome = some after)
      (tail : Trace tables shape fieldFuel choose workerFuel world (index+1) rest after result later) :
      Trace tables shape fieldFuel choose workerFuel world index (item::rest) before result (log++later)

theorem loop_trace {Memory : Type} (tables : Tables) (shape : Shape) (fieldFuel : ℕ)
    (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (workerFuel index : ℕ) (items : List Item) (before : Progress Memory) (world : World) :
    Trace tables shape fieldFuel choose workerFuel world index items before
      (run (loop tables shape fieldFuel choose workerFuel index items before) world).run.1
      (run (loop tables shape fieldFuel choose workerFuel index items before) world).run.2 := by
  induction items generalizing index before with
  | nil => exact .done index before
  | cons item rest ih =>
      let call : Call := ⟨index,item.1.1,item.1.2,item.2⟩
      let current := (run (NativeGoldNttRelationProgram.program (call.context tables shape fieldFuel workerFuel before.parent) choose before.memory) world).run
      have currentAt : (run (NativeGoldNttRelationProgram.program (call.context tables shape fieldFuel workerFuel before.parent) choose before.memory) world).run = (current.1,current.2) := rfl
      cases advanced : advance before call current.1 with
      | none =>
          simpa only [loop,call,current,OracleProgram.run_bind,ObservationReplay.run_bind,advanced,run,CanonicalTranscriptSampler.run_pure,List.append_nil] using
            Trace.stopped index item rest before current.1 current.2 currentAt advanced
      | some after =>
          simpa only [loop,call,current,OracleProgram.run_bind,ObservationReplay.run_bind,advanced,run,CanonicalTranscriptSampler.run_pure] using
            Trace.passed index item rest before after current.1 current.2 _ _ currentAt advanced (ih (index+1) after)

theorem Trace.receipts {Memory : Type} {tables : Tables} {shape : Shape} {fieldFuel : ℕ}
    {choose : NativeGoldBatchPcsProgram.Scheduler Memory} {workerFuel : ℕ} {world : World}
    {index : ℕ} {items : List Item} {before : Progress Memory} {result : Result Memory} {log : List Observation}
    (trace : Trace tables shape fieldFuel choose workerFuel world index items before result log) :
    ∀ after, result = .done after → ∀ receipt ∈ after.receipts, receipt ∈ before.receipts ∨
      Checked tables shape fieldFuel choose workerFuel world receipt ∧
      (run (NativeGoldNttRelationProgram.program (receipt.call.context tables shape fieldFuel workerFuel receipt.before) choose receipt.memory) world).run.2.Sublist log := by
  induction trace with
  | done index before => intro after same receipt member; cases same; exact Or.inl member
  | stopped => intro after impossible; cases impossible
  | passed index item rest before after outcome observed result later executed advanced tail ih =>
      intro final same receipt member
      have found := ih final same receipt member
      obtain ⟨work,completion,outcomeAt,afterAt⟩ := advance_spec before _ outcome after advanced
      rcases found with old | current
      · rw [afterAt] at old
        rcases List.mem_append.mp old with old | current
        · exact Or.inl old
        · cases List.mem_singleton.mp current
          refine Or.inr ⟨?_,?_⟩
          · exact (congrArg Prod.fst executed).trans outcomeAt
          · rw [congrArg Prod.snd executed]
            exact List.sublist_append_left _ _
      · exact Or.inr ⟨current.1,current.2.trans (List.sublist_append_right _ _)⟩

theorem Trace.done_calls {Memory : Type} {tables : Tables} {shape : Shape} {fieldFuel : ℕ}
    {choose : NativeGoldBatchPcsProgram.Scheduler Memory} {workerFuel : ℕ} {world : World}
    {index : ℕ} {items : List Item} {before : Progress Memory} {result : Result Memory} {log : List Observation}
    (trace : Trace tables shape fieldFuel choose workerFuel world index items before result log) :
    ∀ after, result = .done after → after.receipts.map Receipt.call = before.receipts.map Receipt.call ++
      (items.zipIdx index).map (fun entry => (⟨entry.2,entry.1.1.1,entry.1.1.2,entry.1.2⟩ : Call)) := by
  induction trace with
  | done index before => intro after same; cases same; simp
  | stopped => intro after impossible; cases impossible
  | passed index item rest before after outcome observed result later executed advanced tail ih =>
      intro final same
      have ordered := ih final same
      obtain ⟨_,_,_,afterAt⟩ := advance_spec before _ outcome after advanced
      rw [ordered,afterAt]
      simp only [List.map_append,List.map_cons,List.map_nil,List.zipIdx_cons,List.append_assoc,List.singleton_append]


end
end FormalProof4FHE.HasteBoots.NativeGoldPbsNttLoop
