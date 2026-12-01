module
public import FormalProof4FHE.HasteBoots.NativeGoldBatchPcsProgram
public import FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling
@[expose] public section

/-! The NTT verifier's two ordered batch PCS calls. Every original claim,
including aliases, is preserved. Receipts come from the actual accepted
batch executions and record their parent and attacker-memory handoff. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings
open NativeGoldBlockCode (Stored Tables)
open NativeSharedLookupParent (Oracle)
open NativeGoldPcsWire (Query)
open NativeLookupRequestWire (Table)
open NativePrefixCodec (Vector)
open NativeGoldBatchOpening (Opening)
open NativeTranscript (Transcript Observation)
open InputIndexedOracle (World)
open OracleProgram (Program bind run)
noncomputable section

abbrev Item := (Oracle Stored × Table) × Opening
structure Call where
  index : ℕ
  source : Oracle Stored
  query : Vector Query
  value : Table
  opening : Opening

def Call.context (call : Call) (tables : Tables) (fieldFuel : ℕ) (parent : Transcript) : NativeGoldBatchPcsProgram.Context :=
  ⟨tables,call.source.parameters,parent,call.source.root,call.query,call.value,call.opening,fieldFuel⟩

structure Receipt (Memory : Type) where
  call : Call
  before : Transcript
  memory : Memory
  work : NativeGoldBatchPcsProgram.Prepared
  completion : NativeGoldBatchPcsProgram.Completion Memory work.jobs.length
  after : Transcript
structure Progress (Memory : Type) where
  parent : Transcript
  memory : Memory
  receipts : List (Receipt Memory)
inductive Result (Memory : Type) where
  | done (progress : Progress Memory)
  | stopped (progress : Progress Memory) (call : Call) (outcome : NativeGoldBatchPcsProgram.Outcome Memory)

def advance {Memory : Type} (before : Progress Memory) (call : Call) : NativeGoldBatchPcsProgram.Outcome Memory → Option (Progress Memory)
  | .prior _ => none
  | .completed work completion => match completion.status with
      | .accepted parent => some ⟨parent,completion.pool.memory,before.receipts++[⟨call,before.parent,before.memory,work,completion,parent⟩]⟩
      | _ => none

def loop {Memory : Type} (tables : Tables) (query : Vector Query) (fieldFuel : ℕ) (choose : NativeGoldBatchPcsProgram.Scheduler Memory)
    (workerFuel : ℕ) : ℕ → List Item → Progress Memory → Program (Result Memory)
  | _,[],before => .pure (.done before)
  | index,item::rest,before =>
      let call : Call := ⟨index,item.1.1,query,item.1.2,item.2⟩
      bind (NativeGoldBatchPcsProgram.program (call.context tables fieldFuel before.parent) choose workerFuel before.memory)
        (fun outcome => match advance before call outcome with
          | none => .pure (.stopped before call outcome)
          | some after => loop tables query fieldFuel choose workerFuel (index+1) rest after)

def Checked {Memory : Type} (tables : Tables) (fieldFuel : ℕ) (choose : NativeGoldBatchPcsProgram.Scheduler Memory)
    (workerFuel : ℕ) (world : World) (receipt : Receipt Memory) : Prop :=
  (run (NativeGoldBatchPcsProgram.program (receipt.call.context tables fieldFuel receipt.before) choose workerFuel receipt.memory) world).run.1 =
    .completed receipt.work receipt.completion ∧ receipt.completion.status = .accepted receipt.after

theorem advance_spec {Memory : Type} (before : Progress Memory) (call : Call) (outcome : NativeGoldBatchPcsProgram.Outcome Memory)
    (after : Progress Memory) (advanced : advance before call outcome = some after) :
    ∃ work completion parent, outcome = .completed work completion ∧ completion.status = .accepted parent ∧
      after = ⟨parent,completion.pool.memory,before.receipts++[⟨call,before.parent,before.memory,work,completion,parent⟩]⟩ := by
  cases outcome with
  | prior prior => contradiction
  | completed work completion =>
      cases status : completion.status with
      | accepted parent =>
          simp only [advance,status] at advanced
          exact ⟨work,completion,parent,rfl,status,(Option.some.inj advanced).symm⟩
      | columns => simp only [advance,status] at advanced; contradiction
      | claim reason => simp only [advance,status] at advanced; contradiction
      | suspended => simp only [advance,status] at advanced; contradiction

inductive Trace {Memory : Type} (tables : Tables) (query : Vector Query) (fieldFuel : ℕ)
    (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (workerFuel : ℕ) (world : World) :
    ℕ → List Item → Progress Memory → Result Memory → List Observation → Prop
  | done (index : ℕ) (before : Progress Memory) : Trace tables query fieldFuel choose workerFuel world index [] before (.done before) []
  | stopped (index : ℕ) (item : Item) (rest : List Item) (before : Progress Memory) (outcome : NativeGoldBatchPcsProgram.Outcome Memory)
      (log : List Observation)
      (executed : (run (NativeGoldBatchPcsProgram.program ((⟨index,item.1.1,query,item.1.2,item.2⟩ : Call).context tables fieldFuel before.parent)
        choose workerFuel before.memory) world).run = (outcome,log))
      (failed : advance before ⟨index,item.1.1,query,item.1.2,item.2⟩ outcome = none) :
      Trace tables query fieldFuel choose workerFuel world index (item::rest) before
        (.stopped before ⟨index,item.1.1,query,item.1.2,item.2⟩ outcome) log
  | passed (index : ℕ) (item : Item) (rest : List Item) (before after : Progress Memory) (outcome : NativeGoldBatchPcsProgram.Outcome Memory)
      (log : List Observation) (result : Result Memory) (later : List Observation)
      (executed : (run (NativeGoldBatchPcsProgram.program ((⟨index,item.1.1,query,item.1.2,item.2⟩ : Call).context tables fieldFuel before.parent)
        choose workerFuel before.memory) world).run = (outcome,log))
      (advanced : advance before ⟨index,item.1.1,query,item.1.2,item.2⟩ outcome = some after)
      (tail : Trace tables query fieldFuel choose workerFuel world (index+1) rest after result later) :
      Trace tables query fieldFuel choose workerFuel world index (item::rest) before result (log++later)

theorem loop_trace {Memory : Type} (tables : Tables) (query : Vector Query) (fieldFuel : ℕ)
    (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (workerFuel index : ℕ) (items : List Item) (before : Progress Memory) (world : World) :
    Trace tables query fieldFuel choose workerFuel world index items before
      (run (loop tables query fieldFuel choose workerFuel index items before) world).run.1
      (run (loop tables query fieldFuel choose workerFuel index items before) world).run.2 := by
  induction items generalizing index before with
  | nil => exact .done index before
  | cons item rest ih =>
      let call : Call := ⟨index,item.1.1,query,item.1.2,item.2⟩
      let current := (run (NativeGoldBatchPcsProgram.program (call.context tables fieldFuel before.parent) choose workerFuel before.memory) world).run
      have currentAt : (run (NativeGoldBatchPcsProgram.program (call.context tables fieldFuel before.parent) choose workerFuel before.memory) world).run = (current.1,current.2) := rfl
      cases advanced : advance before call current.1 with
      | none =>
          simpa only [loop,call,current,OracleProgram.run_bind,ObservationReplay.run_bind,advanced,run,CanonicalTranscriptSampler.run_pure,List.append_nil] using
            Trace.stopped index item rest before current.1 current.2 currentAt advanced
      | some after =>
          simpa only [loop,call,current,OracleProgram.run_bind,ObservationReplay.run_bind,advanced,run,CanonicalTranscriptSampler.run_pure] using
            Trace.passed index item rest before after current.1 current.2 _ _ currentAt advanced (ih (index+1) after)

theorem Trace.receipts {Memory : Type} {tables : Tables} {query : Vector Query} {fieldFuel : ℕ}
    {choose : NativeGoldBatchPcsProgram.Scheduler Memory} {workerFuel : ℕ} {world : World}
    {index : ℕ} {items : List Item} {before : Progress Memory} {result : Result Memory} {log : List Observation}
    (trace : Trace tables query fieldFuel choose workerFuel world index items before result log) :
    ∀ after, result = .done after → ∀ receipt ∈ after.receipts, receipt ∈ before.receipts ∨
      Checked tables fieldFuel choose workerFuel world receipt ∧
      (run (NativeGoldBatchPcsProgram.program (receipt.call.context tables fieldFuel receipt.before) choose workerFuel receipt.memory) world).run.2.Sublist log := by
  induction trace with
  | done index before => intro after same receipt member; cases same; exact Or.inl member
  | stopped => intro after impossible; cases impossible
  | passed index item rest before after outcome observed result later executed advanced tail ih =>
      intro final same receipt member
      have found := ih final same receipt member
      obtain ⟨work,completion,parent,outcomeAt,accepted,afterAt⟩ := advance_spec before _ outcome after advanced
      rcases found with old | current
      · rw [afterAt] at old
        rcases List.mem_append.mp old with old | current
        · exact Or.inl old
        · cases List.mem_singleton.mp current
          refine Or.inr ⟨⟨?_,accepted⟩,?_⟩
          · exact (congrArg Prod.fst executed).trans outcomeAt
          · rw [congrArg Prod.snd executed]
            exact List.sublist_append_left _ _
      · exact Or.inr ⟨current.1,current.2.trans (List.sublist_append_right _ _)⟩

theorem Trace.done_calls {Memory : Type} {tables : Tables} {query : Vector Query} {fieldFuel : ℕ}
    {choose : NativeGoldBatchPcsProgram.Scheduler Memory} {workerFuel : ℕ} {world : World}
    {index : ℕ} {items : List Item} {before : Progress Memory} {result : Result Memory} {log : List Observation}
    (trace : Trace tables query fieldFuel choose workerFuel world index items before result log) :
    ∀ after, result = .done after → after.receipts.map Receipt.call = before.receipts.map Receipt.call ++
      (items.zipIdx index).map (fun entry => (⟨entry.2,entry.1.1.1,query,entry.1.1.2,entry.1.2⟩ : Call)) := by
  induction trace with
  | done index before => intro after same; cases same; simp
  | stopped => intro after impossible; cases impossible
  | passed index item rest before after outcome observed result later executed advanced tail ih =>
      intro final same
      have ordered := ih final same
      obtain ⟨_,_,_,_,_,afterAt⟩ := advance_spec before _ outcome after advanced
      rw [ordered,afterAt]
      simp only [List.map_append,List.map_cons,List.map_nil,List.zipIdx_cons,List.append_assoc,List.singleton_append]

/-- Every newly appended receipt has an index at or above the start. -/
private theorem Trace.new_index {Memory : Type} {tables : Tables} {query : Vector Query} {fieldFuel : ℕ}
    {choose : NativeGoldBatchPcsProgram.Scheduler Memory} {workerFuel : ℕ} {world : World}
    {index : ℕ} {items : List Item} {before : Progress Memory} {result : Result Memory} {log : List Observation}
    (trace : Trace tables query fieldFuel choose workerFuel world index items before result log) :
    ∀ after, result = .done after → ∀ receipt ∈ after.receipts,
      receipt ∉ before.receipts → index ≤ receipt.call.index := by
  induction trace with
  | done => intro after same receipt member fresh; cases same; exact (fresh member).elim
  | stopped => intro after same; cases same
  | passed index item rest before middle outcome observed result later executed advanced tail ih =>
    intro after same receipt member fresh
    by_cases retained : receipt ∈ middle.receipts
    · obtain ⟨_, _, _, _, _, middleAt⟩ := advance_spec before _ outcome middle advanced
      rw [middleAt, List.mem_append] at retained
      rcases retained with old | justAdded
      · exact (fresh old).elim
      · cases List.mem_singleton.mp justAdded
        exact le_rfl
    · exact (Nat.le_succ index).trans (ih after same receipt member retained)

/-- At the initial index a newly appended receipt uses the initial parent. -/
theorem Trace.first_parent {Memory : Type} {tables : Tables} {query : Vector Query} {fieldFuel : ℕ}
    {choose : NativeGoldBatchPcsProgram.Scheduler Memory} {workerFuel : ℕ} {world : World}
    {index : ℕ} {items : List Item} {before after : Progress Memory} {log : List Observation}
    (trace : Trace tables query fieldFuel choose workerFuel world index items before (.done after) log)
    (receipt : Receipt Memory) (member : receipt ∈ after.receipts)
    (fresh : receipt ∉ before.receipts) (first : receipt.call.index = index) :
    receipt.before = before.parent := by
  cases trace with
  | done => exact (fresh member).elim
  | passed index item rest before middle outcome observed _ later executed advanced tail =>
    by_cases retained : receipt ∈ middle.receipts
    · obtain ⟨_, _, _, _, _, middleAt⟩ := advance_spec before _ outcome middle advanced
      rw [middleAt, List.mem_append] at retained
      rcases retained with old | justAdded
      · exact (fresh old).elim
      · cases List.mem_singleton.mp justAdded
        rfl
    · have later := tail.new_index after rfl receipt member retained
      omega

end
end FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings
