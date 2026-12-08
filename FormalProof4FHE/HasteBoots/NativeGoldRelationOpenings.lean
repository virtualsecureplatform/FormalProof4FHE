module
public import FormalProof4FHE.HasteBoots.NativeGoldPcsProgram
public import FormalProof4FHE.HasteBoots.NativeGoldRelationTerminal
@[expose] public section

/-! The actual canonical relation's sequential single-source PCS loop.
Every original factor is verified, including repeated sources. Receipts
are derived from accepted native PCS executions in this same oracle world;
they are instrumentation, not supplied authentication certificates. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings
open NativeGoldBlockCode (Stored Tables)
open NativeSharedLookupParent (Oracle)
open NativeGoldPcsWire (Query)
open NativeGoldPackedZeroWire (Row)
open NativeGoldPcsOpening (Opening)
open NativeTranscript (Transcript Observation)
open InputIndexedOracle (World)
open OracleProgram (Program bind run)
noncomputable section

abbrev Item := (Oracle Stored × Row) × Opening
structure Call where
  index : ℕ
  source : Oracle Stored
  query : Query
  value : Row
  opening : Opening

def Call.context (call : Call) (tables : Tables) (fieldFuel : ℕ) (parent : Transcript) : NativeGoldPcsExecution.Context :=
  ⟨tables,call.source.parameters,parent,call.source.root,call.query,call.value,call.opening,fieldFuel⟩

structure Receipt (Memory : Type) where
  call : Call
  before : Transcript
  memory : Memory
  work : NativeGoldPcsWorkers.Prepared
  completion : NativeGoldPcsAcceptance.Completion Memory work.jobs.length
  after : Transcript
structure Progress (Memory : Type) where
  parent : Transcript
  memory : Memory
  receipts : List (Receipt Memory)
inductive Result (Memory : Type) where
  | done (progress : Progress Memory)
  | stopped (progress : Progress Memory) (call : Call) (outcome : NativeGoldPcsProgram.Outcome Memory)

def advance {Memory : Type} (before : Progress Memory) (call : Call) : NativeGoldPcsProgram.Outcome Memory → Option (Progress Memory)
  | .prefix _ => none
  | .completed work completion => match completion.status with
      | .accepted parent => some ⟨parent,completion.pool.memory,before.receipts++[⟨call,before.parent,before.memory,work,completion,parent⟩]⟩
      | _ => none

def loop {Memory : Type} (tables : Tables) (query : Query) (fieldFuel : ℕ) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (workerFuel : ℕ) : ℕ → List Item → Progress Memory → Program (Result Memory)
  | _,[],before => .pure (.done before)
  | index,item::rest,before =>
      let call : Call := ⟨index,item.1.1,query,item.1.2,item.2⟩
      bind (NativeGoldPcsProgram.program (call.context tables fieldFuel before.parent) choose workerFuel before.memory)
        (fun outcome => match advance before call outcome with
          | none => .pure (.stopped before call outcome)
          | some after => loop tables query fieldFuel choose workerFuel (index+1) rest after)

/-- Replay a verified opening at any position. Its observations precede
the suffix, and the receipt carries the transcript and worker memory forward. -/
theorem loop_step_accepted {Memory : Type} (tables : Tables) (query : Query)
    (fieldFuel workerFuel index : ℕ) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (world : World) (item : Item) (rest : List Item) (before : Progress Memory)
    (work : NativeGoldPcsWorkers.Prepared)
    (completion : NativeGoldPcsAcceptance.Completion Memory work.jobs.length)
    (next : Transcript) (observations : List NativeTranscript.Observation)
    (accepted : completion.status = .accepted next) :
    let call : Call := ⟨index, item.1.1, query, item.1.2, item.2⟩
    (run (NativeGoldPcsProgram.program (call.context tables fieldFuel before.parent)
      choose workerFuel before.memory) world).run = (.completed work completion, observations) →
    let after : Progress Memory := ⟨next, completion.pool.memory,
      before.receipts ++ [⟨call, before.parent, before.memory, work, completion, next⟩]⟩
    let suffix := (run (loop tables query fieldFuel choose workerFuel (index+1) rest after) world).run
    (run (loop tables query fieldFuel choose workerFuel index (item :: rest) before) world).run =
      (suffix.1, observations ++ suffix.2) := by
  dsimp only
  intro executed
  simp only [loop, OracleProgram.run_bind, ObservationReplay.run_bind, executed, advance, accepted]

def Checked {Memory : Type} (tables : Tables) (fieldFuel : ℕ) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (workerFuel : ℕ) (world : World) (receipt : Receipt Memory) : Prop :=
  (run (NativeGoldPcsProgram.program (receipt.call.context tables fieldFuel receipt.before) choose workerFuel receipt.memory) world).run.1 =
    .completed receipt.work receipt.completion ∧ receipt.completion.status = .accepted receipt.after

theorem advance_spec {Memory : Type} (before : Progress Memory) (call : Call) (outcome : NativeGoldPcsProgram.Outcome Memory)
    (after : Progress Memory) (advanced : advance before call outcome = some after) :
    ∃ work completion parent, outcome = .completed work completion ∧ completion.status = .accepted parent ∧
      after = ⟨parent,completion.pool.memory,before.receipts++[⟨call,before.parent,before.memory,work,completion,parent⟩]⟩ := by
  cases outcome with
  | «prefix» prior => contradiction
  | completed work completion =>
      cases status : completion.status with
      | accepted parent =>
          simp only [advance,status] at advanced
          exact ⟨work,completion,parent,rfl,status,(Option.some.inj advanced).symm⟩
      | columns => simp only [advance,status] at advanced; contradiction
      | claim reason => simp only [advance,status] at advanced; contradiction
      | suspended => simp only [advance,status] at advanced; contradiction

inductive Trace {Memory : Type} (tables : Tables) (query : Query) (fieldFuel : ℕ)
    (choose : NativeGoldPcsProgram.Scheduler Memory) (workerFuel : ℕ) (world : World) :
    ℕ → List Item → Progress Memory → Result Memory → List Observation → Prop
  | done (index : ℕ) (before : Progress Memory) : Trace tables query fieldFuel choose workerFuel world index [] before (.done before) []
  | stopped (index : ℕ) (item : Item) (rest : List Item) (before : Progress Memory) (outcome : NativeGoldPcsProgram.Outcome Memory)
      (log : List Observation)
      (executed : (run (NativeGoldPcsProgram.program ((⟨index,item.1.1,query,item.1.2,item.2⟩ : Call).context tables fieldFuel before.parent)
        choose workerFuel before.memory) world).run = (outcome,log))
      (failed : advance before ⟨index,item.1.1,query,item.1.2,item.2⟩ outcome = none) :
      Trace tables query fieldFuel choose workerFuel world index (item::rest) before
        (.stopped before ⟨index,item.1.1,query,item.1.2,item.2⟩ outcome) log
  | passed (index : ℕ) (item : Item) (rest : List Item) (before after : Progress Memory) (outcome : NativeGoldPcsProgram.Outcome Memory)
      (log : List Observation) (result : Result Memory) (later : List Observation)
      (executed : (run (NativeGoldPcsProgram.program ((⟨index,item.1.1,query,item.1.2,item.2⟩ : Call).context tables fieldFuel before.parent)
        choose workerFuel before.memory) world).run = (outcome,log))
      (advanced : advance before ⟨index,item.1.1,query,item.1.2,item.2⟩ outcome = some after)
      (tail : Trace tables query fieldFuel choose workerFuel world (index+1) rest after result later) :
      Trace tables query fieldFuel choose workerFuel world index (item::rest) before result (log++later)

theorem loop_trace {Memory : Type} (tables : Tables) (query : Query) (fieldFuel : ℕ)
    (choose : NativeGoldPcsProgram.Scheduler Memory) (workerFuel index : ℕ) (items : List Item) (before : Progress Memory) (world : World) :
    Trace tables query fieldFuel choose workerFuel world index items before
      (run (loop tables query fieldFuel choose workerFuel index items before) world).run.1
      (run (loop tables query fieldFuel choose workerFuel index items before) world).run.2 := by
  induction items generalizing index before with
  | nil => exact .done index before
  | cons item rest ih =>
      let call : Call := ⟨index,item.1.1,query,item.1.2,item.2⟩
      let current := (run (NativeGoldPcsProgram.program (call.context tables fieldFuel before.parent) choose workerFuel before.memory) world).run
      have currentAt : (run (NativeGoldPcsProgram.program (call.context tables fieldFuel before.parent) choose workerFuel before.memory) world).run = (current.1,current.2) := rfl
      cases advanced : advance before call current.1 with
      | none =>
          simpa only [loop,call,current,OracleProgram.run_bind,ObservationReplay.run_bind,advanced,run,CanonicalTranscriptSampler.run_pure,List.append_nil] using
            Trace.stopped index item rest before current.1 current.2 currentAt advanced
      | some after =>
          simpa only [loop,call,current,OracleProgram.run_bind,ObservationReplay.run_bind,advanced,run,CanonicalTranscriptSampler.run_pure] using
            Trace.passed index item rest before after current.1 current.2 _ _ currentAt advanced (ih (index+1) after)

/-- A trace assembled from individual opening executions determines the
whole relation loop's verdict, receipts, and ordered observations. -/
theorem Trace.exact {Memory : Type} {tables : Tables} {query : Query} {fieldFuel : ℕ}
    {choose : NativeGoldPcsProgram.Scheduler Memory} {workerFuel : ℕ} {world : World}
    {index : ℕ} {items : List Item} {before : Progress Memory}
    {result : Result Memory} {log : List Observation}
    (trace : Trace tables query fieldFuel choose workerFuel world index items before result log) :
    (run (loop tables query fieldFuel choose workerFuel index items before) world).run = (result, log) := by
  induction trace with
  | done => rfl
  | stopped index item rest before outcome log executed failed =>
    simp only [loop, OracleProgram.run_bind, ObservationReplay.run_bind, executed, failed,
      run, CanonicalTranscriptSampler.run_pure, List.append_nil]
  | passed index item rest before after outcome log result later executed advanced tail ih =>
    simp only [loop, OracleProgram.run_bind, ObservationReplay.run_bind, executed, advanced, ih]

theorem Trace.receipts {Memory : Type} {tables : Tables} {query : Query} {fieldFuel : ℕ}
    {choose : NativeGoldPcsProgram.Scheduler Memory} {workerFuel : ℕ} {world : World}
    {index : ℕ} {items : List Item} {before : Progress Memory} {result : Result Memory} {log : List Observation}
    (trace : Trace tables query fieldFuel choose workerFuel world index items before result log) :
    ∀ after, result = .done after → ∀ receipt ∈ after.receipts, receipt ∈ before.receipts ∨
      Checked tables fieldFuel choose workerFuel world receipt ∧
      (run (NativeGoldPcsProgram.program (receipt.call.context tables fieldFuel receipt.before) choose workerFuel receipt.memory) world).run.2.Sublist log := by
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

/-- At an early stop, the attempted calls are an ordered prefix and the final
observations come from the stopping call on the accumulated memory and transcript. -/
theorem Trace.stopped_calls {Memory : Type} {tables : Tables} {query : Query} {fieldFuel : ℕ}
    {choose : NativeGoldPcsProgram.Scheduler Memory} {workerFuel : ℕ} {world : World}
    {index : ℕ} {items : List Item} {before : Progress Memory} {result : Result Memory} {log : List Observation}
    (trace : Trace tables query fieldFuel choose workerFuel world index items before result log) :
    ∀ final call outcome, result = .stopped final call outcome →
      ∃ rest earlier observed,
        before.receipts.map Receipt.call ++ (items.zipIdx index).map (fun entry =>
          (⟨entry.2,entry.1.1.1,query,entry.1.1.2,entry.1.2⟩ : Call)) =
            final.receipts.map Receipt.call ++ call :: rest ∧
        log = earlier ++ observed ∧
        (run (NativeGoldPcsProgram.program (call.context tables fieldFuel final.parent)
          choose workerFuel final.memory) world).run = (outcome,observed) ∧
        advance final call outcome = none := by
  induction trace with
  | done => intro final call outcome same; cases same
  | stopped index item rest before outcome log executed failed =>
      intro final call stopped same
      cases same
      exact ⟨(rest.zipIdx (index+1)).map (fun entry =>
        (⟨entry.2,entry.1.1.1,query,entry.1.1.2,entry.1.2⟩ : Call)),
        [],log,by simp [List.zipIdx_cons],rfl,executed,failed⟩
  | passed index item rest before after outcome observed result later executed advanced tail ih =>
      intro final call stopped same
      obtain ⟨remaining,earlier,last,ordered,logs,ran,failed⟩ := ih final call stopped same
      obtain ⟨_,_,_,_,_,afterAt⟩ := advance_spec before _ outcome after advanced
      refine ⟨remaining,observed ++ earlier,last,?_,by simp [logs,List.append_assoc],ran,failed⟩
      simpa only [afterAt,List.map_append,List.map_cons,List.map_nil,List.zipIdx_cons,
        List.append_assoc,List.singleton_append] using ordered

theorem Trace.done_calls {Memory : Type} {tables : Tables} {query : Query} {fieldFuel : ℕ}
    {choose : NativeGoldPcsProgram.Scheduler Memory} {workerFuel : ℕ} {world : World}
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

end
end FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings
