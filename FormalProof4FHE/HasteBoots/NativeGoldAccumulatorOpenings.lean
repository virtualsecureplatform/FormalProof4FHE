module
public import FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings
public import FormalProof4FHE.HasteBoots.NativeGoldAccumulatorChecks
@[expose] public section

/-! Ordered accumulator batch calls with a distinct computed query family
per original source. Generic batch receipt records are reused; no common
query is substituted across sources and no alias is removed. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldAccumulatorOpenings
open NativeGoldNttRelationOpenings (Call Receipt Progress Result advance Checked advance_spec)
open NativeGoldBlockCode (Tables)
open NativeTranscript (Observation)
open InputIndexedOracle (World)
open OracleProgram (Program bind run)
noncomputable section

def loop {Memory : Type} (tables : Tables) (fieldFuel : ℕ) (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (workerFuel : ℕ) :
    List Call → Progress Memory → Program (Result Memory)
  | [],before => .pure (.done before)
  | call::rest,before => bind (NativeGoldBatchPcsProgram.program (call.context tables fieldFuel before.parent) choose workerFuel before.memory)
      (fun outcome => match advance before call outcome with
        | none => .pure (.stopped before call outcome)
        | some after => loop tables fieldFuel choose workerFuel rest after)
inductive Trace {Memory : Type} (tables : Tables) (fieldFuel : ℕ) (choose : NativeGoldBatchPcsProgram.Scheduler Memory)
    (workerFuel : ℕ) (world : World) : List Call → Progress Memory → Result Memory → List Observation → Prop
  | done (before : Progress Memory) : Trace tables fieldFuel choose workerFuel world [] before (.done before) []
  | stopped (call : Call) (rest : List Call) (before : Progress Memory) (outcome : NativeGoldBatchPcsProgram.Outcome Memory) (log : List Observation)
      (executed : (run (NativeGoldBatchPcsProgram.program (call.context tables fieldFuel before.parent) choose workerFuel before.memory) world).run = (outcome,log))
      (failed : advance before call outcome = none) : Trace tables fieldFuel choose workerFuel world (call::rest) before (.stopped before call outcome) log
  | passed (call : Call) (rest : List Call) (before after : Progress Memory) (outcome : NativeGoldBatchPcsProgram.Outcome Memory)
      (log later : List Observation) (result : Result Memory)
      (executed : (run (NativeGoldBatchPcsProgram.program (call.context tables fieldFuel before.parent) choose workerFuel before.memory) world).run = (outcome,log))
      (advanced : advance before call outcome = some after)
      (tail : Trace tables fieldFuel choose workerFuel world rest after result later) : Trace tables fieldFuel choose workerFuel world (call::rest) before result (log++later)
theorem loop_trace {Memory : Type} (tables : Tables) (fieldFuel : ℕ) (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (workerFuel : ℕ)
    (calls : List Call) (before : Progress Memory) (world : World) :
    Trace tables fieldFuel choose workerFuel world calls before (run (loop tables fieldFuel choose workerFuel calls before) world).run.1
      (run (loop tables fieldFuel choose workerFuel calls before) world).run.2 := by
  induction calls generalizing before with
  | nil => exact .done before
  | cons call rest ih =>
      let current := (run (NativeGoldBatchPcsProgram.program (call.context tables fieldFuel before.parent) choose workerFuel before.memory) world).run
      have currentAt : (run (NativeGoldBatchPcsProgram.program (call.context tables fieldFuel before.parent) choose workerFuel before.memory) world).run = (current.1,current.2) := rfl
      cases advanced : advance before call current.1 with
      | none =>
          simpa only [loop,current,OracleProgram.run_bind,ObservationReplay.run_bind,advanced,run,CanonicalTranscriptSampler.run_pure,List.append_nil] using
            Trace.stopped call rest before current.1 current.2 currentAt advanced
      | some after =>
          simpa only [loop,current,OracleProgram.run_bind,ObservationReplay.run_bind,advanced,run,CanonicalTranscriptSampler.run_pure] using
            Trace.passed call rest before after current.1 current.2 _ _ currentAt advanced (ih after)
theorem Trace.calls {Memory : Type} {tables : Tables} {fieldFuel : ℕ} {choose : NativeGoldBatchPcsProgram.Scheduler Memory} {workerFuel : ℕ}
    {world : World} {calls : List Call} {before : Progress Memory} {result : Result Memory} {log : List Observation}
    (trace : Trace tables fieldFuel choose workerFuel world calls before result log) :
    ∀ after, result = .done after → after.receipts.map Receipt.call = before.receipts.map Receipt.call ++ calls := by
  induction trace with
  | done before => intro after same; cases same; simp
  | stopped => intro after impossible; cases impossible
  | passed call rest before next outcome observed result later executed advanced tail ih =>
      intro after done
      have ordered := ih after done
      obtain ⟨_,_,_,_,_,nextAt⟩ := advance_spec before call outcome next advanced
      rw [ordered,nextAt]
      simp only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.singleton_append]
theorem Trace.receipts {Memory : Type} {tables : Tables} {fieldFuel : ℕ} {choose : NativeGoldBatchPcsProgram.Scheduler Memory} {workerFuel : ℕ}
    {world : World} {calls : List Call} {before : Progress Memory} {result : Result Memory} {log : List Observation}
    (trace : Trace tables fieldFuel choose workerFuel world calls before result log) :
    ∀ after, result = .done after → ∀ receipt ∈ after.receipts, receipt ∈ before.receipts ∨
      Checked tables fieldFuel choose workerFuel world receipt ∧
        (run (NativeGoldBatchPcsProgram.program (receipt.call.context tables fieldFuel receipt.before) choose workerFuel receipt.memory) world).run.2.Sublist log := by
  induction trace with
  | done before => intro after same receipt member; cases same; exact Or.inl member
  | stopped => intro after impossible; cases impossible
  | passed call rest before next outcome observed result later executed advanced tail ih =>
      intro after done receipt member
      rcases ih after done receipt member with old | checked
      · obtain ⟨work,completion,parent,outcomeAt,accepted,nextAt⟩ := advance_spec before call outcome next advanced
        rw [nextAt] at old
        rcases List.mem_append.mp old with old | added
        · exact Or.inl old
        · cases List.mem_singleton.mp added
          exact Or.inr ⟨⟨(congrArg Prod.fst executed).trans outcomeAt,accepted⟩,
            by rw [congrArg Prod.snd executed]; exact List.sublist_append_left _ _⟩
      · exact Or.inr ⟨checked.1,checked.2.trans (List.sublist_append_right _ _)⟩

end
end FormalProof4FHE.HasteBoots.NativeGoldAccumulatorOpenings
