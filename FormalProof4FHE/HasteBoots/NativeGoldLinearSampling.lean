module
public import FormalProof4FHE.HasteBoots.NativeGoldLinearWire
@[expose] public section

/-! One native linear vector-challenge phase per source variable. The raw
pair constructor and pending collector records are shared with the NTT
implementation; the native linear label and schedule are kept separate.
Suspension retains the pending stream and all previously completed pairs. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldLinearSampling
open NativeGoldNttRelationSampling (Request Draw Compression Step Result sample step Checked step_spec)
open NativeUsizeMessage (Usize)
open NativeTranscript (Transcript Observation)
open NativeFields (goldilocksModulus)
open InputIndexedOracle (World)
open OracleProgram (Program bind run)

def request (width : Usize) (parent : Transcript) : Request :=
  ⟨parent,NativeTranscript.utf8 "packed linear independent challenges",width⟩

def compress (width : Usize) (fuel : ℕ) : ℕ → Compression → Program Result
  | 0,progress => .pure (.done progress)
  | remaining+1,progress =>
      let request := request width progress.parent
      bind (sample fuel request) (fun status => match step progress request status with
        | .suspended state => .pure (.suspended progress request state remaining)
        | .invalid draw => .pure (.invalid progress draw)
        | .next after => compress width fuel remaining after)

def resumeCompression (width : Usize) (fuel extra remaining : ℕ) (progress : Compression) (request : Request)
    (state : NativeFieldVector.State) : Program Result :=
  bind (NativeFieldVector.drive goldilocksModulus extra state) (fun status => match step progress request status with
    | .suspended state => .pure (.suspended progress request state remaining)
    | .invalid draw => .pure (.invalid progress draw)
    | .next after => compress width fuel remaining after)

inductive Trace (width : Usize) (fuel : ℕ) (world : World) : ℕ → Compression → Result → List Observation → Prop
  | done (before : Compression) : Trace width fuel world 0 before (.done before) []
  | stopped (remaining : ℕ) (before : Compression) (status : NativeFieldVector.Status) (log : List Observation)
      (executed : (run (sample fuel (request width before.parent)) world).run = (status,log))
      (result : Result)
      (stopped : match step before (request width before.parent) status with
        | .next _ => False
        | .suspended state => result = .suspended before (request width before.parent) state remaining
        | .invalid draw => result = .invalid before draw) : Trace width fuel world (remaining+1) before result log
  | passed (remaining : ℕ) (before after : Compression) (status : NativeFieldVector.Status)
      (log later : List Observation) (result : Result)
      (executed : (run (sample fuel (request width before.parent)) world).run = (status,log))
      (advanced : step before (request width before.parent) status = .next after)
      (tail : Trace width fuel world remaining after result later) : Trace width fuel world (remaining+1) before result (log++later)

theorem compress_trace (width : Usize) (fuel count : ℕ) (before : Compression) (world : World) :
    Trace width fuel world count before (run (compress width fuel count before) world).run.1
      (run (compress width fuel count before) world).run.2 := by
  induction count generalizing before with
  | zero => exact .done before
  | succ count ih =>
      let current := (run (sample fuel (request width before.parent)) world).run
      have currentAt : (run (sample fuel (request width before.parent)) world).run = (current.1,current.2) := rfl
      cases stepped : step before (request width before.parent)
          current.1 with
      | suspended state =>
          simpa only [compress,current,OracleProgram.run_bind,ObservationReplay.run_bind,stepped,run,CanonicalTranscriptSampler.run_pure,List.append_nil] using
            (Trace.stopped (width := width) (fuel := fuel) (world := world) count before current.1 current.2 currentAt
              (.suspended before (request width before.parent) state count) (by rw [stepped]))
      | invalid draw =>
          simpa only [compress,current,OracleProgram.run_bind,ObservationReplay.run_bind,stepped,run,CanonicalTranscriptSampler.run_pure,List.append_nil] using
            (Trace.stopped (width := width) (fuel := fuel) (world := world) count before current.1 current.2 currentAt
              (.invalid before draw) (by rw [stepped]))
      | next after =>
          simpa only [compress,current,OracleProgram.run_bind,ObservationReplay.run_bind,stepped,run,CanonicalTranscriptSampler.run_pure] using
            (Trace.passed count before after current.1 current.2 _ _ currentAt stepped (ih after))

theorem Trace.completed {width : Usize} {fuel : ℕ} {world : World} {count : ℕ} {before : Compression}
    {result : Result} {log : List Observation} (trace : Trace width fuel world count before result log)
    (after : Compression) (done : result = .done after) :
    after.entries.length = before.entries.length+count ∧
      ∀ entry ∈ after.entries, entry ∈ before.entries ∨ Checked fuel world entry := by
  induction trace with
  | done progress => cases done; exact ⟨by omega,fun _ member => Or.inl member⟩
  | stopped remaining progress status log executed result stopped =>
      cases computed : step progress (request width progress.parent) status <;> simp_all
  | passed remaining progress next status log later result executed advanced tail ih =>
      obtain ⟨state,parent,pair,statusAt,paired,same⟩ := step_spec progress next _ status advanced
      obtain ⟨length,members⟩ := ih done
      subst next
      refine ⟨by simp only [List.length_append,List.length_singleton] at length; omega,?_⟩
      intro entry member
      rcases members entry member with old | checked
      · rcases List.mem_append.mp old with old | added
        · exact Or.inl old
        · have same := List.mem_singleton.mp added
          subst entry
          exact Or.inr ⟨by rw [← statusAt]; exact congrArg Prod.fst executed,paired⟩
      · exact Or.inr checked

theorem Trace.requests {width : Usize} {fuel : ℕ} {world : World} {count : ℕ} {before : Compression}
    {result : Result} {log : List Observation} (trace : Trace width fuel world count before result log)
    (after : Compression) (done : result = .done after) :
    ∀ entry ∈ after.entries, entry ∈ before.entries ∨
      (entry.1.request.label = NativeTranscript.utf8 "packed linear independent challenges" ∧ entry.1.request.count = width) := by
  induction trace with
  | done progress => cases done; exact fun _ member => Or.inl member
  | stopped remaining progress status log executed result stopped =>
      cases computed : step progress (request width progress.parent) status <;> simp_all
  | passed remaining progress next status log later result executed advanced tail ih =>
      obtain ⟨_,_,_,_,_,same⟩ := step_spec progress next _ status advanced
      intro entry member
      rcases ih done entry member with old | checked
      · rw [same] at old
        rcases List.mem_append.mp old with old | added
        · exact Or.inl old
        · cases List.mem_singleton.mp added
          exact Or.inr ⟨rfl,rfl⟩
      · exact Or.inr checked


end FormalProof4FHE.HasteBoots.NativeGoldLinearSampling
