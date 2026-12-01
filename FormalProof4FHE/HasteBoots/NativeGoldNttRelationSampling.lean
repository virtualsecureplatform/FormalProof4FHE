module
public import FormalProof4FHE.HasteBoots.NativeGoldNttRelationData
@[expose] public section

/-! Ordered atomic row sampling and separate compression phases. Suspended
collectors retain their pending request and previous pairs. Resumption drives
that collector without adding another field header or restarting its stream.
Fuel bounds this executable analysis prefix, never native rejection retries. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling
open NativeGoldNttRelationWire (Shape Proof Bound rowVariables coefficientVariables)
open NativeGoldNttRelationData (Obligations)
open NativeGoldBlockCode (Tables Stored)
open NativeSharedLookupParent (Oracle)
open NativeGoldCoefficientsQuery (Pair)
open NativeTranscript (Transcript Observation)
open NativeUsizeMessage (Usize)
open NativeFieldRepresentation (GoldWord)
open NativeFields (goldilocksModulus)
open InputIndexedOracle (Input World)
open OracleProgram (Program bind run)

structure Request where
  before : Transcript
  label : Input
  count : Usize
def sample (fuel : ℕ) (request : Request) : Program NativeFieldVector.Status :=
  NativePrimeRequest.request goldilocksModulus fuel request.before .vector request.label request.count
theorem sample_add (first extra : ℕ) (request : Request) (world : World) :
    (run (sample (first+extra) request) world).run =
      let earlier := (run (sample first request) world).run
      let later := (run (NativeFieldVector.resume goldilocksModulus extra earlier.1) world).run
      (later.1,earlier.2++later.2) :=
  NativePrimeRequest.request_add goldilocksModulus first extra request.before .vector request.label request.count world
structure Draw where
  request : Request
  state : NativeFieldVector.State
  after : Transcript
def Draw.values (draw : Draw) : List GoldWord := draw.state.values.map NativePrimeRequest.goldWord

structure Compression where
  parent : Transcript
  entries : List (Draw × Pair)
def Compression.pairs (progress : Compression) : List Pair := progress.entries.map Prod.snd
def compressionRequest (shape : Shape) (parent : Transcript) : Request :=
  ⟨parent,NativeTranscript.utf8 "packed NTT coefficient compression",shape.width⟩
inductive Step where
  | next (progress : Compression)
  | suspended (state : NativeFieldVector.State)
  | invalid (draw : Draw)
def step (progress : Compression) (request : Request) : NativeFieldVector.Status → Step
  | .suspended state => .suspended state
  | .finished state parent =>
      let draw : Draw := ⟨request,state,parent⟩
      match NativeGoldPackedChallengePair.challengePair draw.values with
      | none => .invalid draw
      | some pair => .next ⟨parent,progress.entries++[(draw,pair)]⟩
inductive Result where
  | done (progress : Compression)
  | suspended (progress : Compression) (request : Request) (state : NativeFieldVector.State) (remaining : ℕ)
  | invalid (progress : Compression) (draw : Draw)

def compress (shape : Shape) (fuel : ℕ) : ℕ → Compression → Program Result
  | 0,progress => .pure (.done progress)
  | remaining+1,progress =>
      let request := compressionRequest shape progress.parent
      bind (sample fuel request) (fun status => match step progress request status with
        | .suspended state => .pure (.suspended progress request state remaining)
        | .invalid draw => .pure (.invalid progress draw)
        | .next after => compress shape fuel remaining after)

def resumeCompression (shape : Shape) (fuel extra remaining : ℕ) (progress : Compression) (request : Request)
    (state : NativeFieldVector.State) : Program Result :=
  bind (NativeFieldVector.drive goldilocksModulus extra state) (fun status => match step progress request status with
    | .suspended state => .pure (.suspended progress request state remaining)
    | .invalid draw => .pure (.invalid progress draw)
    | .next after => compress shape fuel remaining after)

def Checked (fuel : ℕ) (world : World) (entry : Draw × Pair) : Prop :=
  (run (sample fuel entry.1.request) world).run.1 = .finished entry.1.state entry.1.after ∧
    NativeGoldPackedChallengePair.challengePair entry.1.values = some entry.2

theorem step_spec (before after : Compression) (request : Request) (status : NativeFieldVector.Status)
    (advanced : step before request status = .next after) :
    ∃ state parent pair, status = .finished state parent ∧
      NativeGoldPackedChallengePair.challengePair (Draw.values ⟨request,state,parent⟩) = some pair ∧
      after = ⟨parent,before.entries++[(⟨request,state,parent⟩,pair)]⟩ := by
  cases status with
  | suspended state => cases advanced
  | finished state parent =>
      cases paired : NativeGoldPackedChallengePair.challengePair (Draw.values ⟨request,state,parent⟩) with
      | none => simp only [step,paired] at advanced; cases advanced
      | some pair =>
          simp only [step,paired] at advanced
          exact ⟨state,parent,pair,rfl,paired,(Step.next.inj advanced).symm⟩

inductive Trace (shape : Shape) (fuel : ℕ) (world : World) : ℕ → Compression → Result → List Observation → Prop
  | done (before : Compression) : Trace shape fuel world 0 before (.done before) []
  | stopped (remaining : ℕ) (before : Compression) (status : NativeFieldVector.Status) (log : List Observation)
      (executed : (run (sample fuel (compressionRequest shape before.parent)) world).run = (status,log))
      (result : Result)
      (stopped : match step before (compressionRequest shape before.parent) status with
        | .next _ => False
        | .suspended state => result = .suspended before (compressionRequest shape before.parent) state remaining
        | .invalid draw => result = .invalid before draw) : Trace shape fuel world (remaining+1) before result log
  | passed (remaining : ℕ) (before after : Compression) (status : NativeFieldVector.Status)
      (log later : List Observation) (result : Result)
      (executed : (run (sample fuel (compressionRequest shape before.parent)) world).run = (status,log))
      (advanced : step before (compressionRequest shape before.parent) status = .next after)
      (tail : Trace shape fuel world remaining after result later) : Trace shape fuel world (remaining+1) before result (log++later)

theorem compress_trace (shape : Shape) (fuel count : ℕ) (before : Compression) (world : World) :
    Trace shape fuel world count before (run (compress shape fuel count before) world).run.1
      (run (compress shape fuel count before) world).run.2 := by
  induction count generalizing before with
  | zero => exact .done before
  | succ count ih =>
      let current := (run (sample fuel (compressionRequest shape before.parent)) world).run
      have currentAt : (run (sample fuel (compressionRequest shape before.parent)) world).run = (current.1,current.2) := rfl
      cases stepped : step before (compressionRequest shape before.parent)
          current.1 with
      | suspended state =>
          simpa only [compress,current,OracleProgram.run_bind,ObservationReplay.run_bind,stepped,run,CanonicalTranscriptSampler.run_pure,List.append_nil] using
            (Trace.stopped (shape := shape) (fuel := fuel) (world := world) count before current.1 current.2 currentAt
              (.suspended before (compressionRequest shape before.parent) state count) (by rw [stepped]))
      | invalid draw =>
          simpa only [compress,current,OracleProgram.run_bind,ObservationReplay.run_bind,stepped,run,CanonicalTranscriptSampler.run_pure,List.append_nil] using
            (Trace.stopped (shape := shape) (fuel := fuel) (world := world) count before current.1 current.2 currentAt
              (.invalid before draw) (by rw [stepped]))
      | next after =>
          simpa only [compress,current,OracleProgram.run_bind,ObservationReplay.run_bind,stepped,run,CanonicalTranscriptSampler.run_pure] using
            (Trace.passed count before after current.1 current.2 _ _ currentAt stepped (ih after))

theorem Trace.completed {shape : Shape} {fuel : ℕ} {world : World} {count : ℕ} {before : Compression}
    {result : Result} {log : List Observation} (trace : Trace shape fuel world count before result log)
    (after : Compression) (done : result = .done after) :
    after.entries.length = before.entries.length+count ∧
      ∀ entry ∈ after.entries, entry ∈ before.entries ∨ Checked fuel world entry := by
  induction trace with
  | done progress => cases done; exact ⟨by omega,fun _ member => Or.inl member⟩
  | stopped remaining progress status log executed result stopped =>
      cases computed : step progress (compressionRequest shape progress.parent) status <;> simp_all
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

theorem Trace.requests {shape : Shape} {fuel : ℕ} {world : World} {count : ℕ} {before : Compression}
    {result : Result} {log : List Observation} (trace : Trace shape fuel world count before result log)
    (after : Compression) (done : result = .done after) :
    ∀ entry ∈ after.entries, entry ∈ before.entries ∨
      (entry.1.request.label = NativeTranscript.utf8 "packed NTT coefficient compression" ∧ entry.1.request.count = shape.width) := by
  induction trace with
  | done progress => cases done; exact fun _ member => Or.inl member
  | stopped remaining progress status log executed result stopped =>
      cases computed : step progress (compressionRequest shape progress.parent) status <;> simp_all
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

structure Prepared where
  bound : Bound
  rows : Draw
  points : List (List GoldWord)
  compression : Compression
  obligations : Obligations
inductive Outcome where
  | bindingRejected
  | countUnavailable (bound : Bound)
  | rowSuspended (bound : Bound) (request : Request) (state : NativeFieldVector.State)
  | rowsUnavailable (bound : Bound) (draw : Draw)
  | foldedRejected (bound : Bound) (draw : Draw) (points : List (List GoldWord))
  | compressionStopped (bound : Bound) (draw : Draw) (points : List (List GoldWord)) (result : Result)
  | obligationsUnavailable (bound : Bound) (draw : Draw) (points : List (List GoldWord)) (compression : Compression)
  | prepared (work : Prepared)

def afterCompression (shape : Shape) (proof : Proof) (bound : Bound) (draw : Draw) (points : List (List GoldWord)) : Result → Outcome
  | .done progress => match NativeGoldNttRelationData.prepare shape proof points progress.pairs with
      | none => .obligationsUnavailable bound draw points progress
      | some obligations => .prepared ⟨bound,draw,points,progress,obligations⟩
  | result => .compressionStopped bound draw points result

def afterRows (tables : Tables) (shape : Shape) (proof : Proof) (fuel : ℕ) (bound : Bound) (request : Request) :
    NativeFieldVector.Status → Program Outcome
  | .suspended state => .pure (.rowSuspended bound request state)
  | .finished state parent =>
      let draw : Draw := ⟨request,state,parent⟩
      match NativeGoldNttRelationData.rowPoints shape draw.values with
      | none => .pure (.rowsUnavailable bound draw)
      | some points =>
          let parent := NativeGoldNttRelationWire.folded parent proof
          if NativeGoldNttRelationData.check tables shape proof then
            bind (compress shape fuel (coefficientVariables shape) ⟨parent,[]⟩)
              (fun result => .pure (afterCompression shape proof bound draw points result))
          else .pure (.foldedRejected bound draw points)

def resumeRows (tables : Tables) (shape : Shape) (proof : Proof) (fuel extra : ℕ) (bound : Bound) (request : Request)
    (state : NativeFieldVector.State) : Program Outcome :=
  bind (NativeFieldVector.drive goldilocksModulus extra state) (afterRows tables shape proof fuel bound request)

def rowRequest (shape : Shape) (bound : Bound) : Option Request :=
  if fits : shape.width.val*rowVariables shape < 2^64 then
    some ⟨bound.parent,NativeTranscript.utf8 "packed NTT atomic row points v2",⟨shape.width.val*rowVariables shape,fits⟩⟩
  else none
theorem rowRequest_spec (shape : Shape) (bound : Bound) (request : Request) (computed : rowRequest shape bound = some request) :
    request.before = bound.parent ∧ request.label = NativeTranscript.utf8 "packed NTT atomic row points v2" ∧
      request.count.val = shape.width.val*rowVariables shape := by
  unfold rowRequest at computed
  split at computed
  · cases Option.some.inj computed
    exact ⟨rfl,rfl,rfl⟩
  · contradiction
def program (tables : Tables) (parent : Transcript) (shape : Shape) (co ev : Oracle Stored) (proof : Proof) (fuel : ℕ) : Program Outcome :=
  bind (NativeGoldNttRelationWire.binding tables parent shape co ev) (fun bound => match bound with
    | none => .pure .bindingRejected
    | some bound => match rowRequest shape bound with
        | none => .pure (.countUnavailable bound)
        | some request => bind (sample fuel request) (afterRows tables shape proof fuel bound request))

theorem afterCompression_origin (shape : Shape) (proof : Proof) (bound : Bound) (draw : Draw) (points : List (List GoldWord))
    (result : Result) (work : Prepared) (computed : afterCompression shape proof bound draw points result = .prepared work) :
    work.bound = bound ∧ work.rows = draw ∧ work.points = points ∧ result = .done work.compression ∧
      NativeGoldNttRelationData.prepare shape proof points work.compression.pairs = some work.obligations := by
  cases result with
  | suspended _ _ _ _ => cases computed
  | invalid _ _ => cases computed
  | done progress =>
      cases dataAt : NativeGoldNttRelationData.prepare shape proof points progress.pairs with
      | none => simp only [afterCompression,dataAt] at computed; cases computed
      | some obligations =>
          simp only [afterCompression,dataAt] at computed
          cases Outcome.prepared.inj computed
          exact ⟨rfl,rfl,rfl,rfl,dataAt⟩

theorem afterRows_origin (tables : Tables) (shape : Shape) (proof : Proof) (fuel : ℕ) (bound : Bound) (request : Request)
    (status : NativeFieldVector.Status) (world : World) (work : Prepared)
    (computed : (run (afterRows tables shape proof fuel bound request status) world).run.1 = .prepared work) :
    work.bound = bound ∧ work.rows.request = request ∧ status = .finished work.rows.state work.rows.after ∧
      NativeGoldNttRelationData.rowPoints shape work.rows.values = some work.points ∧
      NativeGoldNttRelationData.check tables shape proof = true ∧
      (run (compress shape fuel (coefficientVariables shape) ⟨NativeGoldNttRelationWire.folded work.rows.after proof,[]⟩) world).run.1 = .done work.compression ∧
      NativeGoldNttRelationData.prepare shape proof work.points work.compression.pairs = some work.obligations := by
  cases status with
  | suspended state => cases computed
  | finished state parent =>
      unfold afterRows at computed
      cases pointsAt : NativeGoldNttRelationData.rowPoints shape (Draw.values ⟨request,state,parent⟩) with
      | none => simp only [pointsAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
      | some points =>
          simp only [pointsAt] at computed
          split at computed
          · rename_i checked
            simp only [OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure] at computed
            have facts := afterCompression_origin shape proof bound ⟨request,state,parent⟩ points _ work computed
            rcases facts with ⟨boundAt,rowsAt,pointAt,doneAt,dataAt⟩
            rw [rowsAt,pointAt]
            exact ⟨boundAt,rfl,rfl,pointsAt,checked,doneAt,by simpa only [pointAt] using dataAt⟩
          · cases computed

theorem program_origin (tables : Tables) (parent : Transcript) (shape : Shape) (co ev : Oracle Stored) (proof : Proof)
    (fuel : ℕ) (world : World) (work : Prepared)
    (computed : (run (program tables parent shape co ev proof fuel) world).run.1 = .prepared work) :
    (run (NativeGoldNttRelationWire.binding tables parent shape co ev) world).run.1 = some work.bound ∧
      rowRequest shape work.bound = some work.rows.request ∧
      (run (sample fuel work.rows.request) world).run.1 = .finished work.rows.state work.rows.after ∧
      NativeGoldNttRelationData.rowPoints shape work.rows.values = some work.points ∧
      NativeGoldNttRelationData.check tables shape proof = true ∧
      (run (compress shape fuel (coefficientVariables shape) ⟨NativeGoldNttRelationWire.folded work.rows.after proof,[]⟩) world).run.1 = .done work.compression ∧
      NativeGoldNttRelationData.prepare shape proof work.points work.compression.pairs = some work.obligations := by
  simp only [program,OracleProgram.run_bind,ObservationReplay.run_bind] at computed
  cases boundAt : (run (NativeGoldNttRelationWire.binding tables parent shape co ev) world).run.1 with
  | none => simp only [boundAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
  | some bound =>
      simp only [boundAt] at computed
      cases requestAt : rowRequest shape bound with
      | none => simp only [requestAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
      | some request =>
          simp only [requestAt,OracleProgram.run_bind,ObservationReplay.run_bind] at computed
          have facts := afterRows_origin tables shape proof fuel bound request _ world work computed
          rw [← facts.1] at requestAt
          rw [← facts.2.1] at requestAt
          exact ⟨by rw [facts.1],requestAt,by rw [facts.2.1]; exact facts.2.2.1,facts.2.2.2⟩

theorem initialized (tables : Tables) (parent : Transcript) (shape : Shape) (co ev : Oracle Stored) (proof : Proof)
    (fuel : ℕ) (world : World) (work : Prepared)
    (computed : (run (program tables parent shape co ev proof fuel) world).run.1 = .prepared work) :
    work.compression.entries.length = coefficientVariables shape ∧
      (∀ entry ∈ work.compression.entries, Checked fuel world entry) ∧
      work.points.length = shape.width.val ∧ work.rows.state.values.length = shape.width.val*rowVariables shape := by
  have facts := program_origin tables parent shape co ev proof fuel world work computed
  have trace := compress_trace shape fuel (coefficientVariables shape) ⟨NativeGoldNttRelationWire.folded work.rows.after proof,[]⟩ world
  have completed := trace.completed work.compression facts.2.2.2.2.2.1
  have points := NativeGoldNttRelationData.rowPoints_spec shape work.rows.values work.points facts.2.2.2.1
  refine ⟨by simpa using completed.1,fun entry member => ?_,points.2.2,?_⟩
  · rcases completed.2 entry member with impossible | checked
    · cases impossible
    · exact checked
  · simpa only [Draw.values,List.length_map] using points.1

theorem initialized_requests (tables : Tables) (parent : Transcript) (shape : Shape) (co ev : Oracle Stored) (proof : Proof)
    (fuel : ℕ) (world : World) (work : Prepared)
    (computed : (run (program tables parent shape co ev proof fuel) world).run.1 = .prepared work) :
    ∀ entry ∈ work.compression.entries,
      entry.1.request.label = NativeTranscript.utf8 "packed NTT coefficient compression" ∧ entry.1.request.count = shape.width := by
  have facts := program_origin tables parent shape co ev proof fuel world work computed
  have trace := compress_trace shape fuel (coefficientVariables shape) ⟨NativeGoldNttRelationWire.folded work.rows.after proof,[]⟩ world
  intro entry member
  rcases trace.requests work.compression facts.2.2.2.2.2.1 entry member with impossible | checked
  · cases impossible
  · exact checked

end FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling
