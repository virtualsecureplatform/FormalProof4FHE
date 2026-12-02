module
public import FormalProof4FHE.HasteBoots.NativeGoldNttTranscriptExtension
public import FormalProof4FHE.HasteBoots.NativeFieldCollectorLogs
public import FormalProof4FHE.HasteBoots.NativeFieldReceipt
public import FormalProof4FHE.HasteBoots.FieldConsumedReplay
public import FormalProof4FHE.HasteBoots.ReceiptFrameView
public import FormalProof4FHE.HasteBoots.NativeGoldPackedChallengeMeaning
import all Init.Data.String.Defs
@[expose] public section

/-! Exact frame layout of the compression requests of a prepared native NTT
sampling run. The input of the `index`-th compression stream is the parent
input followed by: the NTT binding frame, the header and the receipt of the
row-point request, the frame of the received folded polynomials, the header
and the receipt of every earlier compression request, and its own header.
Equal inputs of two such requests at the same index (for arbitrary framed
parents and worlds) therefore carry the same shape, context digests, source
roots, received folded polynomials, row-point receipt and earlier compression
receipts.

Claimed: these deterministic facts of one or two prepared runs, the facts of
each finished draw (collector origin, receipt observation, canonical values),
the decomposition of the sampling log, and the challenge-pair meaning of a
checked compression entry. Not claimed: any probability bound, or that any
value is fixed on a fibre. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldNttCompressionLayout
open NativeGoldNttRelationWire (Shape Proof coefficientVariables rowVariables)
open NativeGoldNttRelationSampling (Request Draw Compression Result Prepared Trace Checked sample step step_spec
  compressionRequest)
open NativeGoldBlockCode (Tables Stored)
open NativeSharedLookupParent (Oracle)
open NativeGoldCoefficientsQuery (Pair)
open NativeTranscript (Transcript Observation FieldPhase utf8)
open NativeTranscriptFraming (Framed)
open TranscriptFrame (Frame encodeMany littleEndian)
open NativeFields (Goldilocks goldilocksModulus)
open NativeFieldRepresentation (GoldWord goldValue)
open InputIndexedOracle (Input World)
open OracleProgram (Program run)
noncomputable section

/-- Native collector phase of a field request. -/
def phase (request : Request) : FieldPhase :=
  NativePrimeRequest.phase goldilocksModulus request.before .vector request.label request.count

/-- The three frames a prime vector request appends before its stream. -/
def header (label : Input) (count : ℕ) : List Frame :=
  [⟨1,utf8 "typed request kind",TypedFieldRequest.kindBytes .vector⟩,
   ⟨1,utf8 "field challenge kind",utf8 "prime vector"⟩,
   ⟨4,label,littleEndian 16 goldilocksModulus ++ littleEndian 8 count⟩]

def rowLabel : Input := utf8 "packed NTT atomic row points v2"
def compressionLabel : Input := utf8 "packed NTT coefficient compression"

theorem encodeMany_append (first later : List Frame) :
    encodeMany (first++later) = encodeMany first ++ encodeMany later := by
  induction first with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append,TranscriptFrame.encodeMany,ih,List.append_assoc]

theorem pending_input (request : Request) :
    (phase request).pending.input = request.before.input ++ encodeMany (header request.label request.count.val) := by
  change (NativePrimeRequest.prepare request.before .vector).input ++ TranscriptFrame.encode _ = _
  rw [NativePrimeRequest.prepare_input]
  simp only [header,TranscriptFrame.encodeMany,List.append_nil,List.append_assoc]

theorem header_valid (label : Input) (count : ℕ) (fits : label.length < TranscriptFrame.lengthLimit) :
    ∀ frame ∈ header label count, TranscriptFrame.Valid frame := by
  intro frame member
  simp only [header,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl
  · unfold TranscriptFrame.Valid; decide +kernel
  · unfold TranscriptFrame.Valid; decide +kernel
  · exact ⟨fits,by simp only [List.length_append,TranscriptFrame.littleEndian_length]; decide +kernel⟩

/-- Facts of a finished draw relative to a containing log. -/
structure Drawn (world : World) (draw : Draw) (log : List Observation) : Prop where
  pending : draw.state.phase.pending = (phase draw.request).pending
  label : draw.state.phase.label = draw.request.label
  after : draw.after = (NativeTranscript.finishField world draw.state.phase).run.1
  complete : draw.state.remaining = 0
  source : NativeFieldCollectorLogs.Source goldilocksModulus (phase draw.request) draw.request.count.val draw.state world log
  receipt : Observation.output (NativeReceiptPrefixView.key draw.state.phase.consumed) 0
    (InputIndexedOracle.bytes world (NativeReceiptPrefixView.key draw.state.phase.consumed) 0 64) ∈ log
  traced : FieldConsumedReplay.Traced goldilocksModulus draw.state
  length : draw.state.values.length = draw.request.count.val
  canonical : ∀ value ∈ draw.state.values, value < goldilocksModulus

theorem Drawn.mono {world : World} {draw : Draw} {before later : List Observation} (drawn : Drawn world draw before)
    (included : before.Sublist later) : Drawn world draw later :=
  ⟨drawn.pending,drawn.label,drawn.after,drawn.complete,NativeFieldCollectorLogs.mono drawn.source included,
    included.subset drawn.receipt,drawn.traced,drawn.length,drawn.canonical⟩

/-- A finished sample has the collector origin, the receipt observation and
canonical values in its own log. -/
theorem drawn (fuel : ℕ) (world : World) (draw : Draw)
    (finished : (run (sample fuel draw.request) world).run.1 = .finished draw.state draw.after) :
    Drawn world draw (run (sample fuel draw.request) world).run.2 := by
  obtain ⟨raw,executed,done,logs⟩ := NativeFieldReceipt.finished_origin goldilocksModulus fuel
    draw.request.count.val (NativePrimeRequest.prepare draw.request.before .vector)
    draw.request.label world draw.state draw.after finished
  have stateAt : (NativeFieldVector.execute goldilocksModulus fuel
      (NativeFieldVector.initial (phase draw.request) draw.request.count.val) world).1 = draw.state :=
    congrArg Prod.fst executed
  have rawAt : (NativeFieldVector.execute goldilocksModulus fuel
      (NativeFieldVector.initial (phase draw.request) draw.request.count.val) world).2 = raw :=
    congrArg Prod.snd executed
  have fields := NativeTranscriptExtension.execute_fields goldilocksModulus fuel
    (NativeFieldVector.initial (phase draw.request) draw.request.count.val) world
  rw [stateAt] at fields
  have status := NativeFieldVector.request_status goldilocksModulus fuel
    (NativePrimeRequest.prepare draw.request.before .vector) draw.request.label draw.request.count.val world
  have finishedRaw : (run (NativeFieldVector.request goldilocksModulus fuel
      (NativePrimeRequest.prepare draw.request.before .vector) draw.request.label draw.request.count.val) world).run.1 =
      .finished draw.state draw.after := finished
  rw [finishedRaw] at status
  have logAt : (run (sample fuel draw.request) world).run.2 =
      [.start (NativeTranscript.beginField (NativePrimeRequest.prepare draw.request.before .vector) draw.request.label
        goldilocksModulus draw.request.count.val).run.1.pending.input] ++ raw ++
        (NativeTranscript.finishField world draw.state.phase).run.2 := logs
  have exact := NativePrimeRequest.finished_gold_exact fuel draw.request.before .vector draw.request.label
    draw.request.count world draw.state draw.after finished
  refine ⟨fields.1,fields.2,done,status,⟨fuel,stateAt,?_⟩,?_,?_,exact.1,?_⟩
  · rw [rawAt,logAt]
    exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
  · rw [logAt]
    apply List.mem_append_right
    change _ ∈ (NativeTranscript.receipt world draw.state.phase.consumed).run.2
    rw [NativeTranscript.receipt_observations]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · rw [← stateAt]
    exact FieldConsumedReplay.execute _ _ _ _ (FieldConsumedReplay.initial _ _ _ rfl)
  · intro value member
    have bound := exact.2 value member
    rw [bound.1] at bound
    exact bound.2

/-- A finished draw appends its header and its receipt frame. -/
theorem after_input {world : World} {draw : Draw} {log : List Observation} (drawn : Drawn world draw log) :
    draw.after.input = draw.request.before.input ++
      encodeMany (header draw.request.label draw.request.count.val ++ [ReceiptFrameView.frame world draw.state.phase]) := by
  rw [drawn.after]
  change draw.state.phase.pending.input ++ TranscriptFrame.encode (ReceiptFrameView.frame world draw.state.phase) = _
  rw [drawn.pending,pending_input,encodeMany_append]
  simp only [TranscriptFrame.encodeMany,List.append_nil,List.append_assoc]

theorem receipt_valid {world : World} {draw : Draw} {log : List Observation} (drawn : Drawn world draw log)
    (fits : draw.request.label.length < TranscriptFrame.lengthLimit) :
    TranscriptFrame.Valid (ReceiptFrameView.frame world draw.state.phase) := by
  constructor
  · change draw.state.phase.label.length < _
    rw [drawn.label]
    exact fits
  · change (NativeTranscript.receipt world draw.state.phase.consumed).run.1.length < _
    rw [NativeTranscript.receipt_length]
    decide +kernel

/-- The collector on the request input returns the recorded values. -/
theorem values {world : World} {draw : Draw} {log : List Observation} (drawn : Drawn world draw log) :
    ∃ budget, NativeFieldVectorLaw.values goldilocksModulus budget draw.request.count.val (phase draw.request) world =
      some (fun index : Fin draw.request.count.val => (draw.state.values[index.val]?.getD 0 : Goldilocks)) :=
  NativeFieldCollectorLogs.values drawn.source drawn.complete

/-- The header and receipt frames of one completed compression request. -/
def block (world : World) (label : Input) (count : ℕ) (entry : Draw × Pair) : List Frame :=
  header label count ++ [ReceiptFrameView.frame world entry.1.state.phase]

theorem blocks_length (world : World) (label : Input) (count : ℕ) (entries : List (Draw × Pair)) :
    (entries.flatMap (block world label count)).length = 4*entries.length := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    simp only [List.flatMap_cons,List.length_append,ih,block,header,List.length_cons,List.length_nil]
    omega

theorem blocks_receipts (world : World) (label : Input) (count : ℕ) (entries : List (Draw × Pair)) :
    (entries.flatMap (block world label count)).filter (fun frame => frame.kind = 5) =
      entries.map (fun entry => ReceiptFrameView.frame world entry.1.state.phase) := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    rw [List.flatMap_cons,List.filter_append,ih,List.map_cons]
    have one : ¬((1 : Fin 9) = 5) := by decide
    have four : ¬((4 : Fin 9) = 5) := by decide
    simp only [block,header,List.cons_append,List.nil_append,List.filter_cons,one,four,decide_false,
      Bool.false_eq_true,ite_false,ReceiptFrameView.frame,decide_true,ite_true,List.filter_nil]

/-- Ordered description of the entries appended by a compression trace. -/
theorem chain {shape : Shape} {fuel : ℕ} {world : World} {count : ℕ} {before : Compression}
    {result : Result} {log : List Observation} (trace : Trace shape fuel world count before result log)
    (after : Compression) (done : result = .done after) :
    ∃ suffix : List (Draw × Pair), after.entries = before.entries ++ suffix ∧ suffix.length = count ∧
      ∀ index entry, suffix[index]? = some entry →
        entry.1.request.label = compressionLabel ∧ entry.1.request.count = shape.width ∧ Checked fuel world entry ∧
        entry.1.request.before.input = before.parent.input ++
          encodeMany ((suffix.take index).flatMap (block world compressionLabel shape.width.val)) ∧
        (run (sample fuel entry.1.request) world).run.2.Sublist log := by
  induction trace with
  | done progress =>
    cases done
    refine ⟨[],by simp,rfl,?_⟩
    intro index entry found
    simp only [List.getElem?_nil] at found
    cases found
  | stopped remaining progress status log executed result stopped =>
    cases computed : step progress (compressionRequest shape progress.parent) status <;> simp_all
  | passed remaining progress next status log later result executed advanced tail ih =>
    obtain ⟨state,parent,pair,statusAt,paired,same⟩ := step_spec progress next _ status advanced
    have collected := (congrArg Prod.fst executed).trans statusAt
    obtain ⟨suffix,entries,length,facts⟩ := ih done
    subst next
    have bytes := after_input (drawn fuel world ⟨compressionRequest shape progress.parent,state,parent⟩ collected)
    refine ⟨(⟨compressionRequest shape progress.parent,state,parent⟩,pair)::suffix,?_,?_,?_⟩
    · rw [entries]
      simp only [List.append_assoc,List.singleton_append]
    · simp only [List.length_cons,length]
    · intro index entry found
      cases index with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at found
        subst found
        refine ⟨rfl,rfl,⟨collected,paired⟩,?_,?_⟩
        · simp only [List.take_zero,List.flatMap_nil,TranscriptFrame.encodeMany,List.append_nil]
          rfl
        · rw [show (run (sample fuel (compressionRequest shape progress.parent)) world).run.2 = log from
            congrArg Prod.snd executed]
          exact List.sublist_append_left _ _
      | succ index =>
        rw [List.getElem?_cons_succ] at found
        obtain ⟨label,count,checked,input,observed⟩ := facts index entry found
        refine ⟨label,count,checked,?_,observed.trans (List.sublist_append_right _ _)⟩
        rw [input,List.take_succ_cons,List.flatMap_cons,encodeMany_append,← List.append_assoc]
        exact congrArg (· ++ _) bytes

/-- The binding frame of the link. -/
def bindingFrame (shape : Shape) (root : NativeGoldSolinas.Word) (contexts : NativeRootMessage.Digest × NativeRootMessage.Digest)
    (co ev : Oracle Stored) : Frame :=
  ⟨1,utf8 "packed tensor NTT v2",NativeGoldNttRelationWire.payload shape root contexts co ev⟩

/-- The frame of the received folded polynomials. -/
def foldedFrame (proof : Proof) : Frame :=
  ⟨1,utf8 "packed NTT folded polynomials",
    NativeLookupRequestWire.tableCodec.encode proof.coefficients ++ NativeLookupRequestWire.tableCodec.encode proof.evaluations⟩

/-- Frames between the parent and the stream of compression request `index`. -/
def suffix (world : World) (shape : Shape) (co ev : Oracle Stored) (proof : Proof) (work : Prepared) (index : ℕ) :
    List Frame :=
  bindingFrame shape work.bound.root work.bound.contexts co ev ::
    (header rowLabel (shape.width.val*rowVariables shape) ++
      (ReceiptFrameView.frame world work.rows.state.phase :: foldedFrame proof ::
        ((work.compression.entries.take index).flatMap (block world compressionLabel shape.width.val) ++
          header compressionLabel shape.width.val)))

theorem suffix_length (world : World) (shape : Shape) (co ev : Oracle Stored) (proof : Proof) (work : Prepared) (index : ℕ) :
    (suffix world shape co ev proof work index).length = 9+4*(work.compression.entries.take index).length := by
  simp only [suffix,header,List.length_cons,List.length_append,List.length_nil,blocks_length]
  omega

/-- The log of a prepared sampling run. -/
theorem program_log (tables : Tables) (parent : Transcript) (shape : Shape) (co ev : Oracle Stored) (proof : Proof)
    (fuel : ℕ) (world : World) (work : Prepared)
    (computed : (run (NativeGoldNttRelationSampling.program tables parent shape co ev proof fuel) world).run.1 = .prepared work) :
    (run (NativeGoldNttRelationSampling.program tables parent shape co ev proof fuel) world).run.2 =
      (run (NativeGoldNttRelationWire.binding tables parent shape co ev) world).run.2 ++
        ((run (sample fuel work.rows.request) world).run.2 ++
          (run (NativeGoldNttRelationSampling.compress shape fuel (coefficientVariables shape)
            ⟨NativeGoldNttRelationWire.folded work.rows.after proof,[]⟩) world).run.2) := by
  have facts := NativeGoldNttRelationSampling.program_origin tables parent shape co ev proof fuel world work computed
  have points : NativeGoldNttRelationData.rowPoints shape
      (Draw.values ⟨work.rows.request,work.rows.state,work.rows.after⟩) = some work.points := facts.2.2.2.1
  simp only [NativeGoldNttRelationSampling.program,OracleProgram.run_bind,ObservationReplay.run_bind,facts.1,facts.2.1,
    facts.2.2.1,NativeGoldNttRelationSampling.afterRows,points,facts.2.2.2.2.1,ite_true,run,
    CanonicalTranscriptSampler.run_pure,List.append_nil]

/-- All facts of a prepared sampling run used by the fibre argument. -/
structure Layout (tables : Tables) (parent : Transcript) (shape : Shape) (co ev : Oracle Stored) (proof : Proof)
    (fuel : ℕ) (world : World) (work : Prepared) : Prop where
  rowRequest : work.rows.request.before = work.bound.parent ∧ work.rows.request.label = rowLabel ∧
    work.rows.request.count.val = shape.width.val*rowVariables shape
  rows : Drawn world work.rows (run (NativeGoldNttRelationSampling.program tables parent shape co ev proof fuel) world).run.2
  count : work.compression.entries.length = coefficientVariables shape
  entries : ∀ index entry, work.compression.entries[index]? = some entry →
    entry.1.request.label = compressionLabel ∧ entry.1.request.count = shape.width ∧ Checked fuel world entry ∧
      Drawn world entry.1 (run (NativeGoldNttRelationSampling.program tables parent shape co ev proof fuel) world).run.2 ∧
      (phase entry.1.request).pending.input = parent.input ++ encodeMany (suffix world shape co ev proof work index)

theorem layout (tables : Tables) (parent : Transcript) (shape : Shape) (co ev : Oracle Stored) (proof : Proof)
    (fuel : ℕ) (world : World) (work : Prepared)
    (computed : (run (NativeGoldNttRelationSampling.program tables parent shape co ev proof fuel) world).run.1 = .prepared work) :
    Layout tables parent shape co ev proof fuel world work := by
  have facts := NativeGoldNttRelationSampling.program_origin tables parent shape co ev proof fuel world work computed
  have logs := program_log tables parent shape co ev proof fuel world work computed
  have original := NativeGoldNttRelationWire.binding_origin tables parent shape co ev world work.bound facts.1
  have request := NativeGoldNttRelationSampling.rowRequest_spec shape work.bound work.rows.request facts.2.1
  have rowsOwn := drawn fuel world work.rows facts.2.2.1
  have rowsBytes := after_input rowsOwn
  have trace := NativeGoldNttRelationSampling.compress_trace shape fuel (coefficientVariables shape)
    ⟨NativeGoldNttRelationWire.folded work.rows.after proof,[]⟩ world
  obtain ⟨entries,entriesAt,length,chained⟩ := chain trace work.compression facts.2.2.2.2.2.1
  rw [List.nil_append] at entriesAt
  refine ⟨request,rowsOwn.mono ?_,by rw [entriesAt,length],?_⟩
  · rw [logs]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  · intro index entry found
    rw [entriesAt] at found
    obtain ⟨label,count,checked,input,observed⟩ := chained index entry found
    refine ⟨label,count,checked,(drawn fuel world entry.1 checked.1).mono ?_,?_⟩
    · rw [logs]
      exact observed.trans ((List.sublist_append_right _ _).trans (List.sublist_append_right _ _))
    · rw [pending_input,input,label,count]
      change (work.rows.after.input ++ TranscriptFrame.encode (foldedFrame proof)) ++ _ ++ _ = _
      rw [rowsBytes,request.1,request.2.1,request.2.2,original.2.2.2.2.2]
      change (((parent.input ++ TranscriptFrame.encode (bindingFrame shape work.bound.root work.bound.contexts co ev)) ++ _) ++ _) ++ _ ++ _ = _
      simp only [suffix,entriesAt,rowLabel,encodeMany_append,TranscriptFrame.encodeMany,List.append_nil,List.append_assoc]

theorem payload_length_valid (shape : Shape) (root : NativeGoldSolinas.Word)
    (contexts : NativeRootMessage.Digest × NativeRootMessage.Digest) (co ev : Oracle Stored) :
    TranscriptFrame.Valid (bindingFrame shape root contexts co ev) := by
  constructor
  · change (utf8 "packed tensor NTT v2").length < TranscriptFrame.lengthLimit
    decide +kernel
  · exact lt_of_le_of_lt (NativeGoldNttTranscriptExtension.payload_length shape root contexts co ev)
      (by decide +kernel : 330 < TranscriptFrame.lengthLimit)

theorem folded_valid (shape : Shape) (proof : Proof)
    (checked : NativeGoldNttRelationData.dimensions shape proof = true)
    (width : shape.width.val ≤ 4) (polynomial : shape.polynomialSize.val ≤ 1024) :
    TranscriptFrame.Valid (foldedFrame proof) := by
  have dimensions : (proof.coefficients.val.length = shape.width.val ∧ proof.evaluations.val.length = shape.width.val) ∧
      ∀ row ∈ proof.coefficients.val++proof.evaluations.val, row.val.length = shape.polynomialSize.val := by
    simpa only [NativeGoldNttRelationData.dimensions,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] using checked
  have co := NativeGoldNttTranscriptExtension.table_length proof.coefficients (dimensions.1.1.le.trans width) (by
    intro row member
    exact (dimensions.2 row (List.mem_append.mpr (Or.inl member))).le.trans polynomial)
  have ev := NativeGoldNttTranscriptExtension.table_length proof.evaluations (dimensions.1.2.le.trans width) (by
    intro row member
    exact (dimensions.2 row (List.mem_append.mpr (Or.inr member))).le.trans polynomial)
  constructor
  · change (utf8 "packed NTT folded polynomials").length < TranscriptFrame.lengthLimit
    decide +kernel
  · apply lt_of_le_of_lt (show _ ≤ 73818 from ?_) (by decide +kernel : 73818 < TranscriptFrame.lengthLimit)
    simp only [foldedFrame,List.length_append]
    omega

/-- Every frame of the suffix of a prepared small run is valid. -/
theorem suffix_valid (tables : Tables) (parent : Transcript) (shape : Shape) (co ev : Oracle Stored) (proof : Proof)
    (fuel : ℕ) (world : World) (work : Prepared)
    (computed : (run (NativeGoldNttRelationSampling.program tables parent shape co ev proof fuel) world).run.1 = .prepared work)
    (width : shape.width.val ≤ 4) (polynomial : shape.polynomialSize.val ≤ 1024) (index : ℕ) :
    ∀ frame ∈ suffix world shape co ev proof work index, TranscriptFrame.Valid frame := by
  have facts := NativeGoldNttRelationSampling.program_origin tables parent shape co ev proof fuel world work computed
  have arranged := layout tables parent shape co ev proof fuel world work computed
  have checked := (NativeGoldNttRelationData.check_spec tables shape proof facts.2.2.2.2.1).1
  have rowFits : rowLabel.length < TranscriptFrame.lengthLimit := by decide +kernel
  have compressionFits : compressionLabel.length < TranscriptFrame.lengthLimit := by decide +kernel
  intro frame member
  simp only [suffix,List.mem_cons,List.mem_append,List.mem_flatMap,block,List.not_mem_nil,or_false] at member
  rcases member with rfl | old | rfl | rfl | ⟨entry,inside,old | rfl⟩ | old
  · exact payload_length_valid _ _ _ _ _
  · exact header_valid _ _ rowFits frame old
  · exact receipt_valid arranged.rows (by rw [arranged.rowRequest.2.1]; exact rowFits)
  · exact folded_valid shape proof checked width polynomial
  · exact header_valid _ _ compressionFits frame old
  · obtain ⟨position,located⟩ := List.getElem?_of_mem (List.mem_of_mem_take inside)
    have entryFacts := arranged.entries position entry located
    exact receipt_valid entryFacts.2.2.2.1 (by rw [entryFacts.1]; exact compressionFits)
  · exact header_valid _ _ compressionFits frame old

theorem payload_encode (shape : Shape) (root : NativeGoldSolinas.Word)
    (contexts : NativeRootMessage.Digest × NativeRootMessage.Digest) (co ev : Oracle Stored) :
    NativeGoldNttRelationWire.payload shape root contexts co ev =
      NativeRootInputView.nttBindingCodec.encode
        (NativeBrakedownContext.modulus,shape.polynomialSize,shape.width,shape.numPolynomials,
          NativeGoldSolinas.raw root,contexts.1,contexts.2,co.root,ev.root) := by
  unfold NativeGoldNttRelationWire.payload
  rw [NativeGoldNttRelationWire.shape_encode]
  simp only [List.append_assoc]
  rfl

/-- Equal binding frames carry the same shape, context digests and source roots. -/
theorem binding_eq {shape other : Shape} {root otherRoot : NativeGoldSolinas.Word}
    {contexts otherContexts : NativeRootMessage.Digest × NativeRootMessage.Digest} {co ev otherCo otherEv : Oracle Stored}
    (same : bindingFrame shape root contexts co ev = bindingFrame other otherRoot otherContexts otherCo otherEv) :
    shape = other ∧ contexts = otherContexts ∧ co.root = otherCo.root ∧ ev.root = otherEv.root := by
  have message := congrArg Frame.message same
  change NativeGoldNttRelationWire.payload shape root contexts co ev =
    NativeGoldNttRelationWire.payload other otherRoot otherContexts otherCo otherEv at message
  rw [payload_encode,payload_encode] at message
  have fields := NativeRootInputView.nttBindingCodec.encode_injective message
  simp only [Prod.mk.injEq] at fields
  obtain ⟨_,polynomial,width,number,_,first,second,coRoot,evRoot⟩ := fields
  refine ⟨?_,Prod.ext first second,coRoot,evRoot⟩
  cases shape
  cases other
  simp only at polynomial width number
  rw [polynomial,width,number]

/-- Equal folded frames carry the same received polynomials. -/
theorem folded_eq {proof other : Proof} (same : foldedFrame proof = foldedFrame other) :
    proof.coefficients = other.coefficients ∧ proof.evaluations = other.evaluations := by
  have message := congrArg Frame.message same
  change NativeLookupRequestWire.tableCodec.encode proof.coefficients ++ NativeLookupRequestWire.tableCodec.encode proof.evaluations =
    NativeLookupRequestWire.tableCodec.encode other.coefficients ++ NativeLookupRequestWire.tableCodec.encode other.evaluations at message
  have parts := NativeLookupRequestWire.tableCodec.prefix_injective _ _ _ _ message
  exact ⟨parts.1,NativeLookupRequestWire.tableCodec.encode_injective parts.2⟩

/-- Equal suffixes at the same index carry the same binding, row receipt,
folded polynomials and earlier compression receipts. -/
theorem suffix_eq {world other : World} {shape otherShape : Shape} {co ev otherCo otherEv : Oracle Stored}
    {proof otherProof : Proof} {work otherWork : Prepared} {index : ℕ}
    (same : suffix world shape co ev proof work index = suffix other otherShape otherCo otherEv otherProof otherWork index)
    (count : (work.compression.entries.take index).length = (otherWork.compression.entries.take index).length) :
    shape = otherShape ∧ work.bound.contexts = otherWork.bound.contexts ∧ co.root = otherCo.root ∧ ev.root = otherEv.root ∧
      proof.coefficients = otherProof.coefficients ∧ proof.evaluations = otherProof.evaluations ∧
      ReceiptFrameView.frame world work.rows.state.phase = ReceiptFrameView.frame other otherWork.rows.state.phase ∧
      (work.compression.entries.take index).map (fun entry => ReceiptFrameView.frame world entry.1.state.phase) =
        (otherWork.compression.entries.take index).map (fun entry => ReceiptFrameView.frame other entry.1.state.phase) := by
  simp only [suffix,header,List.cons_append,List.nil_append,List.cons.injEq] at same
  obtain ⟨binding,_,_,_,rows,folded,rest⟩ := same
  have blocks := (List.append_inj rest (by rw [blocks_length,blocks_length,count])).1
  have receipts := congrArg (List.filter (fun frame : Frame => frame.kind = 5)) blocks
  rw [blocks_receipts,blocks_receipts] at receipts
  have bound := binding_eq binding
  have polynomials := folded_eq folded
  exact ⟨bound.1,bound.2.1,bound.2.2.1,bound.2.2.2,polynomials.1,polynomials.2,rows,receipts⟩

/-- A receipt frame of the suffix is quoted by the framed request input. -/
theorem quoted (frames added : List Frame) (valid : ∀ frame ∈ frames, TranscriptFrame.Valid frame)
    (addedValid : ∀ frame ∈ added, TranscriptFrame.Valid frame) (world : World) (phase : FieldPhase)
    (member : ReceiptFrameView.frame world phase ∈ added) :
    ReceiptFrameView.frame world phase ∈ ReceiptFrameView.frames (encodeMany frames ++ encodeMany added) := by
  have decoded : TranscriptFrame.decodeAll (encodeMany frames ++ encodeMany added) = some (frames++added) := by
    rw [← encodeMany_append]
    apply TranscriptFrame.decodeAll_encodeMany
    intro frame inside
    exact (List.mem_append.mp inside).elim (valid frame) (addedValid frame)
  simp only [ReceiptFrameView.frames,decoded,Option.getD_some,List.mem_filter]
  exact ⟨List.mem_append_right _ member,rfl⟩

theorem rows_member (world : World) (shape : Shape) (co ev : Oracle Stored) (proof : Proof) (work : Prepared) (index : ℕ) :
    ReceiptFrameView.frame world work.rows.state.phase ∈ suffix world shape co ev proof work index := by
  simp only [suffix,List.mem_cons,List.mem_append,true_or,or_true]

theorem entry_member (world : World) (shape : Shape) (co ev : Oracle Stored) (proof : Proof) (work : Prepared)
    (index earlier : ℕ) (less : earlier < index) (entry : Draw × Pair)
    (found : work.compression.entries[earlier]? = some entry) :
    ReceiptFrameView.frame world entry.1.state.phase ∈ suffix world shape co ev proof work index := by
  have located : (work.compression.entries.take index)[earlier]? = some entry := by
    simp only [List.getElem?_take,less,ite_true]
    exact found
  have inside : entry ∈ work.compression.entries.take index := List.mem_of_getElem? located
  simp only [suffix,List.mem_cons,List.mem_append,List.mem_flatMap,block]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨entry,inside,Or.inr (Or.inl rfl)⟩))))

/-- A checked entry of positive small width is the Lagrange challenge pair of
its recorded values. -/
theorem entry_pair {fuel : ℕ} {world : World} {entry : Draw × Pair} {log : List Observation}
    (checked : Checked fuel world entry) (drawn : Drawn world entry.1 log) (width : ℕ)
    (count : entry.1.request.count.val = width) (small : 2*width ≤ goldilocksModulus) (squareFits : width*width < 2^64) :
    width ≠ 0 ∧ NativeGoldPackedMeaning.pairValue width entry.2 =
      PackedSumcheckRound.challengePair (NativePackedInterpolation.nodes goldilocksModulus small)
        (fun lane : Fin width => ((entry.1.state.values[lane.val]?.getD 0 : ℕ) : Goldilocks)) := by
  have size : entry.1.values.length = width := by
    rw [Draw.values,List.length_map,drawn.length,count]
  have positive : width ≠ 0 := by
    intro zero
    have paired := checked.2
    have empty : entry.1.values.length = 0 := by rw [size,zero]
    simp only [NativeGoldPackedChallengePair.challengePair,empty,true_or,ite_true] at paired
    cases paired
  refine ⟨positive,?_⟩
  have listed : entry.1.values = List.ofFn (fun lane : Fin width => entry.1.values[lane.val]'(by rw [size]; exact lane.isLt)) := by
    apply List.ext_getElem
    · rw [List.length_ofFn,size]
    · intro position first second
      rw [List.getElem_ofFn]
  have paired := checked.2
  rw [listed] at paired
  rw [NativeGoldPackedChallengeMeaning.semantic width _ positive squareFits small entry.2 paired]
  congr 1
  funext lane
  have inside : lane.val < entry.1.state.values.length := by rw [drawn.length,count]; exact lane.isLt
  have canonical := drawn.canonical _ (List.getElem_mem inside)
  simp only [Draw.values,List.getElem_map,List.getElem?_eq_getElem inside,Option.getD_some,goldValue,
    NativePrimeRequest.goldWord_exact _ canonical]

end
end FormalProof4FHE.HasteBoots.NativeGoldNttCompressionLayout
