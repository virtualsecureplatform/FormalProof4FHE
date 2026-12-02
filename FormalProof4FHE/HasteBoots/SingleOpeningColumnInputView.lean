module
public import FormalProof4FHE.HasteBoots.NativeGoldBatchColumnInputView
public import FormalProof4FHE.HasteBoots.NativeIndexInputView
public import FormalProof4FHE.HasteBoots.SingleOpeningColumnLaw
public import FormalProof4FHE.HasteBoots.NativeExactCodec
import all Init.Data.String.Defs
@[expose] public section

/-! Recover both original raw single-opening responses from the complete pending column input.
The canonical response codec checks the full payload; authentication columns
are later data. The view does not assert trusted parameter identity, receipt
lineage, source ownership or Rust deserializer refinement. -/
namespace FormalProof4FHE.HasteBoots.SingleOpeningColumnInputView
open InputIndexedOracle (Input)
open TranscriptFrame (Frame encodeMany)
open NativeGoldPcsOpening (Opening)
open NativeLookupRequestWire (Row rowCodec)
open NativePrefixCodec (Codec Vector product vector)

def responseFrame (opening : Opening) : Frame :=
  ⟨1,NativeTranscript.utf8 "mw linear responses",SingleOpeningColumnLaw.payload opening⟩

/-- The nonce contains responses, not the later authenticated columns. -/
def responses (opening : Opening) : Opening := {opening with columns := ⟨[],by decide⟩}

def readResponse (frame : Frame) : Option Opening :=
  if frame.kind = 1 ∧ frame.label = NativeTranscript.utf8 "mw linear responses" then
    (NativeExactCodec.read NativeGoldPcsWire.responseCodec frame.message).map (fun pair => ⟨pair.1,pair.2,⟨[],by decide⟩⟩)
  else none

theorem readResponse_native (opening : Opening) : readResponse (responseFrame opening) = some (responses opening) := by
  simp only [readResponse,responseFrame,and_self,ite_true]
  change (NativeExactCodec.read NativeGoldPcsWire.responseCodec (NativeGoldPcsWire.responseCodec.encode (opening.test,opening.evaluation))).map _ = _
  rw [NativeExactCodec.read_encode]
  rfl

theorem readResponse_sound (frame : Frame) (opening : Opening) (parsed : readResponse frame = some opening) :
    frame = responseFrame opening ∧ opening.columns.val = [] := by
  unfold readResponse at parsed
  split at parsed
  next shape =>
    obtain ⟨pair,read,equal⟩ := Option.map_eq_some_iff.mp parsed
    subst opening
    have message := NativeExactCodec.read_sound NativeGoldPcsWire.responseCodec frame.message pair read
    constructor
    · cases frame
      simp only [responseFrame,Frame.mk.injEq]
      exact ⟨shape.1,shape.2,message.symm⟩
    · rfl
  next => contradiction

structure View where
  index : NativeIndexInputView.View
  opening : Opening

def readIndex (index : NativeIndexInputView.View) : Option View :=
  match index.before.reverse with
  | response :: _ => (readResponse response).map (fun opening => ⟨index,opening⟩)
  | [] => none

def parse (input : Input) : Option View := (NativeIndexInputView.parse input).bind readIndex

theorem readIndex_sound (index : NativeIndexInputView.View) (view : View) (parsed : readIndex index = some view) :
    view.index = index ∧ (∃ before, index.before = before ++ [responseFrame view.opening]) ∧ view.opening.columns.val = [] := by
  unfold readIndex at parsed
  split at parsed
  next response rest reversed =>
    obtain ⟨opening,read,equal⟩ := Option.map_eq_some_iff.mp parsed
    subst view
    obtain ⟨frame,columns⟩ := readResponse_sound response opening read
    refine ⟨rfl,⟨rest.reverse,?_⟩,columns⟩
    have same := congrArg List.reverse reversed
    simpa only [List.reverse_reverse,List.reverse_cons,frame] using same
  next => contradiction

/-- Every accepted view has the exact original complete SHAKE input, checked
index dimensions, and a canonical original response frame in its preceding transcript. -/
theorem parse_sound (input : Input) (view : View) (parsed : parse input = some view) (profile : NativeRootMessage.Digest) :
    NativePrequeryIndexLaw.requestInput (view.index.request profile).transcript view.index.label view.index.domain view.index.count = input ∧
      NativeIndexRequest.check view.index.domain view.index.count = true ∧
      (∃ before, view.index.before = before ++ [responseFrame view.opening]) ∧ view.opening.columns.val = [] := by
  obtain ⟨index,read,parsed⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨same,before,columns⟩ := readIndex_sound index view parsed
  obtain ⟨inputEq,checked⟩ := NativeIndexInputView.parse_sound input index read profile
  rw [same]
  exact ⟨inputEq,checked,before,columns⟩

theorem parse_native (before : List Frame) (profile : NativeRootMessage.Digest) (label : Input)
    (domain count : NativeUsizeMessage.Usize) (opening : Opening)
    (valid : NativeIndexRequest.check domain count = true)
    (framed : ∀ frame ∈ NativeIndexInputView.View.frames ⟨before++[responseFrame opening],label,domain,count⟩,
      TranscriptFrame.Valid frame) :
    parse (SingleOpeningColumnLaw.boundInput ⟨encodeMany before,profile⟩ label domain count opening) =
      some ⟨⟨before++[responseFrame opening],label,domain,count⟩,responses opening⟩ := by
  have input : SingleOpeningColumnLaw.boundInput ⟨encodeMany before,profile⟩ label domain count opening =
      NativePrequeryIndexLaw.requestInput ⟨encodeMany (before++[responseFrame opening]),profile⟩ label domain count := by
    simp only [SingleOpeningColumnLaw.boundInput,NativeGoldPcsWire.bindResponses,NativeTranscript.appendBytes,
      NativeTranscript.absorb,SingleOpeningExposure.encodeMany_append,encodeMany,List.append_nil,responseFrame]
    rfl
  rw [input,parse,NativeIndexInputView.parse_native _ _ _ _ _ valid framed,Option.bind_some]
  simp only [readIndex,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
  rw [readResponse_native]
  rfl

/-- The final coefficient batch and extraction single opening cannot use
the same parsed column input, even with different transcript prefixes. -/
theorem parsed_ne_batch {singleKey batchKey : Input} {single : View}
    {batch : NativeGoldBatchColumnInputView.View}
    (hs : parse singleKey = some single)
    (hb : NativeGoldBatchColumnInputView.parse batchKey = some batch) : singleKey ≠ batchKey := by
  rintro rfl
  obtain ⟨si, spi, sri⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨bi, bpi, bri⟩ := Option.bind_eq_some_iff.mp hb
  have same := Option.some.inj (spi.symm.trans bpi)
  subst bi
  obtain ⟨_, ⟨s, sp⟩, _⟩ := readIndex_sound si single sri
  obtain ⟨_, ⟨b, bp⟩, _⟩ := NativeGoldBatchColumnInputView.readIndex_sound si batch bri
  have last := congrArg (fun frames : List Frame => frames.reverse.head?) (sp.symm.trans bp)
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, List.head?_cons, Option.some.injEq] at last
  have labels := congrArg Frame.label last
  exact (by decide +kernel : NativeTranscript.utf8 "mw linear responses" ≠
    NativeTranscript.utf8 "mw batch linear responses") labels

/-- Byte-level domain separation holds for native builders with valid
framing and dimensions, including identical index labels and counts. -/
theorem native_ne_batch (singleBefore batchBefore : List Frame) (singleProfile batchProfile : NativeRootMessage.Digest)
    (singleLabel batchLabel : Input) (sd sc bd bc : NativeUsizeMessage.Usize)
    (single : Opening) (batch : NativeGoldBatchOpening.Opening)
    (singleValid : NativeIndexRequest.check sd sc = true) (batchValid : NativeIndexRequest.check bd bc = true)
    (sf : ∀ f ∈ NativeIndexInputView.View.frames ⟨singleBefore++[responseFrame single],singleLabel,sd,sc⟩,
      TranscriptFrame.Valid f)
    (bf : ∀ f ∈ NativeIndexInputView.View.frames
      ⟨batchBefore++[NativeGoldBatchColumnInputView.responseFrame batch],batchLabel,bd,bc⟩, TranscriptFrame.Valid f) :
    SingleOpeningColumnLaw.boundInput ⟨encodeMany singleBefore,singleProfile⟩ singleLabel sd sc single ≠
      NativeGoldBatchResponseBinding.input ⟨encodeMany batchBefore,batchProfile⟩ batchLabel bd bc batch :=
  parsed_ne_batch (parse_native _ _ _ _ _ _ singleValid sf)
    (NativeGoldBatchColumnInputView.parse_native _ _ _ _ _ _ batchValid bf)

open InputIndexedOracle in
def columnCoordinates (singleKey batchKey : Input) (m n : ℕ) : Fin m ⊕ Fin n → Coordinate :=
  Sum.elim (CachedOracleResponse.shakeCoordinates singleKey 0 m)
    (CachedOracleResponse.shakeCoordinates batchKey 0 n)

private theorem coordinates_injective {singleKey batchKey : Input} {single : View}
    {batch : NativeGoldBatchColumnInputView.View} (hs : parse singleKey = some single)
    (hb : NativeGoldBatchColumnInputView.parse batchKey = some batch) (m n : ℕ) :
    Function.Injective (columnCoordinates singleKey batchKey m n) := by
  intro i j eqn
  cases i <;> cases j
  · exact congrArg Sum.inl (CachedOracleResponse.shake_distinct singleKey 0 m eqn)
  · exact False.elim (parsed_ne_batch hs hb (Prod.mk.inj (Sum.inl.inj eqn)).1)
  · exact False.elim (parsed_ne_batch hs hb (Prod.mk.inj (Sum.inl.inj eqn)).1.symm)
  · exact congrArg Sum.inr (CachedOracleResponse.shake_distinct batchKey 0 n eqn)

open MeasureTheory ProbabilityTheory InputIndexedOracle in
/-- Joint bytes at fixed, parsed coefficient-batch and extraction-single
keys have the independent uniform byte law, for arbitrary finite read lengths. -/
theorem fixed_column_bytes_law {singleKey batchKey : Input} {single : View}
    {batch : NativeGoldBatchColumnInputView.View}
    (hs : parse singleKey = some single)
    (hb : NativeGoldBatchColumnInputView.parse batchKey = some batch) (m n : ℕ) :
    law.map (fun w => Sum.elim (block w singleKey 0 m) (block w batchKey 0 n)) =
      Measure.pi (fun _ : Fin m ⊕ Fin n => byteLaw) := by
  let coords := columnCoordinates singleKey batchKey m n
  have same (w : World) : Sum.elim (block w singleKey 0 m) (block w batchKey 0 n) =
      fun i => w (coords i) := by funext i; cases i <;> rfl
  simp_rw [same]
  exact finite_coordinates coords (coordinates_injective hs hb m n)

open InputIndexedOracle MeasureTheory ProbabilityTheory OracleSpec OracleComp in
/-- Exact joint posterior for final-source column draws whose two input keys
are selected by the replayed prefix. Already exposed bytes on either stream
are read from the prefix assignment. -/
theorem conditional_column_draws {A : Type} {past : World → NativeTranscript.Execution A}
    (replay : ObservationReplay.Replayable past) (world : World)
    (keys : A × List NativeTranscript.Observation → Input × Input)
    {single : View} {batch : NativeGoldBatchColumnInputView.View}
    (hs : parse (keys (past world).run).1 = some single)
    (hb : NativeGoldBatchColumnInputView.parse (keys (past world).run).2 = some batch)
    (test : (Fin 128 → Fin 32) → (Fin 128 → Fin 32) → Prop) :
    let coords := fun packet => columnCoordinates (keys packet).1 (keys packet).2 (128*8) (128*8)
    let check := fun (raw : (Fin (128*8) ⊕ Fin (128*8)) → Byte) =>
      test (NativeIndexRequest.typedDraws 5 128 (raw ∘ Sum.inl))
        (NativeIndexRequest.typedDraws 5 128 (raw ∘ Sum.inr))
    (law[|{other | (past other).run = (past world).run}])
      {other | check (CachedOracleResponse.observe (coords (past other).run) other)} =
      Pr{let raw ← $ᵗ ((Fin (128*8) ⊕ Fin (128*8)) → Byte)}[
        check (CachedOracleResponse.mask (ObservationReplay.footprint (past world).run.2) world
          (coords (past world).run) raw)] := by
  intro coords check
  rw [NativeShakeProjection.conditional_event_congr replay world _
    (fun other => check (CachedOracleResponse.observe (coords (past world).run) other))
    (by intro other same; rw [same])]
  have eqn := congrArg (fun μ => μ {raw | check raw})
    (CachedOracleResponse.execution_response replay world (coords (past world).run) (coordinates_injective hs hb _ _))
  rw [Measure.map_apply (CachedOracleResponse.observe_measurable _) MeasurableSet.of_discrete,
    Measure.map_apply (CachedOracleResponse.mask_measurable _ _ _) MeasurableSet.of_discrete] at eqn
  rw [prEvent_eq_evalDist_of_discrete, SampleableType.evalDist_uniformSample]
  exact eqn

open InputIndexedOracle MeasureTheory ProbabilityTheory OracleSpec OracleComp in
/-- If both selected blocks remain unread at the cut, the final openings
share eight distinct columns except with the joint two-draw overlap loss. -/
theorem fresh_column_overlap {A : Type} {past : World → NativeTranscript.Execution A}
    (replay : ObservationReplay.Replayable past) (world : World)
    (keys : A × List NativeTranscript.Observation → Input × Input)
    {single : View} {batch : NativeGoldBatchColumnInputView.View}
    (hs : parse (keys (past world).run).1 = some single)
    (hb : NativeGoldBatchColumnInputView.parse (keys (past world).run).2 = some batch)
    (fresh : ∀ i, columnCoordinates (keys (past world).run).1 (keys (past world).run).2 (128*8) (128*8) i ∉
      ObservationReplay.footprint (past world).run.2) :
    let draw := fun w key => NativeIndexRequest.typedDraws 5 128 (block w key 0 (128*8))
    (law[|{other | (past other).run = (past world).run}]) {other |
      (Finset.univ.image (draw other (keys (past other).run).1) ∩
       Finset.univ.image (draw other (keys (past other).run).2)).card < 8} ≤ (1 : ENNReal)/2^135 := by
  classical
  intro draw
  let few := fun (a b : Fin 128 → Fin 32) => (Finset.univ.image a ∩ Finset.univ.image b).card < 8
  have posterior := conditional_column_draws replay world keys hs hb few
  dsimp only at posterior
  have identity : CachedOracleResponse.mask (ObservationReplay.footprint (past world).run.2) world
      (columnCoordinates (keys (past world).run).1 (keys (past world).run).2 (128*8) (128*8)) = id := by
    funext raw i
    exact ite_eq_right (fresh i)
  rw [identity] at posterior
  refine posterior.le.trans ?_
  let split := NativeAtomicIndexLaw.splitBlock 5 128 (by decide)
  let rearrange := ((Equiv.sumArrowEquivProdArrow (Fin (128*8)) (Fin (128*8)) Byte).trans
    (split.prodCongr split)).trans ((Equiv.prodProdProdComm _ _ _ _).trans (Equiv.prodComm _ _))
  let test := fun (p : (Fin 128 → Fin 32) × (Fin 128 → Fin 32)) => few p.1 p.2
  have transport := SampleableType.prEvent_uniformSample_equiv rearrange (fun p => test p.1)
  have project := SampleableType.prEvent_uniformSample_fst
    (β := (Fin 128 → Fin (2^(64-5))) × (Fin 128 → Fin (2^(64-5)))) test
  have full := transport.trans project
  change Pr{let raw ← $ᵗ ((Fin (128*8) ⊕ Fin (128*8)) → Byte)}[
      few (split (raw ∘ Sum.inl)).2 (split (raw ∘ Sum.inr)).2] = _ at full
  simp only [split, NativeAtomicIndexLaw.splitBlock_snd] at full
  refine full.le.trans ?_
  rw [SampleableType.uniformSample_prod_eq_bind]
  simpa only [test, few, prEvent_norm] using BalancedTwoOpeningColumns.final_shared_draws_coverage

end FormalProof4FHE.HasteBoots.SingleOpeningColumnInputView
