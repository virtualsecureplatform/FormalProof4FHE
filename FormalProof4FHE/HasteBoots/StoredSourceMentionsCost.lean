module
public import FormalProof4FHE.HasteBoots.StoredRegistrySourcesCost
public import FormalProof4FHE.HasteBoots.StoredBindingFramesCost
public import FormalProof4FHE.HasteBoots.StoredBatchFramesCost
public import FormalProof4FHE.HasteBoots.StoredLinearFramesCost
public import FormalProof4FHE.HasteBoots.StoredSingleSourcesCost
public import FormalProof4FHE.HasteBoots.NativeRootMentionSize
public import FormalProof4FHE.HasteBoots.ExecutableParentLedger
public import FormalProof4FHE.HasteBoots.StoredBabyBearKeySwitchEncodeCost
import all Init.Data.String.Defs
@[expose] public section

/-! Closed original-format source recognition and ordered transcript mentions.
The stored output retains every alias and duplicate. This is a direct-input
projection; inherited metadata replay and first-owner selection remain separate. -/
namespace FormalProof4FHE.HasteBoots.StoredSourceMentionsCost
open InputIndexedOracle (Input)
open TranscriptFrame (Frame)
open SolverOperationCost (Run)
open StoredSourceVectorReadCost (Source sourceView)

def storeSource (source : NativeCanonicalLookupWire.Source) : Source :=
  (Vector.ofFn source.1, Vector.ofFn source.2)

theorem storeSource_view (source : NativeCanonicalLookupWire.Source) :
    sourceView (storeSource source) = source := by
  rcases source with ⟨context, root⟩
  change ((Vector.ofFn context).get, (Vector.ofFn root).get) = (context, root)
  have same (d : NativeRootMessage.Digest) : (Vector.ofFn d).get = d := by
    funext i
    simp
  rw [same context, same root]

/-- The NTT tuple has one length-prefixed byte string, four bounded
integer prefixes and four fixed digests. Charge for the byte string traversal,
canonical reencoding, complete byte comparison and construction of two
stored source pairs. Truncated tuple reads halt at the first missing field. -/
def nttSources (message : Input) : Run (Option (List Source)) :=
  let decoded := NativeExactCodec.read NativeRootInputView.nttBindingCodec message
  ⟨decoded.map (fun fields => (NativeRootInputView.nttBindingSources fields).map storeSource),
    100 * message.length + 4000⟩

theorem nttSources_value (message : Input) :
    (nttSources message).value.map (List.map sourceView) =
      (NativeExactCodec.read NativeRootInputView.nttBindingCodec message).map
        NativeRootInputView.nttBindingSources := by
  unfold nttSources
  cases NativeExactCodec.read NativeRootInputView.nttBindingCodec message with
  | none => rfl
  | some fields => simp [List.map_map, Function.comp_def, storeSource_view]

def relationSources (message : Input) : Run (Option (List Source)) :=
  let decoded := NativeExactCodec.read NativeRootInputView.relationBindingCodec message
  ⟨decoded.map (fun fields => (NativeRootInputView.relationSources fields).map storeSource),
    100 * message.length + 4000⟩

theorem relationSources_value (message : Input) :
    (relationSources message).value.map (List.map sourceView) =
      (NativeExactCodec.read NativeRootInputView.relationBindingCodec message).map
        NativeRootInputView.relationSources := by
  unfold relationSources
  cases NativeExactCodec.read NativeRootInputView.relationBindingCodec message with
  | none => rfl
  | some fields => simp [List.map_map, Function.comp_def, storeSource_view]

/-- The accumulator tuple has three bounded shape words, two length-prefixed
coefficient rows, and one source vector. Charge for parsing and canonical
reencoding, byte comparison, and storing the decoded source pairs. -/
def accumulatorSources (message : Input) : Run (Option (List Source)) :=
  let decoded := NativeExactCodec.read NativeBabyBearAccumulatorWire.codec message
  ⟨decoded.map (fun fields => fields.2.2.2.val.map storeSource), 100 * message.length + 4000⟩

theorem accumulatorSources_value (message : Input) :
    (accumulatorSources message).value.map (List.map sourceView) =
      (NativeExactCodec.read NativeBabyBearAccumulatorWire.codec message).map (fun fields => fields.2.2.2.val) := by
  unfold accumulatorSources
  cases NativeExactCodec.read NativeBabyBearAccumulatorWire.codec message with
  | none => rfl
  | some fields => simp [List.map_map, Function.comp_def, storeSource_view]

def accumulatorFrame (frame : Frame) (prefixCost : ℕ) : Run (Option (List Source)) :=
  let matched := BytePrefixMatchCost.equal NativeBabyBearAccumulatorWire.label frame.label
  if matched.value then
    let decoded := accumulatorSources frame.message
    ⟨decoded.value, prefixCost + matched.cost + decoded.cost + 11⟩
  else ⟨none, prefixCost + matched.cost + 10⟩

def frameSources (frame : Frame) : Run (Option (List Source)) :=
  if frame.kind = 1 then
    let registry := BytePrefixMatchCost.equal StoredRegistrySourcesCost.label frame.label
    if registry.value then
      let decoded := StoredRegistrySourcesCost.frameSources frame
      ⟨decoded.value.map Subtype.val,registry.cost+decoded.cost+2⟩
    else
      let binding := BytePrefixMatchCost.equal StoredBindingFramesCost.label frame.label
      if binding.value then
        let decoded := StoredBindingFramesCost.frameBinding frame
        ⟨decoded.value.map (fun data => data.sources.val),registry.cost+binding.cost+decoded.cost+3⟩
      else
        let batch := BytePrefixMatchCost.equal StoredBatchFramesCost.label frame.label
        if batch.value then
          let decoded := StoredBatchFramesCost.frameBatch frame
          ⟨decoded.value.map (fun data => [data.source]),registry.cost+binding.cost+batch.cost+decoded.cost+3⟩
        else
          let linear := BytePrefixMatchCost.equal StoredLinearFramesCost.label frame.label
          if linear.value then
            let decoded := StoredLinearFramesCost.frameLinear frame
            ⟨decoded.value.map (fun data => data.sources.val),registry.cost+binding.cost+batch.cost+linear.cost+decoded.cost+4⟩
          else
            let known := BytePrefixMatchCost.equal NativeRootInputView.knownInputLabel frame.label
            if known.value then
              let decoded := StoredSourceVectorReadCost.readSource frame.message
              ⟨decoded.value.map (fun pair => [pair.1]),registry.cost+binding.cost+batch.cost+linear.cost+known.cost+decoded.cost+5⟩
            else
              let baby := BytePrefixMatchCost.equal NativeBabyBearKeySwitchBinding.label frame.label
              let common := registry.cost + binding.cost + batch.cost + linear.cost + known.cost + baby.cost
              if baby.value then
                let decoded := StoredBabyBearKeySwitchEncodeCost.readIncrementSource frame.message
                ⟨decoded.value.map (fun source => [storeSource source]), common + decoded.cost + 400⟩
              else
                let ntt := BytePrefixMatchCost.equal NativeRootInputView.nttLabel frame.label
                if ntt.value then
                  let decoded := nttSources frame.message
                  ⟨decoded.value, common + ntt.cost + decoded.cost + 9⟩
                else
                  let relation := BytePrefixMatchCost.equal NativeRootInputView.relationLabel frame.label
                  if relation.value then
                    let decoded := relationSources frame.message
                    ⟨decoded.value, common + ntt.cost + relation.cost + decoded.cost + 10⟩
                  else accumulatorFrame frame (common + ntt.cost + relation.cost)
  else ⟨none,2⟩

theorem frameSources_value (frame : Frame) :
    (frameSources frame).value.map (List.map sourceView) = NativeRootInputView.frameSources frame := by
  dsimp only [frameSources]
  split
  · rename_i kind
    split
    · rename_i named
      have registry : frame.label = StoredRegistrySourcesCost.label := by
        simpa only [BytePrefixMatchCost.equal_value,Eq.comm (a := StoredRegistrySourcesCost.label) (b := frame.label),decide_eq_true_eq] using named
      simpa only [Option.map_map,Function.comp_def,StoredSourceVectorReadCost.view,
        StoredRegistrySourcesCost.registryView,ite_eq_left registry] using StoredRegistrySourcesCost.frameSources_value frame
    · rename_i notNamed
      have registry : frame.label ≠ StoredRegistrySourcesCost.label := by
        simpa only [BytePrefixMatchCost.equal_value,Eq.comm (a := StoredRegistrySourcesCost.label) (b := frame.label),decide_eq_true_eq] using notNamed
      split
      · rename_i named
        have binding : frame.label = StoredBindingFramesCost.label := by
          simpa only [BytePrefixMatchCost.equal_value,Eq.comm (a := StoredBindingFramesCost.label) (b := frame.label),decide_eq_true_eq] using named
        simpa only [Option.map_map,Function.comp_def,StoredSourceVectorReadCost.view]
          using StoredBindingFramesCost.binding_sources_value frame binding
      · rename_i notNamed
        have binding : frame.label ≠ StoredBindingFramesCost.label := by
          simpa only [BytePrefixMatchCost.equal_value,Eq.comm (a := StoredBindingFramesCost.label) (b := frame.label),decide_eq_true_eq] using notNamed
        split
        · rename_i named
          have batch : frame.label = StoredBatchFramesCost.label := by
            simpa only [BytePrefixMatchCost.equal_value,Eq.comm (a := StoredBatchFramesCost.label) (b := frame.label),decide_eq_true_eq] using named
          simpa only [Option.map_map,Function.comp_def,List.map_cons,List.map_nil]
            using StoredBatchFramesCost.batch_sources_value frame batch
        · rename_i notNamed
          have batch : frame.label ≠ StoredBatchFramesCost.label := by
            simpa only [BytePrefixMatchCost.equal_value,Eq.comm (a := StoredBatchFramesCost.label) (b := frame.label),decide_eq_true_eq] using notNamed
          split
          · rename_i named
            have linear : frame.label = StoredLinearFramesCost.label := by
              simpa only [BytePrefixMatchCost.equal_value,
                Eq.comm (a := StoredLinearFramesCost.label) (b := frame.label),decide_eq_true_eq] using named
            simpa only [Option.map_map,Function.comp_def,StoredSourceVectorReadCost.view]
              using StoredLinearFramesCost.linear_sources_value frame linear
          · rename_i notNamed
            have linear : frame.label ≠ StoredLinearFramesCost.label := by
              simpa only [BytePrefixMatchCost.equal_value,
                Eq.comm (a := StoredLinearFramesCost.label) (b := frame.label),decide_eq_true_eq] using notNamed
            dsimp only [StoredRegistrySourcesCost.label] at registry
            dsimp only [StoredBindingFramesCost.label] at binding
            dsimp only [StoredBatchFramesCost.label] at batch
            dsimp only [StoredLinearFramesCost.label] at linear
            simp only [NativeRootInputView.frameSources,ite_eq_left kind,
              ite_eq_right registry,ite_eq_right binding,ite_eq_right batch,ite_eq_right linear]
            split
            · rename_i named
              have known : frame.label = NativeRootInputView.knownInputLabel := by
                simpa only [BytePrefixMatchCost.equal_value,
                  Eq.comm (a := NativeRootInputView.knownInputLabel) (b := frame.label),decide_eq_true_eq] using named
              rw [ite_eq_left known]
              change ((StoredSourceVectorReadCost.readSource frame.message).value.map (fun pair => [pair.1])).map
                (List.map sourceView) =
                  (StoredSourceVectorReadCost.sourceCodec.read frame.message).map (fun decoded => [decoded.1])
              rw [←StoredSourceVectorReadCost.readSource_value]
              cases (StoredSourceVectorReadCost.readSource frame.message).value <;> rfl
            · rename_i notNamed
              have known : frame.label ≠ NativeRootInputView.knownInputLabel := by
                simpa only [BytePrefixMatchCost.equal_value,
                  Eq.comm (a := NativeRootInputView.knownInputLabel) (b := frame.label),decide_eq_true_eq] using notNamed
              rw [ite_eq_right known]
              simp only [BytePrefixMatchCost.equal_value,
                Eq.comm (a := NativeBabyBearKeySwitchBinding.label) (b := frame.label), decide_eq_true_eq]
              split
              · rw [← StoredBabyBearKeySwitchEncodeCost.readIncrementSource_value]
                cases (StoredBabyBearKeySwitchEncodeCost.readIncrementSource frame.message).value with
                | none => rfl
                | some source => simp only [Option.map_some, List.map_cons, List.map_nil, storeSource_view]
              · simp only [Eq.comm (a := NativeRootInputView.nttLabel) (b := frame.label)]
                split
                · exact nttSources_value frame.message
                · simp only [Eq.comm (a := NativeRootInputView.relationLabel) (b := frame.label)]
                  split
                  · exact relationSources_value frame.message
                  · simp only [accumulatorFrame, BytePrefixMatchCost.equal_value, decide_eq_true_eq,
                      Eq.comm (a := NativeBabyBearAccumulatorWire.label) (b := frame.label)]
                    split
                    · exact accumulatorSources_value frame.message
                    · rfl
  · rename_i kind
    simp only [Option.map_none,NativeRootInputView.frameSources,ite_eq_right kind]

def frameLabelBytes := StoredRegistrySourcesCost.label.length+
  StoredBindingFramesCost.label.length+StoredBatchFramesCost.label.length

theorem frameSources_cost (frame : Frame) :
    (frameSources frame).cost ≤ 37000*frame.message.length+12*frameLabelBytes+42000 := by
  have registry := BytePrefixMatchCost.equal_cost StoredRegistrySourcesCost.label frame.label
  have registrySize := Nat.min_le_left StoredRegistrySourcesCost.label.length frame.label.length
  have binding := BytePrefixMatchCost.equal_cost StoredBindingFramesCost.label frame.label
  have bindingSize := Nat.min_le_left StoredBindingFramesCost.label.length frame.label.length
  have batch := BytePrefixMatchCost.equal_cost StoredBatchFramesCost.label frame.label
  have batchSize := Nat.min_le_left StoredBatchFramesCost.label.length frame.label.length
  have registryDecode := StoredRegistrySourcesCost.frameSources_cost frame
  have bindingDecode := StoredBindingFramesCost.frameBinding_cost frame
  have batchDecode := StoredBatchFramesCost.frameBatch_cost frame
  have linear := BytePrefixMatchCost.equal_cost StoredLinearFramesCost.label frame.label
  have linearSize := Nat.min_le_left StoredLinearFramesCost.label.length frame.label.length
  have linearDecode := StoredLinearFramesCost.frameLinear_cost frame
  have linearLength : StoredLinearFramesCost.label.length = 36 := by decide +kernel
  have known := BytePrefixMatchCost.equal_cost NativeRootInputView.knownInputLabel frame.label
  have knownSize := Nat.min_le_left NativeRootInputView.knownInputLabel.length frame.label.length
  have knownLength : NativeRootInputView.knownInputLabel.length = 35 := by decide +kernel
  have knownDecode := StoredSourceVectorReadCost.readSource_cost frame.message
  have baby := BytePrefixMatchCost.equal_cost NativeBabyBearKeySwitchBinding.label frame.label
  have babySize := Nat.min_le_left NativeBabyBearKeySwitchBinding.label.length frame.label.length
  have babyLength : NativeBabyBearKeySwitchBinding.label.length = 47 := by decide +kernel
  have babyDecode := StoredBabyBearKeySwitchEncodeCost.readIncrementSource_cost frame.message
  have ntt := BytePrefixMatchCost.equal_cost NativeRootInputView.nttLabel frame.label
  have nttSize := Nat.min_le_left NativeRootInputView.nttLabel.length frame.label.length
  have nttLength : NativeRootInputView.nttLabel.length = 20 := by decide +kernel
  have relation := BytePrefixMatchCost.equal_cost NativeRootInputView.relationLabel frame.label
  have relationSize := Nat.min_le_left NativeRootInputView.relationLabel.length frame.label.length
  have relationLength : NativeRootInputView.relationLabel.length = 39 := by decide +kernel
  have accumulator := BytePrefixMatchCost.equal_cost NativeBabyBearAccumulatorWire.label frame.label
  have accumulatorSize := Nat.min_le_left NativeBabyBearAccumulatorWire.label.length frame.label.length
  have accumulatorLength : NativeBabyBearAccumulatorWire.label.length = 39 := by decide +kernel
  have divided := Nat.div_le_self frame.message.length 128
  simp only [frameLabelBytes,frameSources]
  split
  · split
    · dsimp only; omega
    · split
      · dsimp only; omega
      · split
        · dsimp only; omega
        · split
          · dsimp only; omega
          · split
            · dsimp only; omega
            · split
              · dsimp only; omega
              · split
                · dsimp only [nttSources]; omega
                · split
                  · dsimp only [relationSources]; omega
                  · simp only [accumulatorFrame]
                    split <;> dsimp only [accumulatorSources] <;> omega
  · dsimp only; omega

theorem frameSources_size (frame : Frame) :
    ((frameSources frame).value.getD []).length ≤ frame.message.length := by
  have native := frameSources_value frame
  have size := NativeRootMentionSize.frameSources_getD_size frame
  cases parsed : (frameSources frame).value with
  | none => exact Nat.zero_le _
  | some values =>
    rw [parsed,Option.map_some] at native
    rw [← native,Option.getD_some,List.length_map] at size
    exact size
def adjacent (head : Frame) (tail : List Frame) : Run (Option Source) :=
  match tail with
  | [] => ⟨none,1⟩
  | next::_ => StoredSingleSourcesCost.single head next

theorem adjacent_value (head : Frame) (tail : List Frame) :
    (adjacent head tail).value.map sourceView =
      match tail with | [] => none | next::_ => NativeRootInputView.single head next := by
  cases tail with
  | nil => rfl
  | cons next rest => exact StoredSingleSourcesCost.single_value head next

def singleLabelBytes := StoredSingleSourcesCost.contextLabel.length+StoredSingleSourcesCost.openingLabel.length

def collect : List Frame → Run (List Source)
  | [] => ⟨[],1⟩
  | head::tail =>
    let first := frameSources head
    let next := adjacent head tail
    let rest := collect tail
    let attached := next.value.toList ++ rest.value
    let joined := StoredRegistrySourcesCost.appendSources (first.value.getD []) attached
    ⟨joined.value,first.cost+next.cost+rest.cost+joined.cost+8⟩

theorem collect_value (frames : List Frame) :
    (collect frames).value.map sourceView = NativeRootInputView.mentions frames := by
  induction frames with
  | nil => rfl
  | cons head tail ih =>
    have first := frameSources_value head
    have next := adjacent_value head tail
    have firstList : ((frameSources head).value.getD []).map sourceView =
        (NativeRootInputView.frameSources head).getD [] := by
      cases parsed : (frameSources head).value with
      | none =>
        rw [parsed,Option.map_none] at first
        rw [← first]
        rfl
      | some values =>
        rw [parsed,Option.map_some] at first
        rw [← first]
        rfl
    have nextList : (adjacent head tail).value.toList.map sourceView =
        (match tail with | [] => [] | frame::_ => (NativeRootInputView.single head frame).toList) := by
      rw [← Option.toList_map,next]
      cases tail <;> rfl
    rw [collect.eq_def,NativeRootInputView.mentions.eq_def]
    simp only [StoredRegistrySourcesCost.appendSources_value,List.map_append,firstList,nextList,ih,
      List.append_assoc]
    cases tail <;> rfl

theorem collect_cost (frames : List Frame) :
    (collect frames).cost ≤ 37003*StoredSingleSourcesCost.messageBytes frames+
      419*StoredSingleSourcesCost.afterMessages frames+
      (12*frameLabelBytes+6*singleLabelBytes+43910)*frames.length+1 := by
  induction frames with
  | nil => simp [collect,StoredSingleSourcesCost.messageBytes,StoredSingleSourcesCost.afterMessages]
  | cons head tail ih =>
    have first := frameSources_cost head
    have size := frameSources_size head
    rw [collect.eq_def]
    simp only [StoredRegistrySourcesCost.appendSources_cost]
    cases tail with
    | nil =>
      simp only [adjacent,collect,StoredSingleSourcesCost.messageBytes,
        StoredSingleSourcesCost.afterMessages,List.length_cons,List.length_nil] at *
      nlinarith
    | cons next rest =>
      have second := StoredSingleSourcesCost.single_cost head next
      simp only [adjacent,StoredSingleSourcesCost.messageBytes,
        StoredSingleSourcesCost.afterMessages,List.length_cons,singleLabelBytes] at *
      nlinarith

def fromInput (input : Input) : Run (List Source) :=
  let frames := TranscriptFrameStreamCost.decodeAll input
  match frames.value with
  | none => ⟨[],frames.cost+2⟩
  | some values =>
    let sources := collect values
    ⟨sources.value,frames.cost+sources.cost+3⟩

theorem fromInput_value (input : Input) :
    (fromInput input).value.map sourceView = (NativeRootInputView.raw input).getD [] := by
  simp only [fromInput,NativeRootInputView.raw,TranscriptFrameStreamCost.decodeAll_value]
  cases parsed : TranscriptFrame.decodeAll input with
  | none => rfl
  | some frames => exact collect_value frames

theorem direct_value (input : Input) :
    (fromInput input).value.map sourceView = ExecutableParentLedger.direct input := fromInput_value input

theorem fromInput_size (input : Input) : (fromInput input).value.length ≤ input.length := by
  have same := congrArg List.length (direct_value input)
  rw [List.length_map,ExecutableParentLedger.direct_eq] at same
  rw [same]
  exact NativeRootMentionSize.direct_size input

theorem fromInput_cost (input : Input) :
    (fromInput input).cost ≤ (81356+12*frameLabelBytes+6*singleLabelBytes)*input.length+5 := by
  have decoded := TranscriptFrameStreamCost.decodeAll_cost input
  simp only [fromInput]
  split
  · dsimp only; nlinarith
  · rename_i frames parsed
    have native : TranscriptFrame.decodeAll input = some frames := by
      rw [← TranscriptFrameStreamCost.decodeAll_value]; exact parsed
    have encoded := (TranscriptFrame.decodeAll_sound input frames native).2
    have messages := StoredSingleSourcesCost.messageBytes_le_encoded frames
    have after := StoredSingleSourcesCost.afterMessages_le_encoded frames
    have count := ParentSeedRequestCost.frameCount_le_encoded frames
    have sources := collect_cost frames
    rw [← encoded] at messages after count
    dsimp only
    nlinarith
end FormalProof4FHE.HasteBoots.StoredSourceMentionsCost
