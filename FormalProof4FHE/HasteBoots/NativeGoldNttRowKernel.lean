module
public import FormalProof4FHE.HasteBoots.FirstReadVectorKernel
public import FormalProof4FHE.HasteBoots.NativeGoldNttLinkEvents
public import FormalProof4FHE.HasteBoots.NativeGoldNttRelationWire
public import FormalProof4FHE.HasteBoots.NativeGoldRelationKeyDecoder
public import FormalProof4FHE.HasteBoots.SourceHistoryOwnerLog
import all Init.Data.String.Defs
@[expose] public section

/-! First-read charge of the row-point miss of one folded NTT link. A decoder
takes the last kind-one frame labelled "packed tensor NTT v2" of a stream
input and reads its binding fields (modulus bytes, shape, table-root word,
two context digests, two source roots). For fixed dimensions the candidate
family at a first positive read has at most one member: the `RowMiss` event
of the two tables that a fixed reader assigns to the owner logs selected from
the observations before the read, at the row points regrouped from the
collected vector.

Claimed: the decoder returns the fields of a binding frame appended to a
framed parent on every descendant whose later frames avoid the label; decoded
sources are direct mentions; every member has uniform probability at most
`(rv/q)^w`; the family has at most one member per nonempty input; the lifetime
private-coin bound. Not claimed here: that an accepted verifier run produces
the event (see `NativeGoldNttRowExposure`), or any meaning of the reader. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldNttRowKernel
open NativeRootInputView (nttLabel NttBindingFields nttBindingCodec nttSourcePair nttBindingSources)
open NativeGoldNttLinkEvents (RowMiss transform sourceRows)
open NativeCanonicalLookupWire (Source)
open NativeTranscript (Transcript Observation)
open NativeTranscriptFraming (Framed AvoidingExtension)
open NativeFields (Goldilocks goldilocksModulus)
open NativeFieldRepresentation (goldValue)
open NativeRootMessage (Digest)
open TranscriptFrame (Frame)
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (Instruction)
open InterpreterScalarLifetime (privateProgram)
open MeasureTheory ProbabilityTheory OracleSpec OracleComp
noncomputable section

/-- Table assigned to an owner log of a source key; `false` is the coefficient side. -/
abbrev Reader := Bool → Source → NativeRootFamilySourceSelection.Log → (width : ℕ) → ℕ → Fin width → Goldilocks

/-- A kind-one frame carrying the NTT binding label. -/
def Named (marker : Frame) : Prop := marker.kind = 1 ∧ marker.label = nttLabel

/-- The last kind-one frame carrying the NTT binding label. -/
def lastNtt : List Frame → Option Frame
  | [] => none
  | frame :: tail =>
    (lastNtt tail).orElse (fun _ => if frame.kind = 1 ∧ frame.label = nttLabel then some frame else none)

theorem lastNtt_absent (suffix : List Frame) (absent : ∀ frame ∈ suffix, ¬Named frame) :
    lastNtt suffix = none := by
  induction suffix with
  | nil => rfl
  | cons head tail ih =>
    rw [lastNtt,ih (fun frame member => absent frame (List.mem_cons_of_mem head member))]
    exact ite_eq_right (absent head List.mem_cons_self)

theorem lastNtt_prefix (before suffix : List Frame) {frame : Frame} (found : lastNtt suffix = some frame) :
    lastNtt (before ++ suffix) = some frame := by
  induction before with
  | nil => exact found
  | cons head tail ih =>
    rw [List.cons_append,lastNtt,ih]
    rfl

theorem lastNtt_member (frames : List Frame) {frame : Frame} (found : lastNtt frames = some frame) :
    frame ∈ frames ∧ Named frame := by
  induction frames with
  | nil => cases found
  | cons head tail ih =>
    rw [lastNtt] at found
    cases later : lastNtt tail with
    | some other =>
      rw [later] at found
      cases Option.some.inj found
      exact ⟨List.mem_cons_of_mem head (ih later).1,(ih later).2⟩
    | none =>
      rw [later] at found
      change (if head.kind = 1 ∧ head.label = nttLabel then some head else none) = some frame at found
      split at found
      · rename_i named
        cases Option.some.inj found
        exact ⟨List.mem_cons_self,named⟩
      · cases found

/-- Decode the fields of the last NTT binding of a framed stream input. -/
def decode (input : Input) : Option NttBindingFields :=
  ((TranscriptFrame.decodeAll input).bind lastNtt).bind (fun frame =>
    NativeExactCodec.read nttBindingCodec frame.message)

/-- Binding fields of the native NTT frame. -/
def fields (shape : NativeGoldNttRelationWire.Shape) (root : NativeGoldSolinas.Word) (contexts : Digest × Digest)
    (co ev : Digest) : NttBindingFields :=
  (NativeBrakedownContext.modulus,shape.polynomialSize,shape.width,shape.numPolynomials,NativeGoldSolinas.raw root,
    contexts.1,contexts.2,co,ev)

/-- The native NTT binding payload is the encoding of its fields. -/
theorem payload_fields (shape : NativeGoldNttRelationWire.Shape) (root : NativeGoldSolinas.Word)
    (contexts : Digest × Digest) (co ev : NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored) :
    NativeGoldNttRelationWire.payload shape root contexts co ev =
      nttBindingCodec.encode (fields shape root contexts co.root ev.root) := by
  unfold NativeGoldNttRelationWire.payload
  rw [NativeGoldNttRelationWire.shape_encode]
  simp only [List.append_assoc]
  rfl

private theorem encodeMany_append (first later : List Frame) :
    TranscriptFrame.encodeMany (first++later) = TranscriptFrame.encodeMany first ++ TranscriptFrame.encodeMany later := by
  induction first with
  | nil => rfl
  | cons frame rest ih => simp only [List.cons_append,TranscriptFrame.encodeMany,ih,List.append_assoc]

/-- An NTT frame appended to a framed parent is the last labelled frame of
every descendant whose later frames avoid the label. -/
theorem latest (parent bound after : Transcript) (framed : Framed parent) (message : Input)
    (appended : bound.input = parent.input ++ TranscriptFrame.encode ⟨1,nttLabel,message⟩)
    (valid : TranscriptFrame.Valid ⟨1,nttLabel,message⟩)
    (avoid : ∀ marker, Named marker → AvoidingExtension marker bound after) :
    (TranscriptFrame.decodeAll after.input).bind lastNtt = some ⟨1,nttLabel,message⟩ := by
  obtain ⟨before,bytes,beforeValid⟩ := framed
  obtain ⟨suffix,suffixValid,afterBytes,_,_⟩ := avoid ⟨1,nttLabel,message⟩ ⟨rfl,rfl⟩
  have absent : ∀ frame ∈ suffix, ¬Named frame := by
    intro frame member named
    obtain ⟨other,otherValid,otherBytes,_,missing⟩ := avoid frame named
    have encoded := List.append_cancel_left (afterBytes.symm.trans otherBytes)
    have same := TranscriptFrame.encodeMany_injective suffix other suffixValid otherValid encoded
    exact missing (same ▸ member)
  have all : after.input = TranscriptFrame.encodeMany (before ++ ⟨1,nttLabel,message⟩ :: suffix) := by
    rw [afterBytes,appended,bytes,encodeMany_append]
    simp only [TranscriptFrame.encodeMany,List.append_assoc]
  have allValid : ∀ frame ∈ before ++ ⟨1,nttLabel,message⟩ :: suffix, TranscriptFrame.Valid frame := by
    intro frame member
    rcases List.mem_append.mp member with old | later
    · exact beforeValid frame old
    · rcases List.mem_cons.mp later with rfl | rest
      · exact valid
      · exact suffixValid frame rest
  have found : lastNtt (⟨1,nttLabel,message⟩ :: suffix) = some ⟨1,nttLabel,message⟩ := by
    rw [lastNtt,lastNtt_absent suffix absent]
    rfl
  rw [all,TranscriptFrame.decodeAll_encodeMany _ allValid,Option.bind_some]
  exact lastNtt_prefix before _ found

/-- The decoder returns the bound fields on such a descendant. -/
theorem decode_complete (parent after : Transcript) (framed : Framed parent) (bound : NttBindingFields)
    (valid : TranscriptFrame.Valid ⟨1,nttLabel,nttBindingCodec.encode bound⟩)
    (avoid : ∀ marker, Named marker →
      AvoidingExtension marker (NativeTranscript.appendBytes parent nttLabel (nttBindingCodec.encode bound)) after) :
    decode after.input = some bound := by
  unfold decode
  rw [latest parent _ after framed (nttBindingCodec.encode bound) rfl valid avoid,Option.bind_some]
  exact NativeExactCodec.read_encode nttBindingCodec bound

theorem decode_nonempty (input : Input) (bound : NttBindingFields) (decoded : decode input = some bound) :
    input ≠ [] := by
  rintro rfl
  unfold decode at decoded
  rw [TranscriptFrame.decodeAll,ite_eq_left rfl] at decoded
  cases decoded

private theorem mentions_member (frames : List Frame) (frame : Frame) (member : frame ∈ frames) (sources : List Source)
    (recognized : NativeRootInputView.frameSources frame = some sources) :
    sources ⊆ NativeRootInputView.mentions frames := by
  induction frames with
  | nil => cases member
  | cons head tail ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact (NativeRootInputView.head_sources frame tail sources recognized).subset
    · intro key inside
      unfold NativeRootInputView.mentions
      exact List.mem_append_right _ (ih later inside)

/-- Both decoded source keys are direct mentions of the input. -/
theorem decode_mentions (input : Input) (bound : NttBindingFields) (decoded : decode input = some bound) :
    nttBindingSources bound ⊆ NativeParentLedger.direct input := by
  unfold decode at decoded
  obtain ⟨frame,selected,parsed⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨frames,all,last⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨member,kind,label⟩ := lastNtt_member frames last
  have message := NativeExactCodec.read_sound nttBindingCodec frame.message bound parsed
  have shaped : frame = ⟨1,nttLabel,nttBindingCodec.encode bound⟩ := by
    obtain ⟨frameKind,frameLabel,frameMessage⟩ := frame
    cases kind
    cases label
    cases message
    rfl
  have recognized := NativeRootInputView.nttBinding_complete bound
  rw [← shaped] at recognized
  simp only [NativeParentLedger.direct,NativeRootInputView.raw,all,Option.map_some,Option.getD_some]
  exact mentions_member frames frame member _ recognized

/-- The decoded fields carry the fixed dimensions. -/
def Shaped (L rv w : ℕ) (bound : NttBindingFields) : Prop :=
  bound.2.1.val = 2^L ∧ bound.2.2.1.val = w ∧ NativeGoldNttRelationWire.log bound.2.2.2.1.val = rv

instance (L rv w : ℕ) (bound : NttBindingFields) : Decidable (Shaped L rv w bound) := by
  unfold Shaped
  infer_instance

/-- The row-miss event of the decoded binding against the tables read from the
owner logs selected from `history`. -/
def member (read : Reader) (L rv w : ℕ) (history : List Observation) (bound : NttBindingFields) :
    (Fin (w*rv) → Goldilocks) → Prop :=
  fun values => RowMiss L rv (goldValue bound.2.2.2.2.1)
    (read false (nttSourcePair bound false)
      (SourceHistoryOwnerLog.selected history (nttSourcePair bound false).1 (nttSourcePair bound false).2) w)
    (read true (nttSourcePair bound true)
      (SourceHistoryOwnerLog.selected history (nttSourcePair bound true).1 (nttSourcePair bound true).2) w)
    (NativeGoldEqualityVectorLaw.points w rv values)

/-- At most one candidate per stream input: the row miss of its last NTT
binding, if that binding has the fixed dimensions. -/
def family (read : Reader) (L rv w : ℕ) : FirstReadVectorKernel.Family (w*rv) :=
  fun history input => match decode input with
    | none => []
    | some bound => if Shaped L rv w bound then [member read L rv w history bound] else []

def rate (rv w : ℕ) : ENNReal := ((rv : ENNReal)/(goldilocksModulus : ℕ))^w

theorem member_bound (read : Reader) (L rv w : ℕ) (history : List Observation) (bound : NttBindingFields) :
    Pr{let values ← $ᵗ (Fin (w*rv) → Goldilocks)}[member read L rv w history bound values] ≤ rate rv w := by
  unfold member
  rw [NativeGoldEqualityVectorLaw.uniform_points w rv (fun points => RowMiss L rv (goldValue bound.2.2.2.2.1)
    (read false (nttSourcePair bound false)
      (SourceHistoryOwnerLog.selected history (nttSourcePair bound false).1 (nttSourcePair bound false).2) w)
    (read true (nttSourcePair bound true)
      (SourceHistoryOwnerLog.selected history (nttSourcePair bound true).1 (nttSourcePair bound true).2) w) points)]
  by_cases related : NTTRowCheck.Relation (transform L (goldValue bound.2.2.2.2.1))
      (sourceRows L rv (read false (nttSourcePair bound false)
        (SourceHistoryOwnerLog.selected history (nttSourcePair bound false).1 (nttSourcePair bound false).2) w))
      (sourceRows L rv (read true (nttSourcePair bound true)
        (SourceHistoryOwnerLog.selected history (nttSourcePair bound true).1 (nttSourcePair bound true).2) w))
  · simp only [RowMiss,related,not_true_eq_false,false_and,prEvent_false]
    exact zero_le
  · have bounded := NTTRowCheck.miss_bound (k := w) _ _ _ related
    rw [NativeFields.goldilocks_card] at bounded
    exact (prEvent_mono _ _ _ (fun _ missed => missed.2)).trans bounded

theorem uniform (read : Reader) (L rv w : ℕ) (history : List Observation) (input : Input) :
    ∀ event ∈ family read L rv w history input,
      Pr{let values ← $ᵗ (Fin (w*rv) → Goldilocks)}[event values] ≤ rate rv w := by
  intro event inside
  unfold family at inside
  cases decoded : decode input with
  | none => rw [decoded] at inside; cases inside
  | some bound =>
    rw [decoded] at inside
    dsimp only at inside
    split at inside
    · cases List.mem_singleton.mp inside
      exact member_bound read L rv w history bound
    · cases inside

theorem size (read : Reader) (L rv w : ℕ) (history : List Observation) (input : Input) :
    (family read L rv w history input).length ≤ input.length := by
  unfold family
  cases decoded : decode input with
  | none => exact Nat.zero_le _
  | some bound =>
    have positive := List.length_pos_of_ne_nil (decode_nonempty input bound decoded)
    dsimp only
    split
    · exact positive
    · exact Nat.zero_le _

/-- All private tapes and all instruction horizons: a row miss of the NTT
binding decoded at a first positive read is charged to expected specified
work at rate `(rv/q)^w`. -/
theorem lifetime_bound (read : Reader) (L rv w : ℕ) (coins : Measure Tape) (code : List Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    (coins.prod law) {execution | ∃ fuel, FirstReadVectorKernel.Event (family read L rv w)
      (privateProgram code publicData execution.1 privateData fuel) execution.2} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData*rate rv w :=
  FirstReadVectorKernel.lifetime_bound (family read L rv w) (rate rv w) (uniform read L rv w) (size read L rv w)
    coins code publicData privateData dummy

/-- Calibrated rate: two polynomial rows (one row variable) and four row points. -/
theorem production_rate : rate 1 4 ≤ 1/(2 : ENNReal)^255 := by
  have finite : ((1 : NNReal)/(goldilocksModulus : ℕ))^4 ≤ 1/(2 : NNReal)^255 := by
    rw [←NNReal.coe_le_coe]
    norm_num [NativeFields.goldilocksModulus]
  have modulus : (goldilocksModulus : NNReal) ≠ 0 := by
    norm_num [NativeFields.goldilocksModulus]
  have power : (2 : NNReal)^255 ≠ 0 := pow_ne_zero _ (by norm_num)
  unfold rate
  simpa only [ENNReal.coe_pow,ENNReal.coe_div modulus,ENNReal.coe_div power,
    ENNReal.coe_ofNat,ENNReal.coe_natCast,ENNReal.coe_one,Nat.cast_one] using (ENNReal.coe_le_coe.mpr finite)

end
end FormalProof4FHE.HasteBoots.NativeGoldNttRowKernel
