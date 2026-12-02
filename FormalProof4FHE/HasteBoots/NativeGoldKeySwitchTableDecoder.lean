module
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBindingTail
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchTables
import all Init.Data.String.Defs
@[expose] public section

/-! A decoder for the two public extraction tables from the bytes of a framed
transcript input. It parses the frames, takes the last kind-one frame with the
outer key-switch binding label, reads the switching key, the claimed
accumulator and the requested output from its payload, and rebuilds the raw
words of the mask and target tables.

Claimed: the decoder returns the word lists of `NativeGoldKeySwitchTables.extraction`
on every framed descendant of the binding frame that appends no further frame
with that label. Not claimed: any statement about inputs of another form, the
table dimension check, or a refinement of the Rust deserializer. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldKeySwitchTableDecoder
open NativeGoldKeySwitchBindingTail (label Named)
open NativeFieldRepresentation (GoldWord)
open NativeUsizeMessage (Usize)
open NativeRootMessage (Digest)
open NativePrefixCodec (Vector)
open NativeTranscript (Transcript)
open NativeTranscriptFraming (Framed AvoidingExtension)
open TranscriptFrame (Frame)
open InputIndexedOracle (Input)
noncomputable section

/-- The last kind-one frame carrying the binding label. -/
def lastBinding : List Frame → Option Frame
  | [] => none
  | frame :: tail =>
    (lastBinding tail).orElse (fun _ => if frame.kind = 1 ∧ frame.label = label then some frame else none)

theorem lastBinding_absent (suffix : List Frame) (absent : ∀ frame ∈ suffix, ¬(frame.kind = 1 ∧ frame.label = label)) :
    lastBinding suffix = none := by
  induction suffix with
  | nil => rfl
  | cons head tail ih =>
    rw [lastBinding,ih (fun frame member => absent frame (List.mem_cons_of_mem head member))]
    exact ite_eq_right (absent head List.mem_cons_self)

theorem lastBinding_prefix (before suffix : List Frame) {frame : Frame} (found : lastBinding suffix = some frame) :
    lastBinding (before ++ suffix) = some frame := by
  induction before with
  | nil => exact found
  | cons head tail ih =>
    rw [List.cons_append,lastBinding,ih]
    rfl

/-- Raw words of the mask and target tables of the final extraction. -/
def rawTables (size : Usize) (lwe : ℕ) (accumulator outputA : List GoldWord) (outputB : GoldWord) :
    Option (List GoldWord × List GoldWord) :=
  if accumulator.length = 2*size.val ∧ outputA.length = lwe then
    (outputA[0]?).bind (fun first =>
      (accumulator[size.val]?).bind (fun body =>
        (NativeGoldPbsPublicInputs.lut size 1).bind (fun lut =>
          (lut[0]?).bind (fun bias =>
            (((List.range (lwe-1)).map (fun i => i+1)).foldlM (fun (pair : List GoldWord × List GoldWord) i =>
              (outputA[i]?).map (fun value =>
                (pair.1.set (size.val-i) 1,pair.2.set (size.val-i) (NativeGoldArithmetic.neg value))))
              ((List.replicate (2*size.val) (0 : GoldWord)).set 0 1,(List.replicate (2*size.val) (0 : GoldWord)).set 0 first)).bind
              (fun pair => some (pair.1.set size.val 1,
                pair.2.set size.val (NativeGoldArithmetic.sub (NativeGoldArithmetic.sub outputB body) bias)))))))
  else none

theorem rawTables_complete (input : NativeGoldKeySwitchWire.Input)
    (tables : NativeGoldPackedFold.Table × NativeGoldPackedFold.Table)
    (computed : NativeGoldKeySwitchTables.extraction input = some tables) :
    rawTables input.key.config.n input.key.config.lwe.val input.accumulator.val input.outputA.val input.outputB =
      some (tables.1.values,tables.2.values) := by
  unfold NativeGoldKeySwitchTables.extraction at computed
  unfold rawTables
  dsimp only at computed ⊢
  split at computed
  · rename_i dimensions
    rw [ite_eq_left dimensions]
    obtain ⟨first,firstAt,computed⟩ := Option.bind_eq_some_iff.mp computed
    obtain ⟨body,bodyAt,computed⟩ := Option.bind_eq_some_iff.mp computed
    obtain ⟨lut,lutAt,computed⟩ := Option.bind_eq_some_iff.mp computed
    obtain ⟨bias,biasAt,computed⟩ := Option.bind_eq_some_iff.mp computed
    obtain ⟨⟨maskWords,targetWords⟩,pairAt,computed⟩ := Option.bind_eq_some_iff.mp computed
    dsimp only at computed
    obtain ⟨mask,maskAt,computed⟩ := Option.bind_eq_some_iff.mp computed
    obtain ⟨target,targetAt,same⟩ := Option.map_eq_some_iff.mp computed
    have maskValues := (NativeGoldKeySwitchTables.checked_spec _ _ _ _ maskAt).2.2.1
    have targetValues := (NativeGoldKeySwitchTables.checked_spec _ _ _ _ targetAt).2.2.1
    rw [firstAt,Option.bind_some,bodyAt,Option.bind_some,lutAt,Option.bind_some,biasAt,Option.bind_some,pairAt,
      Option.bind_some,← same]
    exact congrArg some (Prod.ext maskValues.symm targetValues.symm)
  · cases computed

/-- Read the tables from the payload of the outer key-switch binding. -/
def readPayload (message : Input) : Option (List GoldWord × List GoldWord) :=
  (NativeGoldPbsSetupWire.keyCodec.read message).bind (fun key =>
    (NativePrefixCodec.usize.read key.2).bind (fun backend =>
      ((NativePrefixCodec.vector NativeByteCodec.digest).read backend.2).bind (fun contexts =>
        (NativeLookupRequestWire.rowCodec.read contexts.2).bind (fun accumulator =>
          (NativeLookupRequestWire.rowCodec.read accumulator.2).bind (fun outputA =>
            (NativePrefixCodec.usize.read outputA.2).bind (fun outputB =>
              rawTables key.1.config.n key.1.config.lwe.val accumulator.1.val outputA.1.val outputB.1))))))

theorem readPayload_payload (input : NativeGoldKeySwitchWire.Input) (contexts : Vector Digest) :
    readPayload (NativeGoldKeySwitchBinding.payload input contexts) =
      rawTables input.key.config.n input.key.config.lwe.val input.accumulator.val input.outputA.val input.outputB := by
  unfold readPayload NativeGoldKeySwitchBinding.payload
  rw [show NativeUsizeMessage.encode 3 = NativePrefixCodec.usize.encode 3 from rfl,
    show NativeFieldWire.gold input.outputB = NativePrefixCodec.usize.encode input.outputB from rfl]
  simp only [NativePrefixCodec.Codec.read_encode,Option.bind_some]

/-- Decode the two public extraction tables from a framed stream input. -/
def decodeTables (input : Input) : Option (List GoldWord × List GoldWord) :=
  ((TranscriptFrame.decodeAll input).bind lastBinding).bind (fun frame => readPayload frame.message)

private theorem encodeMany_append (first later : List Frame) :
    TranscriptFrame.encodeMany (first++later) = TranscriptFrame.encodeMany first ++ TranscriptFrame.encodeMany later := by
  induction first with
  | nil => rfl
  | cons frame rest ih => simp only [List.cons_append,TranscriptFrame.encodeMany,ih,List.append_assoc]

/-- A binding frame appended to a framed parent is the last labelled frame of
every descendant whose later frames avoid the label. -/
theorem latest (parent after : Transcript) (framed : Framed parent) (message : Input)
    (valid : TranscriptFrame.Valid ⟨1,label,message⟩)
    (avoid : ∀ marker, Named marker → AvoidingExtension marker (NativeTranscript.absorb parent 1 label message) after) :
    (TranscriptFrame.decodeAll after.input).bind lastBinding = some ⟨1,label,message⟩ := by
  obtain ⟨before,bytes,beforeValid⟩ := framed
  obtain ⟨suffix,suffixValid,afterBytes,_,_⟩ := avoid ⟨1,label,message⟩ ⟨rfl,rfl⟩
  have absent : ∀ frame ∈ suffix, ¬(frame.kind = 1 ∧ frame.label = label) := by
    intro frame member named
    obtain ⟨other,otherValid,otherBytes,_,missing⟩ := avoid frame named
    have encoded := List.append_cancel_left (afterBytes.symm.trans otherBytes)
    have same := TranscriptFrame.encodeMany_injective suffix other suffixValid otherValid encoded
    exact missing (same ▸ member)
  have all : after.input = TranscriptFrame.encodeMany (before ++ ⟨1,label,message⟩ :: suffix) := by
    rw [afterBytes]
    change (parent.input ++ TranscriptFrame.encode ⟨1,label,message⟩) ++ TranscriptFrame.encodeMany suffix = _
    rw [bytes,encodeMany_append]
    simp only [TranscriptFrame.encodeMany,List.append_assoc]
  have allValid : ∀ frame ∈ before ++ ⟨1,label,message⟩ :: suffix, TranscriptFrame.Valid frame := by
    intro frame member
    rcases List.mem_append.mp member with old | later
    · exact beforeValid frame old
    · rcases List.mem_cons.mp later with rfl | rest
      · exact valid
      · exact suffixValid frame rest
  have found : lastBinding (⟨1,label,message⟩ :: suffix) = some ⟨1,label,message⟩ := by
    rw [lastBinding,lastBinding_absent suffix absent]
    rfl
  rw [all,TranscriptFrame.decodeAll_encodeMany _ allValid,Option.bind_some]
  exact lastBinding_prefix before _ found

/-- The decoder returns the raw extraction tables on such a descendant. -/
theorem decodeTables_complete (parent after : Transcript) (framed : Framed parent)
    (input : NativeGoldKeySwitchWire.Input) (contexts : Vector Digest)
    (valid : TranscriptFrame.Valid ⟨1,label,NativeGoldKeySwitchBinding.payload input contexts⟩)
    (avoid : ∀ marker, Named marker →
      AvoidingExtension marker (NativeGoldKeySwitchBinding.append parent input contexts) after)
    (tables : NativeGoldPackedFold.Table × NativeGoldPackedFold.Table)
    (computed : NativeGoldKeySwitchTables.extraction input = some tables) :
    decodeTables after.input = some (tables.1.values,tables.2.values) := by
  unfold decodeTables
  rw [latest parent after framed _ valid avoid,Option.bind_some,readPayload_payload]
  exact rawTables_complete input tables computed

end
end FormalProof4FHE.HasteBoots.NativeGoldKeySwitchTableDecoder
