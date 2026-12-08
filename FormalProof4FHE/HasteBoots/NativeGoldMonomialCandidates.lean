module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsMonomialPublicSource
import all Init.Data.String.Defs
@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeGoldMonomialCandidates
open InputIndexedOracle (Input)
open TranscriptFrame (Frame)
open NativeUsizeMessage (Usize)
open NativePrefixCodec (Codec Vector vector product usize)
open NativeRootMessage (Digest)
open NativeCanonicalLookupWire (Source)
open NativeGoldRelationCandidates (Member Candidates)
open NativeGoldMonomialWire (planBytes)
open ConstructedGoldPbsMonomialPublicSource (shape)
open NativeTranscript (utf8)
noncomputable section

abbrev Fields := Usize × Vector Usize × Usize × Usize × Digest × Vector Source
def codec : Codec Fields := product usize (product (vector usize) (product usize (product usize
  (product NativeByteCodec.digest (vector (product NativeByteCodec.digest NativeByteCodec.digest))))))

def bindingLabel := utf8 "packed canonical backend expected monomial product v1"
def rootsLabel := utf8 "public canonical monomial NTT roots"

def decoded (bundle : ClassicalGoldRoleBundle.Bundle) (dummy : Digest) (history : List NativeTranscript.Observation)
    (fields : Fields) (roots : Vector Digest) : Option Member :=
  let (n,rot,padded,root,context,_) := fields
  let plan : NativeGoldPbsPublicInputs.Plan := ⟨n,rot.val,padded⟩
  if h : ∀ r ∈ plan.rotations, r.val < 2048 then
    let publicTable := NativeGoldMonomialPublicFold.word plan h (NativeFieldRepresentation.goldValue root)
    let tableAt := fun i => ConstructedGoldPbsBlindSplit.table bundle dummy history (context,roots.val.getD i dummy) 4
    some ⟨shape,![tableAt 0,publicTable,tableAt 1]⟩
  else none

def decodePair (bundle : ClassicalGoldRoleBundle.Bundle) (dummy : Digest) (history : List NativeTranscript.Observation)
    (frames : Frame × Frame) : Option Member :=
  if frames.1.kind ≠ 1 ∨ frames.1.label ≠ bindingLabel ∨ frames.2.kind ≠ 1 ∨ frames.2.label ≠ rootsLabel then none else
    match NativeExactCodec.read codec frames.1.message, NativeExactCodec.read (vector NativeByteCodec.digest) frames.2.message with
    | some fields, some roots => decoded bundle dummy history fields roots
    | _, _ => none

private theorem decode_encoded (bundle : ClassicalGoldRoleBundle.Bundle) (dummy : Digest) (history : List NativeTranscript.Observation)
    (fields : Fields) (roots : Vector Digest) :
    decodePair bundle dummy history (⟨1,bindingLabel,codec.encode fields⟩,⟨1,rootsLabel,(vector NativeByteCodec.digest).encode roots⟩) =
      decoded bundle dummy history fields roots := by
  simp only [decodePair,ne_eq,not_true_eq_false,or_self,ite_false,NativeExactCodec.read_encode]

def candidates (bundle : ClassicalGoldRoleBundle.Bundle) (dummy : Digest) : Candidates := fun history input =>
  match TranscriptFrame.decodeAll input with
  | none => []
  | some frames => (frames.zip frames.tail).filterMap (decodePair bundle dummy history)

theorem size (bundle : ClassicalGoldRoleBundle.Bundle) (dummy : Digest) (history : List NativeTranscript.Observation) (input : Input) :
    (candidates bundle dummy history input).length ≤ input.length := by
  unfold candidates
  cases parsed : TranscriptFrame.decodeAll input with
  | none => exact Nat.zero_le _
  | some frames =>
    apply le_trans (List.length_filterMap_le _ _)
    rw [List.length_zip,(TranscriptFrame.decodeAll_sound _ _ parsed).2]
    exact (Nat.min_le_left _ _).trans (NativeRootMentionSize.frames_size frames)

private theorem adjacent {A : Type} (priorFrames suffix : List A) (a b : A) :
    (a,b) ∈ (priorFrames ++ a :: b :: suffix).zip (priorFrames ++ a :: b :: suffix).tail := by
  induction priorFrames with
  | nil => exact List.mem_cons_self
  | cons first rest ih =>
    cases rest with
    | nil => exact List.mem_cons_of_mem _ ih
    | cons second rest => exact List.mem_cons_of_mem _ ih

private theorem decoded_plan (bundle : ClassicalGoldRoleBundle.Bundle) (dummy : Digest) (history : List NativeTranscript.Observation)
    (plan : NativeGoldPbsPublicInputs.Plan) (bounded : ∀ r ∈ plan.rotations, r.val < 2048)
    (fits : plan.rotations.length < 2^64) (root : NativeGoldSolinas.Word) (context : Digest) (keys : Vector Source) (roots : Vector Digest) :
    decoded bundle dummy history (plan.n,⟨plan.rotations,fits⟩,plan.paddedRounds,NativeGoldSolinas.raw root,context,keys) roots =
    some ⟨shape,![ConstructedGoldPbsBlindSplit.table bundle dummy history (context,roots.val.getD 0 dummy) 4,
      NativeGoldMonomialPublicFold.word plan bounded (NativeGoldSolinas.value root),
      ConstructedGoldPbsBlindSplit.table bundle dummy history (context,roots.val.getD 1 dummy) 4]⟩ := by
  cases plan
  unfold decoded
  dsimp only
  exact dite_eq_left bounded

theorem member (bundle : ClassicalGoldRoleBundle.Bundle) (dummy : Digest) (history : List NativeTranscript.Observation)
    (plan : NativeGoldPbsPublicInputs.Plan) (bounded : ∀ r ∈ plan.rotations, r.val < 2048)
    (bytes : Input) (encoded : planBytes plan = some bytes) (root : NativeGoldSolinas.Word)
    (context : Digest) (keys : Vector Source) (roots : Vector Digest) (input : Input) (priorFrames suffix : List Frame)
    (parsed : TranscriptFrame.decodeAll input = some (priorFrames ++
      ⟨1,bindingLabel,bytes ++ (NativeFieldWire.gold (NativeGoldSolinas.raw root) ++
        (List.ofFn context ++ (vector (product NativeByteCodec.digest NativeByteCodec.digest)).encode keys))⟩ ::
      ⟨1,rootsLabel,(vector NativeByteCodec.digest).encode roots⟩ :: suffix)) :
    let tableAt := fun i => ConstructedGoldPbsBlindSplit.table bundle dummy history (context,roots.val.getD i dummy) 4
    (⟨shape,![tableAt 0,NativeGoldMonomialPublicFold.word plan bounded (NativeGoldSolinas.value root),tableAt 1]⟩ : Member) ∈
      candidates bundle dummy history input := by
  intro tableAt
  unfold candidates
  rw [parsed]
  apply List.mem_filterMap.mpr
  refine ⟨_,adjacent priorFrames suffix _ _,?_⟩
  unfold planBytes at encoded
  split at encoded
  · rename_i fits
    cases Option.some.inj encoded
    let fields : Fields := (plan.n,⟨plan.rotations,fits⟩,plan.paddedRounds,NativeGoldSolinas.raw root,context,keys)
    have serial : (NativeUsizeMessage.encode plan.n ++ ((vector usize).encode ⟨plan.rotations,fits⟩ ++ NativeUsizeMessage.encode plan.paddedRounds)) ++
        (NativeFieldWire.gold (NativeGoldSolinas.raw root) ++ (List.ofFn context ++ (vector (product NativeByteCodec.digest NativeByteCodec.digest)).encode keys)) =
        codec.encode fields := by simp only [codec,fields,product,List.append_assoc]; rfl
    simp only [serial,decode_encoded]
    exact decoded_plan bundle dummy history plan bounded fits root context keys roots
  · cases encoded

/-- Both messages are recoverable from every framed extension of the actual
preparation transcript, including descendants with additional bindings. -/
theorem prepared_member (bundle : ClassicalGoldRoleBundle.Bundle) (dummy : Digest) (history : List NativeTranscript.Observation)
    (ctx : NativeGoldMonomialPreparation.Context) (world : InputIndexedOracle.World) (start : NativeGoldMonomialPreparation.Start)
    (prepared : (OracleProgram.run (NativeGoldMonomialPreparation.program ctx) world).run.1 = .prepared start)
    (bounded : ∀ r ∈ ctx.plan.rotations, r.val < 2048) (size : ctx.plan.rotations.length ≤ 2^21)
    (framed : NativeTranscriptFraming.Framed ctx.parent) (after : NativeTranscript.Transcript)
    (extended : NativeTranscriptExtension.Extends start.parent after) :
    let tableAt := fun i => ConstructedGoldPbsBlindSplit.table bundle dummy history
      (start.bound.evaluationContext,ctx.proof.evaluations.val.getD i dummy) 4
    (⟨shape,![tableAt 0,NativeGoldMonomialPublicFold.word ctx.plan bounded (NativeGoldSolinas.value start.bound.root),tableAt 1]⟩ : Member) ∈
      candidates bundle dummy history after.input := by
  intro tableAt
  have prep := NativeGoldMonomialPreparation.program_origin ctx world start prepared
  have orig := NativeGoldMonomialWire.binding_origin _ _ _ _ _ world start.bound prep.1
  obtain ⟨priorFrames,prefixAt,prefixValid⟩ := framed
  obtain ⟨suffix,suffixValid,afterAt,_⟩ := extended
  let binding : Frame := ⟨1,bindingLabel,start.bound.plan ++ (NativeFieldWire.gold (NativeGoldSolinas.raw start.bound.root) ++
    (List.ofFn start.bound.evaluationContext ++ (vector (product NativeByteCodec.digest NativeByteCodec.digest)).encode start.bound.keys))⟩
  let roots : Frame := ⟨1,rootsLabel,(vector NativeByteCodec.digest).encode ctx.proof.evaluations⟩
  have bindingAt : start.bound.parent.input = ctx.parent.input ++ TranscriptFrame.encode binding :=
    congrArg NativeTranscript.Transcript.input orig.2.2.2.2.2.2
  have rootsAt : start.parent.input = start.bound.parent.input ++ TranscriptFrame.encode roots :=
    congrArg NativeTranscript.Transcript.input prep.2.2.2.2
  have encoded := orig.2.2.2.2.2.1
  have valid := orig.2.1
  simp only [NativeGoldMonomialWire.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,and_assoc] at valid
  have count := NativeSharedLookupParent.contexts_length NativeGoldBlockCode.description.row ctx.coefficients.val world start.bound.keys.val orig.2.2.2.1
  have keySize := NativeGoldLinearFrameSize.keys_length start.bound.keys
  have planSize := NativeGoldMonomialTranscriptExtension.plan_bytes_length ctx.plan start.bound.plan encoded
  have rootSize := NativeUsizeMessage.encode_length (NativeGoldSolinas.raw start.bound.root)
  have bv : TranscriptFrame.Valid binding := by
    refine ⟨by change bindingLabel.length < TranscriptFrame.lengthLimit; decide +kernel,?_⟩
    apply lt_of_le_of_lt _ (by decide +kernel : 365+9*2^21 < TranscriptFrame.lengthLimit)
    simp only [binding,List.length_append,List.length_ofFn,NativeFieldWire.gold]
    omega
  have rootCount := (NativeGoldMonomialWire.counts_spec _ _ prep.2.1).1
  have rootLen := NativeGoldSetupFrameSize.roots_length ctx.proof.evaluations
  have rv : TranscriptFrame.Valid roots := by
    refine ⟨by change rootsLabel.length < TranscriptFrame.lengthLimit; decide +kernel,?_⟩
    change (NativeGoldPbsSetupWire.rootsCodec.encode ctx.proof.evaluations).length < _
    exact lt_of_le_of_lt (show _ ≤ 137 by omega) (by decide +kernel : 137 < TranscriptFrame.lengthLimit)
  apply member bundle dummy history ctx.plan bounded _ encoded _ _ _ _ after.input priorFrames suffix
  change TranscriptFrame.decodeAll after.input = some (priorFrames ++ binding :: roots :: suffix)
  have bytes : after.input = TranscriptFrame.encodeMany (priorFrames ++ binding :: roots :: suffix) := by
    rw [afterAt,rootsAt,bindingAt,prefixAt,NativeGoldNttCompressionLayout.encodeMany_append]
    simp only [TranscriptFrame.encodeMany,List.append_assoc]
  rw [bytes]
  apply TranscriptFrame.decodeAll_encodeMany
  intro f hf
  rcases List.mem_append.mp hf with left | right
  · exact prefixValid _ left
  · rcases List.mem_cons.mp right with rfl | right
    · exact bv
    · rcases List.mem_cons.mp right with rfl | right
      · exact rv
      · exact suffixValid _ right

end
end FormalProof4FHE.HasteBoots.NativeGoldMonomialCandidates
