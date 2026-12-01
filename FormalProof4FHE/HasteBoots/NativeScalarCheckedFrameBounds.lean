module
public import FormalProof4FHE.HasteBoots.CheckedScalarStatementSize
@[expose] public section

/-! Original statement metadata and native proof-shape checks bound scalar
frames. No serialized-proof allocation or round-domain certificate is an
input. Invalid initial preflights leave the original transcript unchanged. -/
namespace FormalProof4FHE.HasteBoots.NativeScalarCheckedFrameBounds
open NativeScalarBatchWire (Info Message Statement RoundPacket)
open NativeScalarBatchPreflight (Instance Proof FitsInfo)
open NativeUsizeMessage (Usize)
open NativeTranscript (Transcript)
open NativeScalarTranscriptExtension (Preserves)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

def Small (statement : Statement) : Prop :=
  statement.infos.val.length ≤ 2^21 ∧ ∀ info ∈ statement.infos.val,
    info.maxMultiplicands.val ≤ 4 ∧ info.numVariables.val < 64

theorem statement_size (statement : Statement) (small : Small statement)
    (counts : statement.infos.val.length = statement.claims.val.length) :
    (NativeScalarBatchWire.statementCodec.encode statement).length ≤ 18+30*2^21 := by
  have infos := CheckedPcsMetadataSize.flatMap_length_le NativeScalarBatchWire.infoCodec.encode statement.infos.val 2 (by
    intro info member
    exact (CheckedScalarStatementSize.info_length info (small.2 info member).1 (small.2 info member).2).le)
  have claims := CheckedPcsMetadataSize.flatMap_length_le NativeFieldWire.goldExtension statement.claims.val 28
    (fun value _ => CheckedScalarStatementSize.gold_length value)
  have first := NativeUsizeMessage.encode_length (⟨statement.infos.val.length,statement.infos.property⟩ : Usize)
  have second := NativeUsizeMessage.encode_length (⟨statement.claims.val.length,statement.claims.property⟩ : Usize)
  rw [NativeScalarBatchWire.statement_encode]
  simp only [List.length_append]
  change (NativePrefixCodec.usize.encode ⟨statement.infos.val.length,statement.infos.property⟩).length ≤ 9 at first
  change (NativePrefixCodec.usize.encode ⟨statement.claims.val.length,statement.claims.property⟩).length ≤ 9 at second
  rw [← counts] at claims
  have count := small.1
  omega

private theorem collected_shapes (infos : List Info) (instances : List Instance) (round : ℕ) (messages : List Message)
    (shapes : List.Forall₂ FitsInfo infos instances)
    (computed : NativeScalarBatchRoundPacket.collect round instances = some messages) :
    List.Forall₂ (fun info message => message.evaluations.val.length = info.maxMultiplicands.val+1) infos messages := by
  induction shapes generalizing messages with
  | nil => cases Option.some.inj computed; exact .nil
  | @cons info certificate infos instances fits tail ih =>
      obtain ⟨message,access,rest⟩ := Option.bind_eq_some_iff.mp computed
      obtain ⟨remaining,collected,same⟩ := Option.map_eq_some_iff.mp rest
      cases same
      exact .cons (fits.2.2 message (List.mem_of_getElem? access)) (ih remaining collected)

private theorem message_size (message : Message) (width : message.evaluations.val.length ≤ 5) :
    (NativeScalarBatchWire.messageCodec.encode message).length ≤ 149 := by
  have body := CheckedPcsMetadataSize.flatMap_length_le NativeFieldWire.goldExtension message.evaluations.val 28
    (fun value _ => CheckedScalarStatementSize.gold_length value)
  have header := NativeUsizeMessage.encode_length (⟨message.evaluations.val.length,message.evaluations.property⟩ : Usize)
  rw [NativeScalarBatchWire.message_encode,List.length_append]
  change (NativePrefixCodec.usize.encode ⟨message.evaluations.val.length,message.evaluations.property⟩).length ≤ 9 at header
  omega

private theorem paired_widths {infos : List Info} {messages : List Message}
    (related : List.Forall₂ (fun info message => message.evaluations.val.length = info.maxMultiplicands.val+1) infos messages)
    (degrees : ∀ info ∈ infos, info.maxMultiplicands.val ≤ 4) :
    ∀ message ∈ messages, message.evaluations.val.length ≤ 5 := by
  induction related with
  | nil => simp
  | @cons info message infos messages width tail ih =>
      intro value member
      rcases List.mem_cons.mp member with same | later
      · subst value
        have degree := degrees info List.mem_cons_self
        omega
      · exact ih (fun info member => degrees info (List.mem_cons_of_mem _ member)) value later

theorem packet_size (statement : Statement) (proof : Proof) (round : Usize) (packet : RoundPacket)
    (small : Small statement) (checked : NativeScalarBatchPreflight.proofShape statement proof = true)
    (computed : NativeScalarBatchRoundPacket.packet round proof = some packet) :
    (NativeScalarBatchWire.roundCodec.encode packet).length ≤ 18+149*2^21 := by
  obtain ⟨messages,collected,rest⟩ := Option.bind_eq_some_iff.mp computed
  split at rest
  · cases Option.some.inj rest
    have shapes := collected_shapes statement.infos.val proof.val round.val messages
      ((NativeScalarBatchPreflight.proofShape_iff statement proof).mp checked) collected
    have count : messages.length ≤ 2^21 := shapes.length_eq.symm.le.trans small.1
    have widths := paired_widths shapes (fun info member => (small.2 info member).1)
    have body := CheckedPcsMetadataSize.flatMap_length_le NativeScalarBatchWire.messageCodec.encode messages 149
      (fun message member => message_size message (widths message member))
    have index := NativeUsizeMessage.encode_length round
    have header := NativeUsizeMessage.encode_length (⟨messages.length,‹messages.length < 2^64›⟩ : Usize)
    rw [NativeScalarBatchWire.round_encode]
    simp only [List.length_append]
    change (NativePrefixCodec.usize.encode ⟨messages.length,‹messages.length < 2^64›⟩).length ≤ 9 at header
    omega
  · cases rest

theorem round_domain (statement : Statement) (proof : Proof) (small : Small statement)
    (checked : NativeScalarBatchPreflight.proofShape statement proof = true) :
    NativeScalarTranscriptExtension.RoundDomain proof := by
  intro round packet computed
  exact lt_of_le_of_lt (packet_size statement proof round packet small checked computed)
    (by decide +kernel : 18+149*2^21 < TranscriptFrame.lengthLimit)

theorem verify (state : Transcript) (statement : Statement) (proof : Proof) (fuel : ℕ) (world : World)
    (small : Small statement) :
    Preserves state (run (NativeScalarBatchVerifier.verifyPrefix fuel state statement proof) world).run.1 := by
  cases checked : NativeScalarBatchPreflight.beginVerify state statement proof with
  | error reason =>
      rw [NativeScalarBatchVerifier.verifyPrefix,NativeScalarBatchVerifier.run_steps]
      have failed := NativeScalarBatchVerifier.initial_failure state statement proof reason checked
      rw [NativeScalarBatchVerifier.execute_terminal statement proof fuel _ world (.inr ⟨.reject reason,by rw [failed]⟩),failed]
      exact ⟨NativeTranscriptExtension.Extends.refl _,True.intro,by simp⟩
  | ok bound =>
      have accepted := (NativeScalarBatchPreflight.beginVerify_ok_iff state bound statement proof).mp checked
      obtain ⟨_,_,counts,_⟩ := NativeScalarBatchPreflight.dimensions_success statement accepted.2.1
      exact NativeScalarTranscriptExtension.verify state statement proof fuel world
        (lt_of_le_of_lt (statement_size statement small counts) (by decide +kernel : 18+30*2^21 < TranscriptFrame.lengthLimit))
        (round_domain statement proof small accepted.1)

end
end FormalProof4FHE.HasteBoots.NativeScalarCheckedFrameBounds
