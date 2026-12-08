module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalPacketCodec
public import FormalProof4FHE.HasteBoots.NativeGoldSetupFrameSize
import all Init.Data.String.Defs
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalPacketCodec
open NativeGoldPbsSetupWire (Statement Sources statementCodec sourceCodec rootsCodec wordsCodec)
open ConstructedGoldPbsExternalSetup (Packet)
open NativeFieldRepresentation (GoldWord)

private theorem word_nonempty (word : GoldWord) : 1 ≤ (NativePrefixCodec.usize.encode word).length := by
  change 1 ≤ (NativeUsizeMessage.encode word).length
  unfold NativeUsizeMessage.encode
  split
  · exact Nat.le_refl 1
  · split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · split <;> exact Nat.succ_le_succ (Nat.zero_le _)

private theorem words_length (words : List GoldWord) : words.length ≤ (words.flatMap NativePrefixCodec.usize.encode).length := by
  induction words with
  | nil => exact Nat.le_refl _
  | cons head tail ih =>
    simp only [List.length_cons,List.flatMap_cons,List.length_append]
    have positive := word_nonempty head
    omega

private theorem ciphertext_length (words : NativePrefixCodec.Vector GoldWord) (size : words.val.length = 728) :
    731 ≤ (wordsCodec.encode words).length := by
  have hdr : (⟨words.val.length,words.property⟩ : NativeUsizeMessage.Usize) = 728 := Fin.ext size
  change 731 ≤ (NativeUsizeMessage.encode ⟨words.val.length,words.property⟩ ++ _).length
  rw [List.length_append,hdr]
  have prefixBytes : (NativeUsizeMessage.encode 728).length = 3 := by decide +kernel
  rw [prefixBytes]
  have count := words_length words.val
  omega

theorem public_statement_size (s : Statement) (left : s.leftA.val.length = 728)
    (right : s.rightA.val.length = 728) (output : s.outputA.val.length = 728) :
    2196 ≤ (statementCodec.encode s).length := by
  change 2196 ≤ (wordsCodec.encode s.leftA ++ (NativePrefixCodec.usize.encode s.leftB ++
    (wordsCodec.encode s.rightA ++ (NativePrefixCodec.usize.encode s.rightB ++
    (wordsCodec.encode s.outputA ++ NativePrefixCodec.usize.encode s.outputB))))).length
  simp only [List.length_append]
  have a := ciphertext_length _ left
  have b := ciphertext_length _ right
  have c := ciphertext_length _ output
  have d := word_nonempty s.leftB
  have e := word_nonempty s.rightB
  have f := word_nonempty s.outputB
  omega

/-- The complete proof always carries both a SHA-512 profile identifier and
a SHA-512 input commitment, including when its vectors are all empty. -/
theorem proof_size_with_sources (p : Proof) :
    128 + (sourceCodec.encode p.1.payload.sources).length ≤ (proofCodec.encode p).length := by
  have header : 64 + (sourceCodec.encode p.1.payload.sources).length ≤ (headerCodec.encode p.1).length := by
    change _ ≤ (List.ofFn p.1.profileId ++ (_ ++ (sourceCodec.encode p.1.payload.sources ++ _))).length
    simp only [List.length_append,List.length_ofFn]
    omega
  have switching : 64 ≤ (switchingCodec.encode p.2.2.2).length := by
    change 64 ≤ (_ ++ (_ ++ (List.ofFn p.2.2.2.input ++ _))).length
    simp only [List.length_append,List.length_ofFn]
    omega
  change _ ≤ (headerCodec.encode p.1 ++ (_ ++ (_ ++ switchingCodec.encode p.2.2.2))).length
  simp only [List.length_append]
  omega

theorem proof_size (p : Proof) : 128 ≤ (proofCodec.encode p).length :=
  (Nat.le_add_right _ _).trans (proof_size_with_sources p)

theorem roots_encode_length (roots : NativePrefixCodec.Vector NativeRootMessage.Digest) :
    (rootsCodec.encode roots).length = (NativeUsizeMessage.encode ⟨roots.val.length,roots.property⟩).length + 64*roots.val.length := by
  have body (xs : List NativeRootMessage.Digest) :
      (xs.flatMap NativeByteCodec.digest.encode).length = 64*xs.length := by
    induction xs with
    | nil => rfl
    | cons head tail ih =>
      change (List.ofFn head ++ tail.flatMap NativeByteCodec.digest.encode).length = _
      simp only [List.length_append,List.length_ofFn,List.length_cons,ih,Nat.mul_add,Nat.mul_one,Nat.add_comm]
  change (NativeUsizeMessage.encode ⟨roots.val.length,roots.property⟩ ++ roots.val.flatMap NativeByteCodec.digest.encode).length = _
  rw [List.length_append,body]

private theorem roots_size (roots : NativePrefixCodec.Vector NativeRootMessage.Digest) :
    1 + 64*roots.val.length ≤ (rootsCodec.encode roots).length := by
  rw [roots_encode_length]
  exact Nat.add_le_add_right (word_nonempty _) _

theorem checked_sources_size (s : Sources) (co : s.coefficients.val.length = 17)
    (ev : s.evaluations.val.length = 17) (inputs : s.inputs.val.length = 2) (acc : s.accumulators.val.length = 4)
    (finalAcc : s.finalAccumulator.val.length = 2048) : 4615 ≤ (sourceCodec.encode s).length := by
  have a := roots_size s.coefficients
  have b := roots_size s.evaluations
  have c := roots_size s.inputs
  have d := roots_size s.accumulators
  rw [co] at a
  rw [ev] at b
  rw [inputs] at c
  rw [acc] at d
  have words := words_length s.finalAccumulator.val
  rw [finalAcc] at words
  have header : (⟨s.finalAccumulator.val.length,s.finalAccumulator.property⟩ : NativeUsizeMessage.Usize) = 2048 := Fin.ext finalAcc
  have e : 2051 ≤ (wordsCodec.encode s.finalAccumulator).length := by
    change 2051 ≤ (NativeUsizeMessage.encode ⟨s.finalAccumulator.val.length,s.finalAccumulator.property⟩ ++ _).length
    rw [List.length_append,header]
    have prefixBytes : (NativeUsizeMessage.encode 2048).length = 3 := by decide +kernel
    rw [prefixBytes]
    omega
  change 4615 ≤ (rootsCodec.encode s.coefficients ++ (rootsCodec.encode s.evaluations ++
    (rootsCodec.encode s.inputs ++ (rootsCodec.encode s.accumulators ++ wordsCodec.encode s.finalAccumulator)))).length
  simp only [List.length_append]
  omega

theorem public_request_size (p : Packet Unit)
    (publicInput : (NativeGoldPbsPublicInputs.build (ConstructedGoldPbsHadamardEntry.config 1 1) p.statement).isSome) :
    2324 ≤ (requestCodec.encode p).length := by
  obtain ⟨output,found⟩ := Option.isSome_iff_exists.mp publicInput
  obtain ⟨ha,hb,hc,_⟩ := NativeGoldPbsPublicInputs.build_spec _ _ output found
  have statement := public_statement_size p.statement ha hb hc
  rw [encode_request,List.length_append]
  exact Nat.add_le_add statement (proof_size _)

/-- The version-12 binding copies the statement and source data from the wire.
The remaining growth comes from the fixed framing, setup and role digests. -/
theorem inner_binding_growth (p : Packet Unit) (roots : ConstructedGoldPbsExternalSetup.Roots)
    (parent : NativeTranscript.Transcript) (world : InputIndexedOracle.World)
    (roles : NativeGoldPbsParameters.Roles) (out : NativeGoldPbsInnerBinding.Output)
    (started : (OracleProgram.run (NativeGoldPbsInnerBinding.start roles
      (ConstructedGoldPbsExternalSetup.publicSetup roots) p.statement p.proof.payload.sources parent) world).run.1 = some out) :
    out.parent.input.length ≤ parent.input.length + 3300 + (requestCodec.encode p).length := by
  let setup := ConstructedGoldPbsExternalSetup.publicSetup roots
  have count := (NativeGoldPbsInnerBinding.initialized _ _ _ _ _ _ _ started).1
  have keys := NativeGoldSetupFrameSize.setup_length setup
  have contexts := NativeGoldSetupFrameSize.roots_length out.contexts
  rw [count] at contexts
  change (NativeGoldPbsSetupWire.setupCodec.encode setup).length ≤
    263 + 64*((List.ofFn roots.blind).length+(List.ofFn roots.switching).length) at keys
  simp only [List.length_ofFn] at keys
  have sources : (NativeGoldPbsSetupWire.sourceCodec.encode p.proof.payload.sources).length ≤
      (proofCodec.encode (p.proof,p.accumulator,p.monomial,p.switching)).length := by
    change _ ≤ ((_ ++ (_ ++ (NativeGoldPbsSetupWire.sourceCodec.encode p.proof.payload.sources ++ _))) ++ _).length
    simp only [List.length_append]
    omega
  have label : NativeGoldPbsInnerBinding.label.length ≤ 64 := by decide +kernel
  have frame := (NativeGoldPbsInnerBinding.initialized _ _ _ _ _ _ _ started).2.2
  rw [frame,List.length_append,TranscriptFrame.encode_length,encode_request,List.length_append]
  change _ + (17 + NativeGoldPbsInnerBinding.label.length +
    (NativeGoldPbsSetupWire.bitsCodec.encode 12 ++ (NativeUsizeMessage.encode 3 ++
    (NativeGoldPbsSetupWire.setupCodec.encode setup ++ (NativeGoldPbsSetupWire.rootsCodec.encode out.contexts ++
    (statementCodec.encode p.statement ++ NativeGoldPbsSetupWire.sourceCodec.encode p.proof.payload.sources))))).length) ≤ _
  simp only [List.length_append]
  have version : (NativeGoldPbsSetupWire.bitsCodec.encode 12).length = 1 := by decide +kernel
  have typ : (NativeUsizeMessage.encode 3).length = 1 := by decide +kernel
  omega

end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalPacketCodec
