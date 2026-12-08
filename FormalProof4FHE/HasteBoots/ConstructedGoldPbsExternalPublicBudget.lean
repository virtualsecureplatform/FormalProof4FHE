module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalHeaderCost
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalRequestSize
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ConstructedGoldClassicalStandardEntry (Context)
open ConstructedGoldPbsExternalSetup (Key Packet setup deploy)
open ConstructedGoldPbsExternalPacketCodec (requestCodec decode public_request_size)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input World law sha512)
open PrivateCoinReplay (Tape)
open OracleProgram (run)
open MeasureTheory
noncomputable section

variable {M : Type} (ctx : Context M) (key : Key) (initial : M)

private theorem canonical_context (w : World) (p : Packet Unit) :
    let d := (run (setup ctx key (decode initial)) w).run.1
    ∃ call : Context M, d.decode (requestCodec.encode p) = some (call,initial) ∧ call.bundle = ctx.bundle ∧
      call.proof = p.proof ∧ call.statement = p.statement ∧ call.id = sha512 w (profileInput ctx.bundle) ∧
      (expectedSetup call).inner.config = ConstructedGoldPbsHadamardEntry.config 1 1 := by
  intro d
  simp only [d,setup,OracleProgram.run_bind,ObservationReplay.run_bind,NativeGoldProfileParent.identifier_exact,
    run,ObservationReplay.hash,WriterT.run_mk,CanonicalTranscriptSampler.run_pure,deploy,decode,NativeExactCodec.read_encode,
    Option.map_some]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Every parseable packet outside the calibrated profile, protocol version
or public input domain receives a negative verdict at a constant oracle cost. -/
theorem canonical_preflight_reject (w : World) (p : Packet Unit)
    (bad : ¬ (p.proof.profileId = sha512 w (profileInput ctx.bundle) ∧ p.proof.protocolVersion = 12 ∧
      (NativeGoldPbsPublicInputs.build (ConstructedGoldPbsHadamardEntry.config 1 1) p.statement).isSome)) :
    let bytes := requestCodec.encode p
    let d := (run (setup ctx key (decode initial)) w).run.1
    let result := (run (verifyProgram ctx.bundle d bytes) w).run
    result.1 = false ∧ result.2.length ≤ 24 ∧ observationWork result.2 ≤ 15448 := by
  intro bytes d result
  obtain ⟨call,parsed,bundle,proof,statement,id,config⟩ := canonical_context ctx key initial w p
  by_cases header : p.proof.profileId = sha512 w (profileInput ctx.bundle) ∧ p.proof.protocolVersion = 12
  · have noPublic : NativeGoldPbsPublicInputs.build (ConstructedGoldPbsHadamardEntry.config 1 1) p.statement = none := by
      cases check : NativeGoldPbsPublicInputs.build _ p.statement with
      | none => rfl
      | some _ => exact False.elim (bad ⟨header.1,header.2,by simp [check]⟩)
    have stopped := public_rejected_cost d call initial bytes w parsed (by simpa only [bundle] using id)
      (by rw [proof,bundle]; exact header.1) (by rw [proof]; exact header.2) (by rw [config,statement]; exact noPublic)
    simpa only [bundle] using stopped
  · have different : call.proof.profileId ≠ sha512 w (profileInput call.bundle) ∨ call.proof.protocolVersion ≠ 12 := by
      rw [proof,bundle]
      by_cases same : p.proof.profileId = sha512 w (profileInput ctx.bundle)
      · exact Or.inr (fun version => header ⟨same,version⟩)
      · exact Or.inl same
    have stopped := header_rejected_cost d call initial bytes w parsed different
    rw [bundle] at stopped
    exact ⟨stopped.1,stopped.2.1.trans (by decide),stopped.2.2.trans (by decide)⟩

/-- The two remaining cost obligations concern only packets that pass the
header and public-input checks. Their later semantic rejection is included. -/
theorem public_request_work_128 (a : Machine) (coins : Measure Tape) (dummy : Digest)
    (cache : ConcreteNTTGoldCacheRCU.Machine) (reachable : ConcreteNTTGoldCacheRCU.Reachable cache)
    (backend : ctx.runtime.tables = NativeGoldBlockCodeBackend.observations cache reachable)
    (bounded : ∀ (w : World) (p : Packet Unit),
      p.proof.profileId = sha512 w (profileInput ctx.bundle) → p.proof.protocolVersion = 12 →
      (NativeGoldPbsPublicInputs.build (ConstructedGoldPbsHadamardEntry.config 1 1) p.statement).isSome →
      let bytes := requestCodec.encode p
      let log := wireLog ctx key initial w bytes
      log.length ≤ 500*(1+bytes.length) ∧ observationWork log ≤ 2^28*(1+bytes.length)) :
    let pre := setup ctx key (decode initial)
    (2 : ENNReal)^128 * (coins.prod law) {e | ∃ n, badAt ctx.bundle pre a e n} ≤
      expectedServiceWork ctx.bundle pre a (coins.prod law) := by
  apply canonical_request_work_128 ctx key initial a coins dummy cache reachable backend
  intro w p
  by_cases valid : p.proof.profileId = sha512 w (profileInput ctx.bundle) ∧ p.proof.protocolVersion = 12 ∧
      (NativeGoldPbsPublicInputs.build (ConstructedGoldPbsHadamardEntry.config 1 1) p.statement).isSome
  · exact bounded w p valid.1 valid.2.1 valid.2.2
  · obtain ⟨_,calls,volume⟩ := canonical_preflight_reject ctx key initial w p valid
    exact ⟨calls.trans (by omega),volume.trans (by omega)⟩

private theorem affine_le (fixed slope factor size : ℕ) {base : ℕ} (minimum : base ≤ size)
    (rate : slope ≤ factor) (start : fixed + slope*base ≤ factor*(1+base)) :
    fixed + slope*size ≤ factor*(1+size) := by
  obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le minimum
  calc
    _ = (fixed + slope*base) + slope*extra := by rw [Nat.mul_add,Nat.add_assoc]
    _ ≤ factor*(1+base) + factor*extra := Nat.add_le_add start (Nat.mul_le_mul_right _ rate)
    _ = _ := by rw [←Nat.mul_add,Nat.add_assoc]

/-- A fixed per-verification cost can be charged to the minimum size of every
request that reaches the cryptographic checks. The two slopes need only cover
additional transmitted bytes. -/
theorem public_affine_work_128 (a : Machine) (coins : Measure Tape) (dummy : Digest)
    (cache : ConcreteNTTGoldCacheRCU.Machine) (reachable : ConcreteNTTGoldCacheRCU.Reachable cache)
    (backend : ctx.runtime.tables = NativeGoldBlockCodeBackend.observations cache reachable)
    (fixedReads readsPerByte fixedVolume volumePerByte : ℕ)
    (readRate : readsPerByte ≤ 500) (volumeRate : volumePerByte ≤ 2^28)
    (readStart : fixedReads + readsPerByte*2324 ≤ 500*2325)
    (volumeStart : fixedVolume + volumePerByte*2324 ≤ 2^28*2325)
    (bounded : ∀ (w : World) (p : Packet Unit),
      p.proof.profileId = sha512 w (profileInput ctx.bundle) → p.proof.protocolVersion = 12 →
      (NativeGoldPbsPublicInputs.build (ConstructedGoldPbsHadamardEntry.config 1 1) p.statement).isSome →
      let bytes := requestCodec.encode p
      let log := wireLog ctx key initial w bytes
      log.length ≤ fixedReads + readsPerByte*bytes.length ∧
        observationWork log ≤ fixedVolume + volumePerByte*bytes.length) :
    let pre := setup ctx key (decode initial)
    (2 : ENNReal)^128 * (coins.prod law) {e | ∃ n, badAt ctx.bundle pre a e n} ≤
      expectedServiceWork ctx.bundle pre a (coins.prod law) := by
  apply public_request_work_128 ctx key initial a coins dummy cache reachable backend
  intro w p profile version inputs
  obtain ⟨reads,volume⟩ := bounded w p profile version inputs
  have minimum := public_request_size p inputs
  exact ⟨reads.trans (affine_le _ _ _ _ minimum readRate readStart),
    volume.trans (affine_le _ _ _ _ minimum volumeRate volumeStart)⟩

theorem payload_request_size (p : Packet Unit)
    (inputs : (NativeGoldPbsPublicInputs.build (ConstructedGoldPbsHadamardEntry.config 1 1) p.statement).isSome)
    (shape : payloadShape p.proof.payload) : 6939 ≤ (requestCodec.encode p).length := by
  obtain ⟨out,built⟩ := Option.isSome_iff_exists.mp inputs
  obtain ⟨left,right,output,_⟩ := NativeGoldPbsPublicInputs.build_spec _ _ out built
  obtain ⟨co,ev,endpoints,roots,acc,_⟩ := shape
  have statement := ConstructedGoldPbsExternalPacketCodec.public_statement_size p.statement left right output
  have sources := ConstructedGoldPbsExternalPacketCodec.checked_sources_size _ co ev endpoints roots acc
  let proof : ConstructedGoldPbsExternalPacketCodec.Proof := (p.proof,p.accumulator,p.monomial,p.switching)
  have all := ConstructedGoldPbsExternalPacketCodec.proof_size_with_sources proof
  change 128 + (NativeGoldPbsSetupWire.sourceCodec.encode p.proof.payload.sources).length ≤ _ at all
  rw [ConstructedGoldPbsExternalPacketCodec.encode_request,List.length_append]
  change 6939 ≤ _ + (ConstructedGoldPbsExternalPacketCodec.proofCodec.encode proof).length
  omega

/-- Only packets with all seven supported source and child lengths require
bounds on the remaining verifier. Each has at least 6,939 transmitted bytes. -/
theorem payload_affine_work_128 (a : Machine) (coins : Measure Tape) (dummy : Digest)
    (cache : ConcreteNTTGoldCacheRCU.Machine) (reachable : ConcreteNTTGoldCacheRCU.Reachable cache)
    (backend : ctx.runtime.tables = NativeGoldBlockCodeBackend.observations cache reachable)
    (fixedReads readsPerByte fixedVolume volumePerByte : ℕ)
    (readRate : readsPerByte ≤ 500) (volumeRate : volumePerByte ≤ 2^28)
    (readStart : fixedReads + readsPerByte*6939 ≤ 500*6940)
    (volumeStart : fixedVolume + volumePerByte*6939 ≤ 2^28*6940)
    (bounded : ∀ (w : World) (p : Packet Unit),
      p.proof.profileId = sha512 w (profileInput ctx.bundle) → p.proof.protocolVersion = 12 →
      (NativeGoldPbsPublicInputs.build (ConstructedGoldPbsHadamardEntry.config 1 1) p.statement).isSome →
      payloadShape p.proof.payload →
      let bytes := requestCodec.encode p
      let log := wireLog ctx key initial w bytes
      log.length ≤ fixedReads + readsPerByte*bytes.length ∧ observationWork log ≤ fixedVolume + volumePerByte*bytes.length) :
    let pre := setup ctx key (decode initial)
    (2 : ENNReal)^128 * (coins.prod law) {e | ∃ n, badAt ctx.bundle pre a e n} ≤
      expectedServiceWork ctx.bundle pre a (coins.prod law) := by
  apply public_request_work_128 ctx key initial a coins dummy cache reachable backend
  intro w p id version inputs
  by_cases shape : payloadShape p.proof.payload
  · obtain ⟨reads,volume⟩ := bounded w p id version inputs shape
    have minimum := payload_request_size p inputs shape
    exact ⟨reads.trans (affine_le _ _ _ _ minimum readRate readStart),
      volume.trans (affine_le _ _ _ _ minimum volumeRate volumeStart)⟩
  · obtain ⟨call,parsed,bundle,proof,_,setupId,config⟩ := canonical_context ctx key initial w p
    have stopped := payload_rejected_cost _ call initial _ w parsed (by simpa only [bundle] using setupId)
      (by rw [proof,bundle]; exact id) (by rw [proof]; exact version) config (by rw [proof]; exact shape)
    rw [bundle] at stopped
    exact ⟨stopped.2.1.trans (by omega),stopped.2.2.trans (by omega)⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
