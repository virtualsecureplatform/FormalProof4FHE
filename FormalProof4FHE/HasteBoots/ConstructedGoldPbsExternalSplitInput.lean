module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalPacketCodec
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalPacketCodec
open InputIndexedOracle (Input)
open NativeGoldPbsSetupWire (statementCodec)
open ConstructedGoldPbsExternalSetup (Packet)

/-- Each file must end exactly at its own value, even when their concatenation is valid. -/
def decodeFiles {M : Type} (initial : M) (statement proof : Input) : Option (Packet M) := do
  let s ← NativeExactCodec.read statementCodec statement
  let (header,accumulator,monomial,switching) ← NativeExactCodec.read proofCodec proof
  pure ⟨s,header,accumulator,monomial,switching,initial⟩

theorem decodeFiles_sound {M : Type} (initial : M) (s b : Input) (p : Packet M)
    (h : decodeFiles initial s b = some p) :
    statementCodec.encode p.statement = s ∧
    proofCodec.encode (p.proof,p.accumulator,p.monomial,p.switching) = b ∧
    decode initial (s ++ b) = some p := by
  unfold decodeFiles at h
  cases hs : NativeExactCodec.read statementCodec s with
  | none => simp [hs] at h
  | some st =>
    cases hb : NativeExactCodec.read proofCodec b with
    | none => simp [hs,hb] at h
    | some payload =>
      obtain ⟨hdr,acc,mono,sw⟩ := payload
      simp [hs,hb] at h
      subst p
      have left := NativeExactCodec.read_sound _ _ _ hs
      have right := NativeExactCodec.read_sound _ _ _ hb
      exact ⟨left,right,(decode_iff ..).mpr ⟨rfl,congrArg₂ List.append left right⟩⟩

/-- Canonical reencoding of the two files identifies the exact input packet
for the verifier, including its initial memory. -/
theorem decodeFiles_iff {M : Type} (initial : M) (s b : Input) (p : Packet M) :
    decodeFiles initial s b = some p ↔ p.memory = initial ∧
      statementCodec.encode p.statement = s ∧
      proofCodec.encode (p.proof,p.accumulator,p.monomial,p.switching) = b := by
  constructor
  · intro parsed
    obtain ⟨hs,hb,joined⟩ := decodeFiles_sound initial s b p parsed
    exact ⟨((decode_iff ..).mp joined).1,hs,hb⟩
  · rintro ⟨memory,hs,hb⟩
    rw [← hs,← hb]
    cases p
    subst initial
    simp [decodeFiles,NativeExactCodec.read_encode]

/-- A joined request also represents its two submitted files exactly when
the statement ends at the submitted file boundary. -/
theorem decodeFiles_iff_joined {M : Type} (initial : M) (s b : Input) (p : Packet M) :
    decodeFiles initial s b = some p ↔ decode initial (s ++ b) = some p ∧
      (statementCodec.encode p.statement).length = s.length := by
  constructor
  · intro parsed
    obtain ⟨left,_,joined⟩ := decodeFiles_sound initial s b p parsed
    exact ⟨joined,congrArg List.length left⟩
  · rintro ⟨joined,boundary⟩
    obtain ⟨memory,encoded⟩ := (decode_iff ..).mp joined
    exact (decodeFiles_iff ..).mpr ⟨memory,List.append_inj encoded boundary⟩

/-- Model a split-file submission at the existing single-input service,
preserving the byte charge on local rejection with an invalid integer tag. -/
def fileRequest {M : Type} (initial : M) (s b : Input) : Input :=
  if (decodeFiles initial s b).isSome then s ++ b else List.replicate (s.length + b.length) 255

theorem decode_fileRequest {M : Type} (initial : M) (s b : Input) :
    decode initial (fileRequest initial s b) = decodeFiles initial s b := by
  cases h : decodeFiles initial s b with
  | none =>
    have invalid (n : ℕ) : decode initial (List.replicate n 255) = none := by
      cases n <;> rfl
    simpa [fileRequest,h] using invalid (s.length + b.length)
  | some p =>
    simpa [fileRequest,h] using (decodeFiles_sound _ _ _ _ h).2.2

theorem fileRequest_length {M : Type} (initial : M) (s b : Input) :
    (fileRequest initial s b).length = s.length + b.length := by
  unfold fileRequest
  split <;> simp

open ConstructedGoldPbsExternalVerifier (response verifyProgram)
open ConstructedGoldPbsExternalSetup (Key Roots deploy)

/-- Both input conventions execute the same oracle program, preserving
the ordered observations on rejecting and accepting executions alike. -/
theorem verifyProgram_fileRequest {M : Type} (trusted : ConstructedGoldClassicalStandardEntry.Context M)
    (key : Key) (roots : Roots) (initial : M) (s b : Input) :
    verifyProgram trusted.bundle (deploy trusted key (decode initial) roots) (fileRequest initial s b) =
      verifyProgram trusted.bundle (deploy trusted key (decodeFiles initial s) roots) b := by
  simp only [verifyProgram,deploy,decode_fileRequest]

/-- The enrolled verifier returns the same decision bit for a pair of files
in every oracle world, including when the file boundary causes rejection. -/
theorem response_fileRequest {M : Type} (trusted : ConstructedGoldClassicalStandardEntry.Context M)
    (key : Key) (roots : Roots) (initial : M) (s b : Input) (world : InputIndexedOracle.World) :
    response trusted.bundle (deploy trusted key (decode initial) roots) (fileRequest initial s b) world =
      response trusted.bundle (deploy trusted key (decodeFiles initial s) roots) b world := by
  simp only [response,deploy,decode_fileRequest]

end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalPacketCodec
