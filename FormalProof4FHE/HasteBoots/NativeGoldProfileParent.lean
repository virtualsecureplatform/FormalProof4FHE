module
public import FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction
import all Init.Data.String.Defs
@[expose] public section

/-! Actual SHA-512 profile identifiers and typed-prime schedule parents.
The identifier's leading Rust byte array has no vector header. The parent
recomputes its identifier rather than reusing the wrapper's earlier call. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldProfileParent
open NativeGoldProfileWire (Profile profileCodec)
open NativeRootMessage (Digest)
open NativeTranscript (Transcript appendBytes utf8)
open NativeGoldPbsDigits (Bits)
open InputIndexedOracle (Input World)
open OracleProgram (Program bind run)

def idInput (profile : Profile) : Input := utf8 "HasteBoots classical profile v1" ++ profileCodec.encode profile
def identifier (profile : Profile) : Program Digest := .hash (idInput profile) (fun digest => .pure digest)

def typedPrime (digest : Digest) : Transcript :=
  appendBytes (NativeTranscript.new (utf8 "HasteBoots typed classical prime v1") digest)
    (utf8 "typed prime field") (TranscriptFrame.littleEndian 16 NativeFields.goldilocksModulus)

def atomicNtt (parent : Transcript) : Transcript :=
  appendBytes parent (utf8 "classical challenge schedule") (utf8 "atomic NTT row phase v2")
def atomicPhases (parent : Transcript) : Transcript :=
  appendBytes (atomicNtt parent) (utf8 "classical challenge schedule") (utf8 "atomic joint projections v3")
def atomicZero (parent : Transcript) : Transcript :=
  appendBytes (atomicPhases parent) (utf8 "classical challenge schedule") (utf8 "atomic packed zerocheck v4")
def atomicColumns (parent : Transcript) : Transcript :=
  appendBytes (atomicZero parent) (utf8 "classical challenge schedule") (utf8 "atomic Brakedown columns v5")

def scheduled (version : Bits) (digest : Digest) : Transcript :=
  if version.val = 5 then atomicColumns (typedPrime digest)
  else if version.val = 4 then atomicZero (typedPrime digest)
  else if version.val = 3 then atomicPhases (typedPrime digest)
  else if version.val = 2 then atomicNtt (typedPrime digest)
  else typedPrime digest

def parent (profile : Profile) (digest : Digest) : Transcript :=
  appendBytes (scheduled profile.version digest) (utf8 "classical trusted profile") (profileCodec.encode profile)

def start (profile : Profile) : Program (Option Transcript) :=
  if profile.prime = NativeBrakedownContext.modulus then
    bind (identifier profile) (fun digest => .pure (some (parent profile digest)))
  else .pure none

theorem identifier_exact (profile : Profile) (world : World) :
    (run (identifier profile) world).run =
      (InputIndexedOracle.sha512 world (idInput profile),
        [.hash (idInput profile) (List.ofFn (InputIndexedOracle.sha512 world (idInput profile)))]) := by
  simp only [identifier,run,ObservationReplay.hash]
  rfl

theorem idInput_injective : Function.Injective idInput := by
  intro left right same
  exact profileCodec.encode_injective (List.append_cancel_left same)

theorem start_origin (profile : Profile) (world : World) (output : Transcript)
    (computed : (run (start profile) world).run.1 = some output) :
    profile.prime = NativeBrakedownContext.modulus ∧ output = parent profile (InputIndexedOracle.sha512 world (idInput profile)) := by
  unfold start at computed
  split at computed
  · rename_i prime
    simp only [OracleProgram.run_bind,ObservationReplay.run_bind,identifier_exact,run,CanonicalTranscriptSampler.run_pure] at computed
    exact ⟨prime,(Option.some.inj computed).symm⟩
  · cases computed

theorem parent_profile (profile : Profile) (digest : Digest) : (parent profile digest).profile = digest := by
  unfold parent scheduled
  split_ifs <;> rfl

theorem constructed_parent (specification : ClassicalGoldDescriptor.Specification) (profile : Profile)
    (constructed : NativeGoldProfileConstruction.build specification = .ok profile) (world : World) (output : Transcript)
    (computed : (run (start profile) world).run.1 = some output) :
    output = appendBytes (atomicColumns (typedPrime (InputIndexedOracle.sha512 world (idInput profile))))
      (utf8 "classical trusted profile") (profileCodec.encode profile) := by
  have origin := (start_origin profile world output computed).2
  have exactProfile := (NativeGoldProfileConstruction.build_spec specification profile constructed).1
  rw [origin]
  change appendBytes (scheduled profile.version _) _ _ = _
  rw [exactProfile]
  rfl

end FormalProof4FHE.HasteBoots.NativeGoldProfileParent
