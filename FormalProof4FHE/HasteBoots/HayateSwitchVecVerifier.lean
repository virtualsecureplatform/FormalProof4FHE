module
public import FormalProof4FHE.HasteBoots.HayateSwitchVecEntry
public import FormalProof4FHE.HasteBoots.HayateSwitchFresh

@[expose] public section
/-! Verification on arbitrary Rust proof vectors, or their bincode
input with a final cursor check. Keep the mode and the role in the public
statement and allow the measured output to choose either. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace Wire
open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest payload)
open NativeTranscript (utf8)
open TranscriptFrame (littleEndian sized)
open WhirMultiProof (Raw Cache raw raw_inj raw_len array array_len array_inj)

open PublicCoin

set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

open WhirMultiProof (Adds Collision Safe)
open WhirCacheAgreement (Extends)
open HayateDatabase (Probe)
open HayateFollow (Decoder)

variable {m n : ℕ} {old final : Cache}
open HayateDesign

namespace Replay

namespace Rust
open HayateGoldSix (K)
open NativeFields (Goldilocks)
variable {a : Setup} {p q : Plan K}

variable (api : Backend) (f : Feed) (rest : SetupTail) (arg : Public) (pf : Proof)


def verify (a : Setup) :=
  if arg.role then verifyAt api f rest _ (rotateSource liveRoots a) (mainFormat liveRoots a) arg pf
  else verifyAt api f rest _ (switchSource liveRoots a) (keyFormat liveRoots a) arg pf

theorem verify_eq (a : Setup) :
    verify api f rest arg pf a =
      (submit a arg pf).elim .reject (Decoded.verify api f rest) := by
  rw [verify,submit]
  split
  · rename_i h
    rw [verifyAt_eq]
    cases admitPacket (rotation (E := K) liveRoots a) arg pf <;> simp only [h] <;> rfl
  · rename_i h
    have b : arg.role = false := Bool.eq_false_iff.mpr h
    rw [verifyAt_eq]
    cases admitPacket (switching (E := K) liveRoots a) arg pf <;> simp only [b] <;> rfl

inductive InputProof
  | vectors (v : Proof)
  | encoded (bytes : Bytes)

def InputProof.fields : InputProof → Option Proof
  | .vectors v => some v
  | .encoded bytes => parse bytes

structure Request where
  statement : Public
  proof : InputProof

def Request.packet (a : Setup) (req : Request) :=
  req.proof.fields.bind (submit a req.statement)

def Request.run (a : Setup) (req : Request) :=
  req.proof.fields.elim .reject (fun v => verify api f rest req.statement v a)

theorem run_eq (a : Setup) (req : Request) :
    req.run api f rest a = (req.packet a).elim .reject (Decoded.verify api f rest) := by
  rw [Request.run,Request.packet]
  cases req.proof.fields with
  | none => rfl
  | some v => exact verify_eq api f rest _ v _

theorem run_iff (a : Setup) (req : Request) (s : Cursor) :
    req.run api f rest a = .done s ↔
      ∃ out, req.packet a = some out ∧ out.verify api f rest = .done s := by
  rw [run_eq]
  cases req.packet a <;> simp

theorem encoded_iff (a : Setup) (bytes : Bytes) (s : Cursor) :
    Request.run api f rest a ⟨arg,.encoded bytes⟩ = .done s ↔
      ∃ v, codec.read bytes = some (v,[]) ∧ verify api f rest arg v a = .done s := by
  simp only [Request.run,InputProof.fields,← parse_iff]
  cases parse bytes <;> simp

theorem serialized (a : Setup) :
    Request.run api f rest a ⟨arg,.encoded (codec.encode pf)⟩ = verify api f rest arg pf a := by
  rw [Request.run,InputProof.fields,roundtrip]
  rfl

end Rust

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
