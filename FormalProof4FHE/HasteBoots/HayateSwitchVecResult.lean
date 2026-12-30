module
public import FormalProof4FHE.HasteBoots.HayateSwitchVecUnique

@[expose] public section
/-! The raw first-round decoder has exactly the same success event
as packet extraction with the submitted target check. -/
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
variable (api : Backend) (f : Feed) (b : Registry) (arg : Public) (pf : Proof)


def decode (a : Setup) : Option (List Raw) :=
  if arg.role then decodeAt api f b arg pf (rotateSource liveRoots a)
  else decodeAt api f b arg pf (switchSource liveRoots a)

def matching (a : Setup) (msg : List Raw) :=
  if arg.role then matchesAt api f b arg pf (rotateSource liveRoots a) msg
  else matchesAt api f b arg pf (switchSource liveRoots a) msg

def uniqueMessage (a : Setup) (msg : List Raw) :=
  matching api f b arg pf a msg ∧
  ∀ other, matching api f b arg pf a other → other = msg

theorem decode_spec {out : Decoded a} (sent : submit a arg pf = some out) :
    (out.found api f b ↔ ∃ msg, decode api f b arg pf a = some msg ∧
      correct api f b.rest msg arg pf a) ∧
    ∀ msg, decode api f b arg pf a = some msg ↔ uniqueMessage api f b arg pf a msg := by
  rw [submit] at sent
  split at sent
  · rename_i h
    rw [admitPacket] at sent
    split at sent
    · rename_i ok
      rw [Option.map_some] at sent
      obtain rfl := Option.some.inj sent
      simp only [decode,correct,uniqueMessage,matching,ite_eq_left h]
      have link := decodeAt_found api f b arg pf (rotateSource liveRoots a) ok
      rw [h] at link
      exact ⟨link,decodeAt_spec api f b arg pf (rotateSource liveRoots a) ok⟩
    contradiction
  · rename_i h
    rw [admitPacket] at sent
    split at sent
    · rename_i ok
      rw [Option.map_some] at sent
      obtain rfl := Option.some.inj sent
      simp only [decode,correct,uniqueMessage,matching,ite_eq_right h]
      have link := decodeAt_found api f b arg pf (switchSource liveRoots a) ok
      rw [Bool.eq_false_iff.mpr h] at link
      exact ⟨link,decodeAt_spec api f b arg pf (switchSource liveRoots a) ok⟩
    contradiction

theorem decode_found {out : Decoded a} (sent : submit a arg pf = some out) :
    out.found api f b ↔ ∃ msg, decode api f b arg pf a = some msg ∧
      uniqueMessage api f b arg pf a msg ∧ correct api f b.rest msg arg pf a := by
  obtain ⟨eq,valid⟩ := decode_spec api f b arg pf sent
  rw [eq]
  exact exists_congr fun msg => and_congr_right fun d =>
    (and_iff_right ((valid msg).mp d)).symm

end Rust

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
