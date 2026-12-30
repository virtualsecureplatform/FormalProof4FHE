module
public import FormalProof4FHE.HasteBoots.HayateSwitchVecClaims
public import FormalProof4FHE.HasteBoots.HayateSwitchVecExtraction

@[expose] public section
/-! Carry a row-major original message alongside a submission. The
two public tests are equality of the first root to the complete Merkle
commitment, and correctness of the submitted targets and first replies. -/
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

variable (api : Backend) (f : Feed) (rest : SetupTail) (msg : List Raw)
    (arg : Public) (pf : Proof)

def stageId (arg : Public) : Fin 6 := if arg.role then 2 else 0

def rightSize :=
  msg.length = 2^depth (stageId arg) * (stage (stageId arg)).K

def anchored (a : Setup) :=
  arg.root = Honest.commit api.hash a (stageId arg) (source (stageId arg) msg)

def correct (a : Setup) :=
  if arg.role then exactClaims api f rest msg arg pf (rotateSource liveRoots a)
  else exactClaims api f rest msg arg pf (switchSource liveRoots a)

def attach : Decoded a → Honest.Case a
  | .inl v => .inl (source 0 msg,v)
  | .inr v => .inr (source 2 msg,v)

theorem sameProof (out : Decoded a) : (attach msg out).proof = out := by
  unfold Decoded at out
  cases out <;> rfl

theorem linking {out : Decoded a} (sent : submit a arg pf = some out) :
    ((attach msg out).rooted api.hash ↔ anchored api msg arg a) ∧
    ((attach msg out).correct api f rest ↔ correct api f rest msg arg pf a) := by
  rw [submit] at sent
  split at sent
  · rename_i h
    rw [admitPacket] at sent
    split at sent
    · rename_i ok
      rw [Option.map_some] at sent
      obtain rfl := Option.some.inj sent
      rw [anchored,stageId,correct,ite_eq_left h,ite_eq_left h]
      refine ⟨Iff.rfl,?_⟩
      have eq := accurate_iff api f rest msg arg pf (rotateSource liveRoots a) ok
      rw [h] at eq
      exact eq
    contradiction
  · rename_i h
    rw [admitPacket] at sent
    split at sent
    · rename_i ok
      rw [Option.map_some] at sent
      obtain rfl := Option.some.inj sent
      rw [anchored,stageId,correct,ite_eq_right h,ite_eq_right h]
      refine ⟨Iff.rfl,?_⟩
      have eq := accurate_iff api f rest msg arg pf (switchSource liveRoots a) ok
      rw [Bool.eq_false_iff.mpr h] at eq
      exact eq
    contradiction

end Rust

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
