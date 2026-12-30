module
public import FormalProof4FHE.HasteBoots.HayateSwitchReadBody

@[expose] public section
/-! Run either verifier from its actual setup input. Every
decoded packet has a finite decision tree that computes the deterministic
outcome on all tables, with at most 11817 calls on every accepting path. -/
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

open HayateGoldSix NativeFields Plan

variable {b : Registry} {H : Hash} {names : Names} {f : Feed} {style : Metadata}
    {s : Cursor} {d : ℕ} {p q : Plan K}

open HayateWide (Reads)

variable {A Y : Type}

namespace Access
variable (I : Access A Y)

variable {r : Route p} {a : Setup}

theorem packet (pf : Packet r) (src : Source Response r)
    (fmt : r.Format Goldilocks) (rest : SetupTail) (role : Bool) :
    ∃ code : Reads A Y Outcome, ∀ w,
      code.result w = pf.verify src fmt (I.api w) (I.coins w) rest role ∧
      ∀ s, code.result w = .done s → code.cost w ≤ s.total := by
  choose code spec using opening (I := I) pf src fmt
  refine ⟨(I.start pf rest role).bind code,?_⟩
  intro w
  obtain ⟨eq,le⟩ := I.start_ok w pf rest role
  rw [Reads.result_bind,Reads.cost_bind,eq,(spec _ w).1]
  refine ⟨rfl,?_⟩
  intro t pass
  have cost := (spec _ w).2 t pass
  omega

theorem both (pf : Decoded a) (rest : SetupTail) :
    ∃ code : Reads A Y Outcome, ∀ w,
      code.result w = pf.verify (I.api w) (I.coins w) rest ∧
      ∀ s, code.result w = .done s → code.cost w ≤ s.total := by
  unfold Decoded at pf
  cases pf with
  | inl pf =>
    exact I.packet pf (switchSource liveRoots a) (keyFormat liveRoots a) rest false
  | inr pf =>
    exact I.packet pf (rotateSource liveRoots a) (mainFormat liveRoots a) rest true

def verifier (rest : SetupTail) (pf : Decoded a) : Reads A Y Outcome :=
  (I.both pf rest).choose

theorem verify (rest : SetupTail) (pf : Decoded a) (w : A → Y) :
    (I.verifier rest pf).result w = pf.verify (I.api w) (I.coins w) rest :=
  ((I.both pf rest).choose_spec w).1

theorem accepted_cost {rest : SetupTail} {pf : Decoded a} {w : A → Y}
    (done : pf.verify (I.api w) (I.coins w) rest = .done s) :
    (I.verifier rest pf).cost w ≤ 11817 := by
  have le := ((I.both pf rest).choose_spec w).2 s ((I.verify rest pf w).trans done)
  exact le.trans (verify_cost done).2.2


end Access


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
