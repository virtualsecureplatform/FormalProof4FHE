module
public import FormalProof4FHE.HasteBoots.HayateSwitchReceipt
public import FormalProof4FHE.HasteBoots.HayateSwitchRerun

@[expose] public section
/-! Run with the true ideal hash, or with the answers in the visible
receipt. Equality is needed only where that execution made a call.
Agreement of the receipt with the true function is an exact equivalence. -/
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

open HayateSide (Memory Visible Space)
open HayateConsistency (Log seen agrees overhead)
open HayateLogTransfer (Transcript chance observed)
open HayateProbeFinding (Rule)
open HayateDatabase (cache)
open HayateAverage (mean)
open Quantum OracleSpec

variable {X V B : Type} {a : Setup} {q : ℕ}


theorem Decoded.rerun {pf : Decoded a} {api alt : Backend} {f : Feed}
    {s : Cursor} {rest : SetupTail}
    (done : pf.verify api f rest = .done s) (same : EqualOn api.hash alt.hash s.queries) :
    pf.verify alt f rest = .done s := by
  unfold Decoded at pf
  cases pf with
  | inl pf =>
    exact Packet.rerun (pf := pf) (src := switchSource liveRoots a)
      (enc := keyFormat liveRoots a) (api := api) (alt := alt)
      (role := false) (f := f) (rest := rest) done same
  | inr pf =>
    exact Packet.rerun (pf := pf) (src := rotateSource liveRoots a)
      (enc := mainFormat liveRoots a) (api := api) (alt := alt)
      (role := true) (f := f) (rest := rest) done same

def backend (H : Hash) : Backend := ⟨H,fun xs => xs.map H,fun _ _ => rfl⟩

def ideal (enc : X ↪ Bytes) (h : HayatePurification.Hash X) : Hash :=
  fun x => (cache enc (Database.ofFun h) x).getD 0

theorem ideal_key (enc : X ↪ Bytes) (h : HayatePurification.Hash X) (x : X) :
    ideal enc h (enc x) = h x := by
  rw [ideal,HayateDatabase.atKey]
  rfl

variable {enc : X ↪ Bytes} {s : Cursor} {H : Hash} {h : HayatePurification.Hash X}

theorem receipt_iff (domain : s.inRange enc) :
    agrees (s.entries enc H) h ↔ EqualOn (ideal enc h) H s.queries := by
  rw [HayateConsistency.actual]
  constructor
  · intro valid k hk
    obtain ⟨x,rfl,mem⟩ := cursor_covers enc H domain k hk
    rw [ideal_key]
    exact (valid _ mem).symm
  · intro same p mem
    obtain ⟨k,hk,eq⟩ := List.mem_filterMap.mp mem
    rw [dite_eq_left (domain k hk)] at eq
    cases Option.some.inj eq
    have real := same k hk
    have key := (domain k hk).choose_spec
    exact ((ideal_key enc h _).symm.trans (congrArg (ideal enc h) key)).trans real.symm

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
