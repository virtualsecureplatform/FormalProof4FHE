module
public import FormalProof4FHE.HasteBoots.HayateSwitchXofRealize

@[expose] public section
/-! The digest inputs used before the first draw are part of every
accepted receipt. Replacing any other hash answers leaves both the message
and the target and first-answer checks unchanged. -/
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
variable {api alt : Backend} {f : Feed} {s : Cursor} {b : Registry} {arg : Public} {pf : Proof}


theorem decodeAt_again {i : Fin 6} {r : Route (plan (E := K) liveRoots a i)}
    {src : Source Response r} {fmt : r.Format Goldilocks} (ok : preflight r arg pf)
    (done : (packet r arg pf).verify src fmt api f b.rest arg.role = .done s)
    (same : EqualOn api.hash alt.hash s.queries) :
    decodeAt alt f b arg pf src = decodeAt api f b arg pf src := by
  have start (h : Backend) : (packet r arg pf).start h.hash b.rest arg.role =
      beginAt h b.rest arg := by rw [Packet.start,header ok]; rfl
  have eq := Honest.first_again (alt := alt) done same
  rw [start alt,start api] at eq
  rw [decodeAt,decodeAt,eq]

theorem decode_again {out : Decoded a} (sent : submit a arg pf = some out)
    (done : out.verify api f b.rest = .done s)
    (same : EqualOn api.hash alt.hash s.queries) :
    decode alt f b arg pf a = decode api f b arg pf a := by
  rw [submit] at sent
  split at sent
  · rename_i h
    rw [admitPacket] at sent
    split at sent
    · rename_i ok
      rw [Option.map_some] at sent
      obtain rfl := Option.some.inj sent
      simp only [decode,ite_eq_left h]
      apply decodeAt_again (api := api) (fmt := mainFormat liveRoots a) ok _ same
      rw [h]
      exact done
    contradiction
  · rename_i h
    rw [admitPacket] at sent
    split at sent
    · rename_i ok
      rw [Option.map_some] at sent
      obtain rfl := Option.some.inj sent
      simp only [decode,ite_eq_right h]
      apply decodeAt_again (api := api) (fmt := keyFormat liveRoots a) ok _ same
      rw [Bool.eq_false_iff.mpr h]
      exact done
    contradiction

theorem correct_again {out : Decoded a} {rest : SetupTail} (msg : List Raw)
    (sent : submit a arg pf = some out) (done : out.verify api f rest = .done s)
    (same : EqualOn api.hash alt.hash s.queries) :
    correct alt f rest msg arg pf a ↔ correct api f rest msg arg pf a := by
  rw [← (linking alt f rest msg arg pf sent).2,← (linking api f rest msg arg pf sent).2]
  apply Honest.Case.correct_again _ same
  rw [sameProof]
  exact done

end Rust

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
