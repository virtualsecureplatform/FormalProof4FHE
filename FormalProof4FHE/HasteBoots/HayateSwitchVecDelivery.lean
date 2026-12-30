module
public import FormalProof4FHE.HasteBoots.HayateSwitchVecEmit

@[expose] public section
/-! Identify the successful measured event with the actual return
value. The target check can be audited independently of uniqueness. -/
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
open Single (Other Output Extra enc continuation)
open Single.Extraction (Ticket)
open HayateSide (Memory)
open HayateConsistency (seen)
variable {L : ℕ} {R : Type}
    (a : Setup) (e : Extra) (send : Submit L R)
    (f : Coins) (v : Ticket L R) (d : Memory (Other L))


def delivered (z : Output L R) (msg : List Raw) :=
  ∃ r req pf, v = some (z,r) ∧ send a z = some req ∧
    logged a e f d r req ∧ req.proof.fields = some pf ∧
    ∃ free : d.CollisionFree,
      uniqueMessage (backend r.hash) (recordedFeed e f) (frozen (enc L) (Parameters.tail a) d free)
        req.statement pf a msg ∧
      correct (backend r.hash) (recordedFeed e f) (Parameters.tail a) msg req.statement pf a

theorem emit_spec (z : Output L R) (msg : List Raw) :
    emit a e send f v d = some (z,msg) ↔ delivered a e send f v d z msg := by
  rw [emit_iff,returned,delivered]
  refine exists_congr fun r => exists_congr fun req => exists_congr fun pf =>
    and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun log => and_congr_right fun fields => ?_
  obtain ⟨out,h,_⟩ := (run_iff _ _ _ _ _ _).mp log.1
  rw [Request.packet,fields] at h
  exact exists_congr fun free =>
    and_congr ((decode_spec _ _ _ _ _ h).2 msg) Iff.rfl

def selectedReturn (test : Setup → Output L R → Prop) :=
  ∃ z msg, emit a e send f v d = some (z,msg) ∧ test a z

theorem emits (test : Setup → Output L R → Prop) :
    selectedReturn a e send f v d test ↔
      Single.Extraction.recovered (Parameters.tail a) e (liftRequest send a) (test a) f v d := by
  constructor
  · rintro ⟨z,msg,h,sel⟩
    obtain ⟨r,req,pf,ticket,submitted,log,fields,free,decoded,truth⟩ :=
      (emit_iff _ _ _ _ _ _ _ _).mp h
    obtain ⟨out,sent,ok⟩ := (run_iff _ _ _ _ _ _).mp log.1
    have lifted : liftRequest send a z = some out := by rw [liftRequest,submitted]; exact sent
    refine ⟨z,r,out,ticket,sel,lifted,ok,log.2.1,log.2.2,free,?_⟩
    rw [Request.packet,fields] at sent
    exact (decode_spec _ _ _ _ _ sent).1.mpr ⟨msg,decoded,truth⟩
  rintro ⟨z,r,out,ticket,sel,lifted,ok,range,log,free,found⟩
  obtain ⟨req,submitted,sent⟩ := Option.bind_eq_some_iff.mp lifted
  have run := (run_iff _ _ _ _ _ _).mpr ⟨out,sent,ok⟩
  obtain ⟨pf,fields,admit⟩ := Option.bind_eq_some_iff.mp sent
  obtain ⟨msg,decoded,truth⟩ := (decode_spec _ _ _ _ _ admit).1.mp found
  refine ⟨z,msg,(emit_iff _ _ _ _ _ _ _ _).mpr ?_,sel⟩
  exact ⟨r,req,pf,ticket,submitted,⟨run,range,log⟩,fields,free,decoded,truth⟩

end Rust

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
