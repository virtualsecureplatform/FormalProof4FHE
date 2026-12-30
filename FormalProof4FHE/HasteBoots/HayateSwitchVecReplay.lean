module
public import FormalProof4FHE.HasteBoots.HayateSwitchVecAgain

@[expose] public section
/-! Every emitted vector has a byte-world replay. Any extension of
the measured digests with the same challenge feed accepts the submitted
request, reaches the same cursor and gives the same unique message. -/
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
    {a : Setup} {send : Submit L R}
    {f : Coins} {v : Ticket L R} {d : Memory (Other L)}
open InputIndexedOracle (World)
variable {w u : World} {z : Output L R} {msg : List Raw}


theorem logged.hashes {r : Receipt} {req : Request}
    (log : logged a (Single.Xof.extra w) f d r req)
    (agree : Single.Xof.consistent w f d u) :
    EqualOn r.hash (Single.Xof.hash u) r.cursor.queries := by
  intro k hk
  obtain ⟨x,rfl,seen⟩ := cursor_covers (enc L) r.hash log.2.1 k hk
  exact agree.2 x _ (log.2.2 _ seen)

def replays (a : Setup) (f : Coins) (v : Ticket L R) (d : Memory (Other L))
    (send : Submit L R) (z : Output L R) (msg : List Raw) (w : World) :=
  ∃ r req pf, v = some (z,r) ∧ send a z = some req ∧ req.proof.fields = some pf ∧
    logged a (Single.Xof.extra w) f d r req ∧
    ∃ free : d.CollisionFree, ∀ u, Single.Xof.consistent w f d u →
      execute u (Parameters.file a) req = .done r.cursor ∧
      uniqueMessage (backend (Single.Xof.hash u)) (Single.Xof.feed u)
        (frozen (enc L) (Parameters.tail a) d free) req.statement pf a msg ∧
      correct (backend (Single.Xof.hash u)) (Single.Xof.feed u)
        (Parameters.tail a) msg req.statement pf a

theorem replayed (h : emit a (Single.Xof.extra w) send f v d = some (z,msg)) :
    replays a f v d send z msg w := by
  obtain ⟨r,req,pf,ticket,submitted,log,fields,free,decoded,truth⟩ :=
    (emit_iff _ _ _ _ _ _ _ _).mp h
  refine ⟨r,req,pf,ticket,submitted,fields,log,free,?_⟩
  intro u agree
  have same := logged.hashes (w := w) log agree
  obtain ⟨out,sent,done⟩ := (run_iff _ _ _ _ _ _).mp log.1
  have parsed : submit a req.statement pf = some out := by
    rw [Request.packet,fields] at sent
    exact sent
  let alt := backend (Single.Xof.hash u)
  constructor
  · apply (accepts _ _ _ _).mpr
    refine ⟨out,sent,?_⟩
    rw [Single.Xof.accepts,agree.1]
    exact Decoded.rerun (alt := alt) done same
  rw [agree.1]
  constructor
  · apply ((decode_spec _ _ _ _ _ parsed).2 msg).mp
    rw [decode_again (b := frozen (enc L) (Parameters.tail a) d free)
      (api := backend r.hash) (alt := alt) parsed done same]
    exact decoded
  exact (correct_again (alt := alt) msg parsed done same).mpr truth

theorem replay_exists (h : emit a (Single.Xof.extra w) send f v d = some (z,msg)) :
    ∃ req pf r, send a z = some req ∧ req.proof.fields = some pf ∧ v = some (z,r) ∧
      ∃ u, Single.Xof.consistent w f d u ∧
      execute u (Parameters.file a) req = .done r.cursor ∧
      correct (backend (Single.Xof.hash u)) (Single.Xof.feed u)
        (Parameters.tail a) msg req.statement pf a := by
  obtain ⟨r,req,pf,ticket,submitted,fields,_,_,all⟩ := replayed h
  have eq := Single.Xof.realize_consistent w f d
  obtain ⟨done,_,truth⟩ := all _ eq
  exact ⟨req,pf,r,submitted,fields,ticket,_,eq,done,truth⟩

theorem replay_iff :
    emit a (Single.Xof.extra w) send f v d = some (z,msg) ↔ replays a f v d send z msg w := by
  refine ⟨replayed,?_⟩
  rintro ⟨r,req,pf,ticket,submitted,fields,log,free,all⟩
  have agree := Single.Xof.realize_consistent w f d
  let alt := backend (Single.Xof.hash (Single.Xof.realize w f d))
  have same := logged.hashes (w := w) log agree
  obtain ⟨out,sent,done⟩ := (run_iff _ _ _ _ _ _).mp log.1
  have parsed : submit a req.statement pf = some out := by
    rw [Request.packet,fields] at sent
    exact sent
  obtain ⟨_,valid,truth⟩ := all _ agree
  rw [agree.1] at valid truth
  have decoded := ((decode_spec _ _ _ _ _ parsed).2 msg).mpr valid
  rw [decode_again (b := frozen (enc L) (Parameters.tail a) d free)
      (api := backend r.hash) (alt := alt) parsed done same] at decoded
  exact (emit_iff _ _ _ _ _ _ _ _).mpr ⟨r,req,pf,ticket,submitted,log,fields,free,
    decoded,(correct_again (alt := alt) msg parsed done same).mp truth⟩

end Rust

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
