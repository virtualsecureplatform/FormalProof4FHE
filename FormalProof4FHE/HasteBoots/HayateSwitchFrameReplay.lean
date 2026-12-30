module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameSecurity

@[expose] public section
/-! The emitted witness works for a normal run of the extracted
verifier under every oracle completion consistent with the measured
record. The class of completions is inhabited. The cursor is the one
recorded by the extractor. -/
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

namespace Release
open HayateSwitch.Source.Linked (runs acceptsRequest request_iff runs_iff)
open InputIndexedOracle (World law)
open Single (Other Output Extra enc continuation)
open Single.Extraction (Ticket)
open HayateSide (Memory)
open HayateConsistency (seen)
variable {L : ℕ} {R : Type}
    {send : Submit L R}
    {f : Coins} {v : Ticket L R} {d : Memory (Other L)}
variable {w u : World} {z : Output L R} {msg : List Raw}

def replays (a : Setup) (f : Coins) (v : Ticket L R) (d : Memory (Other L))
    (send : Submit L R) (z : Output L R) (msg : List Raw) (w : World) :=
  ∃ r req pf, v = some (z,r) ∧ send a z = some req ∧
    HayateSwitch.Source.Reader.submission req.proof = some (some pf) ∧
    logged a (Single.Xof.extra w) f d r req ∧
    ∃ free : d.CollisionFree, ∀ u, Single.Xof.consistent w f d u →
      runs a (backend (Single.Xof.hash u)) (Single.Xof.feed u) (Parameters.tail a)
        req.statement pf r.cursor ∧
      uniqueMessage (backend (Single.Xof.hash u)) (Single.Xof.feed u)
        (frozen (enc L) (Parameters.tail a) d free) req.statement pf a msg ∧
      correct (backend (Single.Xof.hash u)) (Single.Xof.feed u)
        (Parameters.tail a) msg req.statement pf a

theorem replay_iff :
    emit a (Single.Xof.extra w) send f v d = some (z,msg) ↔ replays a f v d send z msg w := by
  rw [Rust.replay_iff]
  simp only [replays,Rust.replays,HayateSwitch.Source.Reader.submission_eq,Option.some.injEq]
  refine exists_congr fun r => exists_congr fun req => exists_congr fun pf =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun fields =>
      and_congr_right fun _ => exists_congr fun _ => forall_congr' fun u =>
        forall_congr' fun _ => and_congr ?_ Iff.rfl
  rw [← returns_iff,submitted,fields]
  simp only [Option.some.injEq,exists_eq_left']

theorem replay_exists (h : emit a (Single.Xof.extra w) send f v d = some (z,msg)) :
    ∃ req pf r, send a z = some req ∧ req.proof.fields = some pf ∧ v = some (z,r) ∧
      ∃ u, Single.Xof.consistent w f d u ∧
      runs a (backend (Single.Xof.hash u)) (Single.Xof.feed u) (Parameters.tail a)
        req.statement pf r.cursor ∧
      correct (backend (Single.Xof.hash u)) (Single.Xof.feed u)
        (Parameters.tail a) msg req.statement pf a := by
  obtain ⟨r,req,pf,ticket,submitted,fields,_,_,all⟩ := replay_iff.mp h
  have agree := Single.Xof.realize_consistent w f d
  obtain ⟨ok,_,truth⟩ := all _ agree
  rw [HayateSwitch.Source.Reader.submission_eq,Option.some.injEq] at fields
  exact ⟨req,pf,r,submitted,fields,ticket,_,agree,ok,truth⟩

end Release

end Rust

end Replay

end Wire

end
end FormalProof4FHE.HasteBoots.HayateSwitch
