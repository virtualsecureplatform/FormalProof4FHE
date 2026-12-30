module
public import FormalProof4FHE.HasteBoots.HayateSwitchVecResult

@[expose] public section
/-! A fixed extractor for measured submissions. It checks the
recorded run and emits exactly one canonical message together with the
original public output. The selection predicate is applied afterwards. -/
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
open Single.Extraction (Ticket recovered)
open HayateSide (Memory)
open HayateConsistency (seen)
variable {L : ℕ} {R : Type}
    (a : Setup) (e : Extra) (send : Submit L R)
    (f : Coins) (v : Ticket L R) (d : Memory (Other L))


def recordedFeed (e : Extra) (f : Coins) : Feed := ⟨f,continuation e f⟩

def logged (r : Receipt) (req : Request) :=
  req.run (backend r.hash) (recordedFeed e f) (Parameters.tail a) a = .done r.cursor ∧
    r.cursor.inRange (enc L) ∧ seen (r.cursor.entries (enc L) r.hash) d

def emit : Option (Output L R × List Raw) :=
  if free : d.CollisionFree then
    v.bind fun (z,r) =>
      (send a z).bind fun req =>
        if logged a e f d r req then
          req.proof.fields.bind fun pf =>
            let api := backend r.hash
            let stream := recordedFeed e f
            let b := frozen (enc L) (Parameters.tail a) d free
            (decode api stream b req.statement pf a).bind fun msg =>
              if correct api stream (Parameters.tail a) msg req.statement pf a then
                some (z,msg)
              else none
        else none
  else none

def returned (z : Output L R) (msg : List Raw) :=
  ∃ r req pf, v = some (z,r) ∧ send a z = some req ∧
    logged a e f d r req ∧ req.proof.fields = some pf ∧
    ∃ free : d.CollisionFree,
      decode (backend r.hash) (recordedFeed e f) (frozen (enc L) (Parameters.tail a) d free)
        req.statement pf a = some msg ∧
      correct (backend r.hash) (recordedFeed e f) (Parameters.tail a) msg req.statement pf a

private theorem gate {X : Type} (b : Prop) [Decidable b] (x : Option X) (u : X) :
    (if b then x else none) = some u ↔ b ∧ x = some u := by
  split <;> simp_all

theorem emit_iff (z : Output L R) (msg : List Raw) :
    emit a e send f v d = some (z,msg) ↔ returned a e send f v d z msg := by
  rw [emit,returned]
  split
  · rename_i free
    simp only [Option.bind_eq_some_iff,gate,Option.some.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨u,r⟩,ticket,req,submitted,log,pf,proof,word,out,truth,rfl,rfl⟩
      exact ⟨r,req,pf,ticket,submitted,log,proof,free,out,truth⟩
    rintro ⟨r,req,pf,ticket,submitted,log,proof,_,out,truth⟩
    exact ⟨(z,r),ticket,req,submitted,log,pf,proof,msg,out,truth,rfl,rfl⟩
  · rename_i bad
    simp [bad]

end Rust

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
