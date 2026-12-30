module
public import FormalProof4FHE.HasteBoots.HayateSwitchHeader
public import FormalProof4FHE.HasteBoots.HayateSwitchRequests
public import FormalProof4FHE.HasteBoots.HayateSwitchDigest

@[expose] public section
/-! All challenge addresses of the switching and rotation verifier. The
frame sequence follows the published Rust implementation, including the
child commitment before opening the parent and the claims before batching. -/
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

open HayateGoldSix NativeFields

variable {S : Type} {d t : ℕ} {p : Plan K}
open Plan HayateDesign
variable {Y : Type} [Fintype Y] (b : Registry)

/-- The parent is numbered i. Its child's root has index i+1. -/
def routeCode (coin : Sampler Y K) : {p : Plan K} → (s : Route p) → (c : Channels Y s) →
    (u : p.State) → ℕ → Codec Metadata (script coin s c u)
  | p,.last _,_,u,_ => Codec.send (table p) fun a =>
      Codec.draw [request 4 p.count] rfl fun ids => Codec.finish (u.check a ids)
  | p,@Route.step _ _ _ q l tail,c,u,i =>
      Codec.send (child b q (i+1)) fun y =>
      Codec.draw [request 3 (q.m*q.t)] rfl fun z =>
      Codec.send (answers q) fun r =>
      Codec.draw [request 4 p.count] rfl fun ids =>
      Codec.draw (batchFrames u ids) (batch_count u ids) fun β =>
        roundCode coin q.d (u.reduced ids β).v _ fun γ v =>
          routeCode coin tail c.2 (nextState l u y z r ids β γ v) (i+1)

def onFailure (fail : Prop) {q : Script Y} (c : Codec S q) :
    Codec S (if fail then q else .finish False) := by
  split
  · exact c
  · exact Codec.finish _


def openingCode {s : Route p} (src : Source Y s) (y : p.Columns) (w : p.Message)
    (v : Bits p.d → K) (fail : p.Points → p.Replies → Prop) :
    Codec Metadata (src.opening y w v fail) :=
  Codec.draw [request 3 (p.m*p.t)] rfl fun z =>
  Codec.send (answers p) fun r =>
    onFailure (fail z r) <| firstRows p.d src.head src.short _ fun γ =>
      routeCode b src.coin s src.steps (p.afterFold z y r w γ (combine γ v)) 0

variable {g : Fin 6 → Goldilocks} {a : Setup} {i : Fin 6}

def choiceCode {s : Route (plan (E := K) g a i)} (role : Bool) (src : Source Response s) :
    Codec Metadata (chosenOpening src) :=
  Codec.send (headerCode b role g a i) fun c => openingCode b src (embed K c.1) c.2.1 c.2.2 _

def branch (g : Fin 6 → Goldilocks) (a : Setup) (role : Bool) : Script Response :=
  if role then chosenOpening (rotateSource g a) else chosenOpening (switchSource g a)

def branchCode (g : Fin 6 → Goldilocks) (a : Setup) :
    (role : Bool) → Codec Metadata (branch g a role)
  | false => choiceCode b false (switchSource g a)
  | true => choiceCode b true (rotateSource g a)

def Registry.transcript (b : Registry) {M : Type*} (metadata : M → Metadata)
    (play : M → (joint g a).Play) : (joint g a).Names Digest M :=
  b.names (k := branch g a) (branchCode b g a) metadata play
end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
