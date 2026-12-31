module
public import FormalProof4FHE.HasteBoots.HayateJointPackedReadRounds

@[expose] public section
/-! One adaptive path computes the two initial challenges and the complete scalar loop. The start of every request is the state returned by the preceding receipt. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open NativeFields HayateDesign
open NativeRootMessage (Digest)
open Wire (Bytes)
open Wire.Replay
open PublicCoin (Response)
open InputIndexedOracle (World Byte law shake)
open HayateAverage (mean)
open HayateWave (mass cut)
open MeasureTheory
open Circuit.Replay
open HayateWide.Reversible (run probability)
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

namespace ByteOracle.Xof
variable {L n q k dense : ℕ} {m : Rotation k} {s : Key k}
    {R : Type} [Fintype R] [DecidableEq R]
open Circuit.Replay (PacketAt)
open WhirTableSlots (Tables)
open HayateConsistency (Log agrees)
open HayatePayload (Stream)
variable {a : Setup} {i : Fin 6} {goal : Circuit.Statement k → Prop} {role : Spec i k goal}



namespace Deferred

variable {main : Bool} {task : Spec (Vectors.index main) k goal}

open Submitted (hits)
open NativeBatch.Engine

namespace Packed
open Notice (RoleReader Execution)
open Notice.Headers (Session)
open NativeBatch
open NativeBatch.Engine.Context (scanner)
open HayateLocations (Version)
open HayatePublicClaim (normal)
variable {pk : HayateStatementWords.Key} {w : World} {z : Output L R}
    {claim : Circuit.Statement k} {xs : Stream} {bs bs' : Bytes}
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

open HayateWide (Reads)
open Filter
open Single (Extra)
namespace Adaptive
variable {D E U V : Type} {d n j t : ℕ} {w : World}

open NativeTranscript (Transcript utf8 absorb forkChild finishField challengeBytes)
open NativeFieldVector (State)
open HayateRustChannel (Reader reply prompted request)
open HayateRustBatch (channel)
open HayateLeaves (Sextic)
open TranscriptFrame (littleEndian)
variable {r : ℕ} {p : HayateReadRows.Plan r} {u : NativeBatch.Input p}
    {pf : Vectors.Proof} {x y parent : Transcript} {pairs : List (Sextic × Sextic)}
    {values : List Sextic} {replies : List Reader} {g h : State} {label : String}

open WhirProofBytes (Vec)
variable {path : Path w u pf parent}

def batchRead (u : NativeBatch.Input p) (pf : Vectors.Proof) (child : Transcript) :
    Program L (Option Played) :=
  let start := NativeBatch.prepare u pf child
  let rho := rhoLabel p.layout.lift
  thenSome (draw start gammaLabel) fun g =>
    thenSome (draw g.2 rho) fun h =>
      applySome (rounds 0 h.2 pf.rounds.val) fun a =>
        ⟨a.point,a.next,ask start gammaLabel g.1 :: ask g.2 rho h.1 :: a.readers⟩

theorem batchRead_ok (b : Path w u pf parent) (room : inBounds L b.requests) :
    Program.Gives (L := L) (batchRead u pf (beginAt w u parent).2)
      w (some ⟨b.answers,b.beforeSeed,b.requests⟩) (2*b.requests.length) := by
  have first := draw_ok b.gs (room _ List.mem_cons_self)
  have second := draw_ok b.rs (room _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have tail := rounds_ok b.rounds (L := L)
    (fun _ mem => room _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)))
  have len : 2*b.requests.length = 2+(2+2*b.calls.length) := by
    simp only [Path.requests,List.length_cons]
    omega
  rw [len,batchRead]
  refine then_ok first (j := 2+2*b.calls.length) ?_
  refine then_ok second (j := 2*b.calls.length) ?_
  exact apply_ok _ tail

structure Pending where
  owner : Transcript
  next : Transcript
  answers : Vec Sextic
  calls : List Reader

def pending (b : Path w u pf parent) : Pending :=
  ⟨Path.owner w u parent,b.beforeSeed,b.supplied,b.requests⟩

def initial (u : NativeBatch.Input p) (pf : Vectors.Proof) (parent : Transcript) :
    Program L (Option Pending) :=
  (beginRead u parent).bind fun x =>
    thenSome (batchRead u pf x.2) fun a =>
      if h : a.point.length < 2^64 then
        Program.done (some ⟨x.1,a.next,⟨a.point,h⟩,a.readers⟩)
      else Program.done none

theorem initial_ok (b : Path w u pf parent) (fork : fits L (Path.forkKey u parent).input)
    (room : inBounds L b.requests) :
    Program.Gives (L := L) (initial u pf parent) w (some (pending b)) (2+2*b.requests.length) := by
  unfold initial
  refine (beginRead_ok (w := w) fork).bind (j := 2*b.requests.length) ?_
  refine then_ok (batchRead_ok b room) (j := 0) ?_
  dsimp only
  rw [dite_eq_left (show b.answers.length < 2^64 from b.supplied.property)]
  exact Program.pure _

end Adaptive

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
