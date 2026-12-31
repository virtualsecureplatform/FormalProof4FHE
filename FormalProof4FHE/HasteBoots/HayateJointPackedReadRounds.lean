module
public import FormalProof4FHE.HasteBoots.HayateJointPackedReadDraw

@[expose] public section
/-! Read the adaptive sequence of BatchFold polynomials. A successful run returns every sampled point, the final child state, and all request and receipt pairs. -/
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

open HayateRustChannel (offered)

def applySome (p : Program L (Option D)) (f : D → E) : Program L (Option E) :=
  p.map (Option.map f)

theorem apply_ok {p : Program L (Option D)} (f : D → E) {x : D}
    (pass : p.Gives w (some x) n) :
    (applySome p f).Gives w (some (f x)) n :=
  pass.map (Option.map f)

def rounds : ℕ → Transcript → List (Sextic × Sextic) → Program L (Option Played)
  | _,s,[] => Program.done (some ⟨[],s,[]⟩)
  | i,s,pair::ps =>
    let post := offered s channel i pair
    thenSome (draw post channel.alpha) fun state =>
      applySome (rounds (i+1) state.2 ps) fun a =>
        ⟨reply state.1.values :: a.point,a.next,ask post channel.alpha state.1 :: a.readers⟩

def inBounds (L : ℕ) (xs : List Reader) := ∀ q ∈ xs, short L q

theorem rounds_ok (pass : HayateRustBatch.Batch w j x pairs values y replies)
    (ok : inBounds L replies) :
    Program.Gives (L := L) (rounds j x pairs) w (some ⟨values,y,replies⟩) (2 * replies.length) := by
  induction pass with
  | nil => exact Program.pure _
  | @cons i s ps as t xs pair z read _ ih =>
    have one := draw_ok (x := offered s channel i pair) (label := channel.alpha)
      (w := w) (g := z) read (ok _ List.mem_cons_self)
    have rest := ih fun q mem => ok _ (List.mem_cons_of_mem _ mem)
    rw [rounds,List.length_cons,Nat.mul_succ,Nat.add_comm (2*xs.length) 2]
    refine then_ok one (j := 2*xs.length) ?_
    exact apply_ok _ rest

end Adaptive

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
