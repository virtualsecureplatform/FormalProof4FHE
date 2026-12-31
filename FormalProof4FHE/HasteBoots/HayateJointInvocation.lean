module
public import FormalProof4FHE.HasteBoots.HayateJointEngineSchedule

@[expose] public section
/-! A call of the projected library on an arbitrary
input byte vector. The returned parent, child and cursor come
from execution. No external point or BatchFold trace is supplied. -/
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

structure Request (r : ℕ) where
  plan : HayateReadRows.Plan r
  width : Fin 1024
  size : r = width.val+1
  fit : plan.layout.cap < 2^64
  parent : NativeTranscript.Transcript
  role : ℕ
  stages : NativeBatch.Input plan

def load {r : ℕ} (req : Request r) (w : World) (a : Setup) (pf : Vectors.Proof) :
    Context req.plan :=
  ⟨w,req.parent,a,req.role,req.width,req.size,req.fit,req.stages,pf⟩

def invoked {r : ℕ} (req : Request r) (w : World) (a : Setup)
    (bs : Bytes) (e : Cursor) (parent child : NativeTranscript.Transcript) :=
  ∃ pf, Vectors.parse bs = some pf ∧ (load req w a pf).accepts e parent child

theorem decoded {r : ℕ} (req : Request r) (w : World) (a : Setup)
    (bs : Bytes) (e : Cursor) (parent child : NativeTranscript.Transcript) :
    invoked req w a bs e parent child ↔
    ∃ pf, Vectors.codec.read bs = some (pf,[]) ∧
      let c := load req w a pf
      ∃ b : c.Process, c.verifies b e ∧ b.closed e.state = (parent,child) := by
  simp only [invoked,Vectors.parse_iff,Context.deferred_iff]

theorem bytes_complete {r : ℕ} (req : Request r) (w : World) (a : Setup)
    (pf : Vectors.Proof) (e : Cursor) (parent child : NativeTranscript.Transcript) :
    invoked req w a (Vectors.codec.encode pf) e parent child ↔
      (load req w a pf).accepts e parent child := by
  simp only [invoked,Vectors.roundtrip,Option.some.injEq,exists_eq_left']

theorem bytes_trailing {r : ℕ} (req : Request r) (w : World) (a : Setup)
    (pf : Vectors.Proof) (tail : Bytes) (h : tail ≠ [])
    (e : Cursor) (parent child : NativeTranscript.Transcript) :
    ¬invoked req w a (Vectors.codec.encode pf ++ tail) e parent child := by
  simp [invoked,Vectors.trailing pf tail h]

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
