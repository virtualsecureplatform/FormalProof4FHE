module
public import FormalProof4FHE.HasteBoots.HayateJointPackedReadResult

@[expose] public section
/-! Run one terminating circuit interpreter and process the exact opening bytes it returns. Its own executed calls and the PCS calls are charged separately. -/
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

namespace Side
variable (e : Execution task a w)
    {pk : HayateStatementWords.Key}
    {v : Version} {rdr : RoleReader v main task} {small : k ≤ 1024} {h : Session v k}
    {start : HayateFlow.Cursor} {addr : Fin task.schedule.length → Outer L}

abbrev Front (L : ℕ) (S : Type) (r : ℕ) := Driver.Code L S (Start r)

def execute {r : ℕ} (a : Setup) (f : Front L D r) : Program L (Option Result) :=
  f.read.bind fun x =>
    match x.1 with
    | none => Program.done none
    | some b => read a b x.2

def priceOf := e.calls.length + (e.inputs.length + 65)

theorem execute_ok (pass : e.Checked rdr small h claim xs bs start addr) (room : domain e L)
    {f : Front L D task.r} (call : f.returns w (beginAt e bs) e.calls) :
    (execute a f).Gives w (some (output e)) (priceOf e) := by
  unfold execute priceOf
  exact (f.read_ok call).bind (j := e.inputs.length+65) (read_ok e pass room)

theorem call_price (pass : e.Checked rdr small h claim xs bs start addr) :
    e.inputs.length ≤ e.calls.length + Execution.allowance main :=
  (e.price (RoleReader.shape small pass.shape pass.cap).1 pass.opening).1.trans
    (Nat.add_le_add_right (List.length_filter_le _ _) _)

theorem draw_lengths (pass : e.Checked rdr small h claim xs bs start addr) :
    e.path.requests.length = (if main then 20 else 13) ∧
    e.result.draws.length = (if main then 23 else 9) := by
  have mode := (RoleReader.shape small pass.shape pass.cap).1
  refine ⟨?_,(e.price mode pass.opening).2⟩
  rw [e.path.length pass.valid,NativeBatch.dim,HayateDeferredParser.dimension,mode]
  split <;> rfl

end Side

end Adaptive

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
