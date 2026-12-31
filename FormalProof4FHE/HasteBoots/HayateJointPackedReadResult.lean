module
public import FormalProof4FHE.HasteBoots.HayateJointPackedReadCombine

@[expose] public section
/-! The decision tree recovers the actual role output on every accepted source execution, including the exact ordered inputs used for the later receipt. -/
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

theorem finish_ok (ok : Within e L) (pass : e.accepts bs) (d : e.ctx.Dimensions) :
    Program.Gives (L := L) (finish a (beginAt e bs) e.calls e.proof (pending e.path)) w
      (some (output e)) ((e.directory d).length + e.result.total + 2) := by
  have linked := close_ok e.path (result := e.result.state) ok.close
  rw [resumed e pass] at linked
  simp only [finish,beginAt,output,Execution.inputs,dite_eq_left d]
  refine (verify_eq e ok pass d).bind (j := 2) ?_
  exact Program.Gives.map _ linked

def cost (d : e.ctx.Dimensions) :=
  2 + 2*e.path.requests.length + ((e.directory d).length + e.result.total + 2)

theorem accepted (ok : Within e L) (pass : e.accepts bs) (d : e.ctx.Dimensions) :
    Program.Gives (L := L) (read a (beginAt e bs) e.calls) w (some (output e)) (cost e d) := by
  rw [read,show Vectors.parse (beginAt e bs).proof = some e.proof from pass.1]
  exact then_ok (initial_ok e.path ok.fork ok.tape) (finish_ok e ok pass d)

theorem price (pass : e.Checked rdr small h claim xs bs start addr) (d : e.ctx.Dimensions) :
    cost e d ≤ e.inputs.length + 65 := by
  have mode := (RoleReader.shape small pass.shape pass.cap).1
  have draws := (e.price mode pass.opening).2
  have steps := e.path.length pass.valid
  rw [NativeBatch.dim,HayateDeferredParser.dimension,mode] at steps
  rw [cost,Execution.inputs,dite_eq_left d,Cursor.total]
  simp only [List.length_append,List.length_singleton]
  split_ifs at steps draws <;> omega

theorem read_ok (pass : e.Checked rdr small h claim xs bs start addr) (room : domain e L) :
    Program.Gives (L := L) (read a (beginAt e bs) e.calls) w (some (output e))
      (e.inputs.length+65) :=
  (accepted e (within e room pass.draws) pass.opening pass.dimensions).weaken
    (price e pass pass.dimensions)

end Side

end Adaptive

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
