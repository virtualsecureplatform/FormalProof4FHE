module
public import FormalProof4FHE.HasteBoots.HayateJointPackedReadVectors

@[expose] public section
/-! Compile the existing native circuit reader instructions to decision trees. Charge a call only on an instruction that asks the oracle. -/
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

open HayateWire (contents)
open HayateReaderProgram (Step atStep machine)
open HayateCallList (asked)
namespace Driver
variable {S : Type} {base : Option S} {p : HayateReaderProgram.Program (2^27+L) S}

def single (op : Step (2^27+L) S) : Program L (Option S) :=
  match op.ask with
  | none => Program.done (op.advance none)
  | some x => fetch (contents x) fun z => op.advance (some z)

def calls (op : Step (2^27+L) S) := (op.ask.map contents).toList

theorem single_ok (op : Step (2^27+L) S) (pass : op.execute w ≠ none) :
    (single op).Gives w (op.execute w) (calls op).length := by
  cases h : op.ask with
  | none =>
    simp only [Step.execute,single,calls,h,Option.map_none,Option.toList_none,List.length_nil]
    exact Program.pure _
  | some x =>
    have len : fits L (contents x) := by
      change (List.ofFn x.2).length ≤ _
      rw [List.length_ofFn]
      exact Nat.le_of_lt_succ x.1.isLt
    simp only [Step.execute,single,calls,h,Option.map_some,Option.toList_some,
      List.length_singleton] at pass ⊢
    exact fetch_ok len (op.finite _ pass)

def loop (p : HayateReaderProgram.Program (2^27+L) S) (base : Option S) :
    ℕ → Program L (Option S × List Bytes)
  | 0 => Program.done (base,[])
  | i+1 => (loop p base i).bind fun x =>
    let op := atStep p i x.1
    (single op).map fun r => (r,x.2 ++ calls op)

theorem loop_ok (live : HayateXofReader.run (machine p) w base n ≠ none) :
    (loop p base n).Gives w (HayateXofReader.run (machine p) w base n,asked (machine p) w base n)
      (asked (machine p) w base n).length := by
  induction n with
  | zero => exact Program.pure _
  | succ i ih =>
    rw [HayateReaderProgram.step] at live
    have prior : HayateXofReader.run (machine p) w base i ≠ none := by
      intro e
      rw [e] at live
      exact live rfl
    rw [loop,asked,List.length_append]
    exact (ih prior).bind ((single_ok _ live).map _)

end Driver

end Adaptive

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
