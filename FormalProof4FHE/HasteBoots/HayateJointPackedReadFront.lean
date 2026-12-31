module
public import FormalProof4FHE.HasteBoots.HayateJointPackedReadStopped

@[expose] public section
/-! Compile a native front end with a deterministic exit into an adaptive reader. The code determines the submitted bytes, the returned cursor and every circuit query. -/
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

structure Code (L : ℕ) (S E : Type) where
  init : Option S
  next : HayateReaderProgram.Program (2^27+L) S
  exit : S → Option E

namespace Code
variable (c : Code L S E) {x : E} {calls : List Bytes}

def run : HayateReaderProgram.Program (2^27+L) S :=
  fun i z => if (c.exit z).isSome then .pure (some z) else c.next i z

def returns (w : World) (x : E) (calls : List Bytes) :=
  ∃ z, reached c.run c.init w z calls ∧ c.exit z = some x

def read : Program L (Option E × List Bytes) :=
  (execute c.run c.init).map fun q => (q.1.bind c.exit,q.2)

theorem read_ok (path : c.returns w x calls) :
    c.read.Gives w (some x,calls) calls.length := by
  obtain ⟨z,pass,final⟩ := path
  have endp : stopped c.run z := fun _ => by simp [run,final]
  have seen := (execute_ok pass endp).map fun q => (q.1.bind c.exit,q.2)
  simp only [Option.bind_some,final] at seen
  exact seen

end Code

end Driver

end Adaptive

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
