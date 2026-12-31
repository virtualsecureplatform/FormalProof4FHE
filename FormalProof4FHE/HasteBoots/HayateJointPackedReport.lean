module
public import FormalProof4FHE.HasteBoots.HayateJointPackedSuite

@[expose] public section
/-! Measured challenge addresses and the ordered digest log for both verifiers. -/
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

structure Report (L : ℕ) (m : Rotation k) (s : Key k) where
  first : Fin m.schedule.length → Outer L
  second : Fin s.schedule.length → Outer L
  leftNames : Names
  rightNames : Names
  log : TraceLog L

def Report.keys (r : Report L m s) : List (Hash L) := r.log.map fun x => x.1

def Suite.record (cfg : Suite m s) (pk : HayateStatementWords.Key) (a : Setup)
    (out : Output L R → Report L m s) : OutputLog L R a m s where
  rot := scanner (cfg.left.reader L a cfg.small pk 0)
  sw := scanner (cfg.right.reader L a cfg.small pk m.schedule.length)
  first z := (out z).first
  second z := (out z).second
  mainDraws z := (out z).leftNames
  keyDraws z := (out z).rightNames
  log _ z := (out z).log

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
