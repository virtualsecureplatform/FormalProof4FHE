module
public import FormalProof4FHE.HasteBoots.HayateJointPackedReadLog

@[expose] public section
/-! Obtain the same directory and projected opening cursor from the byte input on the shared XOF, using only range checks for calls actually made. -/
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

open Vectors (Pending Proof Dimensions tables)
variable {b : Fin 1024} {cap : ℕ} {d : Pending t b} {pf : Proof} {role : Bool}
    {fit : cap < 2^64} {s : Wire.Replay.Cursor}

def verify (L : ℕ) (a : Setup) (role : Bool) (cap : ℕ) (fit : cap < 2^64)
    (d : Pending t b) (bs : Bytes) : Program L (List Bytes × Outcome) :=
  fun _ u => Vectors.readBytes (access L u.2) (Parameters.tail a) a role cap fit d bs

theorem verify_ok (h : Dimensions d pf cap)
    (parse : Vectors.parse bs = some pf)
    (run : Vectors.check (backend (Single.Xof.hash w)) (Single.Xof.feed w)
      (Parameters.tail a) a role cap fit d pf = .done s)
    (calls : writable L (Directory.queries (tables d pf) h.valid fit (Single.Xof.hash w)))
    (openings : writable L s.queries) :
    let ks := Directory.queries (tables d pf) h.valid fit (Single.Xof.hash w)
    (verify L a role cap fit d bs).Gives w (ks,.done s) (ks.length+s.total) := by
  rw [← read_feed L w] at run
  have read := Vectors.checkTree_again (I := reader L w) (w := table L w)
    h run (calls.agree w) (openings.agree w)
  refine Eventually.of_forall fun j => ?_
  simp only [Program.eval,verify,Vectors.readBytes,parse,Option.map_some,Option.getD_some]
  exact read

def prepare (L : ℕ) (a : Setup) (pk : HayateStatementWords.Key) (left right : Digest) :
    Program L (((Fin 16 → Digest) × (Fin 13 → Digest)) × List Bytes) :=
  fun _ u => PublicRows.prepare (access L u.2) a pk left right

theorem prepare_ok {left right : Digest}
    (all : writable L (PublicRows.build a (Single.Xof.hash w) pk left right)) :
    (prepare L a pk left right).Gives w
      (PublicRows.roots a (Single.Xof.hash w) pk left right,
        PublicRows.build a (Single.Xof.hash w) pk left right) 2113565 := by
  have tags := PublicRows.prepare_again (I := reader L w) (w := table L w) (a := a)
    (left := left) (right := right) (pk := pk) (H := Single.Xof.hash w) (all.agree w)
  have few := (PublicRows.prepare_ok (reader L w) (table L w) a pk left right).2
  refine Eventually.of_forall fun j => ?_
  simp only [Program.eval,prepare,Single.Xof.suffix]
  exact ⟨tags,few⟩

end Adaptive

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
