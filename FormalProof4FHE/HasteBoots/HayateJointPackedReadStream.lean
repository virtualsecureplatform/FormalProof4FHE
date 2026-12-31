module
public import FormalProof4FHE.HasteBoots.HayateJointPackedReadProgram

@[expose] public section
/-! Expose a finite answer prefix at a bounded input. A continuation that reads only finitely many bytes needs exactly one reversible oracle query. -/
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

def fits (L : ℕ) (x : Bytes) := x.length ≤ 2^27+L

def pad (v : Fin d → Byte) (i : ℕ) : Byte := if h : i < d then v ⟨i,h⟩ else 0

def fetch (x : Bytes) (f : RawStream → D) : Program L D :=
  fun _ u => if h : ∃ i, bytes L i = x then
    .ask h.choose fun v => .done (f (pad (Single.Xof.fill u (rekey L h.choose) v)))
  else .done (f 0)

theorem fetch_ok {x : Bytes} {f : RawStream → D} {y : D} (len : fits L x)
    (uses : ∃ t, ∀ z : RawStream, (∀ j < t, z j = shake w x j) → f z = y) :
    Program.Gives (L := L) (fetch x f) w y 1 := by
  obtain ⟨b,h⟩ := uses
  have val := (covers (L := L) x).mpr len
  filter_upwards [eventually_ge_atTop b] with i hi
  rw [Program.eval,fetch,dite_eq_left val,Reads.result,Reads.result,Reads.cost,Reads.cost]
  refine ⟨h _ ?_,le_rfl⟩
  have eq : Single.Xof.fill (Single.Xof.suffix L i w) (rekey L val.choose)
      (table L w val.choose) = oracle L i w val.choose := Single.Xof.fill_eq w _
  intro j hj
  rw [pad,dite_eq_left (hj.trans_le hi),eq,oracle,val.choose_spec]

def get (x : Bytes) (n : ℕ) : Program L Bytes := fetch x (HayateReaderProgram.chunk n)

theorem get_ok {x : Bytes} (len : fits L x) (n : ℕ) :
    Program.Gives (L := L) (get x n) w (InputIndexedOracle.bytes w x 0 n) 1 := by
  apply fetch_ok len
  refine ⟨n,?_⟩
  intro z eq
  unfold HayateReaderProgram.chunk InputIndexedOracle.bytes
  apply congrArg List.ofFn
  funext i
  rw [eq _ i.isLt,InputIndexedOracle.block,zero_add]

theorem field_ok {s : NativeTranscript.Transcript} {a : Bytes} {n : ℕ}
    {r : NativeFieldVector.State} (len : fits L (HayateFieldRequest.address s a n))
    (answer : HayateStreamField.read w s a n = some r) :
    Program.Gives (L := L)
      (fetch (HayateFieldRequest.address s a n) (HayateStreamField.finish s a n)) w (some r) 1 :=
  fetch_ok len (HayateStreamField.finite s a n answer)

end Adaptive

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
