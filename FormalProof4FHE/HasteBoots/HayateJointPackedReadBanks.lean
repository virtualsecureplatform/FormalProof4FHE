module
public import FormalProof4FHE.HasteBoots.HayateJointPackedReadFixed

@[expose] public section
/-! All digests in both public key banks and the selected directory admit hash addresses. This follows from geometry and applies to all setups and digest replies. -/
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

open Wire (Column leaf leaf_length)
open Wire.Registry (shakeInput)
open NativeTranscript (utf8)
namespace Range
variable {x : Bytes} {H : Wire.Hash}

theorem tree {v : ℕ → Column n} {d : ℕ} (le : n ≤ 1024) :
    writable L (Honest.tree H v d) := by
  apply list
  intro x hx
  obtain ⟨h,_,mem⟩ := List.mem_flatMap.mp hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  cases d-h with
  | zero => exact column _ _ le
  | succ _ => exact node _ _ _

theorem bank {b j : ℕ} (a : Setup) (p : PublicRows.Bank i j b)
    (le : j*b ≤ 1024) (size : j ≤ 1024) : writable L (p.queries a H) := by
  rw [PublicRows.Bank.queries,writable.merge]
  refine ⟨tree le,list ?_⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl|mem
  · apply group
    simpa only [PublicRows.Bank.header,PublicRows.Bank.sizes,List.length_replicate] using size
  obtain ⟨s,rfl⟩ := List.mem_ofFn.mp mem
  exact slot _ _

theorem public_keys (a : Setup) (pk : HayateStatementWords.Key) (left right : Digest) :
    writable L (PublicRows.build a H pk left right) := by
  rw [PublicRows.build,writable.merge]
  exact ⟨bank _ _ (by decide) (by decide),bank _ _ (by decide) (by decide)⟩

theorem directory {cap : ℕ} (u : Tables t) (ok : WhirTableSlots.Valid u cap)
    (fit : cap < 2^64) (size : t ≤ 1024) : writable L (Directory.queries u ok fit H) := by
  apply list
  intro x hx
  rcases List.mem_append.mp hx with mem|mem
  · obtain ⟨g,rfl⟩ := List.mem_ofFn.mp mem
    apply group
    rw [Directory.shape,Directory.counts]
    simp only [List.length_ofFn]
    exact (WhirTableSlots.slot_limit u ok _).trans size
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
  exact slot _ _

end Range

end Adaptive

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
