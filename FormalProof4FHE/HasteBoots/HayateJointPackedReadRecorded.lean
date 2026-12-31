module
public import FormalProof4FHE.HasteBoots.HayateJointPackedReadBanks
public import FormalProof4FHE.HasteBoots.HayateJointPackedReadDriver

@[expose] public section
/-! Build a temporary history on the full byte type. It lets us prove address separation without requiring the very addresses being constructed. -/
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

open CircuitFlow (Logged Seen Regular)
open HayateRustTokens (Token Trace)
open NativeTranscript (Transcript absorb)
open InputIndexedOracle (block)

variable {X : Type} {f : X ↪ Bytes} {log : Log X} {u v : HayateFlow.Cursor}
    {ts : List Token} {tok : Token} {calls here : List Bytes}

def current (f : X ↪ Bytes) (log : Log X) (u : HayateFlow.Cursor) :=
  u.parent = none ∧ ∃ es, Regular f log u.children u.current es

def entire (w : World) (xs : List Bytes) : Log Bytes :=
  xs.map fun y => ⟨y,block w y 0 64⟩

abbrev idBytes := Function.Embedding.refl Bytes

theorem entry (h : x ∈ calls) : Journal.held idBytes (entire w calls) x (block w x 0 64) :=
  ⟨x,rfl,List.mem_map.mpr ⟨x,h,rfl⟩⟩

theorem bounded {c : Driver.Code L D E} {out : E} (read : c.returns w out calls)
    (mem : x ∈ calls) : fits L x := by
  obtain ⟨_,⟨_,_,rfl⟩,_⟩ := read
  obtain ⟨_,_,i,_,rfl⟩ := HayateCallList.occurs _ _ _ _ mem
  change (List.ofFn i.2).length ≤ _
  rw [List.length_ofFn]
  exact Nat.le_of_lt_succ i.1.isLt

theorem calls_ok {c : Driver.Code L D E} {out : E} (read : c.returns w out calls) :
    writable L (calls.filter (fun key => decide (CircuitFlow.retained key))) := by
  intro y hy
  obtain ⟨mem,kept⟩ := List.mem_filter.mp hy
  obtain ⟨head,other⟩ := of_decide_eq_true kept
  refine (on_hash _).mpr ⟨bounded read mem,fun bad => other bad.1,?_⟩
  intro d eq
  rw [eq] at head
  exact (by decide : (some (104 : Byte)) ≠ some 0) head

theorem next (run : Trace w u ts v calls) (init : current f log u)
    (logged : Logged f log w calls) (finished : v.parent = none) : current f log v := by
  obtain ⟨top,es,h⟩ := init
  obtain ⟨_,next,regular,_⟩ := CircuitFlow.advanced run logged top h finished
  exact ⟨finished,next,regular⟩

end Range

end Adaptive

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
