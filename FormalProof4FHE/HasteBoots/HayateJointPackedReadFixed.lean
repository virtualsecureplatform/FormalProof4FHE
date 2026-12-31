module
public import FormalProof4FHE.HasteBoots.HayateJointPackedReadAccess

@[expose] public section
/-! Column, node, group and slot inputs occupy the ordinary hash domain. The bounds hold even at the smallest supported address length. -/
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

def fixed (x : Bytes) :=
  x.length ≤ 2^27 ∧ x.head? ≠ some 0 ∧ Wire.Replay.domain x ≠ some 100

theorem encodable (h : fixed x) (L : ℕ) : ∃ i, enc L i = x := by
  apply (on_hash _).mpr
  refine ⟨h.1.trans (Nat.le_add_right _ _),fun bad => h.2.1 bad.1.1,?_⟩
  rintro d rfl
  exact h.2.2 (draw_domain d)

theorem list {xs : List Bytes} (h : ∀ y ∈ xs, fixed y) : writable L xs :=
  fun y hy => encodable (h y hy) L

theorem column (j : ℕ) (v : Column n) (le : n ≤ 1024) : fixed (leaf j v) := by
  refine ⟨by rw [leaf_length]; omega,?_,?_⟩
  · exact (by decide : (some (80 : Byte)) ≠ some 0)
  exact (by decide : (none : Option Byte) ≠ some 100)

theorem node (d j : ℕ) (v : WhirMultiProof.Pair) : fixed (WhirMultiProof.node d j v) := by
  refine ⟨by rw [WhirMultiProof.node_length]; decide,?_,?_⟩
  · exact (by decide : (some (1 : Byte)) ≠ some 0)
  exact (by decide : (none : Option Byte) ≠ some 100)

theorem group (s : Shape) (le : s.counts.length ≤ 1024) : fixed (groupInput s) := by
  refine ⟨?_,?_,?_⟩
  · have tag : (utf8 "hayate/prs/tree/v1").length = 18 := by decide +kernel
    have len : (s.counts.flatMap WhirMultiProof.raw).length = s.counts.length * 8 := by
      simp [List.length_flatMap,WhirMultiProof.raw_len]
    rw [groupInput]
    simp only [List.length_append,tag,List.length_ofFn,TranscriptFrame.littleEndian_length,len]
    omega
  · exact (by decide : (some (104 : Byte)) ≠ some 0)
  exact (by decide : (some (116 : Byte)) ≠ some 100)

theorem slot (d : Digest) (s : Fin (2^32)) : fixed (slotInput d s) := by
  refine ⟨?_,?_,?_⟩
  · simp only [slotInput,List.length_append,List.length_ofFn,TranscriptFrame.littleEndian_length]
    decide +kernel
  · exact (by decide : (some (104 : Byte)) ≠ some 0)
  exact (by decide : (some (115 : Byte)) ≠ some 100)

end Range

end Adaptive

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
