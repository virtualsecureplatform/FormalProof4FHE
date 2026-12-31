module
public import FormalProof4FHE.HasteBoots.HayateJointNoticeUsage

@[expose] public section
/-! The protocol fixes the statement, message and opening readers.
Both roles share the same version and evaluation key. -/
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

structure Suite (m : Rotation k) (s : Key k) where
  version : Version
  small : k ≤ 1024
  left : RoleReader version true m
  right : RoleReader version false s

namespace Suite
variable (b : HayateNative.Batch) (g h : ℕ)
open Notice.Layout (single16 single17 singleKey many16 many17 manyKey)

def protocol16 : Suite (Spec.fused b g) (Spec.switching b h .fused) :=
  ⟨.fused,b.size,
    ⟨_,many16 b g,Spec.fused_independent b g,fun _ => ⟨rfl,rfl⟩⟩,
    ⟨_,manyKey b h .fused false,Spec.switching_independent b h _,fun _ => ⟨rfl,rfl⟩⟩⟩

def protocol17 : Suite (Spec.prefixed b g) (Spec.switching b h .prefixed) :=
  ⟨.prefixed,b.size,
    ⟨_,many17 b g,Spec.prefixed_independent b g,fun _ => ⟨rfl,rfl⟩⟩,
    ⟨_,manyKey b h .prefixed true,Spec.switching_independent b h _,fun _ => ⟨rfl,rfl⟩⟩⟩

def one16 : Suite (Spec.single16 g) (Spec.singleSwitch h .fused) :=
  ⟨.fused,by decide,
    ⟨_,single16 g,Spec.single16_independent g,fun _ => ⟨rfl,rfl⟩⟩,
    ⟨_,singleKey h .fused false,Spec.singleSwitch_independent h _,fun _ => ⟨rfl,rfl⟩⟩⟩

def one17 : Suite (Spec.single17 g) (Spec.singleSwitch h .prefixed) :=
  ⟨.prefixed,by decide,
    ⟨_,single17 g,Spec.single17_independent g,fun _ => ⟨rfl,rfl⟩⟩,
    ⟨_,singleKey h .prefixed true,Spec.singleSwitch_independent h _,fun _ => ⟨rfl,rfl⟩⟩⟩

end Suite

end Packed

end Deferred
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
