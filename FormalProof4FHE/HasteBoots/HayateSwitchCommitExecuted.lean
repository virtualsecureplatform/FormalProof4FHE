module
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitOriginal
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeWideLeaves

@[expose] public section
/-! Both the general leaf callback and the tagged internal-node
callback run the extracted bodies. The concrete and idealized
interpretations of the lane operations have separate statements. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

open InputIndexedOracle (Byte)
open NativeRootMessage (Digest)
open Wire
open Wire.Replay.Honest (root input)
open Source.Code (Entry Path Total)
namespace Commit

namespace Rows
open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire.Replay
open WhirMultiProof (Raw baseValue)

open NativeFieldRepresentation

open Sponge

variable {W : Type}

def executedRoot (k : Kernel W) (a : Setup) (i : Fin 6) (msg : List Raw) :=
  rootField (Wide.primitive k) (Tag.adapter k) a i msg

theorem executed_iff (k : Kernel W) (hz : k.ZeroMix) (a : Setup) (i : Fin 6)
    (msg : List Raw) (d : Digest) :
    executedRoot k a i msg = some d ↔
      msg.length = width i * (stage i).K ∧ d = Honest.commit k.hash a i (Rust.source i msg) :=
  concrete_iff k hz (Wide.primitive k) rfl a i msg d

theorem sponge_iff (perm : Lane Chunk → Lane Chunk) (a : Setup) (i : Fin 6)
    (msg : List Raw) (d : Digest) :
    executedRoot (concrete perm) a i msg = some d ↔
      msg.length = width i * (stage i).K ∧
      d = Honest.commit (concrete perm).hash a i (Rust.source i msg) :=
  executed_iff _ (concrete_zero perm) a i msg d

def submittedRoot (H : Hash) (a : Setup) (arg : Rust.Public) (msg : List Raw) :=
  executedRoot (Symbolic.ideal H) a (Rust.stageId arg) msg

theorem submitted_iff (H : Hash) (a : Setup) (arg : Rust.Public) (msg : List Raw) :
    submittedRoot H a arg msg = some arg.root ↔
      Rust.rightSize msg arg ∧ Rust.anchored (Wire.Replay.backend H) msg arg a := by
  rw [submittedRoot,executed_iff _ (Symbolic.zero H),Symbolic.hash_eq]
  rfl

end Rows
end Commit

namespace Sponge
variable {W : Type}

theorem backend_eq (k : Kernel W) : Wide.backend k = Wire.Replay.backend k.hash := by
  have he : Wide.eight k = fun xs => xs.map k.hash := funext (Wide.eight_eq k)
  simp only [Wide.backend,Wire.Replay.backend,he]

def engine (H : Hash) := Wide.backend (Symbolic.ideal H)

theorem engine_eq (H : Hash) : engine H = Wire.Replay.backend H := by
  rw [engine,backend_eq,Symbolic.hash_eq]

theorem lift_eq (H : Hash) : Wide.primitive (Symbolic.ideal H) = Shake.lift H := by
  rw [Wide.primitive,backend_eq,Symbolic.hash_eq]
  rfl

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
