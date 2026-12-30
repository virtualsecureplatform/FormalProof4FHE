module
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitRoot
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeOracleHash

@[expose] public section
/-! Commitment with the extracted tagged callback. The statement
given to the verifier uses the public role to select the stage.
A normal return of the requested root enforces both the message
length and the exact root of the field-valued table. -/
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

def originalRoot (p : Shake.Primitive) (a : Setup) (arg : Rust.Public) (msg : List Raw) :=
  rootField p (Symbolic.tagged p.hash) a (Rust.stageId arg) msg

theorem originalRoot_iff (p : Shake.Primitive) (api : Backend) (h : p.hash = api.hash)
    (a : Setup) (arg : Rust.Public) (msg : List Raw) :
    originalRoot p a arg msg = some arg.root ↔
      Rust.rightSize msg arg ∧ Rust.anchored api msg arg a := by
  rw [originalRoot,root_iff p (Symbolic.tagged_correct _),h]
  rfl

theorem concrete_iff {W : Type} (k : Kernel W) (hz : k.ZeroMix)
    (p : Shake.Primitive) (h : p.hash = k.hash) (a : Setup) (i : Fin 6)
    (msg : List Raw) (d : Digest) :
    rootField p (Tag.adapter k) a i msg = some d ↔
      msg.length = width i * (stage i).K ∧ d = Honest.commit k.hash a i (Rust.source i msg) := by
  have ok := Tag.adapter_correct k hz
  rw [← h] at ok
  rw [root_iff p ok,h]

end Rows
end Commit
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
