module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameEntry

@[expose] public section
/-! Both concrete verifier schedules satisfy the iterator invariant
with the exact public generators, code weights, channels and encoders.
The witnesses are independent of all proof contents. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Model
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
variable (a : Setup) (api : Backend) (f : Feed) (rest : SetupTail)
    (arg : Rust.Public) (pf : Rust.Proof)

theorem atStage (i : ℕ) :
    (load arg pf (inputs (a := a) api rest arg)).stage i =
      stageAt a (stageNumber arg.role i) := rfl

theorem switching_track (role : arg.role = false) :
    Follows (args (config a api f false) rest arg pf) 0 0 (switching liveRoots a)
      (keyFormat liveRoots a) (switchSource liveRoots a).steps := by
  have layer := atStage a api rest arg pf
  rw [role] at layer
  exact .step (j := 0) (k := 1) (layer 0)
    (by change 0 < links arg.role; rw [role]; decide) rfl
    (link liveRoots a (i := 0) (j := 1) (by decide +kernel) (by decide +kernel))
    (.last (layer 1) (by change 1 = links arg.role; rw [role]; rfl))

theorem rotation_track (role : arg.role = true) :
    Follows (args (config a api f true) rest arg pf) 0 2 (rotation liveRoots a)
      (mainFormat liveRoots a) (rotateSource liveRoots a).steps := by
  have layer := atStage a api rest arg pf
  rw [role] at layer
  exact .step (j := 2) (k := 3) (layer 0)
    (by change 0 < links arg.role; rw [role]; decide) rfl
    (link liveRoots a (i := 2) (j := 3) (by decide +kernel) (by decide +kernel))
    (.step (j := 3) (k := 4) (layer 1)
      (by change 1 < links arg.role; rw [role]; decide) rfl
      (link liveRoots a (i := 3) (j := 4) (by decide +kernel) (by decide +kernel))
      (.step (j := 4) (k := 5) (layer 2)
        (by change 2 < links arg.role; rw [role]; decide) rfl
        (link liveRoots a (i := 4) (j := 5) (by decide +kernel) (by decide +kernel))
        (.last (layer 3) (by change 3 = links arg.role; rw [role]; rfl))))

end Model

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
