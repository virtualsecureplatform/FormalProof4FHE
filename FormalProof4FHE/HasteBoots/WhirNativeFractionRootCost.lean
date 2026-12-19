module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionRootMeter

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionRootCost
open InputIndexedOracle (Input World)
open NativeTranscript (Observation)
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirSharedMachine (shared)
open WhirHonestAdaptivePlan (value)
open WhirHonestRootProgram (reduce hash up)
open WhirHonestRootSelector.Row (selector merkle finish)
open WhirHonestLayout (standalone)
open WhirGroupSlots (Blocks Row)
noncomputable section

open WhirNativeFractionRootMeter (meter pure_meter bind_meter tree)
open WhirHonestFourRoots (program collect)
variable (w : World) (ctx : Digest) (init : Blocks) (nextRows : Digest → Blocks)

theorem volume (f : ℕ → ℕ) :
    meter w f (program standalone ctx init nextRows) =
      131072 * f 120 + 131068 * f 134 := by
  unfold program collect
  simp only [bind_meter,tree,pure_meter]
  ring

theorem bytes :
    meter w id (program standalone ctx init nextRows) = 33291752 := by
  rw [volume]
  decide +kernel

theorem output :
    meter w (fun _ => 64) (program standalone ctx init nextRows) = 16776960 := by
  rw [volume]

theorem padded :
    meter w (fun n => 1+(42+n)/136) (program standalone ctx init nextRows) = 524280 := by
  rw [volume]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionRootCost
