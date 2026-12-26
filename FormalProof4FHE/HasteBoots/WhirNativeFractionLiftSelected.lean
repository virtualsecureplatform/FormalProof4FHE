module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionLiftStored

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionLiftSelected

open WhirFixedAssignment (Fixed)
open WhirHonestQuerySchedule (Job)
open WhirNativeFractionAuxSender (packageAt)
open InputIndexedOracle (World)
open WhirGoldFour (K)
open WhirOtp (Memory)
open WhirNativeFractionMaskPackage (Placed traces)
open WhirNativeFractionLiftPreserve (initialized retarget)
open WhirStageReader (make)
open WhirNativeFractionAuxTerminal (lifts)
noncomputable section

variable (w : World)
open WhirHonestNativeSeed (Recipe setup ready)
open WhirHonestCompleteCollect (base chosen)
open WhirHonestNativeInitial (guarded)
open WhirHonestNativeRecord (start)
open WhirHonestAdaptivePlan (value)
open WhirHonestFourRoots (Roots)
open WhirHonestRetarget (Positions)
open WhirNativeFractionSender (chosenAt)
open WhirHonestNativePublic (Trusted)
open WhirPbsRows (Ciphertext)
open WhirHonestLoop (Run)
variable (t : Trusted) (x y : Ciphertext 728) (v : Recipe)
    (rs : Roots) (o : WhirNativeFractionIssue.Output v) {ls : List NativeTranscript.Observation}
local notation "R0" => setup t x y v
local notation "Y" => ready t x y v
local notation "I" => base R0 Y
local notation "FX" => WhirHonestQueryInputs.fixed I
local notation "J" => chosen R0 Y w
local notation "Seed" => WhirHonestEncodedRecipe.recipe (WhirHonestNativeSeed.Recipe.seed v)
local notation "Pos" => Positions Seed (Prod.fst (Prod.fst o)) (Prod.fst (Prod.snd o))

open WhirHonestReaderTape (recorded)
open WhirHonestQuerySchedule (fixed plan)
open WhirHonestCompleteInstalled (selected)
open WhirNativeFractionLiftStored (Both stored)
open WhirNativeFractionLiftRoute (rotation switching)
open WhirHonestRequery (spec branch)
local notation "Pick" => WhirNativeFractionIssue.selected t x y v rs o

def routes (u : Fixed) (j : Job u) (w : World) := Both (packageAt u j w)

set_option maxHeartbeats 120000 in
theorem kept (issued : value (start R0 Y) w = rs) (hit : Run w (guarded v rs) o ls)
    (hp : Pos) (prev : Both v.seed.base) : routes FX J w := by
  rw [chosenAt t x y v w rs o issued hit hp]
  let j := Pick hp
  let tape := recorded (fixed FX j) (plan FX j) w
  let g := v.seed.base
  refine stored v.aux v.c.d v.c.fuel w (selected FX w j) ⟨?_,?_⟩
  · exact initialized 16 29000 rotation v.c.d v.c.fuel tape (spec g.left o.1.1) rfl
      (branch g.left o.1.1) (retarget g.left 16 29000 rotation _ prev.top)
  · exact initialized 9 30000 switching v.c.d v.c.fuel tape (spec g.right o.2.1) rfl
      (branch g.right o.2.1) (retarget g.right 9 30000 switching _ prev.bottom)

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionLiftSelected
