module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionMaskPackage

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionMaskPlaced

open WhirFixedAssignment (Fixed)
open WhirHonestQuerySchedule (Job)
open WhirNativeFractionAuxSender (packageAt)
open InputIndexedOracle (World)
open WhirGoldFour (K)
open WhirOtp (Memory)
open WhirNativeFractionMaskPackage (Placed traces)
open WhirNativeFractionMaskFlat (sampled retarget resized)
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

def placed (u : Fixed) (j : Job u) (w : World) := Placed (packageAt u j w)
def stageTrace (u : Fixed) (j : Job u) (w : World) := traces (packageAt u j w)
def liftRest (u : Fixed) (j : Job u) (w : World) (a : Memory) (z : K) :=
  lifts a z (make (packageAt u j w))

local notation "Pick" => WhirNativeFractionIssue.selected t x y v rs o
set_option maxHeartbeats 110000 in
theorem kept (issued : value (start R0 Y) w = rs) (hit : Run w (guarded v rs) o ls)
    (hp : Pos) (prev : Placed v.seed.base) : placed FX J w := by
  rw [chosenAt t x y v w rs o issued hit hp]
  let j := Pick hp
  let tape := recorded (fixed FX j) (plan FX j) w
  let g := v.seed.base
  refine ⟨?_,?_,prev.left,prev.right⟩
  · exact sampled 29000 v.c.d v.c.fuel tape (retarget 29000 g.left o.1.1
      (resized 29000 g.leftWidth prev.rotation))
  · exact sampled 30000 v.c.d v.c.fuel tape (retarget 30000 g.right o.2.1
      (resized 30000 g.rightWidth prev.switching))

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionMaskPlaced
