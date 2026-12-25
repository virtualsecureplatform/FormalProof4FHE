module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionMaskTrace

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionMaskSelected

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


open WhirHonestCompleteInstalled (selected)
open WhirNativeFractionMaskPlaced (stageTrace placed liftRest)
open WhirNativeFractionMaskTrace (Reads traceAt)
open WhirNativeFractionMaskPackage (summed column)
open WhirNativeFractionTermSelected (stageRest)
open WhirNativeFractionAuxView (layout)
open WhirHonestLoop (Run)
open WhirForkExecution (Check)
open WhirStageExecution (Trace)
open WhirOtp (eval)
variable (u : Fixed) (j : Job u) (w : World)

def Observes (f : Check (Trace u.base.rl × Trace u.base.rr)) :=
  Reads u.aux u.base.d w (selected u w j) f

theorem sampledTrace {f : Check (Trace u.base.rl × Trace u.base.rr)}
    (budget : u.base.fuel = 9) (read : Observes u j w f)
    {out} {log : List NativeTranscript.Observation} (run : Run w f out log) :
    stageTrace u j w = out := by
  unfold stageTrace packageAt
  rw [budget]
  exact traceAt _ _ _ _ _ read run

theorem applied (a : Memory) (z : K) (h : placed u j w) :
    stageRest u j w a z = eval a (column z (stageTrace u j w)) + liftRest u j w a z :=
  summed a z (packageAt u j w) h

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionMaskSelected
