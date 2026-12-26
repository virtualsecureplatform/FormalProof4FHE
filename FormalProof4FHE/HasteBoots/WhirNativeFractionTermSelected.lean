module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionTermPackage

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionTermSelected

open WhirFixedAssignment (Fixed)
open WhirHonestQuerySchedule (Job)
open WhirNativeFractionAuxSender (packageAt)
open InputIndexedOracle (World)
open WhirGoldFour (K)
open WhirOtp (Memory)
open WhirNativeFractionTermPackage (residual)
open WhirNativeFractionTermLayout (reset)
noncomputable section

def stageRest (u : Fixed) (j : Job u) (w : World) (a : Memory) (z : K) :=
  residual a z (packageAt u j w)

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


def topData (u : Fixed) (j : Job u) (w : World) : WhirGkrTerminal.Data u.base.br :=
  (packageAt u j w).job.layout.left.data

def bottomData (u : Fixed) (j : Job u) (w : World) : WhirGkrTerminal.Data u.base.ks :=
  (packageAt u j w).job.layout.right.data

set_option maxHeartbeats 90000 in
theorem data (issued : value (start R0 Y) w = rs) (hit : Run w (guarded v rs) o ls)
    (hp : Pos) :
    (∃ f, topData FX J w = reset v.seed.base.job.layout.left.data f) ∧
    (∃ f, bottomData FX J w = reset v.seed.base.job.layout.right.data f) := by
  rw [chosenAt t x y v w rs o issued hit hp]
  let p := packageAt FX (WhirNativeFractionIssue.selected t x y v rs o hp) w
  exact ⟨⟨p.job.layout.left.data.bank.masked,rfl⟩,p.job.layout.right.data.bank.masked,rfl⟩

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionTermSelected
