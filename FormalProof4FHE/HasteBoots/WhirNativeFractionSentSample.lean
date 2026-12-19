module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionInstanceAccepted
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteCoverage

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionSentSample
open InputIndexedOracle (World)
open WhirPbsRows (Ciphertext)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeSeed (Recipe setup ready settings)
open WhirHonestCompleteCollect (base chosen sampled)
open WhirHonestNativeInitial (guarded)
open WhirHonestNativeRecord (start)
open WhirHonestAdaptivePlan (value)
open WhirHonestFourRoots (Roots)
open WhirHonestRetarget (Positions)
open WhirNativeFractionIssue (Output current)
open WhirHonestLoop (Run)
noncomputable section
variable (t : Trusted) (x y : Ciphertext 728) (v : Recipe) (w : World)
    (rs : Roots)
local notation "R" => setup t x y v
local notation "Y" => ready t x y v
local notation "Seed" => WhirHonestEncodedRecipe.recipe (WhirHonestNativeSeed.Recipe.seed v)

theorem initial (sample : sampled R Y w) (issued : value (start R Y) w = rs) :
    ∃ o log, Run w (guarded v rs) o log := by
  have done := WhirHonestCompleteCoverage.branch R Y w (settings t x y v).first sample
  rw [WhirHonestNativeInitial.native t x y v w,issued] at done
  exact done

variable (o : Output v) {ls : List NativeTranscript.Observation}

theorem stages (sample : sampled R Y w) (issued : value (start R Y) w = rs)
    (hit : Run w (guarded v rs) o ls) (hp : Positions Seed o.1.1 o.2.1) :
    ∃ msgs log, Run w (current v o hp) msgs log := by
  have good := sample.ready
  rw [WhirNativeFractionSender.chosenAt t x y v w rs o issued hit hp] at good
  unfold current
  exact (WhirHonestStagePair.succeeds _ _ _ _ _).mpr good

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionSentSample
