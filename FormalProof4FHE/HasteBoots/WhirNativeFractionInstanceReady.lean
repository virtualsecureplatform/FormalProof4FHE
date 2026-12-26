module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionInstanceAccepted
public import FormalProof4FHE.HasteBoots.WhirHonestNativeJoint
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskAvailable

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionInstanceReady
open InputIndexedOracle (World)
open NativeRootMessage (Digest)
open WhirPbsRows (Ciphertext)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeSeed (Recipe setup ready settings)
open WhirHonestCompleteCollect (base chosen sampled)
open WhirHonestQueryInputs (fixed plans)
open WhirHonestNativeInitial (guarded)
open WhirHonestNativeRecord (start)
open WhirHonestAdaptivePlan (value)
open WhirHonestFourRoots (Roots)
open WhirHonestRetarget (Positions)
open WhirNativeFractionIssue (Output selected current)
open WhirHonestLoop (Run)
open WhirHonestRegistryReplay (key)
open WhirHonestCompiledWriter (commitments)
open WhirHonestFixedSampling (bl dr)
open WhirFixedAssignment (compiled Fixed)
open WhirHonestStageRegistry (Ready)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRecipeSelection (FirstOnly)
open WhirOodBinding (Auxiliary)
open WhirHonestLayout (Layout)
noncomputable section

variable (t : Trusted) (x y : Ciphertext 728) (v : Recipe) (w : World)
    (rs : Roots) (o : Output v) {ls : List NativeTranscript.Observation}
local notation "R" => setup t x y v
local notation "Y" => ready t x y v
local notation "I" => base R Y
local notation "F" => fixed I
local notation "J" => chosen R Y w
local notation "Seed" => WhirHonestEncodedRecipe.recipe (WhirHonestNativeSeed.Recipe.seed v)
local notation "Pos" => Positions Seed (Prod.fst (Prod.fst o)) (Prod.fst (Prod.snd o))

open WhirHonestHeader (Header)
open WhirForkVerifier (Wire)
open WhirHonestCompleteResponse (rows config)
open WhirHonestNativeMaskAvailable (before)
open WhirHonestNativeMaskSubmit (updated)
open WhirHonestNativeJoint (after)
open WhirHonestNativeMaskIssue (available)
open WhirNativeFractionInstanceAccepted (accepted)

theorem readyFor (h : Header) (seed : Wire v.c.k) (hit : sampled R Y w) :
    available w F J (rows v.c) (R).layout h := by
  have used := (after R Y w (settings t x y v) hit h seed).2
  apply before w F J (rows v.c) (R).layout h seed
  rw [← updated w R Y (settings t x y v).first h seed]
  exact used

/-- Issuance and the two successful sampler paths establish validity,
the lookup identities and clean placement for the selected job. -/
theorem valid (h : Header) (seed : Wire v.c.k) (issued : value (start R Y) w = rs)
    (hit : Run w (guarded v rs) o ls) (hp : Pos)
    (success : ∃ msgs log, Run w (current v o hp) msgs log) :
    available w F J (rows v.c) (R).layout h := by
  have built := accepted t x y v w rs o issued hit hp success
  exact (readyFor t x y v w h seed built)

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionInstanceReady
