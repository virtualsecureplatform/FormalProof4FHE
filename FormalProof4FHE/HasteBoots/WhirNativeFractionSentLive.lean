module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionSentSample
public import FormalProof4FHE.HasteBoots.WhirNativeFractionStageLogs

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionSentLive

open InputIndexedOracle (Input World)
open NativeRootMessage (Digest)
open WhirHonestNativePublic (Trusted)
open WhirPbsRows (Ciphertext)
open WhirHonestNativeSources (Bound job brWords ksWords)
open WhirHonestNativeComparisons (br ks)
open WhirHonestNativeBanks (left right)
open WhirHonestNativeSchema (blind switchBank blind_member switch_member)
open WhirHonestNativePhysical (rows storage)
open WhirHonestNativeRegistry (smallRows)
open WhirHonestNativeStagePair (keyStorage rotation switching)
open WhirHonestNativeBlinding (install Blinding)
open WhirHonestNativeAnchor (attach)
open WhirHonestNativeStage (input branch)
open WhirHonestNativeProjection (query)
open WhirHonestNativeAllocation (equations gates)
open WhirHonestRequery (stage)
open WhirGkrLayout (Chain)
open WhirOtp (Memory)
open WhirNativeFractionPoint (retarget)
open WhirNativeFractionParameter (fixed)
open WhirNativeFractionStageView (program props)
open WhirNativeFractionStageViewPair (sample viewed)
open WhirHonestNativeBook renaming left → leftBook, right → rightBook
noncomputable section
variable (t : Trusted) (x y : Ciphertext 728) (a : Fin 18 → Digest) (b : Fin 25 → Digest)
    (h : Bound t x y a b) (pr : Digest) (mem : Memory)
    (l : Blinding 186) (r : Blinding 25) (bs : Input × Input)
local notation "L" => install l (rotation t x y a b h)
local notation "R" => install r (switching t x y a b h)
local notation "H" => attach L (Prod.fst bs)
local notation "J" => attach R (Prod.snd bs)

open WhirHonestNativeRoute (withHeads)
open WhirHonestNativeConfig (Context)
open WhirDeltaExecution (Built)
open WhirNativeFractionIssue (current)
open WhirHonestStagePair (both)
open WhirHonestStageSampler (Plan)
open WhirStageReader (Message)
open WhirHonestLoop (Run)
open WhirHonestRetarget (Positions)
open WhirHonestPhaseReplay (exec Log)
variable (c : Context) (first second : Memory) (w : World)
local notation "U" => withHeads c (blind a) (switchBank b) L R mem first second bs
local notation "Recipe0" => WhirHonestEncodedRecipe.recipe (WhirHonestNativeSeed.Recipe.seed U)

open WhirHonestNativeSeed (setup ready)
open WhirHonestCompleteCollect (sampled)
open WhirHonestFourRoots (Roots)
open WhirHonestAdaptivePlan (value)
open WhirHonestNativeRecord (start)
open WhirHonestNativeInitial (guarded)
open WhirHonestNativeConfig (build)
open WhirNativeFractionSentSample (initial stages)
open WhirNativeFractionIssued (positions)
local notation "V" => build c (blind a) (switchBank b) L R mem first second
local notation "S" => setup t x y U
local notation "Y" => ready t x y U
local notation "V0" => start (setup t x y V) (ready t x y V)

set_option maxHeartbeats 142000 in
theorem live (rs : Roots) (issued : value V0 w = rs) (sample : sampled S Y w) :
    ∃ u v o p ls, Run w (guarded V rs) ((u,o),(v,p)) ls ∧
      (value (both c.profile 9 mem
        (fixed leftBook (query (left br a) u) (rows t x y) l bs.1)
        (fixed rightBook (query (right ks b) v) (smallRows t x y) r bs.2)) w).isSome = true := by
  have st : value (start S Y) w = rs := by rw [WhirHonestNativeInitial.roots,issued]
  obtain ⟨⟨⟨u,o⟩,⟨v,p⟩⟩,ls,hit⟩ := initial t x y U w rs sample st
  have hp := positions U rs ((u,o),(v,p)) hit
  obtain ⟨out,log,go⟩ := stages t x y U w rs ((u,o),(v,p)) sample st hit hp
  obtain ⟨msgs,success,_⟩ := WhirNativeFractionStageLogs.installed t x y a b h mem l r bs u v
    c first second o p w hp go
  rw [WhirHonestNativeInitial.check] at hit
  refine ⟨u,v,o,p,ls,hit,?_⟩
  exact congrArg (fun z => Option.isSome z.1) success

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionSentLive
