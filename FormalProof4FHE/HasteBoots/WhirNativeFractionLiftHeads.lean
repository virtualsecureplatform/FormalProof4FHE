module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionLiftRegistered

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionLiftHeads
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
    (u : Chain (WhirHonestNativeLookup.br br) equations gates)
    (v : Chain (WhirHonestNativeLookup.ks ks) equations gates)
local notation "L" => install l (rotation t x y a b h)
local notation "R" => install r (switching t x y a b h)
local notation "H" => attach L (Prod.fst bs)
local notation "J" => attach R (Prod.snd bs)
local notation "L0" => stage (branch H) u (input H)
local notation "R0" => stage (branch J) v (input J)
local notation "L1" => fixed leftBook (query (left br a) u) (rows t x y) l (Prod.fst bs)
local notation "R1" => fixed rightBook (query (right ks b) v) (smallRows t x y) r (Prod.snd bs)

open WhirNativeFractionPointsAt (programs)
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
variable (c : Context) (first second : Memory) (o p : Built) (w : World)

open WhirHonestNativeMaskRequest (configured)
open WhirHonestNativeMaskStage (Init)
open WhirTableInput (Side)
open WhirHonestNativeSeed (setup ready)
open WhirHonestCompleteCollect (base chosen)
open WhirHonestStagePair (both)
open WhirNativeFractionMaskSelected (Observes sampledTrace)
open WhirNativeFractionMaskPlaced (stageTrace placed)
open WhirNativeFractionMaskPackage (Placed)
open WhirNativeFractionMaskTrace (replay)
open WhirHonestAdaptivePlan (value)
open WhirHonestNativeRecord (start)
open WhirHonestNativeInitial (guarded)
open WhirHonestFourRoots (Roots)
variable (iL iR : Init) (bl : Side 41) (dr : Side 25) (rs : Roots)
local notation "V" => configured c (blind a) (switchBank b) L R mem first second bs iL iR bl dr
local notation "T" => ((u,o),(v,p))
local notation "Seed" => WhirHonestEncodedRecipe.recipe (WhirHonestNativeSeed.Recipe.seed V)
local notation "Req" => setup t x y V
local notation "Ok" => ready t x y V
local notation "FX" => WhirHonestQueryInputs.fixed (base Req Ok)
local notation "J0" => chosen Req Ok w
local notation "Pick" => WhirNativeFractionIssue.selected t x y V rs T

open WhirNativeFractionLiftStored (Both)
open WhirNativeFractionLiftRoute (firstRow)
open WhirNativeFractionLiftSelected (kept routes)
open WhirHonestNativePhysical (route)

theorem normalized (i : Fin 18) (j : Fin 8) :
    (route i j).map Fin.val = WhirNativeFractionLiftRoute.rotation i.val j.val := by
  unfold route WhirNativeFractionLiftRoute.rotation
  split <;> rfl

theorem packed (i : Fin 18) (j : Fin (WhirHonestNativePacked.blocks (left br a) (job a b).left)) :
    ((storage t x y a b).location i j).map Fin.val =
      WhirNativeFractionLiftRoute.rotation i.val j.val :=
  normalized i (j.cast (WhirHonestNativePhysical.height a b))

set_option maxHeartbeats 70000 in
theorem initial : Both (WhirHonestNativeSeed.Recipe.seed V).base := by
  exact ⟨WhirNativeFractionLiftRegistered.registered (left br a) (job a b).left
    (blind a).columns (brWords t x y a b) (storage t x y a b) h.rotation
    (fun _ _ => blind_member a _) l iL bs.1 _ (packed t x y a b),
    WhirNativeFractionLiftRegistered.registered (right ks b) (job a b).right
    (switchBank b).columns (ksWords t x y a b) (keyStorage t x y a b) h.switching
    (fun _ _ => switch_member b _) r iR bs.2 _ (fun _ _ => rfl)⟩

theorem installed {obs : Log}
    (issued : value (start Req Ok) w = rs) (hit : Run w (guarded V rs) T obs)
    (hp : Positions Seed u v) : routes FX J0 w :=
  kept w t x y V rs T issued hit hp (initial t x y a b h mem l r bs c first second iL iR bl dr)

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionLiftHeads
