module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionMaskHeads

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionMaskTraceAt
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

open WhirNativeFractionMaskHeads (observe initial)

theorem issuedTraces {log obs : Log} {msgs}
    (issued : value (start Req Ok) w = rs) (hit : Run w (guarded V rs) T obs)
    (hp : Positions Seed u v) (run : Run w (both c.profile 9 mem L1 R1) msgs log) :
    placed FX J0 w ∧ stageTrace FX J0 w = (msgs.1.out,msgs.2.out) := by
  have prior := initial t x y a b h mem l r bs c first second iL iR bl dr
  have got := WhirNativeFractionMaskPlaced.kept w t x y V rs T issued hit hp prior
  have eq := WhirNativeFractionSender.chosenAt t x y V w rs T issued hit hp
  have link := observe t x y a b h mem l r bs u v c first second o p w iL iR bl dr rs hp
  refine ⟨got,?_⟩
  rw [eq]
  exact sampledTrace FX (Pick hp) w rfl link (replay mem c.profile w L1 R1 run)

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionMaskTraceAt
