module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionMaskExtra
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskRequest

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionMaskHeads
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

open WhirHonestCompleteInstalled (selected)

open WhirHonestNativeMaskStage (put)
local notation "HL" => attach (put L iL) (Prod.fst bs)
local notation "JR" => attach (put R iR) (Prod.snd bs)
local notation "L2" => stage (branch HL) u (input HL)
local notation "R2" => stage (branch JR) v (input JR)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 40000 in
theorem unmasked : sample c.profile mem L2 R2 = sample c.profile mem L0 R0 :=
  WhirNativeFractionMaskExtra.together c.profile mem L2 L0 R2 R0
    (WhirNativeFractionMaskExtra.previous c.profile mem iL L bs.1 u rfl)
    (WhirNativeFractionMaskExtra.previous c.profile mem iR R bs.2 v rfl)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 50000 in
theorem observe (hp : Positions Seed u v) :
    Observes FX (Pick hp) w (sample c.profile mem L1 R1) := by
  refine (congrArg (Observes FX (Pick hp) w)
    (programs t x y a b h c.profile mem l r bs u v)).mp ?_
  have e := unmasked t x y a b h mem l r bs u v c iL iR
  refine (congrArg (Observes FX (Pick hp) w) e).mp ?_
  exact WhirNativeFractionMaskBridge.picked w FX (Pick hp) rfl rfl rfl

set_option maxHeartbeats 80000 in
theorem initial : Placed (WhirHonestNativeSeed.Recipe.seed V).base := by
  have l := WhirNativeFractionMaskFlat.allocation leftBook (query (left br a) (job a b).left)
  have r := WhirNativeFractionMaskFlat.allocation rightBook (query (right ks b) (job a b).right)
  exact ⟨⟨l.endAt,l.single,l.lanes⟩,⟨r.endAt,r.single,r.lanes⟩,
    WhirNativeFractionPbsSlots.left a b,WhirNativeFractionPbsSlots.right a b⟩

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionMaskHeads
