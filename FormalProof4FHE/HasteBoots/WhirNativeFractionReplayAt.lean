module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionStageLogs

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionReplayAt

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
local notation "U" => withHeads c (blind a) (switchBank b) L R mem first second bs
local notation "T" => ((u,o),(v,p))
local notation "Recipe0" => WhirHonestEncodedRecipe.recipe (WhirHonestNativeSeed.Recipe.seed U)

open WhirHonestNativeSeed (setup ready)
open WhirHonestNativeRecord (start issue codec pack)
open WhirHonestAdaptivePlan (value cost)
open WhirHonestNativeReplies (replies)
open WhirHonestFourRoots (Roots)
open WhirHonestNativeInitial (guarded)
open WhirHonestNativeConfig (build)
open WhirSharedMachine (shared)
open WhirNativeFractionStageLogs (sameLog)
open WhirNativeFractionSelect (recorded)
variable (roots : Roots) (log : Log)
local notation "V" => build c (blind a) (switchBank b) L R mem first second
local notation "P" => start (setup t x y V) (ready t x y V)
local notation "Guard" => guarded V roots
local notation "Request" => setup t x y U
local notation "Y" => ready t x y U
local notation "Two" => both (WhirHonestNativeConfig.Context.profile c) 9 mem L1 R1

theorem atHeaders (issued : value P w = roots) (hit : Run w Guard T log) :
    value (issue Request Y) w = codec.encode (pack roots) ++ replies Guard (shared w) ++
        replies Two (shared w) ∧
      cost (issue Request Y) w = cost P w + cost Guard w + cost Two w := by
  obtain ⟨hp,bytes,charge⟩ := recorded t x y c (blind a) (switchBank b) L R mem first second
    roots w bs issued hit
  have same := sameLog t x y a b h mem l r bs u v c first second o p w hp
  have msg : replies (current U T hp) (shared w) = replies Two (shared w) :=
    congrArg (List.flatMap WhirHonestNativeReplies.bytesOf) same
  have bill : cost (current U T hp) w = cost Two w := congrArg List.length same
  have msgEq := congrArg (fun z => codec.encode (pack roots) ++ replies Guard (shared w) ++ z) msg
  have billEq := congrArg (fun n => cost P w + cost Guard w + n) bill
  exact ⟨Eq.trans bytes msgEq,Eq.trans charge billEq⟩

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionReplayAt
