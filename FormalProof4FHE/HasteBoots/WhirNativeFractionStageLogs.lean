module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionPointsAt

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionStageLogs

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

theorem sameLog (hp : Positions Recipe0 u v) :
    (exec (current U T hp) w).2 = (exec (both c.profile 9 mem L1 R1) w).2 := by
  change (exec (both c.profile 9 mem L0 R0) w).2 = _
  exact (viewed c.profile mem L0 R0 w).2.trans
    ((congrArg (fun z => (exec z w).2) (programs t x y a b h c.profile mem l r bs u v)).trans
      (viewed c.profile mem L1 R1 w).2.symm)

theorem installed (hp : Positions Recipe0 u v) {log : Log} {res}
    (ok : Run w (current U T hp) res log) :
    ∃ msgs, Run w (both c.profile 9 mem L1 R1) msgs log ∧
      (msgs.1.out,msgs.2.out) = (res.1.out,res.2.out) := by
  have run : exec (both c.profile 9 mem L0 R0) w = (some res,log) := ok
  have prf := viewed c.profile mem L0 R0 w
  rw [programs t x y a b h c.profile mem l r bs u v] at prf
  have same := prf.1
  have logs := prf.2
  exact WhirNativeFractionStageViewPair.recover (viewed c.profile mem L1 R1 w)
    (out := (res.1.out,res.2.out)) (Prod.ext
      (same.trans (congrArg (fun z => z.1.map (Prod.map Message.out Message.out)) run))
      (logs.symm.trans (congrArg Prod.snd run)))

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionStageLogs
