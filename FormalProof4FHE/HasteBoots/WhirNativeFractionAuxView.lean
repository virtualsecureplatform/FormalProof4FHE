module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionAuxBranch

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionAuxView

open WhirGoldFour (K)
open WhirOtp (Memory eval pad Terms)
open WhirNativeFractionAuxGkr (headerForm mult)
open WhirNativeFractionAuxSplit (total)
open WhirNativeFractionAuxBranch (pairTerms columns)
open WhirNativeFractionAuxTerminal (terminals lifts)
open WhirNativeFractionAuxStage (checks masks)
open WhirNativeFractionAuxPackage (Represents compact)
open WhirNativeFractionPbsCharge (native)
open WhirGateLayout (Circuit)
open WhirLookupRegistration (Setup)
open WhirGkrCircuit (spec Plan)
open WhirStageReader (Spec Package make check)
noncomputable section

variable {n m k pl pr rl rr : ℕ} {l : Spec pl rl} {r : Spec pr rr} {br ks : Setup}
    (v : Package l r br ks n m k) (a : Memory) (z : K)

def pending := terminals a z v.job.layout +
  (lifts a z (make v) + masks a z v.job v.space
    (check _ v.left.payload) (check _ v.right.payload))

theorem read (c : Circuit n m k) (es : List ℕ) (rep : Represents c v es) :
    total a z c = eval a (pairTerms z v.job.layout.plan) + (native z es * pad a 0 +
      (mult a z (spec v.job.layout.plan) + pending v a z)) := by
  rw [rep,← columns,compact,checks,headerForm,pending]
  ac_rfl

open WhirFixedAssignment (Fixed)
open WhirHonestQuerySchedule (Job fixed plan)
open WhirNativeFractionAuxSender (packageAt)
open WhirHonestReaderTape (recorded)
open WhirHonestStageRegistry (entry)
open InputIndexedOracle (World)
open WhirNativeFractionInstalled (transported)
open WhirHonestCompleteInstalled (selected)
open WhirNativeFractionPbsSender (actual)
open WhirAuxFork (Parent)
open WhirNativeFractionAuxSender (describes)

variable (u : Fixed) (j : Job u) (w : World)

def layout : Plan u.base.br u.base.ks u.base.n u.base.m u.base.k :=
  (packageAt u j w).job.layout.plan

def rest := pending (packageAt u j w)
theorem kept : layout u j w =
    (entry u.base.d u.base.fuel u.aux w (plan u j)).job.layout.plan :=
  transported (fixed u j) w (plan u j) (recorded (fixed u j) (plan u j) w)

theorem selectedTerms {S R : Type} {q g : ℕ} (aux : WhirOodBinding.Auxiliary S R q g)
    (cfg : WhirHonestLayout.Layout) (p : Parent) (es : List ℕ)
    (rep : describes aux cfg u j w p es) :
    total a z (actual aux cfg u j w p) =
      eval a (pairTerms z (layout u j w)) +
        (native z es * pad a 0 + (mult a z (spec (layout u j w)) + rest u j w a z)) :=
  read (packageAt u j w) a z _ _ rep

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


local notation "Ret" => WhirHonestRetarget.recipe Seed (Prod.fst (Prod.fst o)) (Prod.fst (Prod.snd o))
theorem selectedPlan (issued : value (start R0 Y) w = rs) (hit : Run w (guarded v rs) o ls)
    (hp : Pos) :
    layout FX J w = (entry v.c.d v.c.fuel v.aux w (Ret hp)).job.layout.plan := by
  rw [chosenAt t x y v w rs o issued hit hp]
  exact kept FX (WhirNativeFractionIssue.selected t x y v rs o hp) w

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionAuxView
