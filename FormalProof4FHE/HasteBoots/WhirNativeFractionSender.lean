module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionInstalled

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionSender

open InputIndexedOracle (World)
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
open WhirNativeFractionEmptyGates (compiledGates)
open WhirHonestTemplate (template)
open WhirHonestQuerySchedule (Job plan)
open WhirHonestStageRegistry (entry)
open WhirHonestRegistryReplay (key)
open WhirHonestPackageSampler (left right)
open WhirHonestCompleteInstalled (target)
open WhirHonestLayout (Layout)
open WhirOodBinding (Auxiliary)
open WhirHonestNativeSeed (Recipe setup ready)
open WhirHonestCompleteCollect (base chosen)
open WhirHonestQueryInputs (fixed plans space)
open WhirHonestNativeInitial (guarded)
open WhirHonestNativeRecord (start)
open WhirHonestAdaptivePlan (value)
open WhirHonestFourRoots (Roots)
open WhirHonestRetarget (Positions recipe)
open WhirNativeFractionIssue (Output selector selected choose)
open WhirHonestNativeChoose (generateFor)
open WhirHonestNativePublic (Trusted)
open WhirPbsRows (Ciphertext)
open WhirHonestLoop (Run)
open WhirNativeFractionInstalled (Blank senderGates senderPlans)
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
local notation "Ret" => recipe Seed (Prod.fst (Prod.fst o)) (Prod.fst (Prod.snd o))

theorem chosenAt (issued : value (start R Y) w = rs)
    (hit : Run w (guarded v rs) o ls) (hp : Pos) :
    J = selected t x y v rs o hp := by
  have first : WhirHonestQuerySchedule.task F (plans I) (R).advice.aux (R).layout (R).fields w =
      WhirHonestQueryPhases.task F (plans I) (R).fields rs := by
    rw [← issued]
    unfold WhirHonestQuerySchedule.task WhirHonestAdaptivePlan.pick WhirHonestFixedSampling.program
    rw [WhirHonestAdaptivePlan.result]
    rfl
  have go : Run w (generateFor v rs) o ls :=
    ((WhirHonestGuardedProducer.exact_run _ _ _ _ _ _ _ _ _ _).mp hit).1
  have succ : value (generateFor v rs) w = some o := congrArg Prod.fst go
  unfold chosen WhirHonestQuerySampling.selected WhirHonestQuerySchedule.chosen
  dsimp only
  rw [first]
  change selector t x y v rs (value (generateFor v rs) w) = _
  rw [succ,choose t x y v rs o hp]

variable {S T : Type} {q g : ℕ} (a : Auxiliary S T q g) (l : Layout)

def products (u : Fixed) (j : Job u) (w : World) : Fin (u.base.m+1) → WhirGateLayout.Gate :=
  (template (compiled (target a l u w j)) (key a l u w)).gates

def rotation (u : Fixed) (j : Job u) (w : World) : WhirHonestPointers.Plan u.base.br u.base.rl :=
  left (WhirHonestCompleteInstalled.selected u w j)

def switching (u : Fixed) (j : Job u) (w : World) : WhirHonestPointers.Plan u.base.ks u.base.rr :=
  right (WhirHonestCompleteInstalled.selected u w j)

theorem writtenGates (issued : value (start R Y) w = rs)
    (hit : Run w (guarded v rs) o ls) (hp : Pos) (empty : Blank F (rs 0)) :
    products a l F J w =
      compiledGates (entry v.c.d v.c.fuel v.aux w (Ret hp)).job.layout.plan := by
  rw [chosenAt t x y v w rs o issued hit hp]
  exact senderGates a l F w (selected t x y v rs o hp) empty

theorem writtenPlans (issued : value (start R Y) w = rs)
    (hit : Run w (guarded v rs) o ls) :
    rotation F J w = left Seed ∧ switching F J w = right Seed := by
  have hp := WhirNativeFractionIssued.positions v rs o hit
  rw [chosenAt t x y v w rs o issued hit hp]
  have h := senderPlans F w (selected t x y v rs o hp)
  have b := WhirHonestRetarget.plans Seed o.1.1 o.2.1 hp
  exact ⟨h.1.trans b.1,h.2.trans b.2⟩

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionSender
