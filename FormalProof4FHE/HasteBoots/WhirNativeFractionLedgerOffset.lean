module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionLedgerSender

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionLedgerOffset

open InputIndexedOracle (World)
open WhirAuxFork (Parent)
open WhirLiftTerminal (fill)
open WhirTerminalCircuit (built)
open WhirStageReader (make)
noncomputable section
open WhirFixedAssignment (Fixed compiled)
open WhirHonestQuerySchedule (Job fixed plan)
open WhirHonestStageRegistry (entry)
open WhirHonestCompleteInstalled (target selected)
open WhirHonestReaderTape (recorded)
open WhirHonestRegistryReplay (key)
open WhirNativeFractionInstalled (Blank transported)
open WhirRootRegistration (root packets)

variable {S R : Type} {q g : ℕ} (aux : WhirOodBinding.Auxiliary S R q g)
    (layout : WhirHonestLayout.Layout) (u : Fixed) (j : Job u) (w : InputIndexedOracle.World)
    (z : WhirAuxFork.Parent)

local notation "E" => entry u.base.d u.base.fuel u.aux w
local notation "P" => plan u j
local notation "F" => fixed u j
local notation "A" => target aux layout u w j


theorem sameOffset (current : root z = key aux layout u w) :
    (WhirPbsRelation.circuit (compiled A) z).gm = (E P).job.layout.plan.template.gm := by
  have eq : (E (selected u w j)).job.layout.plan = (E P).job.layout.plan :=
    transported F w P (recorded F P w)
  let f := fun d : WhirLiftTerminal.Stage u.base.br u.base.ks u.base.n u.base.m u.base.k =>
    (built (fill d).layout).template.gm
  exact (congrArg f (WhirHonestNativeMaskArithmetic.atRoot u j w aux layout z current)).trans
    (congrArg (fun d => d.template.gm) eq)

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


def offset (u : Fixed) (j : Job u) (w : World) (z : Parent) :=
  (WhirPbsRelation.circuit (compiled (target aux layout u w j)) z).gm

theorem writtenOffset (issued : value (start R0 Y) w = rs) (hit : Run w (guarded v rs) o ls)
    (hp : Pos) (current : root z = key aux layout FX w) :
    offset aux layout FX J w z =
      (entry v.c.d v.c.fuel v.aux w (Ret hp)).job.layout.plan.template.gm := by
  rw [chosenAt t x y v w rs o issued hit hp]
  exact sameOffset aux layout FX (WhirNativeFractionIssue.selected t x y v rs o hp) w z current

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionLedgerOffset
