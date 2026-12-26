module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionPbsSlice

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionPbsSender
open InputIndexedOracle (World)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestQuerySchedule (Job)
open WhirHonestStageRegistry (entry)
open WhirHonestRegistryReplay (key)
open WhirHonestCompleteInstalled (target)
open WhirAuxFork (Parent)
open WhirRootRegistration (root)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : WhirOodBinding.Auxiliary S R q g)
    (l : WhirHonestLayout.Layout) (w : World) (z : Parent)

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

open WhirStageAllocation (rightSlot)
open WhirNativeFractionPbsSlice (Captures)
open WhirNativeFractionPbsRun (rotations)
open WhirHonestCompleteInstalled (selected)
open WhirGkrCircuit (spec)
open WhirTerminalCircuit (built)
open WhirLiftTerminal (fill)
open WhirMultiplicity (circuit)

def actual (u : Fixed) (j : Job u) (w : World) (z : Parent) :=
  WhirPbsRelation.circuit (compiled (target aux l u w j)) z

local notation "J0" => v.seed.base.job

local notation "Pick" => WhirNativeFractionIssue.selected t x y v rs o

theorem fromJob (hp : Pos) (current : root z = key aux l FX w)
    (off : (rightSlot J0 v.seed.base.space).val = 262330) :
    Captures (actual aux l FX (Pick hp) w z) (rotations (FX).claim) := by
  let j := Pick hp
  let m := entry v.c.d v.c.fuel v.aux w (selected FX w j)
  have position : (rightSlot m.job m.space).val = 262330 := off
  let f := fun d : WhirLiftTerminal.Stage v.c.br v.c.ks v.c.n v.c.m v.c.k =>
    circuit (spec (built (fill d).layout))
  have same : actual aux l FX j w z =
      f (WhirHonestNativeMaskArithmetic.arithmetic FX j w) :=
    congrArg f (WhirHonestNativeMaskArithmetic.atRoot FX j w aux l z current)
  rw [same]
  exact WhirNativeFractionPbsSlice.installed m J0 (FX).claim v.aux
    ((WhirHonestQuerySchedule.fixed FX j).room j.key) position rfl rfl

theorem selectedRows (issued : value (start R0 Y) w = rs) (hit : Run w (guarded v rs) o ls)
    (hp : Pos) (current : root z = key aux l FX w)
    (off : (rightSlot J0 v.seed.base.space).val = 262330) :
    Captures (actual aux l FX J w z)
      (List.ofFn (fun i => NativePublic.switchScalar 2048 (x.mask i + y.mask i))) := by
  rw [chosenAt t x y v w rs o issued hit hp]
  exact fromJob aux l w z t x y v rs o hp current off

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionPbsSender
