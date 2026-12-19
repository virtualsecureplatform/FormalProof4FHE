module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionLedgerPackage

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionLedgerSender

open InputIndexedOracle (World)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestQuerySchedule (Job)
open WhirHonestStageRegistry (entry)
open WhirHonestRegistryReplay (key)
open WhirHonestCompleteInstalled (target)
open WhirNativeFractionInstalled (Blank)
open WhirNativeFractionFreeTables (Sparse)
open WhirNativeFractionLedgerPackage (Represents)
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
local notation "Ret" => WhirHonestRetarget.recipe Seed (Prod.fst (Prod.fst o)) (Prod.fst (Prod.snd o))

def actual (u : Fixed) (j : Job u) (w : World) (z : Parent)
    (p : WhirGkrCircuit.Plan u.base.br u.base.ks u.base.n u.base.m u.base.k) :=
  Represents (WhirPbsRelation.circuit (compiled (target aux l u w j)) z) p

local notation "D" => entry v.c.d v.c.fuel v.aux w

theorem written (issued : value (start R0 Y) w = rs) (hit : Run w (guarded v rs) o ls)
    (hp : Pos) (current : root z = key aux l FX w) (empty : Blank FX (rs 0))
    (blank : Sparse (D (Ret hp)).job.layout.plan) :
    actual aux l FX J w z (D (Ret hp)).job.layout.plan := by
  rw [chosenAt t x y v w rs o issued hit hp]
  exact WhirNativeFractionLedgerPackage.chosen aux l FX
    (WhirNativeFractionIssue.selected t x y v rs o hp) w z current empty blank

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionLedgerSender
