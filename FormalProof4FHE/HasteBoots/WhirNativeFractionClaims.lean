module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionDiagonals

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionClaims

open InputIndexedOracle (World)
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan Output)
open WhirHonestRegistryPlacement (install Within)
open WhirHonestQuerySchedule (Job fixed plan)
open WhirHonestStageRegistry (entry)
open WhirHonestRegistryReplay (key)
open WhirHonestReaderFixed (recipe)
open WhirHonestReaderTape (recorded)
open WhirHonestCompleteInstalled (target)
open WhirHonestLayout (Layout)
open WhirOodBinding (Auxiliary)
open WhirAuxFork (Parent)
open WhirRootRegistration (root)
open WhirHonestCompiled (spec)
open WhirMultiplicity (Lookup Registration)
open WhirNativeFractionInstalled (transported)
noncomputable section

abbrev Claims := Registration × Registration × WhirAuxWire.Pair
def view {n m k : ℕ} (x : Lookup n m k) : Claims := (x.br,x.ks,x.claims)

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (u : Fixed) (w : World) (z : Parent)

theorem selected (d : Digest) (pkg : Output u) (room : Within u d pkg) (current : root z = d) :
    view (spec (compiled (install u d pkg room)) z) =
      view (WhirGkrCircuit.spec pkg.job.layout.plan) := by
  let v := install u d pkg room
  let a := v.base.reg.template (root z)
  have eq : a = pkg := (WhirHonestRegistryUpdate.template u.base.reg pkg d (root z)).trans
    (ite_eq_left current)
  have basic : view (spec (compiled v) z) = view (WhirGkrCircuit.spec a.job.layout.plan) := rfl
  exact basic.trans (congrArg (fun p : Output u => view (WhirGkrCircuit.spec p.job.layout.plan)) eq)

variable (j : Job u)
local notation "F" => fixed u j
local notation "P" => plan u j
local notation "T" => recorded F P w
local notation "A" => target aux l u w j
local notation "K" => key aux l u w
local notation "E" => entry u.base.d u.base.fuel u.aux w

theorem compared (current : root z = K) :
    view (spec (compiled A) z) = view (WhirGkrCircuit.spec (E P).job.layout.plan) := by
  let f := WhirHonestReaderFixed.fixed T F
  let y := recipe T F P
  have h := selected f z (key aux l f w) (E y) ⟨le_rfl,le_rfl⟩ current
  exact h.trans (congrArg (fun p => view (WhirGkrCircuit.spec p)) (transported F w P T))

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

def actual (u : Fixed) (j : Job u) (w : World) (z : Parent) :=
  view (spec (compiled (target aux l u w j)) z)

theorem written (issued : value (start R0 Y) w = rs) (hit : Run w (guarded v rs) o ls)
    (hp : Pos) (current : root z = key aux l FX w) :
    actual aux l FX J w z =
      view (WhirGkrCircuit.spec (entry v.c.d v.c.fuel v.aux w (Ret hp)).job.layout.plan) := by
  rw [chosenAt t x y v w rs o issued hit hp]
  exact compared aux l FX w z (WhirNativeFractionIssue.selected t x y v rs o hp) current

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionClaims
