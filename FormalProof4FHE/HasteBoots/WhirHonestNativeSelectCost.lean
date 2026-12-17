module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeSelect

@[expose] public section
/-! All executions pay for four roots and at most two bounded branches. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeSelectCost
open InputIndexedOracle NativeTranscript
open WhirHonestNativeStage (Stage seed)
open WhirHonestNativeLookup (Tables brSizes ksSizes br ks)
open WhirHonestNativeJob (plan)
open WhirHonestNativeConfig (Context build)
open WhirHonestNativeSeed (Recipe setup ready settings)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeRoute (withHeads)
open WhirHonestAdaptivePlan (value cost)
open WhirHonestNativeRecord (start)
open WhirHonestFourRoots (Roots)
open WhirGkrTerminal (Data)
open WhirPbsRows (Ciphertext)
open WhirOtp (Memory)
open OracleProgram (Program)

open WhirHonestNativeInitial (guarded)
open WhirHonestNativeSelect (choose select)
open WhirHonestNativeBounds (work)
open WhirLookupRegistration (monitored)
open WhirSharedMachine (shared)
open WhirHonestEncodedRecipe (recipe)
noncomputable section

theorem initial (t : Trusted) (x y : Ciphertext 728) (v : Recipe) (w : World) :
    cost (start (setup t x y v) (ready t x y v)) w = 262140 := by
  unfold cost WhirHonestNativeRecord.start WhirHonestQueryPhases.initial
  rw [← WhirHonestFourRoots.standalone]
  exact (WhirHonestRootSchedule.exact_run _ _ _ _ _ _ w WhirHonestRecipeSelection.single).2

variable (t : Trusted) (x y : Ciphertext 728)
    (c : Context) {b : Tables brSizes} {z : Tables ksSizes}
    (d : Data (br b)) (e : Data (ks z))
    (l : Stage (plan d e).left d 186) (r : Stage (plan d e).right e 25)
    (a first second : Memory)
local notation "B" => build c d e l r a first second

private theorem preserve {A Z : Type} (p : Program A) (f : List Observation → A → Z)
    (w : World) : cost (WhirLookupRegistration.monitor p f) w = cost p w := by
  unfold cost
  rw [monitored]

theorem branches (rs : Roots) (w : World) :
    cost (choose c d e l r a first second rs) w ≤ 193646 := by
  rw [choose,preserve]
  unfold guarded
  simp only [WhirHonestGuardedProducer.checked,preserve]
  refine Nat.le_trans (WhirHonestProducerCost.pair (B).c.d (B).c.fuel 1 (shared w) (B).aux
    (recipe (B).seed) (B).fields rs (recipe (B).seed).base.job.layout.plan.left
    (recipe (B).seed).base.job.layout.plan.right) ?_
  exact Nat.add_le_add (work _) (work _)

theorem total (w : World) :
    cost (select t x y c d e l r a first second) w ≤ 455786 := by
  rw [select,WhirHonestAdaptivePlan.charge,initial]
  exact Nat.add_le_add_left (branches c d e l r a first second _ w) _

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeSelectCost
