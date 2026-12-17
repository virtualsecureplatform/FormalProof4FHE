module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeRoute

@[expose] public section
/-! The initial commitment schedule and the checked branch producer
are independent of the two headers selected after branch production. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeInitial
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

open WhirHonestCompleteCoverage (producer)
open WhirHonestCompleteCollect (base)
open WhirHonestQueryInputs (fixed plans)
open WhirHonestGuardedProducer (checked)
open WhirHonestEncodedRecipe (recipe)
open WhirHonestNativeHeaders (updated unchanged)
open WhirHonestQueryPhases (task initial)
open WhirHonestStreamDesign (Request)
open WhirHonestFixedSampling (Task)
open WhirFixedAssignment (Fixed)
noncomputable section

def run (u : Fixed) (j : Task u) : Σ A : Type, WhirForkExecution.Check A :=
  ⟨_,checked u.base.d u.base.fuel 1 j.memory j.recipe j.fields j.roots j.left j.right⟩

def guarded (v : Recipe) (rs : Roots) :=
  let p := recipe v.seed
  checked v.c.d v.c.fuel 1 v.aux p v.fields rs p.base.job.layout.plan.left
    p.base.job.layout.plan.right

private theorem produced (r : Request) (ok : r.table.ready = true) (w : World) :
    let u := fixed (base r ok)
    let ps := plans (base r ok)
    producer r ok w = run u (task u ps r.fields (value (start r ok) w)) := by
  intro u ps
  unfold producer WhirHonestQuerySchedule.task WhirHonestAdaptivePlan.pick
    WhirHonestFixedSampling.program
  rw [WhirHonestAdaptivePlan.result]
  rfl

private theorem specialized (t : Trusted) (x y : Ciphertext 728) (v : Recipe) (rs : Roots) :
    let i := base (setup t x y v) (ready t x y v)
    run (fixed i) (task (fixed i) (plans i) (setup t x y v).fields rs) =
      ⟨_,guarded v rs⟩ := by
  rfl

theorem native (t : Trusted) (x y : Ciphertext 728) (v : Recipe) (w : World) :
    producer (setup t x y v) (ready t x y v) w =
      ⟨_,guarded v (value (start (setup t x y v) (ready t x y v)) w)⟩ :=
  (produced (setup t x y v) (ready t x y v) w).trans (specialized t x y v _)

variable (t : Trusted) (x y : Ciphertext 728)
    (c : Context) {b : Tables brSizes} {z : Tables ksSizes}
    (d : Data (br b)) (e : Data (ks z))
    (l : Stage (plan d e).left d 186) (r : Stage (plan d e).right e 25)
    (a first second : Memory) (bs : Input × Input)
local notation "V" => withHeads c d e l r a first second bs
local notation "B" => build c d e l r a first second
local notation "R" => setup t x y V
local notation "ok" => ready t x y V
local notation "Q" => setup t x y B
local notation "yes" => ready t x y B

theorem roots : start R ok = start Q yes := by
  unfold WhirHonestNativeRecord.start initial WhirHonestRootSchedule.pick
  rfl

theorem check (rs : Roots) : guarded V rs = guarded B rs :=
  unchanged c d e l r a first second rs bs (plan d e).left (plan d e).right

theorem same (w : World) : producer R ok w = producer Q yes w := by
  rw [native,native,roots,check]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeInitial
