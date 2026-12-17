module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeReplay

@[expose] public section
/-! Establish arithmetic readiness for nonce search on the very same
oracle and registry as the sampled lookup writer. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeReady
open InputIndexedOracle NativeTranscript
open WhirFixedAssignment (Fixed compiled)
open WhirHonestCompiledFields (br ks)
open WhirHonestPackageSampler (left right)
open WhirHonestPackageRun (InputPlan)
open WhirHonestCompiledWriter (Valid)
open WhirHonestCompleteMine (Ready)
open WhirHonestLayout (Layout)
open WhirOodBinding (Auxiliary)
open WhirHonestCommitPlan (Fields)
open WhirHonestRecipeSelection (FirstOnly)
open WhirHonestStreamDesign (Request)
open WhirHonestCompleteCollect (base sampled)
open WhirHonestCompleteIssue (Static job assignment recipe)
open WhirHonestQueryInputs (fixed plans sources)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (u : Fixed) (x : InputPlan u) (w : World) (h : Fields u.base.index u.base.k)

def prepared := Ready aux l (compiled u) h.header u.aux (br u (left x)) (ks u (right x)) w

set_option maxHeartbeats 750000 in
theorem writer (first : FirstOnly l) (built : ∃ m n, Valid u x w aux l h m n) :
    prepared aux l u x w h := by
  obtain ⟨m,n,ok⟩ := built
  have a := WhirHonestCompiledWriter.verified u x w aux l h m n ok
  have b := WhirHonestCompiledGkr.verified _ _ _ _ _ _ a
  have c := WhirHonestCompiledPackage.verified _ _ _ _ _ _ b
  have d := WhirHonestCompiledFields.verified _ _ _ _ _ _ _ c
  have e := WhirHonestGenerated.verified _ _ _ _ _ _ _ d
  have f := WhirHonestRetryProver.verified _ _ _ _ _ _ _ e
  have i := WhirHonestArithmetic.verified _ _ _ _ _ _ _ f
  have j := WhirHonestBranches.verified _ _ _ _ _ _ _ i
  have k := WhirHonestHistograms.verified _ _ _ _ _ _ _ j
  have z := WhirHonestRegistered.verified _ _ _ _ _ _ _ k
  obtain ⟨mem,rows⟩ := z.base
  exact ⟨(WhirPbsTransfer.compiled _ _ z.sep rows).mpr z.right,z.lookup,
    WhirHonestClean.clean l first aux (compiled u) u.aux (br u (left x)) (ks u (right x)) w⟩

open WhirHonestCompleteInstalled (target selected)

variable (j : WhirHonestQuerySchedule.Job u)
def readyAt := prepared aux l (target aux l u w j) (selected u w j) w j.h

private theorem stage (first : FirstOnly l)
    (built : ∃ m n, Valid (target aux l u w j) (selected u w j) w aux l j.h m n) :
    readyAt aux l u w j :=
  writer aux l (target aux l u w j) (selected u w j) w j.h first built

set_option maxHeartbeats 550000 in
theorem sampledReady (r : Request) (ok : r.table.ready = true) (pre : Static r ok)
    (hit : sampled r ok w) :
    readyAt r.advice.aux r.layout (fixed (base r ok)) w (job r ok w) := by
  let a := base r ok
  exact stage r.advice.aux r.layout (fixed a) w (job r ok w) pre.first
    (WhirHonestCompleteInstalled.valid r.advice.aux r.layout (fixed a) w (plans a)
      (job r ok w) pre.attempts pre.route (sources a) pre.stable pre.result pre.first pre.sep r.fields hit)

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeReady
