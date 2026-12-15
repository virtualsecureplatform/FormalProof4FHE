module
public import FormalProof4FHE.HasteBoots.WhirHonestPreludePair

@[expose] public section
/-! Use the same source plans for the two generated lookup branches
and the sampled stage package. Discharge the prelude guard locally. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestPackagePrelude
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup branch Prelude before Allowed)
open WhirHonestPreludePair (Path Both par)
open WhirHonestLookupReady (Produced installed)
open WhirHonestPackageSampler (Recipe left right fill generate)
open WhirHonestPackageFields (Routes)
open WhirOtp (Memory)
open WhirStageReader (Spec Package)
open WhirPreludeAudit (Returns)
open WhirHonestLoop (Run)
open WhirTerminalMachine (Job)
noncomputable section

variable {s t : Setup} {n m k i pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}
    (pr : Digest) (fuel attempts : ℕ) (mode : Prelude s t i k)
    (w : World) (path : Path mode w) (a : Memory) (u : Recipe l z s t n m k)

structure Branches : Prop where
  br : Produced pr fuel attempts w (branch s path.start path.left) path.x
    u.base.job.layout.plan.left u.base.job.layout.left.data u.base.job.left a (left u) u.flags.left
  ks : Produced pr fuel attempts w (branch t path.start path.right) path.y
    u.base.job.layout.plan.right u.base.job.layout.right.data u.base.job.right a (right u) u.flags.right

variable {obs : List Observation} {pkg : Package l z s t n m k}

theorem both (branches : Branches pr fuel attempts mode w path a u)
    (routes : Routes u) (h : Run w (generate pr fuel a u) pkg obs) :
    Both pr fuel attempts mode w path pkg.job := by
  obtain ⟨out,run,rfl⟩ := (WhirHonestPackageSampler.exact_run pr fuel a u).mp h
  let p := fill u out
  obtain ⟨_,_,br,ks,_⟩ := (WhirHonestStagePair.split pr fuel a u.br u.ks
    (b := p.left.payload) (d := p.right.payload)).mp run
  have leftOK := installed pr fuel attempts w _ _ _ _ _ a (left u) u.flags.left
    p.left u.br branches.br (fun _ => rfl) rfl routes.1 br
  have rightOK := installed pr fuel attempts w _ _ _ _ _ a (right u) u.flags.right
    p.right u.ks branches.ks (fun _ => rfl) rfl routes.2 ks
  exact ⟨leftOK,rightOK⟩

variable (job : WhirAuxFork.Parent → Job s t n m k)

theorem checked (branches : Branches pr fuel attempts mode w path a u)
    (routes : Routes u) (h : Run w (generate pr fuel a u) pkg obs)
    (matchJob : pkg.job = job (par mode w path)) (allow : Allowed pr fuel attempts s t mode w) :
    Returns w (before pr fuel attempts s t (WhirPreludeObserved.guardMode pr fuel attempts mode job))
      (par mode w path,path.last.body) := by
  have ready := both pr fuel attempts mode w path a u branches routes h
  rw [matchJob] at ready
  exact WhirHonestPreludePair.checked pr fuel attempts mode w path job ready allow

end
end FormalProof4FHE.HasteBoots.WhirHonestPackagePrelude
