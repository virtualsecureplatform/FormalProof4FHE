module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteAnchor

@[expose] public section
/-! Obtain both layer functions directly from the populated stage package. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteAligned
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup Prelude branch)
open WhirHonestPreludePair (Path)
open WhirHonestPackagePrelude (Branches)
open WhirHonestPackageSampler (Recipe left right fill generate)
open WhirHonestPackageFields (Routes)
open WhirOtp (Memory)
open WhirStageReader (Spec Package)
open WhirHonestLoop (Run)
open WhirHonestCompleteAnchor (layers)
open WhirGkrLink (segment)
open WhirTerminalWire (session)
noncomputable section

variable {s t : Setup} {n m k i pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}
    (pr : Digest) (fuel attempts : ℕ) (mode : Prelude s t i k)
    (w : World) (path : Path mode w) (a : Memory) (u : Recipe l z s t n m k)
    {obs : List Observation} {pkg : Package l z s t n m k}

theorem aligned (branches : Branches pr fuel attempts mode w path a u)
    (routes : Routes u) (h : Run w (generate pr fuel a u) pkg obs) :
    (branch s path.start path.left).layers = segment pr fuel (session pkg.job.layout.left.data pkg.job.left) ∧
    (branch t path.start path.right).layers = segment pr fuel (session pkg.job.layout.right.data pkg.job.right) := by
  obtain ⟨out,run,rfl⟩ := (WhirHonestPackageSampler.exact_run pr fuel a u).mp h
  let p := fill u out
  obtain ⟨_,_,br,ks,_⟩ := (WhirHonestStagePair.split pr fuel a u.br u.ks
    (b := p.left.payload) (d := p.right.payload)).mp run
  exact ⟨layers pr fuel attempts w _ _ _ _ _ a (left u) u.flags.left
    p.left u.br branches.br (fun _ => rfl) rfl routes.1 br,
    layers pr fuel attempts w _ _ _ _ _ a (right u) u.flags.right
    p.right u.ks branches.ks (fun _ => rfl) rfl routes.2 ks⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteAligned
