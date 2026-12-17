module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteWritten

@[expose] public section
/-! Transport both challenge prefixes across payload sampling and the
arithmetic package writer, including the installed reader payloads. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativePacketHeads
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirOtp (Memory)
open WhirLookupRegistration (Setup Branch branch)
open WhirStageReader (Spec Package)
open WhirHonestPackageSampler (Recipe generate left right assemble fill)
open WhirHonestChainWriter (write)
open WhirHonestLoop (Run)
open WhirHonestCompleteAnchor (Includes)
noncomputable section

variable {s t : Setup} {n m k pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}
    (pr : Digest) (fuel attempts : ℕ) (a : Memory) (u : Recipe l z s t n m k)
    (w : World) (b : Branch s) (d : Branch t)

def Anchored :=
  Includes pr fuel attempts w b (write u.base.job.layout.plan.left a (left u) u.flags.left) u.br.head ∧
  Includes pr fuel attempts w d (write u.base.job.layout.plan.right a (right u) u.flags.right) u.ks.head

theorem transport (pkg : Package l z s t n m k) (obs : List Observation)
    (run : Run w (generate pr fuel a u) pkg obs)
    (heads : Anchored pr fuel attempts a u w b d) :
    Includes pr fuel attempts w b pkg.job.layout.plan.left pkg.left.payload.head ∧
    Includes pr fuel attempts w d pkg.job.layout.plan.right pkg.right.payload.head := by
  obtain ⟨out,h,rfl⟩ := (WhirHonestPackageSampler.exact_run pr fuel a u).mp run
  obtain ⟨xs,ys,hb,hd,_⟩ := (WhirHonestStagePair.split pr fuel a u.br u.ks
    (b := out.1) (d := out.2)).mp h
  have el : out.1.head = u.br.head := congrArg (fun msg => msg.head)
    ((WhirHonestStageSampler.exact_run _ pr fuel a u.br).mp hb).1
  have er : out.2.head = u.ks.head := congrArg (fun msg => msg.head)
    ((WhirHonestStageSampler.exact_run _ pr fuel a u.ks).mp hd).1
  have eq := WhirHonestPackageWriter.payloads a (fill u out) (left u) (right u) u.flags
  unfold assemble
  rw [eq.1,eq.2]
  unfold Anchored at heads
  rw [← el,← er] at heads
  exact heads

open WhirHonestCompiledWriter (Valid trace)
open WhirHonestCompleteWritten (Headers)
open WhirHonestPackageRun (InputPlan)
open WhirHonestCommitPlan (Fields)
open WhirDeltaExecution (Built)

theorem installed (v : WhirFixedAssignment.Fixed) (x : InputPlan v)
    {S R : Type} {q g : ℕ} (aux : WhirOodBinding.Auxiliary S R q g)
    (layout : WhirHonestLayout.Layout) (h : Fields v.base.index v.base.k) (i j : Built)
    (ok : Valid v x w aux layout h i j)
    (heads : let p := trace v x w aux layout h i j
             Anchored v.base.d v.base.fuel v.base.attempts v.aux x w
               (branch v.base.br p.start p.left) (branch v.base.ks p.start p.right)) :
    Headers v x w aux layout h i j := by
  obtain ⟨obs,hp⟩ := ok.packageRun
  exact transport _ _ _ _ x w _ _ _ obs hp heads

end
end FormalProof4FHE.HasteBoots.WhirHonestNativePacketHeads
