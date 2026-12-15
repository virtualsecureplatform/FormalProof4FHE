module
public import FormalProof4FHE.HasteBoots.WhirHonestCompiledGkr

@[expose] public section
/-! Serialize the lookup packets for a completed proof. The writer takes
four digests and performs no oracle operations of its own. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCommitPlan
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open NativeUsizeMessage (Usize)
open TranscriptFrame (Frame Valid)
open WhirLookupRegistration (Setup Start Packet Finish Prelude Allowed)
open WhirHonestHeader (Header)
open WhirHonestPreludePair (Path)
open WhirHonestPackageSampler (Recipe left right)
open WhirHonestBranchProducer (packet)
open WhirDeltaExecution (Built)
open WhirOtp (Memory)
open WhirStageReader (Spec)
noncomputable section

structure Gap where
  frames : List Frame
  valid : ∀ f ∈ frames, Valid f

structure Fields (i k : ℕ) where
  prior : Gap
  atIndex : prior.frames.length = i
  m : Usize
  br : Gap
  ks : Gap
  header : Header
  body : WhirMultiplicity.Body k

variable {s t : Setup} {n m k i pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}
    (pr : Digest) (fuel attempts : ℕ) (a : Memory) (u : Recipe l z s t n m k)
    (h : Fields i k) (v : Fin 4 → Digest)

def start : Start i := ⟨h.prior.frames,h.atIndex,h.prior.valid,h.m,v 0⟩

def context (gap : Gap) (d : Digest) : WhirDeltaParent.Parent :=
  ⟨h.prior.frames,h.m,v 0,gap.frames,d,h.prior.valid,gap.valid⟩

def first : Packet s :=
  let b := packet pr fuel (context h v h.br (v 1)) a (left u) u.flags.left
    u.base.job.layout.left.data u.base.job.left u.base.job.layout.plan.left
  ⟨h.br.frames,h.br.valid,v 1,b.top,b.layers⟩

def second : Packet t :=
  let b := packet pr fuel (context h v h.ks (v 2)) a (right u) u.flags.right
    u.base.job.layout.right.data u.base.job.right u.base.job.layout.plan.right
  ⟨h.ks.frames,h.ks.valid,v 2,b.top,b.layers⟩

def finish : Finish k :=
  ⟨h.header.prior,h.header.valid,(h.header.padding,h.header.cursor,h.header.gateCount),v 3,h.body⟩

def write : Prelude s t i k where
  initial := .pure (some (start h v,first pr fuel a u h v))
  second := fun _ _ _ => .pure (some (second pr fuel a u h v))
  finish := fun _ _ _ _ _ => .pure (some (finish h v))

variable (w : World) (x y : Built)

def path : Path (write pr fuel a u h v) w :=
  ⟨start h v,first pr fuel a u h v,x,second pr fuel a u h v,y,finish h v,rfl,rfl,rfl⟩

theorem allowed : Allowed pr fuel attempts s t (write pr fuel a u h v) w := True.intro

theorem matches_roots :
    WhirHonestPathHeader.Matches w (path pr fuel a u h v w x y) v :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem header_eq :
    WhirHonestPathHeader.header w (path pr fuel a u h v w x y) = h.header := rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestCommitPlan
