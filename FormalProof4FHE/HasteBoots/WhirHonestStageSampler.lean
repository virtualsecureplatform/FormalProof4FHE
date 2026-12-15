module
public import FormalProof4FHE.HasteBoots.WhirHonestRetryProver

@[expose] public section
/-! Sample stage challenges in order. The cross frame follows gamma,
and the suffix may use the mask value computed after the row draws. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStageSampler
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirOtp (Memory)
open WhirStageReader (Spec Message)
open WhirStageWire (rowFrame crossFrame)
open WhirHonestPayload (Source values cross)
open WhirStageExecution (Trace coefficients)
open WhirForkExecution (Series Check next scalar)
open WhirHonestLoop (Run parts done pure_run)
open WhirGamma (firstTag secondTag)
open WhirLiftPhysical (tag)
open WhirStageTrial (betaTag)
noncomputable section

variable {p r : ℕ} (cfg : Spec p r)

structure Plan where
  src : Source cfg.book
  head : Input
  middle : K → K → Input
  suffix : K → K → Series r → K → Input
  size : head.length = cfg.headBytes
  width : ∀ x y, (middle x y).length = cfg.middleBytes

variable (pr : Digest) (fuel : ℕ) (a : Memory) (s : Plan cfg)

def rhs (x y : K) (t : Series r) :=
  WhirOtp.eval a (WhirStageAllocation.mask cfg.book cfg.alloc cfg.off cfg.cap
    (values cfg.book s.src a) (cross cfg.book s.src a x) x y t.xs 0).ts

def message (out : Trace r) : Message cfg :=
  let x := out.gamma.2
  let y := out.beta.2
  let z := rhs cfg a s x y out.fold
  ⟨s.head,values cfg.book s.src a,cross cfg.book s.src a x,s.middle x y,
    s.suffix x y out.fold z,out,z,s.size,s.width x y⟩

def generate : Check (Message cfg) :=
  next (scalar pr fuel tag (s.head ++ rowFrame cfg.shape (values cfg.book s.src a))) fun x =>
  next (scalar pr fuel betaTag (x.1 ++ crossFrame cfg.shape (cross cfg.book s.src a x.2))) fun y =>
  next (coefficients pr fuel r (y.1 ++ s.middle x.2 y.2)) fun t =>
  let z := rhs cfg a s x.2 y.2 t
  next (scalar pr fuel firstTag (t.post ++ s.suffix x.2 y.2 t z)) fun first =>
  next (scalar pr fuel secondTag first.1) fun second =>
  .pure (some (message cfg a s ⟨x,y,t,first,second⟩))

def replay (msg : Message cfg) :=
  WhirStageExecution.run pr fuel msg.head msg.values msg.cross msg.middle msg.suffix r

variable {w : World} {log : List Observation} {msg : Message cfg}

theorem exact_run :
    Run w (generate cfg pr fuel a s) msg log ↔
      msg = message cfg a s msg.out ∧ Run w (replay cfg pr fuel msg) msg.out log := by
  constructor
  · intro h
    unfold generate at h
    obtain ⟨x,l0,r0,hx,h0,rfl⟩ := parts h
    obtain ⟨y,l1,r1,hy,h1,rfl⟩ := parts h0
    obtain ⟨t,l2,r2,ht,h2,rfl⟩ := parts h1
    obtain ⟨f,l3,r3,hf,h3,rfl⟩ := parts h2
    obtain ⟨g,l4,r4,hg,h4,rfl⟩ := parts h3
    obtain ⟨rfl,rfl⟩ := done h4
    refine ⟨rfl,?_⟩
    rw [replay,WhirStageExecution.run]
    exact WhirHonestLoop.join hx (WhirHonestLoop.join hy (WhirHonestLoop.join ht
      (WhirHonestLoop.join hf (WhirHonestLoop.join hg (pure_run _ _)))))
  · rintro ⟨e,h⟩
    rw [replay,WhirStageExecution.run] at h
    obtain ⟨x,l0,r0,hx,h0,rfl⟩ := parts h
    obtain ⟨y,l1,r1,hy,h1,rfl⟩ := parts h0
    obtain ⟨t,l2,r2,ht,h2,rfl⟩ := parts h1
    obtain ⟨f,l3,r3,hf,h3,rfl⟩ := parts h2
    obtain ⟨g,l4,r4,hg,h4,rfl⟩ := parts h3
    obtain ⟨eq,rfl⟩ := done h4
    rw [← eq] at e
    subst msg
    rw [generate]
    exact WhirHonestLoop.join hx (WhirHonestLoop.join hy (WhirHonestLoop.join ht
      (WhirHonestLoop.join hf (WhirHonestLoop.join hg (pure_run _ _)))))

theorem passed (h : Run w (generate cfg pr fuel a s) msg log) :
    WhirForkExecution.Passed w log (replay cfg pr fuel msg) msg.out := by
  have run := ((exact_run cfg pr fuel a s).mp h).2
  unfold Run at run
  rw [WhirForkExecution.Passed,run]
  exact ⟨rfl,List.Sublist.refl _⟩

theorem mask (h : Run w (generate cfg pr fuel a s) msg log) :
    msg.rhs = WhirOtp.eval a (WhirStageReader.check cfg msg).ts := by
  rw [((exact_run cfg pr fuel a s).mp h).1]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestStageSampler
