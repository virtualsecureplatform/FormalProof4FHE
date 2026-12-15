module
public import FormalProof4FHE.HasteBoots.WhirHonestCompiledWriter

@[expose] public section
/-! Honest stage readers computed from the same response function as
the sampler. Their definitions do not require a completed transcript. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWorldReader
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirStageReader (Spec Message pre gpSize bpSize resize)
open WhirHonestStageSampler (replay)
open WhirHonestStageReplay (Reads recovered)
open WhirForkExecution (Passed scalar split returned)
open WhirGroundQueries (answer)
open WhirSharedMachine (shared)
open WhirLiftPhysical (tag)
open WhirStageTrial (betaTag)
noncomputable section

variable {p r : ℕ} (cfg : Spec p r) (pr : Digest) (fuel : ℕ) (w : World)

def readAt (label : Input) (n : ℕ) (xs : Input) : K :=
  ((answer (scalar pr fuel label (xs.take n)) w).map Prod.snd).getD 0

def gamma := readAt pr fuel w tag (gpSize cfg)
def beta := readAt pr fuel w betaTag (bpSize cfg pr)

def reader : Spec p r :=
  {cfg with gamma := gamma cfg pr fuel w
            base := fun xs => {cfg.base xs with beta := beta cfg pr fuel w xs}}

structure Configured : Prop where
  first : cfg.gamma = gamma cfg pr fuel w
  second : ∀ xs, (cfg.base xs).beta = beta cfg pr fuel w xs

theorem configured : Configured (reader cfg pr fuel w) pr fuel w := ⟨rfl,fun _ => rfl⟩

theorem resized {q : ℕ} (h : p = q) (ok : Configured cfg pr fuel w) :
    Configured (resize cfg h) pr fuel w := by
  subst q
  exact ok

variable {msg : Message cfg} {obs : List Observation}

theorem sampled (h : Passed w obs (replay cfg pr fuel msg) msg.out) :
    gamma cfg pr fuel w (pre cfg msg) = msg.out.gamma.2 ∧
    beta cfg pr fuel w (pre cfg msg) = msg.out.beta.2 := by
  obtain ⟨_,first,second,_⟩ := WhirStageReader.frameCuts cfg msg ⟨fuel,h⟩
  unfold replay WhirStageExecution.run at h
  obtain ⟨x,hx,h1⟩ := split h
  obtain ⟨y,hy,h2⟩ := split h1
  obtain ⟨_,_,h3⟩ := split h2
  obtain ⟨_,_,h4⟩ := split h3
  obtain ⟨_,_,h5⟩ := split h4
  have eq := returned h5
  have xeq : msg.out.gamma = x := congrArg WhirStageExecution.Trace.gamma eq.symm
  have yeq : msg.out.beta = y := congrArg WhirStageExecution.Trace.beta eq.symm
  rw [gamma,beta,readAt,readAt,first,second,xeq,yeq]
  unfold answer
  rw [hx.1,hy.1]
  exact ⟨rfl,rfl⟩

theorem reads (ok : Configured cfg pr fuel w)
    (h : Passed w obs (replay cfg pr fuel msg) msg.out)
    (agree : ObservationReplay.Agrees (shared w) obs) :
    Reads cfg pr fuel obs (pre cfg msg) := by
  obtain ⟨g,b⟩ := sampled cfg pr fuel w h
  obtain ⟨x,y⟩ := recovered cfg pr fuel obs h agree
  exact ⟨(congrFun ok.first _).trans (g.trans x.symm),(ok.second _).trans (b.trans y.symm)⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestWorldReader
