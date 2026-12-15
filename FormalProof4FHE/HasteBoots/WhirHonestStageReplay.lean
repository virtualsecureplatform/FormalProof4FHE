module
public import FormalProof4FHE.HasteBoots.WhirHonestStageSampler

@[expose] public section
/-! Replay the two typed requests at their exact frame boundaries,
using the observations already made by the stage sampler. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStageReplay
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirOtp (Memory)
open WhirStageReader (Spec Message pre gpSize bpSize)
open WhirHonestStageSampler (Plan generate replay)
open WhirHonestLoop (Run)
open WhirForkExecution (Passed scalar split returned)
open WhirGroundQueries (answer)
open WhirSharedMachine (shared)
open WhirLiftPhysical (tag)
open WhirStageTrial (betaTag)
open WhirPreludeCases (tape)
noncomputable section

variable {p r : ℕ} (cfg : Spec p r) (pr : Digest) (fuel : ℕ) (obs : List Observation)

def readAt (label : Input) (n : ℕ) (xs : Input) : K :=
  ((answer (scalar pr fuel label (xs.take n)) (tape obs)).map Prod.snd).getD 0

def gamma := readAt pr fuel obs tag (gpSize cfg)
def beta := readAt pr fuel obs betaTag (bpSize cfg pr)

variable {w : World} {msg : Message cfg}

theorem recovered (h : Passed w obs (replay cfg pr fuel msg) msg.out)
    (agree : ObservationReplay.Agrees (shared w) obs) :
    gamma cfg pr fuel obs (pre cfg msg) = msg.out.gamma.2 ∧
    beta cfg pr fuel obs (pre cfg msg) = msg.out.beta.2 := by
  obtain ⟨_,first,second,_⟩ := WhirStageReader.frameCuts cfg msg ⟨fuel,h⟩
  have run := (WhirStageAudit.replay agree).mpr h
  unfold replay WhirStageExecution.run at run
  obtain ⟨x,hx,h1⟩ := split run
  obtain ⟨y,hy,h2⟩ := split h1
  obtain ⟨t,_,h3⟩ := split h2
  obtain ⟨f,_,h4⟩ := split h3
  obtain ⟨g,_,h5⟩ := split h4
  have eq := returned h5
  have xeq : msg.out.gamma = x := congrArg WhirStageExecution.Trace.gamma eq.symm
  have yeq : msg.out.beta = y := congrArg WhirStageExecution.Trace.beta eq.symm
  rw [gamma,beta,readAt,readAt,first,second,xeq,yeq]
  unfold answer
  rw [hx.1,hy.1]
  exact ⟨rfl,rfl⟩

variable (a : Memory) (s : Plan cfg) {log : List Observation}

theorem truthful (h : Run w (generate cfg pr fuel a s) msg log) :
    ObservationReplay.Agrees (shared w) log := by
  have ok := (OracleProgram.run_replay (generate cfg pr fuel a s)).truthful (shared w)
  unfold Run at h
  rw [h] at ok
  exact ok

structure Reads (xs : Input) : Prop where
  first : cfg.gamma xs = gamma cfg pr fuel obs xs
  second : (cfg.base xs).beta = beta cfg pr fuel obs xs

theorem draws (h : Run w (generate cfg pr fuel a s) msg log)
    (sub : log.Sublist obs) (agree : ObservationReplay.Agrees (shared w) obs)
    (reader : Reads cfg pr fuel obs (pre cfg msg)) :
    WhirStageAudit.Draws pr fuel cfg msg w obs := by
  have old := WhirHonestStageSampler.passed cfg pr fuel a s h
  have run : Passed w obs (replay cfg pr fuel msg) msg.out := ⟨old.1,old.2.trans sub⟩
  have eq := recovered cfg pr fuel obs run agree
  exact ⟨run,reader.first.trans eq.1,reader.second.trans eq.2⟩

theorem localDraws (h : Run w (generate cfg pr fuel a s) msg log)
    (reader : Reads cfg pr fuel log (pre cfg msg)) :
    WhirStageAudit.Draws pr fuel cfg msg w log :=
  draws cfg pr fuel log a s h (List.Sublist.refl _) (truthful cfg pr fuel a s h) reader

/-- Instantiate the two challenge readers on an existing observation
log. This is a replay construction for the honest transcript. -/
def reader : Spec p r :=
  { cfg with gamma := gamma cfg pr fuel obs
             base := fun xs => {cfg.base xs with beta := beta cfg pr fuel obs xs} }

def plan : Plan (reader cfg pr fuel obs) :=
  ⟨s.src,s.head,s.middle,s.suffix,s.size,s.width⟩

def adapt (m : Message cfg) : Message (reader cfg pr fuel obs) :=
  ⟨m.head,m.values,m.cross,m.middle,m.suffix,m.out,m.rhs,m.headLen,m.midLen⟩

theorem adapted (h : Run w (generate cfg pr fuel a s) msg log) :
    Run w (generate (reader cfg pr fuel obs) pr fuel a (plan cfg pr fuel obs s))
      (adapt cfg pr fuel obs msg) log := by
  obtain ⟨eq,ok⟩ := (WhirHonestStageSampler.exact_run cfg pr fuel a s).mp h
  apply (WhirHonestStageSampler.exact_run _ _ _ _ _).mpr
  exact ⟨congrArg (adapt cfg pr fuel obs) eq,ok⟩

theorem recorded (h : Run w (generate cfg pr fuel a s) msg log)
    (sub : log.Sublist obs) (agree : ObservationReplay.Agrees (shared w) obs) :
    WhirStageAudit.Draws pr fuel (reader cfg pr fuel obs) (adapt cfg pr fuel obs msg) w obs :=
  draws _ pr fuel obs a _ (adapted cfg pr fuel obs a s h) sub agree ⟨rfl,rfl⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestStageReplay
