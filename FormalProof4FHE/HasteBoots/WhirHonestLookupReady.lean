module
public import FormalProof4FHE.HasteBoots.WhirHonestBranchProducer

@[expose] public section
/-! Link an independently generated lookup branch to the terminal
message installed by the stage writer. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestLookupReady
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup Branch verify)
open WhirGkrLayout (Chain)
open WhirGkrTerminal (Data)
open WhirOtp (Memory)
open WhirHonestPointers (Plan Routed)
open WhirHonestChainWriter (Flags write)
open WhirHonestBranchProducer (produce packet)
open WhirHonestTerminalWriter (suffix)
open WhirTerminalWire (Message Logged)
open WhirHonestLoop (Run)
open WhirDeltaExecution (Built)
open WhirPreludeTrace (events)
open WhirPreludeAudit (Returns)
open WhirStageReader (Spec)
noncomputable section

variable {s : Setup} {n m r : ℕ} (pr : Digest) (fuel attempts : ℕ) (w : World)
    (b : Branch s) (out : Built) (c : Chain s n m) (d : Data s) (msg : Message d)

structure Ready : Prop where
  accepted : Returns w (verify s pr fuel attempts b) out
  logged : Logged d msg pr fuel attempts w (events w (verify s pr fuel attempts b)) b out c

variable (a : Memory) (x : Plan s r) (f : Flags s)

def Produced :=
  ∃ (seed : Chain s n m) (log : List Observation), Run w (produce pr fuel attempts b.parent seed a x f d msg)
    (c,out) log ∧ b = packet pr fuel b.parent a x f d msg c

theorem ready (h : Produced pr fuel attempts w b out c d msg a x f)
    {target : Data s} {actual : Message target}
    (eq : WhirHonestDeltaSampler.session a x f (suffix a x d msg) c =
      WhirTerminalWire.session target actual) :
    Ready pr fuel attempts w b out (write c a x f) target actual := by
  obtain ⟨seed,log,run,same⟩ := h
  have replay := WhirHonestBranchProducer.replay pr fuel attempts b.parent seed a x f d msg run
  have align := WhirHonestBranchProducer.aligned pr fuel attempts b.parent seed a x f d msg
    run eq (events w (verify s pr fuel attempts b)) out
  rw [← same] at replay align
  have pass := WhirHonestLookupSampler.passed replay
  exact ⟨pass.1,WhirTerminalWire.logged _ _ _ _ _ _ _ _ _ _ align (WhirPreludeTrace.own pass)⟩

variable {cfg : Spec d.shape.extra r} (stage : WhirStageReader.Branch c d cfg)
    (plan : WhirHonestStageSampler.Plan cfg)

theorem installed (h : Produced pr fuel attempts w b out c d msg a x f)
    (layout : Routed x stage) (values : plan.src.v = x.v)
    (routes : WhirHonestRoutes.Compatible cfg.book plan.src)
    {log : List Observation}
    (run : Run w (WhirHonestStageSampler.generate cfg pr fuel a plan) stage.payload log) :
    Ready pr fuel attempts w b out (write c a x f) (WhirHonestRebind.data a stage x f)
      (WhirHonestPackageWriter.terminal a stage x f msg) := by
  obtain ⟨_,rows,_⟩ := WhirHonestStageRun.framing cfg pr fuel a plan run
  have same := WhirHonestTerminalWriter.frame a x d msg c stage f layout plan.src stage.payload.out.gamma.2
    (WhirHonestRoutes.consistent _ _ _ _ routes) rows values
  apply ready pr fuel attempts w b out c d msg a x f h
  unfold WhirHonestDeltaSampler.session WhirTerminalWire.session
  rw [same]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestLookupReady
