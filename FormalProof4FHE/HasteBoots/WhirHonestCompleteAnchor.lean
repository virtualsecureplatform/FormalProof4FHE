module
public import FormalProof4FHE.HasteBoots.WhirHonestCompletePair

@[expose] public section
/-! Recover GKR challenge receipts from the producer traces and the stage header bytes. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteAnchor
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup Branch verify)
open WhirGkrLayout (Chain)
open WhirGkrTerminal (Data)
open WhirTerminalWire (Message session)
open WhirDeltaExecution (Built)
open WhirHonestLookupReady (Ready Produced)
open WhirHonestLoop (Run)
open WhirPreludeTrace (events)
open WhirHonestStageSampler (generate)
open WhirHonestLogs (Local history)
open WhirOtp (Memory)
open WhirHonestPointers (Plan Routed)
open WhirHonestChainWriter (Flags)
open WhirGkrLink (segment)
open WhirHonestTerminalWriter (suffix)
noncomputable section

variable {s : Setup} {n m r : ℕ} (pr : Digest) (fuel attempts : ℕ) (w : World)
    (b : Branch s) (out : Built) (c : Chain s n m) (d : Data s) (msg : Message d)

def Includes (head : Input) :=
  ∀ first, WhirGroundQueries.answer (WhirLookupRetry.challenges pr fuel attempts _
    (WhirLookupLayout.rows s.keys) (WhirDeltaParent.child pr b.parent w).input) w =
    some (first,c.stage.draws) → first ++ WhirLookupTop.frame c.stage.top <+: head

theorem anchor (head : Input) (ok : Ready pr fuel attempts w b out c d msg)
    (bytes : Includes pr fuel attempts w b c head) :
    WhirMuAnchor.Anchor pr fuel w (events w (verify s pr fuel attempts b)) c.mu head := by
  obtain ⟨first,mid,_,_,start,run,_⟩ := ok.logged.2.2
  obtain ⟨x,h,rest⟩ := WhirForkExecution.split run
  obtain ⟨_,_,rest⟩ := WhirForkExecution.split rest
  obtain ⟨_,_,ret⟩ := WhirForkExecution.split rest
  have eq : x.2 = c.mu := congrArg (fun a => a.2.mu) (WhirForkExecution.returned ret)
  exact ⟨_,x.1,bytes first start.1,eq ▸ h⟩

variable (a : Memory) (x : Plan s r) (f : Flags s)
    {cfg : WhirStageReader.Spec d.shape.extra r} (stage : WhirStageReader.Branch c d cfg)
    (plan : WhirHonestStageSampler.Plan cfg)

theorem layers (h : Produced pr fuel attempts w b out c d msg a x f)
    (layout : Routed x stage) (values : plan.src.v = x.v)
    (routes : WhirHonestRoutes.Compatible cfg.book plan.src)
    {log : List Observation} (run : Run w (generate cfg pr fuel a plan) stage.payload log) :
    b.layers = segment pr fuel (session (WhirHonestRebind.data a stage x f)
      (WhirHonestPackageWriter.terminal a stage x f msg)) := by
  obtain ⟨_,rows,_⟩ := WhirHonestStageRun.framing cfg pr fuel a plan run
  have same := WhirHonestTerminalWriter.frame a x d msg c stage f layout plan.src stage.payload.out.gamma.2
    (WhirHonestRoutes.consistent _ _ _ _ routes) rows values
  obtain ⟨seed,obs,built,eq⟩ := h
  have align := WhirHonestBranchProducer.aligned pr fuel attempts b.parent seed a x f d msg
    built (data := WhirHonestRebind.data a stage x f)
    (wire := WhirHonestPackageWriter.terminal a stage x f msg)
    (by unfold WhirHonestDeltaSampler.session session; rw [same]; rfl) obs out
  rw [← eq] at align
  exact align.1

theorem sample (ok : Local pr fuel a stage x w) :
    WhirHonestCompleteLogs.Sample pr fuel w cfg stage.payload (history pr fuel stage w) := by
  have draw := WhirHonestStageRun.draws pr fuel a stage _ ok.emitted
    (WhirHonestLogs.truthful _ _)
  obtain ⟨u,log,run,_⟩ := ok.emitted.sampled
  refine ⟨⟨a,u,?_⟩,draw.2.1,draw.2.2⟩
  rw [WhirHonestLogs.trace pr fuel a stage w run]
  exact run

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteAnchor
