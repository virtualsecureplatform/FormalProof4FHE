module
public import FormalProof4FHE.HasteBoots.WhirHonestResolved

@[expose] public section
/-! Use each stage's own replay log. Transfer to any truthful history
containing that replay without assuming that other events are disjoint. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestLogs
open InputIndexedOracle NativeTranscript ObservationReplay
open NativeRootMessage (Digest)
open WhirOtp (Memory)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain)
open WhirGkrTerminal (Data)
open WhirStageReader (Spec Branch)
open WhirHonestStageSampler (generate replay)
open WhirHonestResolved (Fields prover)
open WhirHonestPointers (Plan)
open WhirSharedMachine (shared)
open WhirPreludeTrace (events)
open WhirForkExecution (Check)
noncomputable section

theorem truthful {A : Type} (w : World) (p : Check A) : Agrees (shared w) (events w p) :=
  (OracleProgram.run_replay p).truthful (shared w)

variable {s : Setup} {n m r : ℕ} {c : Chain s n m} {d : Data s}
    {spec : Spec d.shape.extra r} (pr : Digest) (fuel : ℕ) (a : Memory)
    (b : Branch c d spec) (x : Plan s r) (w : World) {obs more : List Observation}

def history := events w (replay spec pr fuel b.payload)

def Local := Fields pr fuel a b x w (history pr fuel b w)

theorem trace {plan : WhirHonestStageSampler.Plan spec}
    (run : WhirHonestLoop.Run w (generate spec pr fuel a plan) b.payload obs) :
    history pr fuel b w = obs :=
  congrArg Prod.snd ((WhirHonestStageSampler.exact_run spec pr fuel a plan).mp run).2

theorem transfer (h : Fields pr fuel a b x w obs) (ok : Agrees (shared w) obs)
    (sub : (history pr fuel b w).Sublist more) (agree : Agrees (shared w) more) :
    Fields pr fuel a b x w more := by
  have old := WhirHonestStageRun.draws pr fuel a b (prover pr b x) h.emitted ok
  have recov := WhirHonestStageReplay.recovered spec pr fuel more
    (msg := b.payload) (w := w) ⟨old.1.1,sub⟩ agree
  obtain ⟨plan,log,run,_,v,con⟩ := h.emitted.sampled
  rw [trace pr fuel a b w run] at sub
  exact ⟨h.desc,h.layout,⟨⟨plan,log,run,sub,v,con⟩,
    old.2.1.trans recov.1.symm,old.2.2.trans recov.2.symm⟩,
    h.bank,h.evals,h.fractions,h.levels⟩

theorem local_iff :
    Local pr fuel a b x w ↔ ∃ log, Agrees (shared w) log ∧ Fields pr fuel a b x w log := by
  have ok : Agrees (shared w) (history pr fuel b w) := truthful _ _
  exact ⟨fun h => ⟨_,ok,h⟩,fun ⟨_,agree,h⟩ =>
    transfer pr fuel a b x w h agree (List.Sublist.refl _) ok⟩

theorem extend (h : Local pr fuel a b x w)
    (sub : (history pr fuel b w).Sublist more) (agree : Agrees (shared w) more) :
    Fields pr fuel a b x w more :=
  transfer pr fuel a b x w (obs := history pr fuel b w) h (truthful _ _) sub agree

end
end FormalProof4FHE.HasteBoots.WhirHonestLogs
