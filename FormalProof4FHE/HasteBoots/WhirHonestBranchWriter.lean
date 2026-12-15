module
public import FormalProof4FHE.HasteBoots.WhirHonestRebind

@[expose] public section
/-! Local correctness of a generated branch. All arithmetic words come
from the writer. The input stage supplies only the sampled payload. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestBranchWriter
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirOtp (Memory)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain)
open WhirGkrTerminal (Data)
open WhirStageReader (Spec Branch pre)
open WhirHonestPointers (Plan Routed)
open WhirHonestChainWriter (Flags write)
open WhirHonestRebind (branch)
open WhirHonestResolved (Fields prover)
open WhirHonestStageRun (Emitted)
open WhirGkrBooks (schema)
open WhirHonestLogs (Local history)
noncomputable section

variable {s : Setup} {n m r : ℕ} {c : Chain s n m} {d : Data s}
    {cfg : Spec d.shape.extra r} (pr : Digest) (fuel : ℕ)
    (a : Memory) (b : Branch c d cfg) (x : Plan s r) (f : Flags s)
    {w : World} {obs : List Observation}

def Sampled := Emitted pr fuel a b (prover pr b x) w obs

theorem emitted (h : Sampled pr fuel a b x (w := w) (obs := obs)) :
    Emitted pr fuel a (branch a b x f) (prover pr (branch a b x f) x) w obs := by
  obtain ⟨plan,trace,run,sub,v,ok⟩ := h.sampled
  have eq := WhirHonestRebind.payload a b x f
  refine ⟨⟨plan,trace,?_,sub,v,?_⟩,?_⟩
  · rw [eq]; exact run
  · rw [eq]; exact ok
  · rw [eq]; exact h.reads

theorem generated (desc : x.desc = schema d) (layout : Routed x b)
    (h : Sampled pr fuel a b x (w := w) (obs := obs)) :
    Fields pr fuel a (branch a b x f) x w obs := by
  have id := desc.trans (WhirHonestRebind.description a b x f).symm
  have route := WhirHonestRebind.routed a b x f layout
  refine ⟨id,route,emitted pr fuel a b x f h,?_,⟨f.evals,rfl⟩,
    WhirHonestChainWriter.fractions c a x f,?_⟩
  · obtain ⟨plan,_,run,_,v,ok⟩ := h.sampled
    obtain ⟨_,rows,_⟩ := WhirHonestStageRun.framing cfg pr fuel a plan run
    have bank := WhirHonestRebind.bank a b x f plan.src _ ok rows
    change plan.src.v = x.v at v
    rw [v] at bank
    exact bank
  · have eq : WhirHonestChainWriter.leaves c x =
        WhirHonestStageArithmetic.leaves (branch a b x f) (prover pr (branch a b x f) x) := by
      unfold WhirHonestChainWriter.leaves
      rw [id]
      exact WhirGkrBooks.evaluated (write c a x f) _ _ _
        (WhirHonestPointers.agrees x _ route)
    rw [← eq]
    exact WhirHonestChainWriter.levels c a x f

theorem replayed (desc : x.desc = schema d) (layout : Routed x b)
    (h : Sampled pr fuel a b x (w := w) (obs := history pr fuel b w)) :
    Local pr fuel a (branch a b x f) x w := by
  unfold Local history
  rw [WhirHonestRebind.payload]
  exact generated pr fuel a b x f desc layout h

theorem sampled (plan : WhirHonestStageSampler.Plan cfg)
    (run : WhirHonestLoop.Run w (WhirHonestStageSampler.generate cfg pr fuel a plan) b.payload obs)
    (reader : WhirHonestStageReplay.Reads cfg pr fuel obs (pre cfg b.payload))
    (v : plan.src.v = x.v) (ok : WhirHonestRoutes.Compatible cfg.book plan.src) :
    Sampled pr fuel a b x (w := w) (obs := history pr fuel b w) := by
  rw [WhirHonestLogs.trace pr fuel a b w run]
  exact ⟨⟨plan,obs,run,List.Sublist.refl _,v,WhirHonestRoutes.consistent _ _ _ _ ok⟩,reader⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestBranchWriter
