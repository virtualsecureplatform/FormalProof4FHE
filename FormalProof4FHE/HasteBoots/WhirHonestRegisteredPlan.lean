module
public import FormalProof4FHE.HasteBoots.WhirHonestBranchWriter

@[expose] public section
/-! The public registration determines the pointer map and column schema.
Only membership of active entries is needed to form the source plan. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestRegisteredPlan
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirOtp (Memory)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain)
open WhirGkrTerminal (Data)
open WhirStageReader (Spec Branch pre)
open WhirHonestPointers (Plan raw Routed)
open WhirHonestChainWriter (Flags)
open WhirStageWire (publicLayout)
open WhirJointSource (Values)
open WhirGkrBooks (schema)
open WhirHonestLogs (Local)
noncomputable section

variable {s : Setup} {n m r : ℕ} {c : Chain s n m} {d : Data s}
    {cfg : Spec d.shape.extra r} (b : Branch c d cfg) (v : Values r)

def layout := publicLayout (cfg.book.parts cfg.j) b.reg

def Member := ∀ j u, (FlatMatrixFold.index (s.layers+1) u).val < d.logical j →
  raw (schema d) (layout b) v j u ∈ (s.keys.get j).table

def plan (tail : Memory) (ok : Member b v) : Plan s r :=
  ⟨schema d,layout b,v,tail,ok⟩

theorem routed (tail : Memory) (ok : Member b v) : Routed (plan b v tail ok) b :=
  fun _ => rfl

variable (pr : Digest) (fuel : ℕ) (a tail : Memory) (f : Flags s)
    (p : WhirHonestStageSampler.Plan cfg) (ok : Member b p.src.v)
    {w : World} {obs : List Observation}

theorem local_stage
    (run : WhirHonestLoop.Run w (WhirHonestStageSampler.generate cfg pr fuel a p) b.payload obs)
    (reader : WhirHonestStageReplay.Reads cfg pr fuel obs (pre cfg b.payload))
    (routes : WhirHonestRoutes.Compatible cfg.book p.src) :
    let x := plan b p.src.v tail ok
    Local pr fuel a (WhirHonestRebind.branch a b x f) x w := by
  intro x
  apply WhirHonestBranchWriter.replayed pr fuel a b x f rfl (routed b _ tail ok)
  exact WhirHonestBranchWriter.sampled pr fuel a b x p run reader rfl routes

end
end FormalProof4FHE.HasteBoots.WhirHonestRegisteredPlan
